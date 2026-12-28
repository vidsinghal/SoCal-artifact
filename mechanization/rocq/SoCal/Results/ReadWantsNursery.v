(** * Nonroot allocation lookups require pending occupancy
    (lem:read-wants-nursery)

    An allocation lookup is a rule premise constraining the input [A] at
    one exact key, [A(R.π) = v]. [a_lookup] is the census: the six rules
    that carry one, and the key and value each reads, as the rule instance
    fixes them (T-DataConstructor's entry is computed from its own chain
    data, [Ls'] when [p > 0], [L :: Ls] when [p = 0]):
    - T-LetLoc-Start: [A(R.ε) = φ], at the region's root, not a location;
    - T-LetLoc-Advance-Tags and T-LetLoc-Advance-Field:
      [A(ρ) = L'^ρ], [ρ] the binder's position;
    - T-LetLoc-After: [A(ρ) = L'^ρ], the argument;
    - T-DataConstructor: [A(ρ) = L'_{p-1}^ρ] or [A(ρ) = L_m^ρ];
    - T-App: [A(ρ_out) = L'_out^{ρ_out}].
    Nothing else is counted: freshness ranges over the whole environment,
    a where-block update writes the conclusion's or a premise's [A],
    T-LetRegion's [A'' ∖ R] removes a key, the bootstrap environments of
    T-FunctionDef and T-Program are built, and T-Var's and
    T-Concrete-Loc's output equation is not a lookup.

    - [a_lookup_holds]: each counted lookup is a premise the node carries:
      it holds of the node's own input [A] at the node's [Θ].
    - [a_lookup_defined], [a_lookup_rule]: the six rules, and only they,
      carry one.
    - [lem_read_wants_nursery] (node level) and [read_wants_nursery_at]
      (occurrence level, by address in a valid tree): when the value is a
      location [E] and the path is nonempty, some [L_x^ρ] is in the node's
      own input pending set, at that same position. The witness is
      existential: [L_x] need not be [E].
    - Per rule: at Advance-Tags, Advance-Field and T-App the entry itself
      is pending ([rwn_entry_pending]); at T-DataConstructor the
      destination is ([rwn_data]); at T-LetLoc-After the entry is not
      pending, and no witness at its position is the entry ([rwn_after]);
      at T-LetLoc-Start the lookup is at a root and is [φ] ([rwn_start]).

    Only each node's own rule premises are read: no premise subderivation,
    store invariant, configuration witness or frontier totality. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs Names Results.Names Traversal Deriv Results.Deriv Chains Results.Chains
  Typing Results.Typing Results.AllocDomain Results.Nursery.

(** The lookup a rule instance carries, read off the node. *)
Definition a_lookup (lab : TLabel) : option (Pos * Obs) :=
  match lrule lab, lconcl lab with
  | RStart, JExp j =>
      match ej_e j with ELetLoc _ (LStart R _) _ => Some (MkPos R [], OPhi) | _ => None end
  | RTags _ _, JExp j =>
      match ej_e j with ELetLoc l (LAdvTags l' _) _ => Some (loc_pos l, OLoc l') | _ => None end
  | RField, JExp j =>
      match ej_e j with ELetLoc l (LAdvField l' _ _ _) _ => Some (loc_pos l, OLoc l') | _ => None end
  | RAfter, JExp j =>
      match ej_e j with ELetLoc l (LAfter t') _ => Some (loc_pos l, OLoc (lty_loc t')) | _ => None end
  | RData τs Ls Ls', JExp j =>
      match ej_e j with
      | EData _ l args =>
          let m := num_factored τs (lty_ty (ej_t j)) in
          let p := length args - m in
          (λ a, (loc_pos l, OLoc (MkLoc a (loc_pos l)))) <$>
            (if decide (0 < p) then Ls' !! (p - 1) else (loc_atom l :: Ls) !! m)
      | _ => None
      end
  | RApp _ _ _, JExp j =>
      match ej_e j with EApp _ _ _ => Some (loc_pos (lty_loc (ej_t j)), OLoc (lty_loc (ej_t j))) | _ => None end
  | _, _ => None
  end.

(** The six rules. *)
Definition lookup_rule (r : RuleName) : Prop :=
  r = NStartR ∨ r = NTagsR ∨ r = NFieldR ∨ r = NAfterR ∨ r = NDataR ∨ r = NAppR.

(** The input components of a node. *)
Definition jinputs (lab : TLabel) : option (Theta * AlCtx) :=
  match lconcl lab with JExp j => Some (ej_theta j, ej_in j) | _ => None end.

Lemma a_lookup_rule lab ρ o : a_lookup lab = Some (ρ, o) → lookup_rule (rule_name (lrule lab)).
Proof.
  unfold a_lookup, lookup_rule. destruct (lrule lab), (lconcl lab); simpl; try discriminate; intros _; tauto.
Qed.

Section rwn.
  Context {DD : Decls} {FD : list FunDecl}.

  Local Ltac dj := let Θ := fresh "Θ" in let Γ := fresh "Γ" in let Σ := fresh "Σ" in let C := fresh "C" in
    let A := fresh "A" in let N := fresh "N" in let U := fresh "U" in let e := fresh "e" in let t := fresh "t" in
    let A' := fresh "A'" in let N' := fresh "N'" in let U' := fresh "U'" in
    intros [Θ [Γ Σ C] [A N U] e t [A' N' U']].

  (** Each counted lookup holds of the node's own input [A]. *)
  Theorem a_lookup_holds lab ρ o :
    RuleConcl DD FD lab → a_lookup lab = Some (ρ, o) →
    ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρ o.
  Proof.
    destruct lab as [r J]. unfold RuleConcl, a_lookup, jinputs. simpl.
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]| | |]; [|destruct r; done..].
    simpl. intros Hr Hl. exists Θ, (MkAlCtx A N U). split; [done|]. simpl.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R0 L]; try discriminate Hl.
    - (* T-App *)
      destruct e as [|f locs args| | | | |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ho & _). exact Ho.
    - (* T-DataConstructor *)
      destruct e as [| |K l args| | | |]; try discriminate. simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & H0 & _).
      destruct (decide _) as [Hlt|Hle]; simpl in Hl.
      + destruct (Ls' !! _) as [a|] eqn:Ha; simpl in Hl; [|discriminate]. injection Hl as <- <-.
        destruct (Hp Hlt) as (a' & Ha' & Ho). injection Ha' as <-. exact Ho.
      + destruct ((loc_atom l :: Ls) !! _) as [a|] eqn:Ha; simpl in Hl; [|discriminate]. injection Hl as <- <-.
        destruct (H0 ltac:(lia)) as (a' & Ha' & Ho & _). injection Ha' as <-. exact Ho.
    - (* T-LetLoc-Start *)
      destruct e as [| | | |l [R τ| | |] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & Ho & _). exact Ho.
    - (* T-LetLoc-Advance-Tags *)
      destruct e as [| | | |l [|l' K| |] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & Ho & _). exact Ho.
    - (* T-LetLoc-Advance-Field *)
      destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & _ & Ho & _). exact Ho.
    - (* T-LetLoc-After *)
      destruct e as [| | | |l [| |t'|] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & Ho & _). exact Ho.
  Qed.

  (** Each of the six rules carries its lookup. *)
  Theorem a_lookup_defined lab :
    RuleConcl DD FD lab → lookup_rule (rule_name (lrule lab)) → is_Some (a_lookup lab).
  Proof.
    destruct lab as [r J]. unfold RuleConcl, a_lookup, lookup_rule. simpl.
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|j|j|j];
      [|destruct r; simpl; try done; intros _ H; repeat destruct H as [H|H]; discriminate ..].
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R0 L]; simpl;
      try (intros _ H; repeat destruct H as [H|H]; discriminate).
    - destruct e; try done; by eexists.
    - destruct e as [| |K l args| | | |]; try done. simpl. intros Hr _.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hp & H0 & _).
      destruct (decide _) as [Hlt|Hle].
      + destruct (Hp Hlt) as (a & Ha & _). rewrite Ha. by eexists.
      + destruct (H0 ltac:(lia)) as (a & Ha & _). rewrite Ha. by eexists.
    - destruct e as [| | | |l [| | |] e0| |]; try done; by eexists.
    - destruct e as [| | | |l [| | |] e0| |]; try done; by eexists.
    - destruct e as [| | | |l [| | |] e0| |]; try done; by eexists.
    - destruct e as [| | | |l [| | |] e0| |]; try done; by eexists.
  Qed.

  (** lem:read-wants-nursery, at a node: a location-valued lookup at a
      nonempty path has a location at the same position in the node's own
      input pending set. *)
  Theorem lem_read_wants_nursery lab ρ E :
    RuleConcl DD FD lab → a_lookup lab = Some (ρ, OLoc E) → pos_path ρ ≠ [] →
    ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ∃ Lx, MkLoc Lx ρ ∈ ac_N Ω.
  Proof.
    destruct lab as [r J]. unfold RuleConcl, a_lookup, jinputs. simpl.
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]| | |]; [|destruct r; done..].
    simpl. intros Hr Hl Hπ. exists Θ, (MkAlCtx A N U). split; [done|]. simpl.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R0 L]; try discriminate Hl.
    - (* T-App: the output location itself *)
      destruct e as [|f locs args| | | | |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _). exists (loc_atom (lty_loc t)).
      by destruct (lty_loc t).
    - (* T-DataConstructor: the destination *)
      destruct e as [| |K l args| | | |]; try discriminate. simpl in Hr.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
      assert (Hρ : ρ = loc_pos l).
      { destruct (decide _); simpl in Hl; [destruct (Ls' !! _)|destruct ((loc_atom l :: Ls) !! _)];
          simpl in Hl; try discriminate; by injection Hl as <- _. }
      subst ρ. exists (loc_atom l). by destruct l.
    - (* T-LetLoc-Start: its lookup is [φ] *)
      destruct e as [| | | |l [R τ| | |] e0| |]; try discriminate.
    - (* T-LetLoc-Advance-Tags: the entry itself *)
      destruct e as [| | | |l [|l' K| |] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (Hp & _ & HN & _). exists (loc_atom l'). rewrite <-Hp. by destruct l'.
    - (* T-LetLoc-Advance-Field: the entry itself *)
      destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (Hp & _ & _ & HN & _). exists (loc_atom l'). rewrite <-Hp. by destruct l'.
    - (* T-LetLoc-After: its guarded premise *)
      destruct e as [| | | |l [| |t'|] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & _ & _ & _ & _ & _ & Hg & _). by apply Hg.
  Qed.

  (** The same at an address of a valid tree. *)
  Corollary read_wants_nursery_at t a lab ρ E :
    TValid DD FD t → label_at t a = Some lab → a_lookup lab = Some (ρ, OLoc E) → pos_path ρ ≠ [] →
    ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc E) ∧ ∃ Lx, MkLoc Lx ρ ∈ ac_N Ω.
  Proof.
    intros Hv Hl Ha Hπ. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done].
    injection Hl as Hl. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hl. subst lab0.
    apply TValid_adequacy in Hvs as [Hr _].
    destruct (lem_read_wants_nursery lab ρ E Hr Ha Hπ) as (Θ & Ω & Hj & Hw).
    destruct (a_lookup_holds lab ρ (OLoc E) Hr Ha) as (Θ' & Ω' & Hj' & Ho). rewrite Hj in Hj'. injection Hj' as <- <-.
    exists Θ, Ω. done.
  Qed.

  (** ** Per rule *)

  (** Advance-Tags, Advance-Field and T-App: the entry itself is pending,
      at any path. *)
  Theorem rwn_entry_pending lab ρ E :
    RuleConcl DD FD lab → a_lookup lab = Some (ρ, OLoc E) →
    rule_name (lrule lab) = NTagsR ∨ rule_name (lrule lab) = NFieldR ∨ rule_name (lrule lab) = NAppR →
    loc_pos E = ρ ∧ ∃ Θ Ω, jinputs lab = Some (Θ, Ω) ∧ E ∈ ac_N Ω.
  Proof.
    destruct lab as [r J]. unfold RuleConcl, a_lookup, jinputs. simpl.
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]| | |]; [|destruct r; done..].
    simpl. intros Hr Hl Hn.
    destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R0 L]; try discriminate Hl;
      simpl in Hn; try (exfalso; repeat destruct Hn as [Hn|Hn]; discriminate).
    - destruct e as [|f locs args| | | | |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & HN & _). split; [done|]. by exists Θ, (MkAlCtx A N U).
    - destruct e as [| | | |l [|l' K| |] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (Hp & _ & HN & _). split; [done|]. by exists Θ, (MkAlCtx A N U).
    - destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try discriminate. injection Hl as <- <-.
      destruct Hr as (Hp & _ & _ & HN & _). split; [done|]. by exists Θ, (MkAlCtx A N U).
  Qed.

  (** T-DataConstructor: the destination is pending at the lookup's
      position, at any path; at [p = 0] the entry is pending as well. *)
  Theorem rwn_data τs Ls Ls' j ρ E :
    RuleConcl DD FD (MkTLabel (RData τs Ls Ls') (JExp j)) → a_lookup (MkTLabel (RData τs Ls Ls') (JExp j)) = Some (ρ, OLoc E) →
    ∃ K l args, ej_e j = EData K l args ∧ loc_pos l = ρ ∧ loc_pos E = ρ ∧ l ∈ ac_N (ej_in j) ∧
      (length args - num_factored τs (lty_ty (ej_t j)) = 0 → E ∈ ac_N (ej_in j)).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. unfold RuleConcl, a_lookup. simpl. intros Hr Hl.
    destruct e as [| |K l args| | | |]; try discriminate. simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HN & _ & _ & _ & _ & H0 & _).
    exists K, l, args. destruct (decide _) as [Hlt|Hle]; simpl in Hl.
    - destruct (Ls' !! _) as [a|]; simpl in Hl; [|discriminate]. injection Hl as <- <-.
      split_and!; [done|done|done|done|]. intros Hp. lia.
    - destruct ((loc_atom l :: Ls) !! _) as [a|] eqn:Ha; simpl in Hl; [|discriminate]. injection Hl as <- <-.
      split_and!; [done|done|done|done|]. intros _. destruct (H0 ltac:(lia)) as (a' & Ha' & _ & Hin).
      by injection Ha' as <-.
  Qed.

  (** T-LetLoc-After: the entry is not pending; at a nonempty path some
      location at its position is, and none of those is the entry. *)
  Theorem rwn_after j ρ E :
    RuleConcl DD FD (MkTLabel RAfter (JExp j)) → a_lookup (MkTLabel RAfter (JExp j)) = Some (ρ, OLoc E) →
    E ∉ ac_N (ej_in j) ∧ (pos_path ρ ≠ [] → ∃ Lx, MkLoc Lx ρ ∈ ac_N (ej_in j)) ∧
    ∀ Lx, MkLoc Lx ρ ∈ ac_N (ej_in j) → MkLoc Lx ρ ≠ E.
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. unfold RuleConcl, a_lookup. simpl. intros Hr Hl.
    destruct e as [| | | |l [| |t'|] e0| |]; try discriminate. injection Hl as <- <-.
    destruct Hr as (_ & _ & _ & _ & _ & HnN & Hg & _). split_and!; [done|done|].
    intros Lx Hx Heq. apply HnN. by rewrite <-Heq.
  Qed.

  (** T-LetLoc-Start: its lookup is at a region root and is [φ]; it is
      outside the lemma's hypotheses on both counts. *)
  Theorem rwn_start j ρ o :
    a_lookup (MkTLabel RStart (JExp j)) = Some (ρ, o) → pos_path ρ = [] ∧ o = OPhi.
  Proof.
    destruct j as [Θ G Ω e t Ω']. unfold a_lookup. simpl.
    destruct e as [| | | |l [R τ| | |] e0| |]; try discriminate. by injection 1 as <- <-.
  Qed.
End rwn.
