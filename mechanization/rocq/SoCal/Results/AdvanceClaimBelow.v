(** * lem:advance-claim-below and lem:family-frontier at the location advances

    The Rocq counterparts of Lean's [lem_advance_claim_below]
    ([Results/AdvanceClaimBelow.lean]) and [lem_family_frontier]
    ([Results/FamilyFrontier.lean]).

    The setting is lem:claim-descends's, read at the root input only, as in
    lem:constructor-claim-below ([Results.ConstructorClaimBelow]); [J] is a
    T-LetLoc-Advance-Tags or T-LetLoc-After node of [t] at [pJ] whose [C],
    [A] (pointwise), [N] and [U] are the root's, at position [ρ], with
    argument [l']. Its premises are read at its own [Θ], which agrees with the
    root's at [ρ]'s region.

    - The frame, at a position [ρ] and a fixed branch [S] (shared by both
      rules): [fr_down] (Part A's descent, given the rule's own reading at
      [ρ]) and [fr_direct] (the one-key case: the direct consumer
      lem:claim-ascent returns).
    - [fr_b3]: lem:constructor-claim-below's case B3 at a general root entry
      [E₀]: the consumer's field links are root entries, a link recorded
      only by an enclosing T-LetLoc-Advance-Field being refused through
      lem:entry-follows (the empty sequence by the caller's [Hempty]); the
      bound by swf:member-front, at every frontier witness of [E₀].
    - T-LetLoc-Advance-Tags: [tags_facts], [tags_core] (Part A's Tags
      reading, both [m = 0] and [m ≥ 1]), [tags_b1] ([J]'s own field chain
      carries the consumable's end to [f] below [κ]),
      [lem_advance_claim_below_tags].
    - T-LetLoc-After: [after_facts], [lem_advance_claim_below_after].
    - lem:family-frontier: [lem_family_frontier_tags],
      [lem_family_frontier_after], from [Results.FamilyFrontier]'s core.

    Not assumed: [CfgWF], invariants at interior judgments, the family-wide
    bound, preservation. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Names Results.Names Rename Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Results.VWFMeta
  Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent Results.Coherent Prepare Admission
  Results.Admission Alloc Results.Alloc StoreWF Results.AllocDomain Results.OutputAtoms Flow Results.Flow
  Results.Weaken Results.CEnv Results.Nursery Results.ClaimFlow Results.CallDisjoint Results.BinderScope
  Results.RootAtom Results.ChainDense Results.ClaimDescends Results.ClaimAscent Results.EntryFollows
  Results.ChainForward Results.LivePrefix Results.ClaimDescendsFull Results.ClaimBelow Results.ChainWalk
  Results.ConstructorClaimBelow Results.FamilyFrontier.

(** ** Readings of the rules *)

(** A factored field index of a constructor of [τ] is a one-key path of [τ]. *)
Lemma fac_PathOf {DD} τ K τs jj τj :
  WfDecl DD → InCtors DD τ K τs → 1 ≤ jj → jj ≤ num_factored τs τ → τs !! (jj - 1) = Some τj →
  PathOf DD τ [MkKey K jj] ∧ TypeOfField DD K jj τj.
Proof.
  intros Hwf Hc Hj1 Hj2 Hl.
  assert (Htf : TypeOfField DD K jj τj) by (apply (TypeOfField_of_InCtors τ K τs); [apply Hwf|done|done|done]).
  split; [|done].
  assert (Hfac : InFac DD τ (MkKey K jj)).
  { exists τs, τj. simpl. split_and!; [done|lia|done|]. apply (proj1 (num_factored_spec _ _ _ _ _ Hwf Hc Hl)). lia. }
  econstructor; [exact Hfac|exact Htf|constructor].
Qed.

Lemma rule_tags_inv {DD} τs L0 Θ G Ω l l' K e0 t Ω' :
  Rule_Tags DD τs L0 (MkEJ Θ G Ω (ELetLoc l (LAdvTags l' K) e0) t Ω') →
  loc_pos l' = loc_pos l ∧ ObsAt DD Θ (ac_A Ω) (loc_pos l) (OLoc l') ∧ l' ∈ ac_N Ω ∧
  (∃ τρ, TyAt DD Θ (loc_pos l) τρ ∧ InCtors DD τρ K τs ∧ length τs > num_factored τs τρ ∧
     FieldChain DD (tc_C G) (MkLoc L0 (loc_pos l)) K (S (num_factored τs τρ)) l') ∧
  ChainRoot (tc_C G) l' (MkLoc L0 (loc_pos l)) ∧
  (∀ κ π' Lx, PathsAt DD Θ (loc_pos l) (κ :: π') → MkLoc Lx (pos_extend (loc_pos l) (κ :: π')) ∈ ac_N Ω →
     Lx = L0 ∧ kcon κ ≠ K).
Proof. destruct G as [Γ Σ C], Ω as [A N U]. simpl. intros (H1 & H2 & H3 & H4 & H5 & H6 & _). split_and!; done. Qed.

Lemma rule_after_inv {DD} Θ G Ω l t' e0 t Ω' :
  Rule_After DD (MkEJ Θ G Ω (ELetLoc l (LAfter t') e0) t Ω') →
  loc_pos (lty_loc t') = loc_pos l ∧ ObsAt DD Θ (ac_A Ω) (loc_pos l) (OLoc (lty_loc t')) ∧
  TyAt DD Θ (loc_pos l) (lty_ty t') ∧ lty_loc t' ∈ ac_U Ω ∧ lty_loc t' ∉ ac_N Ω.
Proof. destruct G as [Γ Σ C], Ω as [A N U]. simpl. intros (H1 & H2 & _ & H4 & H5 & H6 & _). split_and!; done. Qed.

(** The only edge leaving a body rule's input enters its continuation. *)
Lemma Gen_from_in_body t q z r :
  Gen t (MkBnd q SIn) z → rname_at t q = Some r → body_rule r → z = MkBnd (q ++ [0]) SIn.
Proof.
  intros H Hr Hb. inversion H; subst; try reflexivity; exfalso;
    unfold one_step, body_rule in *; repeat match goal with H : _ ∨ _ |- _ => destruct H end; subst; congruence.
Qed.

(** A T-LetLoc-Advance-Field's argument is pending at its own input. *)
Lemma letloc_field_argN {DD FD} t a lab kk la Ka ia ta :
  TValid DD FD t → label_at t a = Some lab → letloc_entry lab = Some (kk, LAdvField la Ka ia ta) →
  la ∈ BN t (MkBnd a SIn).
Proof.
  intros Hv Hl He. unfold label_at in Hl. destruct (subtree_at t a) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab0 ks]. simpl in Hl. subst lab0.
  unfold letloc_entry in He. shapes Hvs; simpl in He; try done.
  injection He as -> -> -> -> ->. apply adequacy_Field in Hvs as (Hr & _). simpl in Hr.
  unfold BN. simpl. rewrite (nodeJ_at t a _ Hs). simpl. apply Hr.
Qed.

(** After a T-LetLoc-Advance-Tags, its continuation observes the rule's
    own bound location at the rule's position. *)
Lemma tags_child_obs {DD FD} t p τs L0 Θ G Ω l l' K e0 τ Ω' :
  TValid DD FD t →
  label_at t p = Some (MkTLabel (RTags τs L0) (JExp (MkEJ Θ G Ω (ELetLoc l (LAdvTags l' K) e0) τ Ω'))) →
  ObsAt DD Θ (BA t (MkBnd (p ++ [0]) SIn)) (loc_pos l) (OLoc l).
Proof.
  intros Hv Hl. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done]. injection Hl as Hl.
  pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks]. simpl in Hl. subst lab.
  destruct G as [Γ Σ C], Ω as [A N U].
  apply adequacy_Tags in Hvs as (Hr & k & -> & Hvk & Hp).
  apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hck & _ & HAk & _).
  rewrite (BA_child t p _ 0 k SIn Θ Gk (MkAlCtx Ak Nk Uk) τ Ok Hs eq_refl ltac:(by rewrite Hck)). simpl.
  destruct (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) as [A'|] eqn:Ha;
    [|by simpl in HAk].
  simpl in HAk. rename HAk into HE.
  pose proof Ha as (τR & f & HΘ & Hpth & _)%a_desc_Some.
  destruct (PathOf_TypeAt _ _ Hpth) as [τ0 Ht0].
  pose proof (a_desc_observe_in A _ _ _ A' _ Ha ltac:(rewrite HΘ; simpl; exact (Desc_self _ _ _ Ht0))) as Ho.
  rewrite pos_eta in Ho. destruct l as [La lp]. unfold ObsAt. simpl in *.
  apply (Observe_proper_1 A'); [exact HE|exact Ho].
Qed.

(** ** The frame *)

Section frame.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hcc : ClauseComplete t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (St : Store) (M : MEnv) (Lb : Atom) (Rb : Region).
  Context (Hwf : WfDecl DD) (Hwl : WLog (AllocPos DD Θ M) St) (Hsort : AOfSort DD Θ (ac_A Ω)) (HM : MWF DD Θ M)
    (Hswf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M St)
    (Hsb : SinglyBoundAgainst e FD Lb Rb) (Hout : ∀ y, y ∈ ac_U Ω' → pos_path (loc_pos y) = []).
  Context (ρ : Pos) (E0 : Loc) (HE0 : Observe DD Θ (ac_A Ω) (pos_region ρ) [] (OLoc E0)).

  Local Notation C0 := (tc_C G).

  Lemma fr_cr : CReal DD Θ St C0 M. Proof. apply Hswf. Qed.
  Lemma fr_nur : Nursery DD Θ St M (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma fr_walk : ClaimsWalk DD Θ St M (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma fr_mf : MemberFront DD Θ St (ac_A Ω) M (ac_N Ω) (ac_U Ω). Proof. apply Hswf. Qed.
  Lemma fr_uses : ChainsUses C0 (ac_N Ω). Proof. apply Hswf. Qed.
  Lemma fr_sc : ScopeDisc e. Proof. exact (SinglyBound_ScopeDisc_main _ _ _ _ Hsb). Qed.
  Lemma fr_wo : WriteOnce St. Proof. apply Hwl. Qed.
  Lemma fr_E : ExpClause (tconcl t). Proof. by rewrite Hc. Qed.
  Lemma fr_EP : IsExpOrPat (tconcl t). Proof. by rewrite Hc. Qed.

  Lemma fr_disj x : x ∈ ac_U Ω → x ∈ ac_N Ω → False.
  Proof. intros HU HN. exact (Nursery_ClaimsWalk_disjoint _ _ _ _ _ (proj2 HM) fr_nur fr_walk HN HU). Qed.

  (** A node's [Θ] agrees with the root's at [ρ]'s region. *)
  Lemma fr_theta c lab : label_at t c = Some lab → judg_theta (lconcl lab) !! pos_region ρ = Θ !! pos_region ρ.
  Proof.
    intros Hl. pose proof (theta_grows (DD := DD) (FD := FD) t c lab Hv fr_EP Hl) as Hsub. rewrite Hc in Hsub.
    exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0).
  Qed.

  Section branch.
  Context (Sb : list Bnd) (HS : Branch t Sb) (Hin : MkBnd [] SIn ∈ Sb).

  (** The rule's own reading at [ρ]: a constructor on the branch taking the
      factored field [κ] of a pending destination [L_z^ρ], that field
      pending too, with [L_z^ρ] the chain root of a pending [A(ρ)]. *)
  Definition PartA : Prop :=
    ∀ z κ cz Ee, FieldConsumes DD t cz (MkLoc z (pos_extend ρ [κ])) (MkLoc z ρ) κ → MkBnd cz SIn ∈ Sb →
      MkLoc z (pos_extend ρ [κ]) ∈ ac_N Ω → MkLoc z ρ ∈ ac_N Ω →
      ObsAt DD Θ (ac_A Ω) ρ (OLoc Ee) → Ee ∈ ac_N Ω → ChainRoot C0 Ee (MkLoc z ρ) → False.

  (** Part A's descent: a pending destination strictly below [ρ], of a
      constructor on the branch, is refused. *)
  Theorem fr_down : PartA →
    ∀ n π1 c a, length π1 = S n → DestAt (DD := DD) t c (MkLoc a (pos_extend ρ π1)) → MkBnd c SIn ∈ Sb →
      MkLoc a (pos_extend ρ π1) ∈ ac_N Ω → False.
  Proof.
    intros HpA n. induction n as [|n IH]; intros π1 c a Hlen Hd HcS HaN;
      (destruct (exists_last (l := π1)) as (π0 & κ & ->); [by intros ->; simpl in Hlen|]);
      rewrite <-pos_extend_app in Hd, HaN;
      (destruct (lem_claim_descends DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb (pos_extend ρ π0) κ E0 a c Hwf Hwl Hv Hcc Hc
        Hsort HM Hswf Hsb Hout HE0 Hd HaN HS HcS) as (n' & ls & ks & cz & Hds & E & HE & HEN & _));
      pose proof Hds as (_ & _ & _ & _ & Hpend & _ & ((_ & HczS & _) & _ & _) & Hfc & HzN & E' & HE' & Hroot).
    - destruct π0; [|rewrite length_app in Hlen; simpl in Hlen; lia].
      rewrite pos_extend_nil in Hfc, HzN, Hpend, Hroot, HE, HE'.
      assert (E' = E) as -> by (by injection (Observe_functional _ _ _ _ _ HE' HE)).
      exact (HpA (ls n') κ cz E Hfc HczS (Hpend n' ltac:(lia)) HzN HE HEN Hroot).
    - apply (IH π0 cz (ls n')); [rewrite length_app in Hlen; simpl in Hlen; lia|exact (FieldConsumes_DestAt _ _ _ _ _ Hfc)
        |exact HczS|exact HzN].
  Qed.

  (** The one-key case: lem:claim-ascent's chain-mediated alternative is the
      rule's own reading or the descent; so the consumable stands one key
      below [ρ] and a constructor on the branch consumes it directly, as the
      factored field [κ] of its pending destination [L_u^ρ]. *)
  Theorem fr_direct π0 κ Lu : PartA → MkLoc Lu (pos_extend ρ (π0 ++ [κ])) ∈ ac_U Ω →
    π0 = [] ∧ ∃ c, FieldConsumes DD t c (MkLoc Lu (pos_extend ρ [κ])) (MkLoc Lu ρ) κ ∧ MkBnd c SIn ∈ Sb ∧
      MkLoc Lu ρ ∈ ac_N Ω.
  Proof.
    intros HpA HU.
    assert (HU1 : MkLoc Lu (pos_extend (pos_extend ρ π0) [κ]) ∈ ac_U Ω) by (by rewrite pos_extend_app).
    destruct (lem_claim_ascent DD FD t Θ G Ω e τ̂ Ω' St M Lb Rb Sb (pos_extend ρ π0) κ E0 Lu Hwf Hwl Hv Hcc Hc Hsort HM
      Hswf Hsb Hout HE0 HU1 HS Hin) as (c & Hfirst & [(Hfc & HdN & _)|((La & n & ls & ks & cz & _ & _ & Hds & _) & _)]).
    2: { exfalso. pose proof Hds as (_ & _ & _ & _ & Hpend & _ & ((_ & HczS & _) & _ & _) & Hfc & HzN & E' & HE' & Hroot).
      destruct π0 as [|κ0 π0'].
      - rewrite pos_extend_nil in Hfc, HzN, Hpend, Hroot, HE', Hds.
        destruct (descends_closing DD FD t Θ G Ω e τ̂ Ω' St M Sb ρ κ La c n ls ks cz Hv Hcc Hc fr_wo Hsort HM fr_cr fr_nur
          fr_uses Hds) as (E & HE & HEN & _).
        assert (E' = E) as -> by (by injection (Observe_functional _ _ _ _ _ HE' HE)).
        exact (HpA (ls n) κ cz E Hfc HczS (Hpend n ltac:(lia)) HzN HE HEN Hroot).
      - exact (fr_down HpA (length π0') (κ0 :: π0') cz (ls n) eq_refl (FieldConsumes_DestAt _ _ _ _ _ Hfc) HczS HzN). }
    destruct Hfirst as ((_ & HcS & _) & _ & _).
    destruct π0 as [|κ0 π0'].
    2: { exfalso. exact (fr_down HpA (length π0') (κ0 :: π0') c Lu eq_refl (FieldConsumes_DestAt _ _ _ _ _ Hfc) HcS HdN). }
    rewrite pos_extend_nil in Hfc, HdN. split; [done|]. by exists c.
  Qed.

  End branch.

  (** ** Case B3 at a general root entry

      A constructor at [c] consuming [L_u^{ρ.κ}] directly, as the factored
      field [κ] of its pending destination [L_u^ρ]. Its field links up to
      the field are the root [C]'s entries and pending at the root input:
      a link recorded only by an enclosing T-LetLoc-Advance-Field is
      refused through lem:entry-follows from the root entry [E₀], at its
      last replacement, or, with no replacement, by [Hempty]. The
      [j]-th link then holds the consumable's traversal end at [κ], and
      swf:member-front bounds it by every frontier witness of [E₀]. *)
  Theorem fr_b3 c Lu κ Ee τ :
    FieldConsumes DD t c (MkLoc Lu (pos_extend ρ [κ])) (MkLoc Lu ρ) κ → MkLoc Lu ρ ∈ ac_N Ω →
    MkLoc Lu (pos_extend ρ [κ]) ∈ ac_U Ω → ObsAt DD Θ (ac_A Ω) ρ (OLoc Ee) → TyAt DD Θ ρ τ →
    (∀ k, Ee = MkLoc k ρ → MkLoc k ρ ∈ ac_N Ω → ChainRoot C0 Ee (MkLoc Lu ρ) → False) →
    ∃ K2 jj τs2 τj, κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
      TyAt DD Θ (pos_extend ρ [κ]) τj ∧ TypeAt DD τ [κ] τj ∧
      ∃ cx ce, MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cx ∧ VWF DD St (pos_extend ρ [κ]) cx τj ce ∧
        ∀ cf, Front DD Θ St M (ac_N Ω) Ee cf → ∀ πe, PathOf DD τj πe →
          ∃ a b, root_at ce πe = Some a ∧ root_at cf (κ :: πe) = Some b ∧ a ≤ b.
  Proof.
    intros Hfc HdN HU HEe HTr Hempty.
    destruct Hfc as (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & jj &
      HD & -> & Hj1 & Hj2 & _).
    pose proof HD as [Hlc Hrc].
    pose proof (fr_theta c _ Hlc) as Hθc. simpl in Hθc.
    destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hrc)
      as (HK2 & HT2 & Hlen2 & HLs2 & HLs2' & Hfac2 & _ & _ & HdNc & HLsN2 & _). simpl in HT2, Hfac2, HdNc, HLsN2.
    assert (Htc : lty_ty tc = τ) by (eapply TyAt_functional; [exact (TyAt_theta_eq Θc Θ ρ _ Hθc HT2)|exact HTr]).
    destruct (Hfac2 jj Hj1 Hj2) as (ajj & ajj1 & τj & _ & _ & Hτj & _).
    (* the field's type at [ρ.κ]: [K]'s own value premise, read at the root's [Θ] *)
    assert (HTj : TyAt DD Θ (pos_extend ρ [MkKey K2 jj]) τj).
    { pose proof Hlc as Hlc'. unfold label_at in Hlc'. destruct (subtree_at t c) as [sc|] eqn:Hsc'; [|done].
      injection Hlc' as Hlc'. pose proof (TValid_subtree _ _ _ Hv Hsc') as Hvc. destruct sc as [labc ksc].
      simpl in Hlc'. subst labc. apply adequacy_Data in Hvc as (_ & Hlenk & Hks).
      destruct (lookup_lt_is_Some_2 args2 (jj - 1)) as [v Hvj]; [apply lookup_lt_Some in Hτj; lia|].
      destruct (lookup_lt_is_Some_2 ksc (jj - 1)) as [kc Hkc]; [apply lookup_lt_Some in Hvj; lia|].
      destruct (Hks (jj - 1) v kc Hvj Hkc) as (Hvk & H1 & _).
      destruct (H1 ltac:(lia)) as (τj' & Hτj' & Hp). rewrite Hτj in Hτj'. injection Hτj' as <-.
      apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hck & _).
      pose proof (value_TyAt kc _ _ _ _ _ _ Hvk Hck) as HTk. simpl in HTk.
      replace (S (jj - 1)) with jj in HTk by lia. exact (TyAt_theta_eq Θc Θ (pos_extend ρ [MkKey K2 jj]) τj Hθc HTk). }
    rewrite Htc in HK2, Hj2, Hfac2, HLsN2, HLs2.
    set (κ := MkKey K2 jj) in *.
    assert (Hτκ : TypeAt DD τ [κ] τj).
    { destruct HTr as (τR & HΘR & HtR). destruct HTj as (τR' & HΘR' & HtR'). simpl in HΘR', HtR'.
      rewrite HΘR in HΘR'. injection HΘR' as <-. destruct (TypeAt_app_inv _ _ _ _ HtR') as (τ0 & H0' & H1).
      by rewrite (TypeAt_functional _ _ _ _ H0' HtR) in H1. }
    set (lsK := λ i, default Lu ((Lu :: Ls2) !! i)).
    assert (HlsK : ∀ i, i ≤ num_factored τs2 τ → (Lu :: Ls2) !! i = Some (lsK i)).
    { intros i' Hi. unfold lsK. destruct ((Lu :: Ls2) !! i') eqn:H; [done|]. apply lookup_ge_None in H. simpl in H. lia. }
    assert (HKN : ∀ i, i ≤ num_factored τs2 τ → MkLoc (lsK i) ρ ∈ Nc).
    { intros [|i'] Hi; [exact HdNc|]. apply (HLsN2 (S i')); [lia|lia|]. simpl. rewrite Nat.sub_0_r.
      pose proof (HlsK (S i') Hi) as H. simpl in H. exact H. }
    assert (HKC : ∀ k, 1 ≤ k → k ≤ num_factored τs2 τ → ∃ τk, τs2 !! (k - 1) = Some τk ∧
      Cc !! MkLoc (lsK k) ρ = Some (LAdvField (MkLoc (lsK (k - 1)) ρ) K2 k (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k]))))).
    { intros k Hk1 Hk2. destruct (Hfac2 k Hk1 Hk2) as (aj & aj1 & τk & Haj & Haj1 & Hτk & HCk).
      rewrite (HlsK k Hk2) in Haj. injection Haj as <-. rewrite (HlsK (k - 1) ltac:(lia)) in Haj1. injection Haj1 as <-.
      by exists τk. }
    assert (HnC : nodeC t c = Some Cc) by (unfold nodeC; by rewrite Hlc).
    assert (HBNc : BN t (MkBnd c SIn) = Nc) by (by rewrite (BN_data_in t c _ _ Hlc eq_refl)).
    pose proof (rootU_free t Θ G Ω e τ̂ Ω' Hv Hcc Hc fr_sc _ HU) as HfLu. simpl in HfLu.
    destruct (rule_data_more _ _ _ _ _ _ _ _ _ _ _ Hrc) as (HnlK & _). simpl in HnlK.
    assert (Hnl0 : ¬ InFieldLinks C0 (MkLoc Lu ρ)).
    { intros (l1 & K1 & k1 & t1 & H1). apply HnlK. exists l1, K1, k1, t1.
      exact (cenv_mono c t C0 Cc Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) HnC _ _ H1). }
    assert (HBc : HasBnd t c) by (apply (HasBnd_nonval t c _ _ Hv Hlc eq_refl); by intros ? ?).
    (* the links [1 … j]: root entries, pending at the root input *)
    set (Q := λ k, FreeAtom t (lsK k) ∧ MkLoc (lsK k) ρ ∈ ac_N Ω ∧
      (1 ≤ k → ∃ τk, τs2 !! (k - 1) = Some τk ∧
         C0 !! MkLoc (lsK k) ρ = Some (LAdvField (MkLoc (lsK (k - 1)) ρ) K2 k (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k])))))).
    assert (HQ : ∀ k, k ≤ jj → ∀ i', i' ≤ k → Q i').
    { induction k as [|k IH]; intros Hk i' Hi'.
      { assert (i' = 0) as -> by lia. split_and!; [exact HfLu|exact HdN|lia]. }
      destruct (decide (i' ≤ k)) as [Hik|Hik]; [apply IH; lia|]. assert (i' = S k) as -> by lia.
      destruct (IH ltac:(lia) k ltac:(lia)) as (Hfk & HNk & _).
      destruct (HKC (S k) ltac:(lia) ltac:(lia)) as (τk & Hτk & HCk). simpl in HCk. rewrite Nat.sub_0_r in HCk.
      destruct (cenv_decomp (DD := DD) (FD := FD) c t C0 Cc Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) HnC _ _ HCk)
        as [Hroot0|(a0 & rr & labL & Hca & HlL & HeL)].
      2: { (* a T-LetLoc-Advance-Field enclosing [K] records it: impossible *)
        exfalso.
        destruct (letloc_field_obs t a0 labL _ _ _ _ _ Hv HlL HeL) as (_ & Θa & Ga & Ωa & τa & Ωa' & HJa & Hoa).
        simpl in Hoa.
        assert (HBa : HasBnd t a0).
        { unfold letloc_entry in HeL. destruct (Nursery.is_letloc_rule (lrule labL)); [|done].
          destruct (lconcl labL) as [jL| | |] eqn:HjL; try done.
          apply (HasBnd_nonval t a0 labL jL Hv HlL HjL). intros v Hve. by rewrite Hve in HeL. }
        pose proof (proj1 (sandwich t Hv Hcc fr_E (MkBnd a0 SIn) HBa)) as Hfla.
        destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρ Ee Hv fr_EP Hfla
          ltac:(rewrite (cb_BA t Θ G Ω e τ̂ Ω' Hc), (cb_theta t Θ G Ω e τ̂ Ω' Hc); exact HEe)) as (l'' & Ho'' & Hseq' & _).
        assert (Hoa' : ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd a0 SIn)) ρ (OLoc (MkLoc (lsK k) ρ))).
        { unfold BA. simpl. rewrite HJa. simpl. rewrite (cb_theta t Θ G Ω e τ̂ Ω' Hc).
          destruct (nodeJ_theta t a0 _ _ _ _ _ HJa) as (labA & HlA & HθA).
          pose proof (fr_theta a0 labA HlA) as HθA'. rewrite HθA in HθA'.
          exact (ObsAt_theta Θa Θ _ _ _ HθA' Hoa). }
        pose proof (Observe_functional _ _ _ _ _ Ho'' Hoa') as Hl''. injection Hl'' as ->.
        apply rtc_inv_r in Hseq' as [Heq|(x & _ & Hst)].
        - (* no replacement: the root entry at [ρ] is [L^K_k] itself *)
          assert (HKr : ∀ q, q ≤ k → ChainRoot C0 (MkLoc (lsK q) ρ) (MkLoc Lu ρ)).
          { induction q as [|q IHi]; intros Hq; [by apply CR_base|].
            destruct (IH ltac:(lia) (S q) ltac:(lia)) as (_ & _ & Hent).
            destruct (Hent ltac:(lia)) as (τi & _ & Hci). simpl in Hci. rewrite Nat.sub_0_r in Hci.
            eapply CR_step; [exact Hci|done|]. apply IHi. lia. }
          apply (Hempty (lsK k) Heq HNk). rewrite Heq. exact (HKr k ltac:(lia)).
        - destruct Hst as (_ & _ & p1 & lab1 & v & Hl1 & _ & Hsf & _ & Hg1 & Hfv).
          destruct lab1 as [r1 [j1| | |]]; unfold StepFacts in Hsf; simpl in Hsf; try done.
          destruct (ej_e j1) as [| | | | | lb le1 e1 |] eqn:He1; destruct r1; simpl in Hsf; try done.
          1: { destruct Hsf as (_ & _ & Hout1 & _).
            assert (Hrn : rname_at t p1 = Some NDataR) by (unfold rname_at; by rewrite Hl1).
            pose proof (Gen_from_in_data t p1 v Hg1 Hrn) as ->.
            assert (HBo : BN t (MkBnd p1 SOut) = ac_N (ej_out j1))
              by (unfold BN; simpl; by rewrite (nodeJ_label t p1 _ _ Hl1 eq_refl)).
            assert (Hac : Flow t (MkBnd a0 SIn) (MkBnd c SIn))
              by exact (proj1 (sandwich_at t a0 (MkBnd c SIn) Hv Hcc HBa HBc ltac:(rewrite Hca; by eexists))).
            apply (free_not_reenter t Hv (MkLoc (lsK k) ρ) _ _ Hfk (Flow_trans _ _ _ _ Hfv Hac)); [by rewrite HBo|].
            rewrite HBNc. apply HKN. lia. }
          all: destruct Hsf as [Ha _];
            exact (Hfk p1 _ _ (LetlocAt_of_label t p1 _ j1 _ _ _ Hl1 eq_refl eq_refl He1) (eq_sym Ha)). }
      (* the link is a root entry *)
      assert (HfK1 : FreeAtom t (lsK (S k)))
        by (apply (rootC_free t Θ G Ω e τ̂ Ω' Hv Hc); exact (key_in_names _ _ _ Hroot0)).
      split_and!.
      - exact HfK1.
      - apply (free_pending_root t Θ G Ω e τ̂ Ω' Hv Hcc Hc (MkLoc (lsK (S k)) ρ) (MkBnd c SIn) HfK1 HBc).
        rewrite HBNc. apply HKN. lia.
      - intros _. exists τk. replace (S k - 1) with k in * by lia. split; [exact Hτk|exact Hroot0]. }
    destruct (HQ jj ltac:(lia) jj ltac:(lia)) as (_ & HjN & Hjent). destruct (Hjent Hj1) as (τj' & Hτj' & HCj).
    rewrite Hτj in Hτj'. injection Hτj' as <-.
    (* the [j]-th link holds the consumable's traversal end at [κ] *)
    destruct (fr_walk _ HU) as (cx & Hcx & _ & τx & ce & HTx & Hce). simpl in HTx, Hce.
    assert (τx = τj) as -> by (eapply TyAt_functional; eauto).
    destruct (fr_nur _ HdN) as (c0 & Hc0 & _).
    pose proof (MRes_child M Lu ρ κ c0 cx HM Hc0 Hcx) as Hpx.
    destruct (proj_preserved (DD := DD) (Θ := Θ) St C0 M ρ K2 jj lsK (jj - 1) c0 cx (proj2 HM) fr_cr
      ltac:(intros k Hk1 Hk2; destruct (HQ jj ltac:(lia) k ltac:(lia)) as (_ & _ & Hk); destruct (Hk Hk1) as (τk & _ & Hck);
            exists k, (MkLTy τk (MkLoc Lu (pos_extend ρ [MkKey K2 k]))); split; [lia|exact Hck])
      Hc0 Hpx (jj - 1) ltac:(lia)) as (c'' & Hc'' & Hp'').
    pose proof (fr_cr _ _ HCj) as Hre. apply Realizes_Field_iff in Hre as (_ & cj & c' & ck & g & Hcj & Hc' & Hpk & HVk & ->).
    rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc'') in Hpk. rewrite Hp'' in Hpk. injection Hpk as <-.
    simpl in HVk.
    assert (g = ce) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf fr_wo HVk Hce).
    exists K2, jj, τs2, τj. split_and!; try done.
    exists cx, ce. split_and!; [done|done|].
    intros cf Hcf πe Hπe.
    assert (Hπκ : PathOf DD τ (κ :: πe)) by exact (PathOf_app _ [κ] _ πe Hτκ Hπe).
    destruct (fr_mf (pos_region ρ) (pos_path ρ) Ee (MkLoc (lsK jj) ρ) HEe ltac:(by apply elem_of_union_l)
      ltac:(simpl; by rewrite pos_eta) ltac:(by exists (replace c' κ ce))) as [_ Hall].
    destruct (Hall (replace c' κ ce) cf τ (κ :: πe) ltac:(left; split; done) Hcf ltac:(by rewrite pos_eta) Hπκ)
      as (kb & kf & Hkb & Hkf & Hle).
    exists kb, kf. split_and!; [|done|done]. rewrite <-Hkb. apply root_at_proj. by rewrite proj_replace_eq.
  Qed.

  (** A replacement sequence ending at a location on a free atom, not
      starting there, is refused at a node whose own input holds that
      location pending: its last step installs the location, which a
      [letloc] cannot (the atom is free) and a T-DataConstructor does only
      by dropping it from [N] for good. *)
  Lemma fr_last K0 a0 x z :
    rtc (EntryStep (DD := DD) t K0 (MkBnd a0 SIn) ρ) x (MkLoc z ρ) → x ≠ MkLoc z ρ → FreeAtom t z →
    MkLoc z ρ ∈ BN t (MkBnd a0 SIn) → False.
  Proof.
    intros Hseq Hne Hfz HzN. apply rtc_inv_r in Hseq as [Heq|(y & _ & Hst)]; [done|].
    destruct Hst as (_ & _ & p1 & lab1 & v & Hl1 & _ & Hsf & _ & Hg1 & Hfv).
    destruct lab1 as [r1 [j1| | |]]; unfold StepFacts in Hsf; simpl in Hsf; try done.
    destruct (ej_e j1) as [| | | | | lb le1 e1 |] eqn:He1; destruct r1; simpl in Hsf; try done.
    1: { destruct Hsf as (_ & _ & Hout1 & _).
      assert (Hrn : rname_at t p1 = Some NDataR) by (unfold rname_at; by rewrite Hl1).
      pose proof (Gen_from_in_data t p1 v Hg1 Hrn) as ->.
      assert (HBo : BN t (MkBnd p1 SOut) = ac_N (ej_out j1))
        by (unfold BN; simpl; by rewrite (nodeJ_label t p1 _ _ Hl1 eq_refl)).
      apply (free_not_reenter t Hv (MkLoc z ρ) _ _ Hfz Hfv); [by rewrite HBo|done]. }
    all: destruct Hsf as [Ha _];
      exact (Hfz p1 _ _ (LetlocAt_of_label t p1 _ j1 _ _ _ Hl1 eq_refl eq_refl He1) (eq_sym Ha)).
  Qed.

  (** ** The three conclusions against the frontier of a root entry

      Exhibited (the field type, the resolution, the traversal end at the
      original store, a frontier witness), then at every witness. *)
  Definition AdvBound (Ee : Loc) (τ : Ty) (π'' : Path) (Lu : Atom) : Prop :=
    (∃ K2 jj τs2, π'' = [MkKey K2 jj] ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ) ∧
    (∃ τκ cx ce cf, TypeAt DD τ π'' τκ ∧ TyAt DD Θ (pos_extend ρ π'') τκ ∧
       MRes DD Θ M (MkLoc Lu (pos_extend ρ π'')) cx ∧ VWF DD St (pos_extend ρ π'') cx τκ ce ∧
       Front DD Θ St M (ac_N Ω) Ee cf ∧
       (∃ iκ, root_at cf π'' = Some iκ ∧ cur_idx cx < iκ) ∧
       (∀ πe, PathOf DD τκ πe → ∃ a b, root_at ce πe = Some a ∧ root_at cf (π'' ++ πe) = Some b ∧ a ≤ b)) ∧
    (∀ cx cf iκ, MRes DD Θ M (MkLoc Lu (pos_extend ρ π'')) cx → Front DD Θ St M (ac_N Ω) Ee cf →
       root_at cf π'' = Some iκ → cur_idx cx < iκ) ∧
    (∀ ce cf, EndOf DD Θ St M (MkLoc Lu (pos_extend ρ π'')) ce → Front DD Θ St M (ac_N Ω) Ee cf →
       ∀ τκ πe, TypeAt DD τ π'' τκ → PathOf DD τκ πe →
         ∃ a b, root_at ce πe = Some a ∧ root_at cf (π'' ++ πe) = Some b ∧ a ≤ b).

  Lemma fr_assemble Ee τ κ Lu K2 jj τs2 τj cx ce :
    κ = MkKey K2 jj → InCtors DD τ K2 τs2 → 1 ≤ jj → jj ≤ num_factored τs2 τ →
    TyAt DD Θ (pos_extend ρ [κ]) τj → TypeAt DD τ [κ] τj →
    MRes DD Θ M (MkLoc Lu (pos_extend ρ [κ])) cx → VWF DD St (pos_extend ρ [κ]) cx τj ce →
    (∃ cf, Front DD Θ St M (ac_N Ω) Ee cf) →
    (∀ cf, Front DD Θ St M (ac_N Ω) Ee cf → ∀ πe, PathOf DD τj πe →
       ∃ a b, root_at ce πe = Some a ∧ root_at cf (κ :: πe) = Some b ∧ a ≤ b) →
    AdvBound Ee τ [κ] Lu.
  Proof.
    intros Hκ HK Hj1 Hj2 HTj Hτκ Hcx Hce [cf0 Hcf0] Hall.
    assert (Hlt : ∀ cf, Front DD Θ St M (ac_N Ω) Ee cf → ∃ b, root_at cf [κ] = Some b ∧ cur_idx cx < b).
    { intros cf Hcf. destruct (Hall cf Hcf [] (PathOf_nil _ _)) as (a & b & Ha & Hb & Hab).
      exists b. split; [done|]. destruct (vwf_curle _ _ _ _ _ Hce) as [_ Hl].
      unfold root_at in Ha. simpl in Ha. injection Ha as <-. lia. }
    split; [exists K2, jj, τs2; by subst κ|]. split_and!.
    - exists τj, cx, ce, cf0. split_and!; try done; [exact (Hlt cf0 Hcf0)|intros πe Hπe; exact (Hall cf0 Hcf0 πe Hπe)].
    - intros cx' cf iκ Hcx' Hcf Hiκ. rewrite (MRes_functional _ _ _ _ (proj2 HM) Hcx' Hcx).
      destruct (Hlt cf Hcf) as (b & Hb & Hl). rewrite Hb in Hiκ. injection Hiκ as <-. done.
    - intros ce' cf (c1 & τ1 & Hc1 & HT1 & HV1) Hcf τκ πe Hτκ' Hπe.
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc1 Hcx) in HV1.
      assert (τ1 = τj) as -> by (eapply TyAt_functional; [exact HT1|exact HTj]).
      rewrite (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf fr_wo HV1 Hce).
      rewrite (TypeAt_functional _ _ _ _ Hτκ' Hτκ) in Hπe. exact (Hall cf Hcf πe Hπe).
  Qed.

  (** ** T-LetLoc-Advance-Tags *)

  Section tags.
    Context (pJ : NodeAddr) (τsT : list Ty) (L0 : Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx) (l l' : Loc) (K : Con)
      (e0 : Expr) (tJ : LTy) (ΩJ' : AlCtx).
    Context (HJ : label_at t pJ = Some (MkTLabel (RTags τsT L0)
        (JExp (MkEJ ΘJ GJ ΩJ (ELetLoc l (LAdvTags l' K) e0) tJ ΩJ'))))
      (HCJ : tc_C GJ = C0) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω)
      (Hlρ : loc_pos l = ρ).

    Lemma tg_rule : Rule_Tags DD τsT L0 (MkEJ ΘJ GJ ΩJ (ELetLoc l (LAdvTags l' K) e0) tJ ΩJ').
    Proof.
      pose proof HJ as Hl. unfold label_at in Hl. destruct (subtree_at t pJ) as [s|] eqn:Hs; [|done].
      injection Hl as Hl. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks].
      simpl in Hl. subst lab. exact (TValid_RuleConcl _ _ Hvs).
    Qed.

    Lemma tg_theta : ΘJ !! pos_region ρ = Θ !! pos_region ρ.
    Proof. exact (fr_theta pJ _ HJ). Qed.

    (** [J]'s own premises, read at the root's components and [Θ]: the
        allocation entry at [ρ] is the argument [l'], pending. *)
    Lemma tg_facts :
      loc_pos l' = ρ ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc l') ∧ l' ∈ ac_N Ω ∧
      (∃ τρ, TyAt DD Θ ρ τρ ∧ InCtors DD τρ K τsT ∧ length τsT > num_factored τsT τρ ∧
         FieldChain DD C0 (MkLoc L0 ρ) K (S (num_factored τsT τρ)) l') ∧
      ChainRoot C0 l' (MkLoc L0 ρ) ∧
      (∀ κ π' Lx, PathsAt DD Θ ρ (κ :: π') → MkLoc Lx (pos_extend ρ (κ :: π')) ∈ ac_N Ω → Lx = L0 ∧ kcon κ ≠ K).
    Proof.
      destruct (rule_tags_inv _ _ _ _ _ _ _ _ _ _ _ tg_rule) as (H1 & H2 & H3 & (τρ & HT & HK & Hlen & Hch) & H5 & H6).
      rewrite Hlρ in H1, H2, HT, Hch, H5, H6. rewrite HCJ in Hch, H5. rewrite HNJ in H3, H6.
      split_and!; try done.
      - apply (ObsAt_theta ΘJ); [exact tg_theta|]. unfold ObsAt in *. by apply (Observe_proper_1 (ac_A ΩJ)).
      - exists τρ. split_and!; [|done|done|done]. by apply (TyAt_theta_eq ΘJ); [exact tg_theta|].
      - intros κ π' Lx (τ0 & HT0 & Hp0) Hx. apply (H6 κ π' Lx); [|done]. exists τ0. split; [|done].
        apply (TyAt_theta_eq Θ); [symmetry; exact tg_theta|exact HT0].
    Qed.

    Lemma tg_front : ∃ cf, Front DD Θ St M (ac_N Ω) l' cf.
    Proof.
      destruct tg_facts as (_ & _ & HEN & _). destruct (fr_nur _ HEN) as (c & Hc1 & _).
      exists c. by apply Front_pending.
    Qed.

    Section tbranch.
      Context (Sb : list Bnd) (HS : Branch t Sb) (HJS : MkBnd pJ SIn ∈ Sb).

      (** Part A's Tags reading: a constructor on the branch at [L_0^ρ],
          pending, taking a factored field of a constructor other than [K],
          is refused. Its first field link names [L_0^ρ]:
          - recorded by the root [C]: at [m = 0] against swf:chains' third
            conjunct ([l' = L_0^ρ] would be a source), at [m ≥ 1] against
            its second ([J]'s own first link names [L_0^ρ] too);
          - recorded by an enclosing T-LetLoc-Advance-Field [B] reading
            [A(ρ) = L_0^ρ] pending: lem:entry-follows from the root (at
            [m ≥ 1], [l'] a field link and [L_0^ρ] not), or at [m = 0] from
            [J]'s continuation, which [J] reaches before [B]: [J] precedes the
            constructor on the branch, and is not within [B]. *)
      Theorem tags_core cz κ :
        FieldConsumes DD t cz (MkLoc L0 (pos_extend ρ [κ])) (MkLoc L0 ρ) κ → MkBnd cz SIn ∈ Sb →
        MkLoc L0 ρ ∈ ac_N Ω → kcon κ ≠ K → False.
      Proof.
        intros Hfc HczS HL0N HκK.
        destruct tg_facts as (Hl'ρ & HEo & HEN & (τρ & HTρ & HKρ & Hlenρ & Hch) & Hroot & Hoth).
        pose proof (rootN_free t Θ G Ω e τ̂ Ω' Hv Hcc Hc fr_sc _ HL0N) as HfL0. simpl in HfL0.
        destruct Hfc as (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & jj &
          HD & -> & Hj1 & Hj2 & _). simpl in HκK.
        pose proof HD as [Hlc Hrc].
        destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hrc) as (_ & _ & _ & _ & _ & Hfac2 & _). simpl in Hfac2.
        destruct (Hfac2 1 ltac:(lia) ltac:(lia)) as (a1 & a0' & τ1 & Ha1 & Ha0 & _ & HC1).
        simpl in Ha0. injection Ha0 as <-.
        assert (HnC : nodeC t cz = Some Cc) by (unfold nodeC; by rewrite Hlc).
        assert (Hl'eq0 : num_factored τsT τρ = 0 → l' = MkLoc L0 ρ).
        { intros Hm0. destruct Hch as (_ & _ & Ls & _ & HLs0 & HLsm & _). rewrite Hm0 in HLsm. simpl in HLsm, HLs0.
          rewrite HLs0 in HLsm. injection HLsm as HL'. destruct l'; simpl in *. by subst. }
        destruct (cenv_decomp (DD := DD) (FD := FD) cz t C0 Cc Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) HnC _ _ HC1)
          as [Hroot1|(a0 & rr & labL & Hca & HlL & HeL)].
        - (* the root [C] records [K_z]'s first link *)
          pose proof Hswf as (_ & _ & _ & _ & _ & _ & _ & (_ & Huse & Hent) & _).
          destruct (decide (num_factored τsT τρ = 0)) as [Hm0|Hm0].
          + apply (Hent (pos_region ρ) (pos_path ρ) l' HEo HEN).
            exists (MkLoc a1 ρ), (LAdvField (MkLoc L0 ρ) K2 1 (MkLTy τ1 (MkLoc L0 (pos_extend ρ [MkKey K2 1])))).
            split; [exact Hroot1|]. simpl. by rewrite (Hl'eq0 Hm0).
          + destruct Hch as (_ & _ & Ls & _ & HLs0 & _ & Hlinks).
            destruct (Hlinks 1 ltac:(lia) ltac:(lia)) as (b1 & b0 & τb & Hb1 & Hb0 & _ & HCb).
            simpl in Hb0, HLs0, HCb. rewrite HLs0 in Hb0. injection Hb0 as <-.
            pose proof (Huse (MkLoc L0 ρ) _ _ _ _ HL0N Hroot1 HCb eq_refl eq_refl) as Hk.
            rewrite Hk, HCb in Hroot1. injection Hroot1. intros. congruence.
        - (* an enclosing T-LetLoc-Advance-Field [B] records it *)
          destruct (letloc_field_obs t a0 labL _ _ _ _ _ Hv HlL HeL) as (HrB & Θa & Ga & Ωa & τa & Ωa' & HJa & Hoa).
          pose proof (letloc_field_argN t a0 labL _ _ _ _ _ Hv HlL HeL) as HBN.
          simpl in Hoa.
          assert (HBa : HasBnd t a0).
          { unfold letloc_entry in HeL. destruct (Nursery.is_letloc_rule (lrule labL)); [|done].
            destruct (lconcl labL) as [jL| | |] eqn:HjL; try done.
            apply (HasBnd_nonval t a0 labL jL Hv HlL HjL). intros v Hve. by rewrite Hve in HeL. }
          assert (Hoa' : ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd a0 SIn)) ρ (OLoc (MkLoc L0 ρ))).
          { unfold BA. simpl. rewrite HJa. simpl. rewrite (cb_theta t Θ G Ω e τ̂ Ω' Hc).
            destruct (nodeJ_theta t a0 _ _ _ _ _ HJa) as (labA & HlA & HθA).
            pose proof (fr_theta a0 labA HlA) as HθA'. rewrite HθA in HθA'.
            exact (ObsAt_theta Θa Θ _ _ _ HθA' Hoa). }
          destruct (decide (num_factored τsT τρ = 0)) as [Hm0|Hm0].
          + (* [m = 0]: [l'] is [L_0^ρ]; the order [In(J) ⪯ In(B)] *)
            pose proof (Hl'eq0 Hm0) as Hl'eq.
            assert (Hne : cz ≠ pJ) by (intros ->; rewrite HJ in Hlc; discriminate).
            assert (HJz : Flow t (MkBnd pJ SIn) (MkBnd cz SIn)).
            { destruct (proj2 (proj1 HS) _ _ HczS HJS) as [Hf|Hf]; [exfalso|done].
              pose proof (flow_after_data t cz _ ltac:(unfold rname_at; by rewrite Hlc) Hf ltac:(by intros [= ?])) as Hf'.
              destruct (rule_data_more _ _ _ _ _ _ _ _ _ _ _ Hrc) as (_ & _ & HNc'). simpl in HNc'.
              apply (free_not_reenter t Hv (MkLoc L0 ρ) _ _ HfL0 Hf').
              + rewrite (BN_data_out t cz _ _ Hlc eq_refl). simpl. intros Hx. by apply (HNc' _ Hx).
              + rewrite (BN_data_in t pJ _ _ HJ eq_refl). simpl. rewrite HNJ, <-Hl'eq. exact HEN. }
            (* [J] is not within [B]: [B]'s entry would stand in [J]'s [C], the root's *)
            assert (HnotB : ¬ a0 `prefix_of` pJ).
            { intros [r Hr]. destruct r as [|i r'].
              - rewrite app_nil_r in Hr. pose proof HJ as HJ'. rewrite Hr, HlL in HJ'. injection HJ' as HlabL.
                rewrite HlabL in HrB. discriminate.
              - pose proof HlL as HlL'. unfold label_at in HlL'. destruct (subtree_at t a0) as [sa|] eqn:Hsa; [|done].
                injection HlL' as HlL'. pose proof (TValid_subtree _ _ _ Hv Hsa) as Hvsa. destruct sa as [labA ksA].
                simpl in HlL'. subst labA. pose proof (letloc_one_child _ _ _ _ Hvsa HeL) as Hone.
                assert (Hi : i = 0).
                { pose proof HJ as HJ'. unfold label_at in HJ'. rewrite Hr, subtree_at_app, Hsa in HJ'. simpl in HJ'.
                  destruct (ksA !! i) eqn:Hki; [|done]. apply lookup_lt_Some in Hki. lia. }
                subst i.
                assert (HnJ : nodeC t pJ = Some (tc_C GJ)).
                { rewrite (nodeC_label t pJ _ HJ). cbn [lconcl]. by rewrite JC_exp. }
                assert (Hx : tc_C GJ !! MkLoc a1 ρ =
                  Some (LAdvField (MkLoc L0 ρ) K2 1 (MkLTy τ1 (MkLoc L0 (pos_extend ρ [MkKey K2 1]))))).
                { apply (lem_cenv t pJ C0 (tc_C GJ) Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) HnJ). right. by exists a0, r', labL. }
                rewrite HCJ in Hx.
                apply (letloc_not_rootC t C0 a0 (MkLoc a1 ρ) _ Hv (rb_JC t Θ G Ω e τ̂ Ω' Hc) (entry_LetlocAt t a0 labL _ _ HlL HeL)).
                exact (key_in_names _ _ _ Hx). }
            (* the flow from [In(J)] into [B]'s subderivation passes [In(B)] *)
            destruct HJz as (HbJ & Hbz & Hr).
            destruct (rtc_enter t a0 _ _ Hr HnotB ltac:(simpl; rewrite Hca; by eexists)) as (b & Hrb & Hgb & _).
            assert (HJB : rtc (Gen t) (MkBnd pJ SIn) (MkBnd a0 SIn)) by (eapply rtc_r; [exact Hrb|exact Hgb]).
            apply rtc_inv in HJB as [Heq|(w & Hw & Hwr)].
            { injection Heq as Heq. apply HnotB. rewrite Heq. exists []. by rewrite app_nil_r. }
            pose proof (Gen_from_in_body t pJ w NTagsR Hw ltac:(unfold rname_at; by rewrite HJ)
              ltac:(unfold body_rule; tauto)) as ->.
            assert (HFl : Flow t (MkBnd (pJ ++ [0]) SIn) (MkBnd a0 SIn))
              by (split_and!; [exact (proj2 (Gen_BndIn _ _ _ Hw))|exact HBa|exact Hwr]).
            (* from [J]'s continuation, where [A(ρ)] is [J]'s own [l], to [In(B)], where it is [L_0^ρ] *)
            assert (HJc : ObsAt DD (judg_theta (tconcl t)) (BA t (MkBnd (pJ ++ [0]) SIn)) ρ (OLoc l)).
            { rewrite (cb_theta t Θ G Ω e τ̂ Ω' Hc). pose proof (tags_child_obs t pJ _ _ _ _ _ _ _ _ _ _ _ Hv HJ) as Ho.
              rewrite Hlρ in Ho. exact (ObsAt_theta ΘJ Θ _ _ _ tg_theta Ho). }
            destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρ l Hv fr_EP HFl HJc) as (l'' & Ho'' & Hseq & _).
            pose proof (Observe_functional _ _ _ _ _ Ho'' Hoa') as Hl''. injection Hl'' as ->.
            apply (fr_last _ a0 l L0 Hseq); [|exact HfL0|exact HBN].
            intros Heq. apply (HfL0 pJ l (LAdvTags l' K)); [exact (LetlocAt_of_label t pJ _ _ _ _ _ HJ eq_refl eq_refl eq_refl)|].
            by rewrite Heq.
          + (* [m ≥ 1]: from the root entry [l'], a field link, to [L_0^ρ], which is not *)
            pose proof (proj1 (sandwich t Hv Hcc fr_E (MkBnd a0 SIn) HBa)) as Hfla.
            destruct (lem_entry_follows_core (DD := DD) (FD := FD) t _ _ ρ l' Hv fr_EP Hfla
              ltac:(rewrite (cb_BA t Θ G Ω e τ̂ Ω' Hc), (cb_theta t Θ G Ω e τ̂ Ω' Hc); exact HEo)) as (l'' & Ho'' & Hseq & _).
            pose proof (Observe_functional _ _ _ _ _ Ho'' Hoa') as Hl''. injection Hl'' as ->.
            apply (fr_last _ a0 l' L0 Hseq); [|exact HfL0|exact HBN].
            intros Heq. destruct Hch as (_ & _ & Ls & _ & _ & HLsm & Hlinks).
            destruct (Hlinks (num_factored τsT τρ) ltac:(lia) ltac:(lia)) as (bm & bm1 & τm & Hbm & _ & _ & HCm).
            replace (S (num_factored τsT τρ) - 1) with (num_factored τsT τρ) in HLsm by lia.
            rewrite Hbm in HLsm. injection HLsm as ->. simpl in HCm.
            apply (ChainRoot_root _ _ _ Hroot). rewrite <-Heq. destruct l' as [La lp]. simpl in *. subst lp.
            by do 4 eexists.
      Qed.

      (** Part A at [ρ], for T-LetLoc-Advance-Tags: the entry is [l'], its
          chain root [L_0^ρ]; a pending field [L_0^{ρ.κ}] stands under
          another constructor's key (the rule's occupancy premise), which
          [tags_core] refuses. *)
      Lemma tg_partA : PartA Sb.
      Proof.
        intros z κ cz Ee Hfc HczS HzκN HzN HEe HEeN Hroot.
        destruct tg_facts as (Hl'ρ & HEo & HEN & (τρ & HTρ & HKρ & Hlenρ & Hch) & Hroot' & Hoth).
        assert (Ee = l') as -> by (by injection (Observe_functional _ _ _ _ _ HEe HEo)).
        pose proof (ChainRoot_functional _ _ _ _ Hroot Hroot') as Hz. injection Hz as ->.
        pose proof Hfc as (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & jj &
          [Hlc Hrc] & Hκ & Hj1 & Hj2 & _).
        pose proof (fr_theta cz _ Hlc) as Hθc. simpl in Hθc.
        destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hrc) as (HK2 & HT2 & _ & _ & _ & Hfac2 & _). simpl in HT2, Hfac2.
        destruct (Hfac2 jj Hj1 Hj2) as (_ & _ & τj & _ & _ & Hτj & _).
        assert (Htc : lty_ty tc = τρ) by (eapply TyAt_functional; [exact (TyAt_theta_eq Θc Θ ρ _ Hθc HT2)|exact HTρ]).
        rewrite Htc in HK2, Hj2.
        destruct (fac_PathOf _ _ _ _ _ Hwf HK2 Hj1 Hj2 Hτj) as [Hpκ _].
        destruct (Hoth κ [] L0 ltac:(exists τρ; rewrite Hκ; split; done) HzκN) as [_ HκK].
        exact (tags_core cz κ Hfc HczS HzN HκK).
      Qed.
    End tbranch.

    (** B1 for T-LetLoc-Advance-Tags, at [K]'s own key: [J]'s field chain
        records the consumable's traversal at its [j]-th link and carries
        the projection at [κ] to the chain's end [l'], whose frontier is
        [M(l')]. *)
    Theorem tg_b1 c κ τ :
      FieldConsumes DD t c (MkLoc L0 (pos_extend ρ [κ])) (MkLoc L0 ρ) κ → kcon κ = K →
      MkLoc L0 (pos_extend ρ [κ]) ∈ ac_U Ω → MkLoc L0 ρ ∈ ac_N Ω → TyAt DD Θ ρ τ →
      ∃ K2 jj τs2 τj, κ = MkKey K2 jj ∧ InCtors DD τ K2 τs2 ∧ 1 ≤ jj ∧ jj ≤ num_factored τs2 τ ∧
        TyAt DD Θ (pos_extend ρ [κ]) τj ∧ TypeAt DD τ [κ] τj ∧
        ∃ cx ce, MRes DD Θ M (MkLoc L0 (pos_extend ρ [κ])) cx ∧ VWF DD St (pos_extend ρ [κ]) cx τj ce ∧
          ∀ cf, Front DD Θ St M (ac_N Ω) l' cf → ∀ πe, PathOf DD τj πe →
            ∃ a b, root_at ce πe = Some a ∧ root_at cf (κ :: πe) = Some b ∧ a ≤ b.
    Proof.
      intros Hfc HκK HU HdN HTr.
      destruct tg_facts as (Hl'ρ & HEo & HEN & (τρ & HTρ & HKρ & Hlenρ & Hch) & Hroot & Hoth).
      assert (τρ = τ) as -> by (eapply TyAt_functional; eauto).
      destruct Hfc as (τs2 & Ls2 & Ls2' & Θc & Γc & Σc & Cc & Ac & Nc & Uc & K2 & args2 & tc & Ac' & Nc' & Uc' & jj &
        HD & -> & Hj1 & Hj2 & _). simpl in HκK. subst K2.
      pose proof HD as [Hlc Hrc].
      pose proof (fr_theta c _ Hlc) as Hθc. simpl in Hθc.
      destruct (rule_data_inv _ _ _ _ _ _ _ _ _ _ _ Hrc) as (HK2 & HT2 & Hlen2 & _ & _ & Hfac2 & _). simpl in HT2, Hfac2.
      destruct (Hfac2 jj Hj1 Hj2) as (_ & _ & τj & _ & _ & Hτj & _).
      (* the field's type at [ρ.κ]: the consumer's own value premise *)
      assert (HTj : TyAt DD Θ (pos_extend ρ [MkKey K jj]) τj).
      { pose proof Hlc as Hlc'. unfold label_at in Hlc'. destruct (subtree_at t c) as [sc|] eqn:Hsc'; [|done].
        injection Hlc' as Hlc'. pose proof (TValid_subtree _ _ _ Hv Hsc') as Hvc. destruct sc as [labc ksc].
        simpl in Hlc'. subst labc. apply adequacy_Data in Hvc as (_ & Hlenk & Hks).
        destruct (lookup_lt_is_Some_2 args2 (jj - 1)) as [v Hvj]; [apply lookup_lt_Some in Hτj; lia|].
        destruct (lookup_lt_is_Some_2 ksc (jj - 1)) as [kc Hkc]; [apply lookup_lt_Some in Hvj; lia|].
        destruct (Hks (jj - 1) v kc Hvj Hkc) as (Hvk & H1 & _).
        destruct (H1 ltac:(lia)) as (τj' & Hτj' & Hp). rewrite Hτj in Hτj'. injection Hτj' as <-.
        apply ExpPrem_inv in Hp as (Gk & Ak & Nk & Uk & Ok & Hck & _).
        pose proof (value_TyAt kc _ _ _ _ _ _ Hvk Hck) as HTk. simpl in HTk.
        replace (S (jj - 1)) with jj in HTk by lia. exact (TyAt_theta_eq Θc Θ (pos_extend ρ [MkKey K jj]) τj Hθc HTk). }
      assert (Htc : lty_ty tc = τ) by (eapply TyAt_functional; [exact (TyAt_theta_eq Θc Θ ρ _ Hθc HT2)|exact HTr]).
      rewrite Htc in HK2, Hj2.
      destruct (InCtors_unique _ _ _ _ _ ltac:(apply Hwf) HK2 HKρ) as [_ ->].
      destruct (fac_PathOf _ _ _ _ _ Hwf HK2 Hj1 Hj2 Hτj) as [_ Htfj].
      set (κ := MkKey K jj) in *.
      assert (Hτκ : TypeAt DD τ [κ] τj).
      { destruct HTr as (τR & HΘR & HtR). destruct HTj as (τR' & HΘR' & HtR'). simpl in HΘR', HtR'.
        rewrite HΘR in HΘR'. injection HΘR' as <-. destruct (TypeAt_app_inv _ _ _ _ HtR') as (τ0 & H0' & H1).
        by rewrite (TypeAt_functional _ _ _ _ H0' HtR) in H1. }
      set (m := num_factored τsT τ) in *.
      destruct Hch as (_ & _ & Ls & HLslen & HLs0 & HLsm & Hlinks). simpl in HLs0.
      set (lsF := λ i, default L0 (Ls !! i)).
      assert (HlsF : ∀ i, i ≤ m → Ls !! i = Some (lsF i)).
      { intros i Hi. unfold lsF. destruct (Ls !! i) eqn:H; [done|]. apply lookup_ge_None in H. lia. }
      assert (HL : ∀ k, 1 ≤ k → k ≤ m → ∃ τk, TypeOfField DD K k τk ∧
        C0 !! MkLoc (lsF k) ρ = Some (LAdvField (MkLoc (lsF (k - 1)) ρ) K k (MkLTy τk (MkLoc L0 (pos_extend ρ [MkKey K k]))))).
      { intros k Hk1 Hk2. destruct (Hlinks k Hk1 ltac:(lia)) as (ak & ak1 & τk & Hak & Hak1 & Htk & HCk). simpl in HCk.
        rewrite (HlsF k Hk2) in Hak. injection Hak as <-. rewrite (HlsF (k - 1) ltac:(lia)) in Hak1. injection Hak1 as <-.
        by exists τk. }
      assert (HlsF0 : lsF 0 = L0) by (pose proof (HlsF 0 ltac:(lia)) as H; rewrite HLs0 in H; by injection H).
      (* the consumable's traversal (swf:claims-walk) *)
      destruct (fr_walk _ HU) as (cx & Hcx & _ & τx & ce & HTx & Hce). simpl in HTx, Hce.
      assert (τx = τj) as -> by (eapply TyAt_functional; eauto).
      destruct (fr_nur _ HdN) as (c0 & Hc0 & _).
      pose proof (MRes_child M L0 ρ κ c0 cx HM Hc0 Hcx) as Hpx.
      (* below the [j]-th link, the projection at [κ] is [M(L_0^ρ)]'s *)
      destruct (proj_preserved (DD := DD) (Θ := Θ) St C0 M ρ K jj lsF (jj - 1) c0 cx (proj2 HM) fr_cr
        ltac:(intros k Hk1 Hk2; destruct (HL k Hk1 ltac:(lia)) as (τk & _ & Hck);
              exists k, (MkLTy τk (MkLoc L0 (pos_extend ρ [MkKey K k]))); split; [lia|exact Hck])
        ltac:(by rewrite HlsF0) Hpx (jj - 1) ltac:(lia)) as (c'' & Hc'' & Hp'').
      (* at the [j]-th link, the traversal from [M(L_0^{ρ.κ})], whose end is the consumable's *)
      destruct (HL jj Hj1 Hj2) as (τk & Htk & HCj).
      rewrite (TypeOfField_functional _ _ _ _ Htk Htfj) in HCj.
      pose proof (fr_cr _ _ HCj) as Hre. apply Realizes_Field_iff in Hre as (_ & cj & c' & ck & g & Hcj & Hc' & Hpk & HVk & ->).
      rewrite (MRes_functional _ _ _ _ (proj2 HM) Hc' Hc'') in Hpk. rewrite Hp'' in Hpk. injection Hpk as <-.
      simpl in HVk.
      assert (g = ce) as -> by exact (lem_vwf_fun_functional_VWF _ _ _ _ _ _ Hwf fr_wo HVk Hce).
      (* above it, the projection at [κ] is carried to [M(l')] *)
      destruct (proj_preserved (DD := DD) (Θ := Θ) St C0 M ρ K jj (λ i, lsF (jj + i)) (m - jj) (replace c' κ ce) ce
        (proj2 HM) fr_cr
        ltac:(intros i Hi1 Hi2; destruct (HL (jj + i) ltac:(lia) ltac:(lia)) as (τi & _ & Hci); cbv beta;
              exists (jj + i), (MkLTy τi (MkLoc L0 (pos_extend ρ [MkKey K (jj + i)]))); split; [lia|];
              replace (jj + (i - 1)) with (jj + i - 1) by lia; exact Hci)
        ltac:(cbv beta; by rewrite Nat.add_0_r) ltac:(by rewrite proj_replace_eq) (m - jj) ltac:(lia)) as (cm & Hcm & Hpm).
      replace (jj + (m - jj)) with m in Hcm by lia.
      assert (Hcm' : MRes DD Θ M l' cm).
      { replace (S m - 1) with m in HLsm by lia. rewrite (HlsF m ltac:(lia)) in HLsm. injection HLsm as HLm.
        rewrite HLm in Hcm. by destruct l' as [La lp]; simpl in *; subst lp. }
      exists K, jj, τsT, τj. split_and!; try done.
      exists cx, ce. split_and!; [done|done|].
      intros cf Hcf πe Hπe.
      rewrite (Front_functional _ _ _ _ _ _ Hwf (proj2 HM) Hcf (Front_pending _ _ _ _ _ HEN Hcm')).
      destruct (proj2 (proj_defined_iff _ _ _ (proj2 (VWF_sorts _ _ _ _ _ Hce))) Hπe) as [x Hx].
      exists (cur_idx x), (cur_idx x). split_and!; [unfold root_at; by rewrite Hx| |done].
      assert (Hs : cur_sub cm !! κ = Some ce) by (by rewrite <-proj_single).
      unfold root_at. rewrite proj_cons, Hs. simpl. by rewrite Hx.
    Qed.

    (** lem:advance-claim-below at T-LetLoc-Advance-Tags. *)
    Theorem lem_advance_claim_below_tags τ π'' Lu :
      TyAt DD Θ ρ τ → PathOf DD τ π'' → π'' ≠ [] → MkLoc Lu (pos_extend ρ π'') ∈ ac_U Ω → AdvBound l' τ π'' Lu.
    Proof.
      intros HTr Hπ Hne HU.
      assert (HBJ : HasBnd t pJ) by (apply (HasBnd_nonval t pJ _ _ Hv HJ eq_refl); by intros ? ?).
      pose proof (proj1 (sandwich t Hv Hcc fr_E (MkBnd pJ SIn) HBJ)) as Hfl.
      destruct (proj1 (comparable_iff_branch t (MkBnd [] SIn) (MkBnd pJ SIn)) (or_introl Hfl)) as (Sb & HS & Hin & HJin).
      destruct (exists_last Hne) as (π0 & κ & ->).
      destruct (fr_direct Sb HS Hin π0 κ Lu (tg_partA Sb HS HJin) HU) as (-> & c & Hfc & HcS & HdN).
      simpl in HU |- *.
      destruct tg_facts as (Hl'ρ & HEo & HEN & _ & Hroot & _).
      destruct (decide (Lu = L0)) as [->|HLu].
      - destruct (decide (kcon κ = K)) as [HκK|HκK].
        + destruct (tg_b1 c κ τ Hfc HκK HU HdN HTr)
            as (K2 & jj & τs2 & τj & Hκ & HK2 & Hj1 & Hj2 & HTj & Hτκ & cx & ce & Hcx & Hce & Hall).
          exact (fr_assemble l' τ κ L0 K2 jj τs2 τj cx ce Hκ HK2 Hj1 Hj2 HTj Hτκ Hcx Hce tg_front Hall).
        + exfalso. exact (tags_core Sb HS HJin c κ Hfc HcS HdN HκK).
      - destruct (fr_b3 c Lu κ l' τ Hfc HdN HU HEo HTr
          ltac:(intros k Heq HkN Hr; apply HLu; pose proof (ChainRoot_functional _ _ _ _ Hr Hroot) as H; by injection H))
          as (K2 & jj & τs2 & τj & Hκ & HK2 & Hj1 & Hj2 & HTj & Hτκ & cx & ce & Hcx & Hce & Hall).
        exact (fr_assemble l' τ κ Lu K2 jj τs2 τj cx ce Hκ HK2 Hj1 Hj2 HTj Hτκ Hcx Hce tg_front Hall).
    Qed.

    (** lem:family-frontier at T-LetLoc-Advance-Tags: the frontier of the
        pending [l'] is its member boundary [M(l')], and the descendant
        bound is [lem_advance_claim_below_tags]. *)
    Theorem lem_family_frontier_tags τ cf :
      TyAt DD Θ ρ τ → Front DD Θ St M (ac_N Ω) l' cf → (Z.of_nat (cur_idx cf) > max_idx St ρ)%Z →
      ∀ πc, PathOf DD τ πc → πc ≠ [] → ∃ k, root_at cf πc = Some k ∧ (Z.of_nat k > max_idx St (pos_extend ρ πc))%Z.
    Proof.
      intros HTr Hcf Hf. destruct tg_facts as (Hl'ρ & HEo & HEN & _).
      apply (family_frontier_core St M (tc_S G) C0 (ac_A Ω) (ac_N Ω) (ac_U Ω) Hwf Hwl HM Hswf ρ τ l' cf HTr HEo Hl'ρ
        (front_boundary_pending _ _ _ _ _ _ HEN Hcf) Hcf); [|exact Hf].
      intros πd Lu Hπd Hne HU. destruct (lem_advance_claim_below_tags τ πd Lu HTr Hπd Hne HU) as ((K2 & jj & _ & -> & _) & _ & _ & H4).
      exists (MkKey K2 jj). split; [done|]. intros ce τκ πe Hce Hτκ Hπe. exact (H4 ce cf Hce Hcf τκ πe Hτκ Hπe).
    Qed.
  End tags.

  (** ** T-LetLoc-After *)

  Section after.
    Context (pJ : NodeAddr) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx) (l : Loc) (t' : LTy) (e0 : Expr) (tJ : LTy)
      (ΩJ' : AlCtx).
    Context (HJ : label_at t pJ = Some (MkTLabel RAfter (JExp (MkEJ ΘJ GJ ΩJ (ELetLoc l (LAfter t') e0) tJ ΩJ'))))
      (HCJ : tc_C GJ = C0) (HAJ : AEnvEq (ac_A ΩJ) (ac_A Ω)) (HNJ : ac_N ΩJ = ac_N Ω) (HUJ : ac_U ΩJ = ac_U Ω)
      (Hlρ : loc_pos l = ρ).

    Local Notation l' := (lty_loc t').

    Lemma af_rule : Rule_After DD (MkEJ ΘJ GJ ΩJ (ELetLoc l (LAfter t') e0) tJ ΩJ').
    Proof.
      pose proof HJ as Hl. unfold label_at in Hl. destruct (subtree_at t pJ) as [s|] eqn:Hs; [|done].
      injection Hl as Hl. pose proof (TValid_subtree _ _ _ Hv Hs) as Hvs. destruct s as [lab ks].
      simpl in Hl. subst lab. exact (TValid_RuleConcl _ _ Hvs).
    Qed.

    (** [J]'s own premises at the root: the allocation entry at [ρ] is the
        argument [l'], consumable and not pending. *)
    Lemma af_facts : loc_pos l' = ρ ∧ ObsAt DD Θ (ac_A Ω) ρ (OLoc l') ∧ l' ∈ ac_U Ω ∧ l' ∉ ac_N Ω.
    Proof.
      destruct (rule_after_inv _ _ _ _ _ _ _ _ af_rule) as (H1 & H2 & _ & H4 & H5).
      rewrite Hlρ in H1, H2. rewrite HUJ in H4. rewrite HNJ in H5.
      split_and!; try done.
      apply (ObsAt_theta ΘJ); [exact (fr_theta pJ _ HJ)|]. unfold ObsAt in *. by apply (Observe_proper_1 (ac_A ΩJ)).
    Qed.

    (** The frontier of [l']: the end of its own traversal (swf:claims-walk). *)
    Lemma af_front : ∃ cf, Front DD Θ St M (ac_N Ω) l' cf.
    Proof.
      destruct af_facts as (_ & _ & HU & HN). destruct (fr_walk _ HU) as (c & Hc1 & _ & τ'' & c' & HT & HV).
      exists c'. by eapply Front_traversal.
    Qed.

    (** Part A at [ρ], for T-LetLoc-After: the entry [l'] is consumable, so
        not the pending entry the reading asks. *)
    Lemma af_partA Sb : PartA Sb.
    Proof.
      intros z κ cz Ee _ _ _ _ HEe HEeN _. destruct af_facts as (_ & HEo & HU & _).
      assert (Ee = l') as -> by (by injection (Observe_functional _ _ _ _ _ HEe HEo)).
      exact (fr_disj _ HU HEeN).
    Qed.

    (** lem:advance-claim-below at T-LetLoc-After. *)
    Theorem lem_advance_claim_below_after τ π'' Lu :
      TyAt DD Θ ρ τ → PathOf DD τ π'' → π'' ≠ [] → MkLoc Lu (pos_extend ρ π'') ∈ ac_U Ω → AdvBound l' τ π'' Lu.
    Proof.
      intros HTr Hπ Hne HU.
      assert (HBJ : HasBnd t pJ) by (apply (HasBnd_nonval t pJ _ _ Hv HJ eq_refl); by intros ? ?).
      pose proof (proj1 (sandwich t Hv Hcc fr_E (MkBnd pJ SIn) HBJ)) as Hfl.
      destruct (proj1 (comparable_iff_branch t (MkBnd [] SIn) (MkBnd pJ SIn)) (or_introl Hfl)) as (Sb & HS & Hin & HJin).
      destruct (exists_last Hne) as (π0 & κ & ->).
      destruct (fr_direct Sb HS Hin π0 κ Lu (af_partA Sb) HU) as (-> & c & Hfc & HcS & HdN).
      simpl in HU |- *.
      destruct af_facts as (_ & HEo & HU' & _).
      destruct (fr_b3 c Lu κ l' τ Hfc HdN HU HEo HTr
        ltac:(intros k Heq HkN _; apply (fr_disj l' HU'); by rewrite Heq))
        as (K2 & jj & τs2 & τj & Hκ & HK2 & Hj1 & Hj2 & HTj & Hτκ & cx & ce & Hcx & Hce & Hall).
      exact (fr_assemble l' τ κ Lu K2 jj τs2 τj cx ce Hκ HK2 Hj1 Hj2 HTj Hτκ Hcx Hce af_front Hall).
    Qed.

    (** lem:family-frontier at T-LetLoc-After: the frontier of the
        consumable, nonpending [l'] is its member boundary [EndOf(l')]. *)
    Theorem lem_family_frontier_after τ cf :
      TyAt DD Θ ρ τ → Front DD Θ St M (ac_N Ω) l' cf → (Z.of_nat (cur_idx cf) > max_idx St ρ)%Z →
      ∀ πc, PathOf DD τ πc → πc ≠ [] → ∃ k, root_at cf πc = Some k ∧ (Z.of_nat k > max_idx St (pos_extend ρ πc))%Z.
    Proof.
      intros HTr Hcf Hf. destruct af_facts as (Hl'ρ & HEo & HU & HN).
      apply (family_frontier_core St M (tc_S G) C0 (ac_A Ω) (ac_N Ω) (ac_U Ω) Hwf Hwl HM Hswf ρ τ l' cf HTr HEo Hl'ρ
        (front_boundary_consumable _ _ _ _ _ _ Hwf (proj2 HM) fr_walk HU HN Hcf) Hcf); [|exact Hf].
      intros πd Lu Hπd Hne HU1. destruct (lem_advance_claim_below_after τ πd Lu HTr Hπd Hne HU1)
        as ((K2 & jj & _ & -> & _) & _ & _ & H4).
      exists (MkKey K2 jj). split; [done|]. intros ce τκ πe Hce Hτκ Hπe. exact (H4 ce cf Hce Hcf τκ πe Hτκ Hπe).
    Qed.
  End after.
End frame.
