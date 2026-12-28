(** * Static allocation-environment traces (def:aenv-traces, def:mustagree)

    The author-approved interpretation (CORRESPONDENCE-HISTORY.md#reading-34):
    a trace is a finite ordered sequence of symbolic blocks. A block is one
    read, or one write of a set of keys that may be infinite (a descendant
    set or a region's paths, under a [▷]-cycle). Within a block the written
    keys are pairwise distinct, so every key meets a trace in finitely many
    events: its keywise projection [kproj] is a finite event list, and W,
    W_all and FirstRead are read off it, key by key, as the source states
    them. Where every block is finite, a trace has ordinary event-list
    flattenings, all with the same keywise projections
    ([SoCal.Results.Traces]).

    Traces follow the source table rule by rule: one-step rules contribute
    their own block; a prefix rule its own block before its continuation's
    trace; T-Pattern its body's; T-LetRegion its body's with every event at
    its region erased; T-Let the concatenation; T-Case one clause's trace,
    so one clause choice per trace. Own reads precede own writes, and the
    descendant writes include the position itself. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Decide Envs Deriv Results.Deriv Typing Results.Typing.

(** ** Blocks, traces, and their equality *)

Inductive Block := BRead (q : Pos) | BWrite (ws : Pos → bool).

Notation Trace := (list Block).

(** Blocks compared extensionally: a write block by its keys. *)
Definition BlockEq (b1 b2 : Block) : Prop :=
  match b1, b2 with
  | BRead q1, BRead q2 => q1 = q2
  | BWrite w1, BWrite w2 => ∀ q, w1 q = w2 q
  | _, _ => False
  end.

Definition TraceEq : Trace → Trace → Prop := Forall2 BlockEq.

(** Ordinary events. *)
Inductive Event := ERead (q : Pos) | EWrite (q : Pos).

Definition ev_key (e : Event) : Pos := match e with ERead q => q | EWrite q => q end.

#[global] Instance Event_eq_dec : EqDecision Event.
Proof. solve_decision. Defined.

(** The events of a block, and of a trace, at one key: at most one per
    block, so finitely many. *)
Definition block_kproj (q : Pos) (b : Block) : list Event :=
  match b with
  | BRead q' => if decide (q' = q) then [ERead q] else []
  | BWrite w => if w q then [EWrite q] else []
  end.

Definition kproj (q : Pos) (tr : Trace) : list Event := mjoin (block_kproj q <$> tr).

(** [q] is written on [tr]; the first event naming [q] on [tr] is a read. *)
Definition writes (q : Pos) (tr : Trace) : Prop := EWrite q ∈ kproj q tr.
Definition first_read (q : Pos) (tr : Trace) : Prop := head (kproj q tr) = Some (ERead q).

(** [t ∖ R]: the events at positions of [R] removed. *)
Definition erase_block (R : Region) (b : Block) : option Block :=
  match b with
  | BRead q => if decide (pos_region q = R) then None else Some (BRead q)
  | BWrite w => Some (BWrite (λ q, w q && bool_decide (pos_region q ≠ R)))
  end.

Definition erase (R : Region) (tr : Trace) : Trace := omap (erase_block R) tr.

Section own.
  Context (DD : Decls).

  #[global] Instance DescAt_dec Θ ρ q : Decision (DescAt DD Θ ρ q).
  Proof.
    unfold DescAt. destruct (Θ !! pos_region ρ) as [τR|] eqn:E.
    - destruct (decide (Desc DD τR (pos_path ρ) q)) as [H|H].
      + left. by exists τR.
      + right. intros (τR' & [= <-] & ?). done.
    - right. by intros (? & ? & _).
  Defined.

  #[global] Instance PathsReg_dec Θ R π : Decision (PathsReg DD Θ R π).
  Proof.
    unfold PathsReg. destruct (Θ !! R) as [τR|] eqn:E.
    - destruct (decide (PathOf DD τR π)) as [H|H].
      + left. by exists τR.
      + right. intros (τR' & [= <-] & ?). done.
    - right. by intros (? & ? & _).
  Defined.

  (** The descendant set [Desc(R, π)] as positions, root included; the
      paths of a region as positions. *)
  Definition desc_set (Θ : Theta) (ρ : Pos) (q : Pos) : bool :=
    bool_decide (pos_region q = pos_region ρ ∧ DescAt DD Θ ρ (pos_path q)).
  Definition region_set (Θ : Theta) (R : Region) (q : Pos) : bool :=
    bool_decide (pos_region q = R ∧ PathsReg DD Θ R (pos_path q)).

  (** A rule's own event block, read then write. *)
  Definition own_block (lab : TLabel) : Trace :=
    match lrule lab, lconcl lab with
    | RApp _ _ _, JExp j => [BRead (loc_pos (lty_loc (ej_t j)))]
    | RData _ _ _, JExp j =>
        match ej_e j with EData _ l _ => [BRead (loc_pos l); BWrite (desc_set (ej_theta j) (loc_pos l))] | _ => [] end
    | RStart, JExp j =>
        match ej_e j with
        | ELetLoc _ (LStart R _) _ => [BRead (MkPos R []); BWrite (region_set (ej_theta j) R)]
        | _ => []
        end
    | RField, JExp j =>
        match ej_e j with
        | ELetLoc l (LAdvField _ _ _ _) _ => [BRead (loc_pos l); BWrite (λ q, bool_decide (q = loc_pos l))]
        | _ => []
        end
    | RTags _ _, JExp j | RAfter, JExp j =>
        match ej_e j with
        | ELetLoc l _ _ => [BRead (loc_pos l); BWrite (desc_set (ej_theta j) (loc_pos l))]
        | _ => []
        end
    | _, _ => []
    end.

  Definition OwnRead (lab : TLabel) (q : Pos) : Prop := BRead q ∈ own_block lab.
  Definition OwnWrite (lab : TLabel) (q : Pos) : Prop := ∃ w, BWrite w ∈ own_block lab ∧ w q = true.

  (** The region a T-LetRegion node binds. *)
  Definition letregion_of (lab : TLabel) : option Region :=
    match lconcl lab with JExp j => match ej_e j with ELetRegion R _ _ => Some R | _ => None end | _ => None end.

  Definition leaf_rule (r : RuleName) : Prop := r = NVarR ∨ r = NConcLocR ∨ r = NAppR ∨ r = NDataR.
  Definition prefix_rule (r : RuleName) : Prop := r = NStartR ∨ r = NTagsR ∨ r = NFieldR ∨ r = NAfterR.

  (** [Traces(D)], as a relation. *)
  Inductive IsTrace : rtree TLabel → Trace → Prop :=
    | IT_leaf lab ks :
        leaf_rule (rule_name (lrule lab)) → IsTrace (RNode lab ks) (own_block lab)
    | IT_prefix lab k tr :
        prefix_rule (rule_name (lrule lab)) → IsTrace k tr → IsTrace (RNode lab [k]) (own_block lab ++ tr)
    | IT_pattern lab k tr :
        rule_name (lrule lab) = NPatternR → IsTrace k tr → IsTrace (RNode lab [k]) tr
    | IT_letregion lab k tr R :
        rule_name (lrule lab) = NLetRegionR → letregion_of lab = Some R → IsTrace k tr →
        IsTrace (RNode lab [k]) (erase R tr)
    | IT_let lab k0 k1 tr0 tr1 :
        rule_name (lrule lab) = NLetR → IsTrace k0 tr0 → IsTrace k1 tr1 → IsTrace (RNode lab [k0; k1]) (tr0 ++ tr1)
    | IT_case lab ks i k tr :
        rule_name (lrule lab) = NCaseR → 1 ≤ i → ks !! i = Some k → IsTrace k tr → IsTrace (RNode lab ks) tr.

  (** ** The derived sets *)

  Definition W (t : rtree TLabel) (q : Pos) : Prop := ∃ tr, IsTrace t tr ∧ writes q tr.
  Definition W_all (t : rtree TLabel) (q : Pos) : Prop := ∀ tr, IsTrace t tr → writes q tr.
  Definition FirstRead (t : rtree TLabel) (q : Pos) : Prop := ∃ tr, IsTrace t tr ∧ first_read q tr.

  (** [Asym(J)] over a T-Case node's clauses (children [1 .. n]). *)
  Definition Asym (ks : list (rtree TLabel)) (q : Pos) : Prop :=
    (∃ i k, 1 ≤ i ∧ ks !! i = Some k ∧ W k q) ∧ ¬ (∀ i k, 1 ≤ i → ks !! i = Some k → W k q).

  (** [MustAgree(D)], by recursion on the rule concluding [D]. *)
  Fixpoint MustAgree (t : rtree TLabel) : Pos → Prop :=
    match t with
    | RNode lab ks =>
        let mas := List.map MustAgree ks in
        match rule_name (lrule lab) with
        | NVarR | NConcLocR => λ q, False
        | NAppR | NDataR => λ q, OwnRead lab q
        | NStartR | NTagsR | NFieldR | NAfterR =>
            λ q, OwnRead lab q ∨ ((∃ M, mas !! 0 = Some M ∧ M q) ∧ ¬ OwnWrite lab q)
        | NLetRegionR => λ q, (∃ M, mas !! 0 = Some M ∧ M q) ∧ letregion_of lab ≠ Some (pos_region q)
        | NPatternR => λ q, ∃ M, mas !! 0 = Some M ∧ M q
        | NLetR =>
            λ q, (∃ M, mas !! 0 = Some M ∧ M q) ∨
                 ((∃ M, mas !! 1 = Some M ∧ M q) ∧ ∃ k0, ks !! 0 = Some k0 ∧ ¬ W k0 q)
        | NCaseR => λ q, (∃ i M, 1 ≤ i ∧ mas !! i = Some M ∧ M q) ∨ Asym ks q
        | NFunDefR | NProgramR => λ q, False
        end
    end.
End own.

(** ** Ordinary event-list flattenings *)

(** A block is finite when it writes finitely many keys. *)
Definition BlockFinite (b : Block) : Prop :=
  match b with BRead _ => True | BWrite w => ∃ l : list Pos, ∀ q, w q = true ↔ q ∈ l end.

(** A block's flattenings: its read, or its written keys in some order,
    each once. *)
Definition FlattensBlock (b : Block) (evs : list Event) : Prop :=
  match b with
  | BRead q => evs = [ERead q]
  | BWrite w => ∃ l, NoDup l ∧ (∀ q, w q = true ↔ q ∈ l) ∧ evs = EWrite <$> l
  end.

Inductive Flattens : Trace → list Event → Prop :=
  | F_nil : Flattens [] []
  | F_cons b tr e1 e2 : FlattensBlock b e1 → Flattens tr e2 → Flattens (b :: tr) (e1 ++ e2).

(** An event list's projection at a key, and its derived sets. *)
Definition eproj (q : Pos) (evs : list Event) : list Event := filter (λ e, ev_key e = q) evs.
Definition ev_writes (q : Pos) (evs : list Event) : Prop := EWrite q ∈ evs.
Definition ev_first_read (q : Pos) (evs : list Event) : Prop := head (eproj q evs) = Some (ERead q).
