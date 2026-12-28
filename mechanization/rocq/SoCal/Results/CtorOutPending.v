(** * lem:ctor-out-pending: pending locations after construction

    The Rocq counterpart of Lean's [lem_ctor_out_pending]
    ([Results/Nursery.lean]).

    The three conclusions read the T-DataConstructor rule's own output
    components alone: no store, no append, no location map, no
    well-formedness and no post-state invariant.

    - [ctor_out_pending_rule]: at an instance of the rule at its own [Θ],
      building [K] at [L^{R.π}] with [τ = typeAt(τ_R, π)], at every path
      [π'] of [τ]: (1) [A'] observes [L^{R.π.π'}] at [R.π.π'] (the
      where-clause's descendant-set update, the region started); (2)
      [L^{R.π.π'} ∉ N'], by the TeX's three cases ([π' = ε]: the first
      subtracted set; a head key of another constructor: the third; a head
      key of [K]'s own: the rule's descendant premise keeps it out of [N]);
      (3) for [π' ≠ ε], no member of [N'] on any atom stands at [R.π.π']
      (lem:constructor-nursery-clear). (2) concerns the one atom [L], (3)
      every atom; (2) is not derived from (3).
    - [lem_ctor_out_pending]: the same at a T-DataConstructor node [J] of an
      enclosing valid derivation, read at the root's [Θ]: [J]'s own [Θ_J]
      agrees with the root's at [R] ([cop_theta]: [Θ_J] extends the root's,
      which is defined at [R] by the root's observation at [R.ε]). The
      destination's type is read at the root's [Θ]. No store hypothesis is
      in the section. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Decide Envs Results.Envs Deriv Results.Deriv
  Typing Results.Typing Alloc Results.Alloc Results.OutputAtoms Results.ClaimFlow Results.EntryFollows Results.NurseryClear
  Results.ChainWalk.

Section cop_rule.
  Context (DD : Decls).

  (** lem:ctor-out-pending at an instance of the rule, at its own [Θ]. *)
  Theorem ctor_out_pending_rule Θ Γ Σ C A N U K l args t A' N' U' τs Ls Ls' τ π' :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    TyAt DD Θ (loc_pos l) τ → PathOf DD τ π' →
    ObsAt DD Θ A' (pos_extend (loc_pos l) π') (OLoc (MkLoc (loc_atom l) (pos_extend (loc_pos l) π'))) ∧
    MkLoc (loc_atom l) (pos_extend (loc_pos l) π') ∉ N' ∧
    (π' ≠ [] → ∀ x, x ∈ N' → loc_pos x ≠ pos_extend (loc_pos l) π').
  Proof.
    intros Hr HT Hp. pose proof Hr as Hr0. simpl in Hr.
    destruct Hr as (_ & _ & HT' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbelow & _ & _ & _ & _ & HA' & HN' & _).
    assert (τ = lty_ty t) as Hτ by (eapply TyAt_functional; eauto). subst τ.
    split_and!.
    - (* (1) the descendant-set update writes [L] at every position of [Desc(R, π)] *)
      destruct (a_desc DD Θ A (pos_region (loc_pos l)) (pos_path (loc_pos l)) (loc_atom l)) as [A0|] eqn:Hd;
        [|done].
      simpl in HA'.
      destruct HT as (τR & HR & Hτ).
      assert (HD : Desc DD (default (MkTy 0) (Θ !! pos_region (loc_pos l))) (pos_path (loc_pos l))
        (pos_path (loc_pos l) ++ π')).
      { rewrite HR. simpl. by exists (lty_ty t), π'. }
      pose proof (a_desc_observe_in (DD := DD) (Θ := Θ) A _ _ _ A0 _ Hd HD) as Ho.
      unfold ObsAt. destruct (loc_pos l) as [R π] eqn:Hl. unfold pos_extend. simpl in *.
      exact (Observe_proper_1 A0 A' _ _ _ HA' Ho).
    - (* (2) [L^{R.π.π'} ∉ N'], by the shape of [π'] *)
      intros Hx. apply HN' in Hx as (HxN & Hxl & _ & Hnot).
      destruct π' as [|[K' j'] π''].
      + (* [π' = ε]: the destination itself, the first subtracted set *)
        apply Hxl. rewrite pos_extend_nil. by destruct l.
      + destruct (decide (K' = K)) as [->|HK].
        * (* [K]'s own key: the descendant premise keeps it out of [N] *)
          destruct (Hbelow _ _ Hp ltac:(done) HxN) as (_ & K'' & j'' & π3 & Heq & HK'').
          injection Heq as <- _ _. by apply HK''.
        * (* another constructor's key: the third subtracted set *)
          apply Hnot. by exists K', j', π''.
    - (* (3) lem:constructor-nursery-clear, every atom *)
      intros Hne x Hx.
      exact (lem_constructor_nursery_clear DD Θ Γ Σ C A N U K l args t A' N' U' τs Ls Ls' (lty_ty t) π' x Hr0
        HT' Hp Hne Hx).
  Qed.
End cop_rule.

(** ** At a node of an enclosing derivation, read at the root's [Θ] *)

Section cop.
  Context {DD : Decls} {FD : list FunDecl}.
  Context (t : rtree TLabel) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ̂ : LTy) (Ω' : AlCtx).
  Context (Hv : TValid DD FD t) (Hc : tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω')).
  Context (pJ : NodeAddr) (τs : list Ty) (Ls Ls' : list Atom) (ΘJ : Theta) (GJ : TyCtx) (ΩJ : AlCtx)
    (K : Con) (l : Loc) (args : list Val) (tJ : LTy) (ΩJ' : AlCtx).
  Context (HJ : label_at t pJ = Some (MkTLabel (RData τs Ls Ls') (JExp (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ')))).
  Context (E0 : Loc) (HE0 : Observe DD Θ (ac_A Ω) (pos_region (loc_pos l)) [] (OLoc E0)).

  Local Notation ρ := (loc_pos l).
  Local Notation L := (loc_atom l).
  Local Notation τ := (lty_ty tJ).

  Lemma cop_rule : Rule_Data DD τs Ls Ls' (MkEJ ΘJ GJ ΩJ (EData K l args) tJ ΩJ').
  Proof. exact (cw_rule t Hv pJ τs Ls Ls' ΘJ GJ ΩJ K l args tJ ΩJ' HJ). Qed.

  (** [J]'s [Θ_J] agrees with the root's at [R]: it extends the root's,
      which is defined at [R] by the root's observation at [R.ε]. *)
  Lemma cop_theta : ΘJ !! pos_region ρ = Θ !! pos_region ρ.
  Proof.
    assert (HEP : IsExpOrPat (tconcl t)) by (by rewrite Hc).
    pose proof (theta_grows (DD := DD) (FD := FD) t pJ _ Hv HEP HJ) as Hsub. rewrite Hc in Hsub. simpl in Hsub.
    exact (Observe_theta_sub DD _ _ _ _ _ _ Hsub HE0).
  Qed.

  (** The destination's type, at the root's [Θ]. *)
  Lemma cop_ty : TyAt DD Θ ρ τ.
  Proof.
    pose proof cop_rule as Hr. pose proof cop_theta as Hθ.
    destruct GJ as [Γ Σ C], ΩJ as [A N U], ΩJ' as [A' N' U']. simpl in Hr.
    destruct Hr as (_ & _ & HT & _). exact (TyAt_theta_eq ΘJ Θ ρ τ Hθ HT).
  Qed.

  (** lem:ctor-out-pending at [J], read at the root's [Θ]: the type at the
      destination, and the three conclusions at every path of it, at [J]'s
      own output components. *)
  Theorem lem_ctor_out_pending :
    TyAt DD Θ ρ τ ∧
    ∀ π', PathOf DD τ π' →
      ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
      MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
      (π' ≠ [] → ∀ x, x ∈ ac_N ΩJ' → loc_pos x ≠ pos_extend ρ π').
  Proof.
    split; [exact cop_ty|]. intros π' Hp.
    pose proof cop_rule as Hr. pose proof cop_theta as Hθ.
    destruct GJ as [Γ Σ C], ΩJ as [A N U], ΩJ' as [A' N' U']. simpl in *.
    assert (HTJ : TyAt DD ΘJ ρ τ) by (destruct Hr as (_ & _ & HT & _); exact HT).
    destruct (ctor_out_pending_rule DD ΘJ Γ Σ C A N U K l args tJ A' N' U' τs Ls Ls' τ π' Hr HTJ Hp)
      as (H1 & H2 & H3).
    split_and!; [|done|done].
    apply (ObsAt_theta ΘJ); [|done].
    unfold pos_extend. simpl. exact Hθ.
  Qed.

  (** The same at every type the root's [Θ] gives the destination. *)
  Corollary ctor_out_pending_all τ' π' :
    TyAt DD Θ ρ τ' → PathOf DD τ' π' →
    ObsAt DD Θ (ac_A ΩJ') (pos_extend ρ π') (OLoc (MkLoc L (pos_extend ρ π'))) ∧
    MkLoc L (pos_extend ρ π') ∉ ac_N ΩJ' ∧
    (π' ≠ [] → ∀ x, x ∈ ac_N ΩJ' → loc_pos x ≠ pos_extend ρ π').
  Proof.
    intros HT' Hp. destruct lem_ctor_out_pending as (HT & H).
    assert (τ' = τ) as -> by (eapply TyAt_functional; eauto). by apply H.
  Qed.
End cop.
