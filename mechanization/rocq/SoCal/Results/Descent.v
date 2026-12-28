(** * lem:descent: the judgment of a context's hole, at its address

    An evaluation context [E] names an address in any derivation of
    [E[e₀]]: [ctx_addr E], one [0] per [let] layer, each passing to that
    [let]'s first child (def:let-descent). The judgment there is [e₀]'s.
    - [descent_node]: at [ctx_addr E] there is a valid node concluding a
      judgment for [e₀] at the root's [Θ] and typing context, and at the
      root's three allocation inputs up to [AlCtxEq] ([AEnvEq] at [A]).
    - [lem_descent]: in addition,
      - if [E = []], the node is the root itself, its outputs the root's;
      - otherwise [E = E₁[let x : τ̂₁ = [] in e₂]], [E]'s last layer, and the
        node at [ctx_addr E₁] is that [let]: a T-Let node with rule data
        [mid] whose children are exactly the selected node (its first
        premise, at [ctx_addr E₁ ++ [0]]) and its continuation (at
        [ctx_addr E₁ ++ [1]]). The selected node's output and the
        continuation's input are both [mid] up to [AlCtxEq]: these are the
        two slots, identified by address, not by value. Nothing is said of
        other slots that may carry an equal triple
        ([Examples.Descent.ex_equal_triples]).
    - The context need not be maximal: [e₀] may itself be a [let].
      [descent_focus] is the maximal decomposition (def:evalfocus).
    - [descent_transport]: an equivalent tree ([rtree_rel LabelEq]) has the
      node at the same address, equivalent. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Traversal Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent
  Results.Coherent Results.Envs Results.Inversion.

(** The address [E] selects: one first-child step per [let] layer. *)
Fixpoint ctx_addr (E : Ctx) : NodeAddr :=
  match E with CHole => [] | CLet _ _ E' _ => 0 :: ctx_addr E' end.

Lemma ctx_addr_comp E1 E2 : ctx_addr (ctx_comp E1 E2) = ctx_addr E1 ++ ctx_addr E2.
Proof. induction E1; simpl; by f_equal. Qed.

(** A non-empty context ends in a [let] layer whose bound expression is the
    hole. *)
Lemma ctx_last E : E ≠ CHole → ∃ E1 x t e2, E = ctx_comp E1 (CLet x t CHole e2).
Proof.
  induction E as [|x t E IH e2]; [done|]. intros _. destruct E as [|x0 t0 E0 e0] eqn:HE; [|subst E].
  - by exists CHole, x, t, e2.
  - destruct (IH ltac:(done)) as (E1 & x' & t' & e2' & HE1). rewrite HE1.
    by exists (CLet x t E1 e2), x', t', e2'.
Qed.

(** def:let-descent: [p] follows zero or more links, each from a T-Let
    node to its first child (the child concluding its first expression
    premise). [LetDescent d t] is [d ⪯_let t]. *)
Fixpoint LetPath (t : rtree TLabel) (p : NodeAddr) : Prop :=
  match p with
  | [] => True
  | i :: p' => i = 0 ∧ (∃ mid, lrule (rlabel t) = RLet mid) ∧ ∃ k, rkids t !! 0 = Some k ∧ LetPath k p'
  end.

Definition LetDescent (d t : rtree TLabel) : Prop := ∃ p, LetPath t p ∧ subtree_at t p = Some d.

Section descent.
  Context {DD : Decls} {FD : list FunDecl}.

  Theorem descent_node E : ∀ t Θ G Ω e0 τ̂ Ω',
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E e0) τ̂ Ω') →
    ∃ k Ω0 t0 Ω0', subtree_at t (ctx_addr E) = Some k ∧ TValid DD FD k ∧
      tconcl k = JExp (MkEJ Θ G Ω0 e0 t0 Ω0') ∧ AlCtxEq Ω0 Ω ∧ LetPath t (ctx_addr E).
  Proof.
    induction E as [|x t1 E IH e2]; intros t Θ G Ω e0 τ̂ Ω' Hv Hc; simpl in *.
    - exists t, Ω, τ̂, Ω'. split_and!; [done|done|done|reflexivity|done].
    - destruct G as [Γ Σ C].
      destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & -> & Hv0 & _ & H0 & _).
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & <- & HA & <- & <- & _).
      destruct (IH k0 Θ (MkTyCtx Γ Σ C) (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) e0 t1 O0 Hv0 E0)
        as (k & Ω1 & t2 & Ω2 & Hk & Hvk & Hck & HΩ & Hp).
      exists k, Ω1, t2, Ω2. refine (conj _ (conj Hvk (conj Hck (conj _ _)))); [simpl; exact Hk| |].
      + rewrite HΩ. destruct Ω. split_and!; simpl; [by symmetry|done|done].
      + split; [done|]. split; [by eexists|]. by exists k0.
  Qed.

  (** The selected node is a [let]-descendant of the root (def:let-descent). *)
  Corollary descent_let_descent t Θ G Ω E e0 τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E e0) τ̂ Ω') →
    ∃ k, subtree_at t (ctx_addr E) = Some k ∧ LetDescent k t.
  Proof.
    intros Hv Hc. destruct (descent_node E t Θ G Ω e0 τ̂ Ω' Hv Hc) as (k & _ & _ & _ & Hk & _ & _ & _ & Hp).
    exists k. split; [done|]. by exists (ctx_addr E).
  Qed.

  (** lem:descent. *)
  Theorem lem_descent t Θ G Ω E e0 τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E e0) τ̂ Ω') →
    ∃ k Ω0 t0 Ω0', subtree_at t (ctx_addr E) = Some k ∧ TValid DD FD k ∧
      tconcl k = JExp (MkEJ Θ G Ω0 e0 t0 Ω0') ∧ AlCtxEq Ω0 Ω ∧
      (E = CHole → k = t ∧ t0 = τ̂ ∧ Ω0' = Ω') ∧
      (E ≠ CHole →
         ∃ E1 x t1 e2 mid Ωl tl Ωl' k1 Ω1 Ω1',
           E = ctx_comp E1 (CLet x t1 CHole e2) ∧ ctx_addr E = ctx_addr E1 ++ [0] ∧
           subtree_at t (ctx_addr E1) =
             Some (RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ G Ωl (ELet x t1 e0 e2) tl Ωl'))) [k; k1]) ∧
           AlCtxEq Ωl Ω ∧ t0 = t1 ∧ AlCtxEq Ω0' mid ∧
           tconcl k1 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> (tc_G G)) (tc_S G ∪ {[lty_loc t1]}) (tc_C G)) Ω1 e2 tl Ω1') ∧
           AlCtxEq Ω1 mid).
  Proof.
    intros Hv Hc.
    destruct (descent_node E t Θ G Ω e0 τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & Hk & Hvk & Hck & HΩ & _).
    exists k, Ω0, t0, Ω0'. split_and!; [done|done|done|done| |].
    - intros ->. simpl in Hk. injection Hk as <-. rewrite Hc in Hck. by injection Hck as -> ->.
    - intros Hne. destruct (ctx_last E Hne) as (E1 & x & t1 & e2 & ->).
      rewrite fill_comp in Hc. simpl in Hc.
      destruct (descent_node E1 t Θ G Ω (ELet x t1 e0 e2) τ̂ Ω' Hv Hc) as (kl & Ωl & tl & Ωl' & Hkl & Hvl & Hcl & HΩl & _).
      destruct G as [Γ Σ C].
      destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hvl Hcl) as (mid & k0 & k1 & -> & _ & _ & H0 & H1).
      rewrite ctx_addr_comp in Hk. simpl in Hk. rewrite <-subtree_at_sub with (s := RNode _ [k0; k1]) in Hk by done.
      simpl in Hk. injection Hk as <-.
      apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & E0 & _ & _ & _ & _ & HO0).
      rewrite Hck in E0. injection E0 as _ _ Ht0 HO0e. subst t0 O0.
      apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & E1' & <- & HA1 & HN1 & HU1 & _).
      exists E1, x, t1, e2, mid, Ωl, tl, Ωl', k1, (MkAlCtx A1 N1 U1), O1.
      split_and!; [done|by rewrite ctx_addr_comp|done|done|done|done|done|].
      destruct mid. split_and!; simpl in *; [by symmetry|done|done].
  Qed.

  (** At the maximal decomposition: the evaluation focus's judgment. *)
  Corollary descent_focus t Θ G Ω e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ̂ Ω') →
    ∃ k Ω0 t0 Ω0', subtree_at t (ctx_addr (max_ctx e)) = Some k ∧ TValid DD FD k ∧
      tconcl k = JExp (MkEJ Θ G Ω0 (focus e) t0 Ω0') ∧ AlCtxEq Ω0 Ω.
  Proof.
    intros Hv Hc. rewrite <-(fill_max_ctx_focus e) in Hc.
    destruct (descent_node _ t Θ G Ω _ τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & ? & ? & ? & ? & _). by exists k, Ω0, t0, Ω0'.
  Qed.

  (** Under tree equivalence the node is at the same address, equivalent. *)
  Corollary descent_transport t u Θ G Ω E e0 τ̂ Ω' :
    rtree_rel LabelEq t u → TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E e0) τ̂ Ω') →
    ∃ k k' Ω0 t0 Ω0', subtree_at t (ctx_addr E) = Some k ∧ subtree_at u (ctx_addr E) = Some k' ∧
      rtree_rel LabelEq k k' ∧ TValid DD FD k' ∧
      tconcl k = JExp (MkEJ Θ G Ω0 e0 t0 Ω0') ∧ JudgEq (tconcl k) (tconcl k') ∧ AlCtxEq Ω0 Ω.
  Proof.
    intros Hr Hv Hc. destruct (descent_node E t Θ G Ω e0 τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & Hk & Hvk & Hck & HΩ & _).
    destruct (rtree_rel_subtree _ _ _ _ _ Hr Hk) as (k' & Hk' & Hkk').
    exists k, k', Ω0, t0, Ω0'. split_and!; [done|done|done|by eapply TValid_proper|done| |done].
    exact (proj2 (rtree_rel_label _ _ _ Hkk')).
  Qed.
End descent.
