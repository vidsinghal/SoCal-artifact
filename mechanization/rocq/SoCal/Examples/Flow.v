(** * Examples: allocation domains and consumable-value flow

    - [ex_zero_domain]: a zero-clause T-Case may end at an allocation
      environment with a different domain, so lem:aenv-domain-grows needs
      clause-completeness; [ex_zero_no_sandwich]: and so does
      lem:uenv-flow-facts item 3.
    - [ex_local_region_domain]: a local region's body reads an extended
      domain; the [letregion] node keeps its own (lem:aenv-domain-grows).
    - [ex_value_premises_unbounded]: T-App's two equal argument children
      are value premises and have no boundaries.
    - [ex_let_flow]: a value judgment at T-Let's first premise has
      boundaries, and its output flows to the second premise's input.
    - [ex_clauses_incomparable]: the two clauses of a T-Case are
      incomparable, so no branch holds both;
      [ex_equal_clauses_incomparable]: also when their subtrees are equal. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Results.AllocDomain Flow Results.Flow
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

Lemma HasBnd_intro t p lab r :
  label_at t p = Some lab → ExpClause (lconcl lab) → role_at t p = Some r → r ≠ RoleValuePrem → HasBnd t p.
Proof. intros Hl He Hr Hne. split; [by exists lab|]. rewrite Hr. congruence. Qed.

Lemma not_HasBnd_value t p : role_at t p = Some RoleValuePrem → ¬ HasBnd t p.
Proof. intros Hr [_ H]. done. Qed.

Lemma not_HasBnd_none t p : label_at t p = None → ¬ HasBnd t p.
Proof. intros Hl [(lab & H & _) _]. congruence. Qed.

Ltac hasbnd := eapply HasBnd_intro; [reflexivity|exact I|reflexivity|discriminate].

(** ** A zero-clause case changes the domain *)

Definition Ωz' : AlCtx := MkAlCtx {[R3 := Unstarted]} ∅ ∅.
Definition tzero' : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy T7 lu)) (JExp (MkEJ Θz Gz Ωc (ECase (VVar vu) []) tw Ωz')))
    [leaf RVar (MkEJ Θz Gz Ωc (EVal (VVar vu)) (MkLTy T7 lu) Ωc)].

Lemma valid_tzero' : TValid DD [] tzero'.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
  - done.
  - eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
    split_and!; [reflexivity|set_solver| |reflexivity]. exists T7. split; [reflexivity|constructor].
  - intros i p k Hp. done.
Qed.

Theorem ex_zero_domain :
  TValid DD [] tzero' ∧ ¬ ClauseComplete tzero' ∧
  jin (tconcl tzero') = Some ∅ ∧ jout (tconcl tzero') = Some {[R3 := Unstarted]} ∧
  dom ({[R3 := Unstarted]} : AEnv) ≠ dom (∅ : AEnv).
Proof.
  split_and!; [apply valid_tzero'| |reflexivity|reflexivity|].
  - intros Hc. specialize (Hc [] _ 0 eq_refl eq_refl). lia.
  - rewrite dom_singleton_L, dom_empty_L. set_solver.
Qed.

(** The scrutinee is a value premise, the case has no clause: the root's
    two boundaries are the only ones, and nothing joins them. *)
Theorem ex_zero_no_sandwich :
  BndIn tzero' (MkBnd [] SOut) ∧ ¬ Flow tzero' (MkBnd [] SIn) (MkBnd [] SOut).
Proof.
  split; [hasbnd|]. intros (_ & _ & H). apply rtc_inv in H as [[=]|(b & Hg & _)].
  assert (Hn : rname_at tzero' [] = Some NCaseR) by reflexivity.
  inversion Hg as [p r Hr Hs Hb| p r Hr Hs Hb Hb'| | p Hr Hb Hb'| | | p i Hr Hi Hb Hb'|]; subst; rewrite Hn in Hr.
  - injection Hr as <-. destruct Hs as [|[|[|]]]; discriminate.
  - injection Hr as <-. destruct Hs as [|[|[|[|[|]]]]]; discriminate.
  - discriminate.
  - apply (not_HasBnd_none tzero' ([] ++ [i])); [|done]. destruct i as [|[|i]]; [lia|reflexivity|reflexivity].
Qed.

(** ** A local region: the body reads an extended domain *)

Ltac cc := repeat match goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split
  | |- ∀ n, case_clauses _ = Some n → 1 ≤ n => let n := fresh in let H := fresh in intros n H; discriminate H
  | |- Forall _ _ => constructor
  end.

(** The domain lemma applied to the [letregion] node: its output domain is
    its input domain, while its body is read at a domain with [R5]. *)
Theorem ex_local_region_domain (F5 : Family) (HF5 : FamEq F5 (fam_const DD P L5)) :
  ClauseComplete (tlr F5) ∧
  (∀ A A', jin (tconcl (tlr F5)) = Some A → jout (tconcl (tlr F5)) = Some A' → dom A' = dom A) ∧ jin (tconcl (tlr F5)) = Some (ac_A Ωc) ∧ jout (tconcl (tlr F5)) = Some (ac_A Ωc) ∧
  jin (tconcl (tst F5)) = Some {[R5 := Unstarted]} ∧ label_at (tlr F5) [0] = Some (rlabel (tst F5)) ∧
  R5 ∉ dom (ac_A Ωc) ∧ R5 ∈ dom ({[R5 := Unstarted]} : AEnv).
Proof.
  assert (Hc : ClauseComplete (tlr F5)) by (unfold tlr, tst, tlet5, tmkp, tw2, leaf; cc).
  split_and!; [done| |reflexivity..| |].
  - intros A A'. apply (lem_aenv_domain_grows (DD := DD) (FD := []) (tlr F5)); [apply (valid_tlr F5 HF5)|done].
  - simpl. rewrite dom_empty_L. set_solver.
  - rewrite dom_singleton_L. set_solver.
Qed.

(** ** Value premises have no boundaries *)

Theorem ex_value_premises_unbounded :
  HasBnd tapp2 [] ∧ ¬ HasBnd tapp2 [0] ∧ ¬ HasBnd tapp2 [1] ∧ label_at tapp2 [0] = label_at tapp2 [1].
Proof. split_and!; [hasbnd|by apply not_HasBnd_value|by apply not_HasBnd_value|reflexivity]. Qed.

(** ** T-Let: an expression premise concluding a value judgment *)

Theorem ex_let_flow :
  HasBnd tletv [0] ∧ HasBnd tletv [1] ∧
  Flow tletv (MkBnd [] SIn) (MkBnd [0] SIn) ∧ Flow tletv (MkBnd [0] SIn) (MkBnd [0] SOut) ∧
  Flow tletv (MkBnd [0] SOut) (MkBnd [1] SIn) ∧ Flow tletv (MkBnd [1] SOut) (MkBnd [] SOut).
Proof.
  assert (H0 : HasBnd tletv [0]) by hasbnd. assert (H1 : HasBnd tletv [1]) by hasbnd.
  assert (Hr : HasBnd tletv []) by hasbnd.
  split_and!; try done; (split; [done|split; [done|apply rtc_once]]).
  - by apply (G_let_in tletv []).
  - by apply (G_step tletv [0] NVarR); [|left|].
  - by apply (G_let_mid tletv []).
  - by apply (G_let_out tletv []).
Qed.

(** ** T-Case: clauses are incomparable *)

Theorem ex_clauses_incomparable :
  HasBnd tcase [1] ∧ HasBnd tcase [2] ∧ ¬ HasBnd tcase [0] ∧
  ¬ Comparable tcase (MkBnd [1] SIn) (MkBnd [2] SIn) ∧
  ∀ S, Branch tcase S → ¬ (MkBnd [1] SIn ∈ S ∧ MkBnd [2] SIn ∈ S).
Proof.
  assert (Hi : ¬ Comparable tcase (MkBnd [1] SIn) (MkBnd [2] SIn)).
  { apply (sibling_incomparable tcase [] 1 2); [reflexivity|lia|done|done]. }
  split_and!; [hasbnd|hasbnd|by apply not_HasBnd_value|done|].
  intros S [[_ HC] _] [H1 H2]. apply Hi, HC; done.
Qed.

(** Incomparability is by occurrence, not by content: a tree with
    [tcase]'s root and two equal clause subtrees still has two
    incomparable clauses. (No valid T-Case has two equal clauses; flow is
    defined on any tree, and item 2 asks no validity.) *)
Definition tcase_eq : rtree TLabel := RNode (rlabel tcase) [tscr; tcl pLeaf []; tcl pLeaf []].

Theorem ex_equal_clauses_incomparable :
  subtree_at tcase_eq [1] = subtree_at tcase_eq [2] ∧ HasBnd tcase_eq [1] ∧ HasBnd tcase_eq [2] ∧
  ¬ Comparable tcase_eq (MkBnd [1] SIn) (MkBnd [2] SIn) ∧ ¬ Comparable tcase_eq (MkBnd [1] SOut) (MkBnd [2] SOut).
Proof.
  split_and!; [reflexivity|hasbnd|hasbnd| |];
    (apply (sibling_incomparable tcase_eq [] 1 2); [reflexivity|lia|done|done]).
Qed.
