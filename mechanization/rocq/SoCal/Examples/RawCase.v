(** * D-Case on raw branches: step-level examples

    The three-field [Node] scrutinee of [Examples.Dynamic] and
    [Examples.OpSubstCase], with the selected branch replaced.
    [exrcs_step] is the D-Case step for any clause-distinct branch whose
    names avoid the step's fresh atoms; the examples instantiate it.

    - [exrcs_rebind]: the branch rebinds the annotation atom [La2] with an
      inner [letloc]. The step opens only the free occurrences: the
      annotation, the value before the inner binder and the inner binder's
      location expression (outside its scope) become [Lf2]; the inner
      binder and the occurrence it binds keep [La2].
    - [exrcs_region]: the branch binds the scrutinee's own region with a
      [letregion] around the variable [x2]. The opening introduces no
      binder; the substitution of the field location [Lf2^{ρ0}] clashes
      with the [letregion], which the step renames to a fresh region, so
      the substituted location keeps its region.
    - [exrcs_dup_branch]: the selected branch contains a nested clause that
      binds one variable twice. The branch is not clause-distinct, so no
      D-Case step exists, in any context and at any state. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Syntax Results.Syntax Names Results.Names Envs
  Results.Envs Resolve Traversal Results.Traversal Deriv Results.Deriv Typing Results.Typing Rename
  Results.Rename Subst Results.Subst CASubst Results.CASubst OpSubst Results.OpSubst Prepare Results.Prepare
  Dynamic Results.Dynamic Examples.Foundations Examples.TypingLib
  Examples.Typing Examples.Traversal Examples.Subst Examples.Layout Examples.Dynamic.

Definition exrcs_pats (e : Expr) : list Pat := [PClause Leaf [] (EVal (VLoc ls0)); PClause Node bs_n e].
Definition exrcs_r (e : Expr) : Expr := ECase (VLoc ls0) (exrcs_pats e).
Definition exrcs_θ : gmap Var Val :=
  {[x1 := VLoc (MkLoc Lf1 ρ1); x2 := VLoc (MkLoc Lf2 ρ0); x3 := VLoc (MkLoc Lf3 ρ0)]}.

(** The D-Case step at any clause-distinct branch for which the fresh
    atoms are fresh. *)
Lemma exrcs_step e :
  ClND e → FreshPicks Θ_n St_node M_n CHole (exrcs_r e) [] (NAtom <$> Lfs_n) →
  BasicStep DD [] Θ_n St_node M_n CHole (exrcs_r e) Θ_n St_node M_case
    (osub (footprint [] Θ_n St_node M_n CHole (exrcs_r e) ++ (NAtom <$> Lfs_n)) exrcs_θ (rn (case_ren bs_n Lfs_n) e)).
Proof.
  intros Hcd Hfp. unfold exrcs_r.
  apply (D_Case DD [] Θ_n St_node M_n CHole ls0 (exrcs_pats e) 0 {[MkKey Node 1 := cP 0]} Node Tree [P; Tree; Tree] 1
    bs_n e 3 1 2 d_n (λ _, cP 1) f_n (λ _, P) (λ _, cP 0) Lfs_n).
  - apply ls0_res.
  - split; [by_decide|by exists 3].
  - by_decide.
  - reflexivity.
  - intros [|[|κ']] p' Hp' Hc; [|done|by destruct κ'].
    simpl in Hp'. injection Hp' as <-. discriminate Hc.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - intros j H1 H2. rewrite (one_le j H1 H2). simpl.
    apply (VWF_of (mkp ρ1 0)); [|reflexivity]. apply mkp_valid. split; [by_decide|by exists 0].
  - intros j H1 H2. rewrite (one_le j H1 H2). reflexivity.
  - reflexivity.
  - intros [|[|[|k]]] H1 H2; [lia| | |lia].
    + apply (VWF_of (Examples.Traversal.leaf ρ0 1 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 1].
    + apply (VWF_of (Examples.Traversal.leaf ρ0 2 1)); [|reflexivity]. apply leaf_valid. split; [by_decide|by exists 2].
  - intros [|[|[|h]]] b Hb; simpl in Hb; [injection Hb as <-..|done]; split; reflexivity.
  - reflexivity.
  - exact Hfp.
  - by_decide.
  - reflexivity.
  - exact Hcd.
Qed.

(** ** A branch that rebinds an annotation atom *)

Notation za := (MkVar 950).
Definition exrcs_e_rb : Expr :=
  ELet za (MkLTy Tree (MkLoc La2 ρ0)) (EVal (VLoc (MkLoc La2 ρ0)))
    (ELetLoc (MkLoc La2 ρ0) (LAdvTags (MkLoc La2 ρ0) Node) (EVal (VLoc (MkLoc La2 ρ0)))).

Definition exrcs_open_rb : Expr :=
  ELet za (MkLTy Tree (MkLoc Lf2 ρ0)) (EVal (VLoc (MkLoc Lf2 ρ0)))
    (ELetLoc (MkLoc La2 ρ0) (LAdvTags (MkLoc Lf2 ρ0) Node) (EVal (VLoc (MkLoc La2 ρ0)))).

Theorem exrcs_rebind :
  rn (case_ren bs_n Lfs_n) exrcs_e_rb = exrcs_open_rb ∧
  BasicStep DD [] Θ_n St_node M_n CHole (exrcs_r exrcs_e_rb) Θ_n St_node M_case exrcs_open_rb.
Proof.
  split; [reflexivity|].
  assert (Hr : osub (footprint [] Θ_n St_node M_n CHole (exrcs_r exrcs_e_rb) ++ (NAtom <$> Lfs_n)) exrcs_θ
                 (rn (case_ren bs_n Lfs_n) exrcs_e_rb) = exrcs_open_rb) by reflexivity.
  rewrite <-Hr. apply exrcs_step; [by_decide|].
  split; [by_decide|]. repeat (apply Forall_cons_2; [fresh_ok|]). apply Forall_nil_2.
Qed.

(** ** A branch that binds the scrutinee's region *)

Definition exrcs_e_rg : Expr := ELetRegion (MkRegion 0) Tree (EVal (VVar x2)).

Theorem exrcs_region :
  rn (case_ren bs_n Lfs_n) exrcs_e_rg = exrcs_e_rg ∧
  ∃ R', R' ≠ MkRegion 0 ∧
    BasicStep DD [] Θ_n St_node M_n CHole (exrcs_r exrcs_e_rg) Θ_n St_node M_case
      (ELetRegion R' Tree (EVal (VLoc (MkLoc Lf2 ρ0)))).
Proof.
  split; [reflexivity|].
  exists (MkRegion 1). split; [by_decide|].
  assert (Hr : osub (footprint [] Θ_n St_node M_n CHole (exrcs_r exrcs_e_rg) ++ (NAtom <$> Lfs_n)) exrcs_θ
                 (rn (case_ren bs_n Lfs_n) exrcs_e_rg) = ELetRegion (MkRegion 1) Tree (EVal (VLoc (MkLoc Lf2 ρ0))))
    by reflexivity.
  rewrite <-Hr. apply exrcs_step; [by_decide|].
  split; [by_decide|]. repeat (apply Forall_cons_2; [fresh_ok|]). apply Forall_nil_2.
Qed.

(** ** A selected branch with a nested clause that binds one variable twice *)

Notation zd := (MkVar 951).
Definition exrcs_e_dup : Expr :=
  ELet za (MkLTy Tree (MkLoc La2 ρ0)) (EVal (VVar x2))
    (ECase (VVar za) [PClause Leaf [(zd, MkLTy P (MkLoc La1 ρ1)); (zd, MkLTy P (MkLoc La3 ρ0))] (EVal (VVar zd))]).

(** Every clause's branch is the one above, so whichever clause the tag
    selects, its branch is not clause-distinct. *)
Definition exrcs_r_dup : Expr := ECase (VLoc ls0) [PClause Leaf [] exrcs_e_dup; PClause Node bs_n exrcs_e_dup].

Theorem exrcs_dup_branch Θ S M E Θ' S' M' r' : ¬ BasicStep DD [] Θ S M E exrcs_r_dup Θ' S' M' r'.
Proof.
  intros Hs. apply case_step_guards in Hs as (κ & K & bs & eκ & Hκ & _ & _ & _ & Hc).
  destruct κ as [|[|κ]]; simpl in Hκ.
  - injection Hκ as <- <- <-. apply clnd_spec in Hc. cbv in Hc. discriminate Hc.
  - injection Hκ as <- <- <-. apply clnd_spec in Hc. cbv in Hc. discriminate Hc.
  - by destruct κ.
Qed.
