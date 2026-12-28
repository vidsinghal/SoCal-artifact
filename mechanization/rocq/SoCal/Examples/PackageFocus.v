(** * The focused nodes of a contextual reduct package: examples

    Each example is labelled by what it is checked at:
    - full theorem application: a result of [Results.PackageFocus] or
      [Results.PackageFocusCases] applied at actual valid trees, an actual
      [BasicStep] and, where the result asks it, a fully discharged
      [PresHyps];
    - typing-tree application: a result applied at actual valid trees, with
      the step shown separately;
    - predicate-only: a predicate evaluated on chosen data.

    The state is [Examples.PreservationLV]'s hand-built one: [Θ = {R_b ↦
    Tree, R₂ ↦ P}], one [Leaf] written at the bootstrap location, [tT] is
    [Tree@L_b^{R_b}]. Every step below is a D-Let-Val step of that state,
    lifted by D-Ctx.

    1. [expf_nonempty] (typing-tree application, with the actual D-Ctx
       step): [E₃ = let z : tT = □ in k₃], [r = let x : tT = L_b^{R_b} in w],
       [r'' = w]. [focus_nodes_same] at [exlv_troot3] (typing [E₃[r]]) and
       [expf_troot] (typing [E₃[r'']]) gives both nodes at [[0]]: the
       original's is [exlv_tstep3], the reduct's the T-Var leaf for [w].
    2. [expf_depth2] (typing-tree application, with the actual step): the
       context [E₂ = let z = (let y = □ in w) in k₃] has address [[0; 0]];
       both nodes are found there in the new trees [expf_t2], [expf_t2r].
    3. [expf_nonmaximal] (typing-tree application): at [E₃] the hole holds
       [r], itself a [let]; [max_ctx E₃[r]] has address [[0; 0]] and its
       hole holds the value [L_b^{R_b}]. [focus_nodes] is applied at the
       strictly shorter context [E₃].
    4. [expf_equal_judgments] (typing-tree application, with the actual
       step): at [Γ = {y ↦ tT}], [let y : tT = (let x : tT = L_b^{R_b} in y)
       in y] steps to [let y : tT = y in y]. In the reduct's tree the leaves
       at [[0]] and [[1]] are equal trees (Γ's rebinding of [y] and Σ's
       union with [{L_b^{R_b}}] are no-ops). The focused node is the one at
       the context's address [[0]].
    5. [expf_lv_roots], [expf_ls_roots] (full theorem applications):
       [lv_focus] at [Examples.PreservationLV]'s rooted D-Let-Val instance
       ([exlv_hyps3], [exlv_step3]) and [ls_focus] at
       [Examples.PreservationLS]'s D-LetLoc-Start instance ([exls_hyps],
       [exls_step]): the reduct's typing and the pending update at the roots
       ([D_step] itself).
    6. [expf_vacuous] (full theorem application of [package_vacuous_ctx]
       and [linked_excludes]): the D-Let-Val package at [exlv_tstep3] and
       [E = []] also satisfies the standalone [ReductPackageAt] at a depth-2
       context whose address [[0; 0]] [exlv_tstep3] lacks; no [r] fills that
       context to [exlv_tstep3]'s subject, so it is never linked. This shows
       vacuity of the standalone predicate at unlinked arguments. It is not
       a soundness counterexample. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic ValSubst OpSubst StoreWF Results.StoreWF Package Results.Rooted Results.PreservationLV
  Results.LSBridge Results.PreservationLS Results.Descent Results.PackageFocus Results.PackageFocusCases
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission
  Examples.PreservationLV Examples.PreservationLS.

(** ** 1. A nonempty context, both focused nodes *)

Definition expf_tw : rtree TLabel := leaf RVar (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (EVal (VVar exlv_w)) tT exlv_Ω3).

(** The reduct [E₃[w]]'s tree: [w]'s T-Var leaf, then [exlv_tk] unchanged. *)
Definition expf_troot : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (ELet exlv_z tT (EVal (VVar exlv_w)) exlv_k3) tT exlv_Ωd)))
    [expf_tw; exlv_tk].

Lemma expf_valid_tw : TValid DD [] expf_tw.
Proof. unfold expf_tw, exlv_G3, exlv_Γ3. exlv_var. Qed.

Lemma expf_valid_troot : TValid DD [] expf_troot.
Proof.
  unfold expf_troot, exlv_G3. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact expf_valid_tw|exact exlv_valid_tk|eprem|eprem].
Qed.

Lemma expf_concl_troot :
  tconcl expf_troot = JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (fill exlv_E3 exlv_r3) tT exlv_Ωd).
Proof. reflexivity. Qed.

Lemma expf_concl_troot3 :
  tconcl exlv_troot3 = JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (fill exlv_E3 exlv_e3) tT exlv_Ωd).
Proof. reflexivity. Qed.

Theorem expf_nonempty :
  exlv_E3 ≠ CHole ∧ ctx_addr exlv_E3 = [0] ∧
  Step DD [] (MkCfg exlv_Θ exlv_S exlv_M (fill exlv_E3 exlv_e3)) (MkCfg exlv_Θ exlv_S exlv_M (fill exlv_E3 exlv_r3)) ∧
  Linked (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (fill exlv_E3 exlv_e3) tT exlv_Ωd) (fill exlv_E3 exlv_r3) exlv_E3 exlv_e3 exlv_r3 ∧
  ∃ k k'' Ωk tk Ωk' Ωk2 tk2 Ωk2',
    subtree_at exlv_troot3 (ctx_addr exlv_E3) = Some k ∧ subtree_at expf_troot (ctx_addr exlv_E3) = Some k'' ∧
    k = exlv_tstep3 ∧ k'' = expf_tw ∧
    tconcl k = JExp (MkEJ exlv_Θ exlv_G3 Ωk exlv_e3 tk Ωk') ∧
    tconcl k'' = JExp (MkEJ exlv_Θ exlv_G3 Ωk2 exlv_r3 tk2 Ωk2') ∧
    AlCtxEq Ωk exlv_Ω3 ∧ AlCtxEq Ωk2 exlv_Ω3.
Proof.
  split_and!; [discriminate|reflexivity|apply D_Ctx, exlv_step3|split; reflexivity|].
  destruct (focus_nodes_same (DD := DD) (FD := []) exlv_troot3 expf_troot exlv_Θ exlv_G3 exlv_Ω3 exlv_E3 exlv_e3 tT
    exlv_Ωd exlv_Θ exlv_G3 exlv_Ω3 exlv_r3 tT exlv_Ωd exlv_valid_troot3 expf_concl_troot3 expf_valid_troot
    expf_concl_troot)
    as (k & k'' & Ωk & tk & Ωk' & Ωk2 & tk2 & Ωk2' & H1 & H2 & _ & _ & H5 & H6 & H7 & H8).
  exists k, k'', Ωk, tk, Ωk', Ωk2, tk2, Ωk2'. split_and!; try done.
  - simpl in H1. by injection H1 as <-.
  - simpl in H2. by injection H2 as <-.
Qed.

(** ** 2. A descent of depth two *)

Definition expf_E2 : Ctx := CLet exlv_z tT (CLet exlv_y tT CHole (EVal (VVar exlv_w))) exlv_k3.

Definition expf_r2 : Expr :=
  osub (footprint [] exlv_Θ exlv_S exlv_M expf_E2 exlv_e3) {[exlv_x := VLoc (lr Lb)]} (EVal (VVar exlv_w)).

Lemma expf_r2_eq : expf_r2 = EVal (VVar exlv_w).
Proof. reflexivity. Qed.

Lemma expf_step2 : BasicStep DD [] exlv_Θ exlv_S exlv_M expf_E2 exlv_e3 exlv_Θ exlv_S exlv_M expf_r2.
Proof. apply D_LetVal. by_decide. Qed.

Definition expf_twy : rtree TLabel :=
  leaf RVar (MkEJ exlv_Θ (MkTyCtx (<[exlv_y := tT]> exlv_Γ3) (exlv_Σ ∪ {[lr Lb]}) ∅) exlv_Ω3 (EVal (VVar exlv_w)) tT
    exlv_Ω3).

(** The inner [let y = □ in w] layer, at the original and at the reduct. *)
Definition expf_tin : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (ELet exlv_y tT exlv_e3 (EVal (VVar exlv_w))) tT
    exlv_Ω3))) [exlv_tstep3; expf_twy].
Definition expf_tinr : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3
    (ELet exlv_y tT (EVal (VVar exlv_w)) (EVal (VVar exlv_w))) tT exlv_Ω3))) [expf_tw; expf_twy].

Definition expf_t2 : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3
    (ELet exlv_z tT (ELet exlv_y tT exlv_e3 (EVal (VVar exlv_w))) exlv_k3) tT exlv_Ωd))) [expf_tin; exlv_tk].
Definition expf_t2r : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω3) (JExp (MkEJ exlv_Θ exlv_G3 exlv_Ω3
    (ELet exlv_z tT (ELet exlv_y tT (EVal (VVar exlv_w)) (EVal (VVar exlv_w))) exlv_k3) tT exlv_Ωd))) [expf_tinr; exlv_tk].

Lemma expf_valid_twy : TValid DD [] expf_twy.
Proof. unfold expf_twy, exlv_Γ3. exlv_var. Qed.

Lemma expf_valid_t2 : TValid DD [] expf_t2.
Proof.
  unfold expf_t2, exlv_G3. apply adequacy_Let. eexists _, _. split_and!; [done| |exact exlv_valid_tk|eprem|eprem].
  unfold expf_tin. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exlv_valid_tstep3|exact expf_valid_twy|eprem|eprem].
Qed.

Lemma expf_valid_t2r : TValid DD [] expf_t2r.
Proof.
  unfold expf_t2r, exlv_G3. apply adequacy_Let. eexists _, _. split_and!; [done| |exact exlv_valid_tk|eprem|eprem].
  unfold expf_tinr. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact expf_valid_tw|exact expf_valid_twy|eprem|eprem].
Qed.

Theorem expf_depth2 :
  ctx_addr expf_E2 = [0; 0] ∧
  Step DD [] (MkCfg exlv_Θ exlv_S exlv_M (fill expf_E2 exlv_e3)) (MkCfg exlv_Θ exlv_S exlv_M (fill expf_E2 expf_r2)) ∧
  ∃ k k'' Ωk tk Ωk' Ωk2 tk2 Ωk2',
    subtree_at expf_t2 (ctx_addr expf_E2) = Some k ∧ subtree_at expf_t2r (ctx_addr expf_E2) = Some k'' ∧
    k = exlv_tstep3 ∧ k'' = expf_tw ∧
    tconcl k = JExp (MkEJ exlv_Θ exlv_G3 Ωk exlv_e3 tk Ωk') ∧
    tconcl k'' = JExp (MkEJ exlv_Θ exlv_G3 Ωk2 expf_r2 tk2 Ωk2') ∧
    AlCtxEq Ωk exlv_Ω3 ∧ AlCtxEq Ωk2 exlv_Ω3 ∧ LetPath expf_t2 (ctx_addr expf_E2) ∧ LetPath expf_t2r (ctx_addr expf_E2).
Proof.
  split_and!; [reflexivity|apply D_Ctx, expf_step2|].
  destruct (focus_nodes (DD := DD) (FD := []) expf_t2 expf_t2r exlv_Θ exlv_G3 exlv_Ω3 expf_E2 exlv_e3 tT exlv_Ωd
    exlv_Θ exlv_G3 exlv_Ω3 expf_E2 expf_r2 tT exlv_Ωd expf_valid_t2 eq_refl expf_valid_t2r eq_refl eq_refl)
    as (k & k'' & Ωk & tk & Ωk' & Ωk2 & tk2 & Ωk2' & H1 & H2 & _ & _ & H5 & H6 & H7 & H8 & H9 & H10).
  exists k, k'', Ωk, tk, Ωk', Ωk2, tk2, Ωk2'. split_and!; try done.
  - simpl in H1. by injection H1 as <-.
  - simpl in H2. by injection H2 as <-.
Qed.

(** ** 3. A redex beginning with [let]: a non-maximal context *)

Theorem expf_nonmaximal :
  (∃ x t1 v e2, exlv_e3 = ELet x t1 (EVal v) e2) ∧
  ctx_addr (max_ctx (fill exlv_E3 exlv_e3)) = [0; 0] ∧ focus (fill exlv_E3 exlv_e3) = EVal (VLoc (lr Lb)) ∧
  ctx_addr exlv_E3 ≠ ctx_addr (max_ctx (fill exlv_E3 exlv_e3)) ∧
  ∃ k k'' Ωk tk Ωk' Ωk2 tk2 Ωk2',
    subtree_at exlv_troot3 (ctx_addr exlv_E3) = Some k ∧ subtree_at expf_troot (ctx_addr exlv_E3) = Some k'' ∧
    tconcl k = JExp (MkEJ exlv_Θ exlv_G3 Ωk exlv_e3 tk Ωk') ∧
    tconcl k'' = JExp (MkEJ exlv_Θ exlv_G3 Ωk2 exlv_r3 tk2 Ωk2').
Proof.
  split_and!; [by do 4 eexists|reflexivity|reflexivity|discriminate|].
  destruct (focus_nodes (DD := DD) (FD := []) exlv_troot3 expf_troot exlv_Θ exlv_G3 exlv_Ω3 exlv_E3 exlv_e3 tT exlv_Ωd
    exlv_Θ exlv_G3 exlv_Ω3 exlv_E3 exlv_r3 tT exlv_Ωd exlv_valid_troot3 expf_concl_troot3 expf_valid_troot
    expf_concl_troot eq_refl)
    as (k & k'' & Ωk & tk & Ωk' & Ωk2 & tk2 & Ωk2' & H1 & H2 & _ & _ & H5 & H6 & _).
  by exists k, k'', Ωk, tk, Ωk', Ωk2, tk2, Ωk2'.
Qed.

(** ** 4. Equal judgments at distinct addresses *)

Definition expf_G2y : TyCtx := MkTyCtx (<[exlv_y := tT]> exlv_Γ2) (exlv_Σ ∪ {[lr Lb]}) ∅.
Definition expf_r4 : Expr := ELet exlv_x tT (EVal (VLoc (lr Lb))) (EVal (VVar exlv_y)).
Definition expf_E4 : Ctx := CLet exlv_y tT CHole (EVal (VVar exlv_y)).
Definition expf_r4r : Expr :=
  osub (footprint [] exlv_Θ exlv_S exlv_M expf_E4 expf_r4) {[exlv_x := VLoc (lr Lb)]} (EVal (VVar exlv_y)).

Lemma expf_r4r_eq : expf_r4r = EVal (VVar exlv_y).
Proof. reflexivity. Qed.

Lemma expf_step4 : BasicStep DD [] exlv_Θ exlv_S exlv_M expf_E4 expf_r4 exlv_Θ exlv_S exlv_M expf_r4r.
Proof. apply D_LetVal. by_decide. Qed.

Definition expf_ty0 : rtree TLabel := leaf RVar (MkEJ exlv_Θ exlv_G2 exlv_Ω1 (EVal (VVar exlv_y)) tT exlv_Ω1).
Definition expf_ty1 : rtree TLabel := leaf RVar (MkEJ exlv_Θ expf_G2y exlv_Ω1 (EVal (VVar exlv_y)) tT exlv_Ω1).

Definition expf_t4 : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω1) (JExp (MkEJ exlv_Θ exlv_G2 exlv_Ω1 (ELet exlv_y tT expf_r4 (EVal (VVar exlv_y))) tT
    exlv_Ω1)))
    [RNode (MkTLabel (RLet exlv_Ω1) (JExp (MkEJ exlv_Θ exlv_G2 exlv_Ω1 expf_r4 tT exlv_Ω1)))
       [leaf RConcLoc (MkEJ exlv_Θ exlv_G2 exlv_Ω1 (EVal (VLoc (lr Lb))) tT exlv_Ω1);
        leaf RVar (MkEJ exlv_Θ (MkTyCtx (<[exlv_x := tT]> exlv_Γ2) (exlv_Σ ∪ {[lr Lb]}) ∅) exlv_Ω1
          (EVal (VVar exlv_y)) tT exlv_Ω1)];
     expf_ty1].
Definition expf_t4r : rtree TLabel :=
  RNode (MkTLabel (RLet exlv_Ω1) (JExp (MkEJ exlv_Θ exlv_G2 exlv_Ω1
    (ELet exlv_y tT (EVal (VVar exlv_y)) (EVal (VVar exlv_y))) tT exlv_Ω1))) [expf_ty0; expf_ty1].

Lemma expf_valid_ty0 : TValid DD [] expf_ty0.
Proof. unfold expf_ty0, exlv_G2, exlv_Γ2. exlv_var. Qed.

Lemma expf_valid_ty1 : TValid DD [] expf_ty1.
Proof. unfold expf_ty1, expf_G2y, exlv_Γ2. exlv_var. Qed.

Lemma expf_valid_t4 : TValid DD [] expf_t4.
Proof.
  unfold expf_t4, exlv_G2. apply adequacy_Let. eexists _, _. split_and!; [done| |exact expf_valid_ty1|eprem|eprem].
  unfold expf_r4. apply adequacy_Let. eexists _, _. split_and!; [done|exlv_loc|exlv_var|eprem|eprem].
Qed.

Lemma expf_valid_t4r : TValid DD [] expf_t4r.
Proof.
  unfold expf_t4r, exlv_G2. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact expf_valid_ty0|exact expf_valid_ty1|eprem|eprem].
Qed.

(** The rebinding of [y] and the union with [{L_b^{R_b}}] are no-ops. *)
Lemma expf_G2y_eq : expf_G2y = exlv_G2.
Proof.
  unfold expf_G2y, exlv_G2, exlv_Γ2, exlv_Σ. by rewrite insert_insert, union_idemp_L.
Qed.

Theorem expf_equal_judgments :
  Step DD [] (MkCfg exlv_Θ exlv_S exlv_M (fill expf_E4 expf_r4)) (MkCfg exlv_Θ exlv_S exlv_M (fill expf_E4 expf_r4r)) ∧
  subtree_at expf_t4r [0] = Some expf_ty0 ∧ subtree_at expf_t4r [1] = Some expf_ty1 ∧ expf_ty0 = expf_ty1 ∧
  tconcl expf_ty0 = tconcl expf_ty1 ∧ ([0] : NodeAddr) ≠ [1] ∧ ctx_addr expf_E4 = [0] ∧
  ∃ k k'' Ωk tk Ωk' Ωk2 tk2 Ωk2',
    subtree_at expf_t4 (ctx_addr expf_E4) = Some k ∧ subtree_at expf_t4r (ctx_addr expf_E4) = Some k'' ∧
    k'' = expf_ty0 ∧
    tconcl k = JExp (MkEJ exlv_Θ exlv_G2 Ωk expf_r4 tk Ωk') ∧
    tconcl k'' = JExp (MkEJ exlv_Θ exlv_G2 Ωk2 expf_r4r tk2 Ωk2').
Proof.
  assert (Heq : expf_ty0 = expf_ty1) by (unfold expf_ty1; by rewrite expf_G2y_eq).
  split_and!; [apply D_Ctx, expf_step4|reflexivity|reflexivity|exact Heq|by rewrite Heq|discriminate|reflexivity|].
  destruct (focus_nodes_same (DD := DD) (FD := []) expf_t4 expf_t4r exlv_Θ exlv_G2 exlv_Ω1 expf_E4 expf_r4 tT exlv_Ω1
    exlv_Θ exlv_G2 exlv_Ω1 expf_r4r tT exlv_Ω1 expf_valid_t4 eq_refl expf_valid_t4r eq_refl)
    as (k & k'' & Ωk & tk & Ωk' & Ωk2 & tk2 & Ωk2' & H1 & H2 & _ & _ & H5 & H6 & _).
  exists k, k'', Ωk, tk, Ωk', Ωk2, tk2, Ωk2'. split_and!; try done.
  simpl in H2. by injection H2 as <-.
Qed.

(** ** 5. Empty-context applications at existing full packages *)

(** D-Let-Val, rooted at [Q = {R₉}] under [E_out = let z = □ in …]. *)
Theorem expf_lv_roots :
  ∃ N'' D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = exlv_r3 ∧ ac_N (ej_in jB'') = N'' ∧
    PendUp DD PR_Same exlv_tstep3 N''.
Proof.
  exact (proj2 (lv_focus DD [] bN exlv_Θ exlv_S exlv_M exlv_E3 exlv_tstep3 exlv_Droot3 exlv_D03 exlv_Q [0] exlv_G3 exlv_Ω3
    exlv_x tT (VLoc (lr Lb)) (EVal (VVar exlv_w)) tT exlv_Ω3 ∅ exlv_Utgt exlv_Θ exlv_S exlv_M exlv_r3
    exlv_hyps3 exlv_step3)).
Qed.

(** D-LetLoc-Start, at [Examples.PreservationLS]'s main instance. *)
Theorem expf_ls_roots :
  ∃ Lf, StartStepOf exls_M exls_M' exls_e exls_r (ls_sd LT Lf RT Tree) ∧
    ∃ N'' D'' jB'', TValid DD [] D'' ∧ tconcl D'' = JExp jB'' ∧ ej_e jB'' = exls_r ∧ ac_N (ej_in jB'') = N'' ∧
      PendUp DD (PR_Start Lf RT) exls_tstep N''.
Proof.
  exact (ls_focus DD [] bN exls_Θ exlv_S exls_M exlv_E3 exls_tstep exls_Droot exls_D0 exlv_Q [0] exls_G exls_Ω
    LT RT Tree exls_k tT exls_Ω2 exls_Ntgt exls_Utgt exls_Θ exlv_S exls_M' exls_r exls_hyps exls_step
    exls_tgt_L exls_tgt_Lf).
Qed.

(** ** 6. The standalone predicate at an unlinked context *)

Definition expf_E6 : Ctx := CLet exlv_x tT (CLet exlv_q tT CHole (EVal (VVar exlv_w))) (EVal (VVar exlv_w)).

Theorem expf_vacuous :
  ctx_addr expf_E6 = [0; 0] ∧ subtree_at exlv_tstep3 (ctx_addr expf_E6) = None ∧
  ∃ D'',
    ReductPackageAt DD [] bN exlv_tstep3 (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3) ∅ exlv_Utgt
      exlv_S exlv_M exlv_Θ exlv_S exlv_M exlv_r3 exlv_E3 CHole lv_sd exlv_Σ ∅ exlv_A2 ∅ exlv_U exlv_A2 ∅ D'' ∧
    ReductPackageAt DD [] bN exlv_tstep3 (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3) ∅ exlv_Utgt
      exlv_S exlv_M exlv_Θ exlv_S exlv_M exlv_r3 exlv_E3 expf_E6 lv_sd exlv_Σ ∅ exlv_A2 ∅ exlv_U exlv_A2 ∅ D'' ∧
    (∀ r, exlv_e3 ≠ fill expf_E6 r) ∧
    (∀ r r'', ¬ Linked (MkEJ exlv_Θ exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3) exlv_r3 expf_E6 r r'').
Proof.
  assert (Hnone : subtree_at exlv_tstep3 (ctx_addr expf_E6) = None) by reflexivity.
  assert (Hex : ∀ r, exlv_e3 ≠ fill expf_E6 r)
    by exact (linked_excludes (DD := DD) (FD := []) exlv_tstep3 exlv_Θ exlv_G3 exlv_Ω3 exlv_e3 tT exlv_Ω3 expf_E6
      exlv_valid_tstep3 eq_refl Hnone).
  destruct (lem_preservation_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exlv_hyps3 exlv_step3)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D'' & Hpkg).
  split_and!; [reflexivity|exact Hnone|]. exists D''. split_and!.
  - exact Hpkg.
  - exact (package_vacuous_ctx (DD := DD) (FD := []) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg Hnone).
  - exact Hex.
  - intros r r'' [Hs _]. exact (Hex r Hs).
Qed.
