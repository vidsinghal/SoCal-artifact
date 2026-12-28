(** * More typing examples

    Function and program typing (T-FunctionDef, T-App, T-Program), a call
    with two equal argument children, T-Case with two clauses (T-Pattern)
    and with none, T-Concrete-Loc, a local region (T-LetRegion,
    T-LetLoc-Start) whose body is read at the extended [Θ], replacement of
    family representatives by pointwise-equal ones, occurrence roles, and
    clause-completeness. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Examples.Foundations Examples.TypingLib Examples.Typing.

(** ** A function and a program calling it

    [f : ∀_{L_f^{R_f}}. → Tree@L_f^{R_f}; f () = Leaf L_f^{R_f}], and the
    program [f [L^R] ()] at bootstrap [R], [L]. *)

Notation Rf := (MkRegion 1).
Notation Lf := (MkAtom 10).
Notation vf := (MkVar 10).
Notation lfr := (MkLoc Lf (MkPos Rf [])).
Notation lfrN := (MkLoc Lf (MkPos Rf [MkKey Node 1])).
Notation Af := ({[Rf := Started (fam_const DD Tree Lf)]} : AEnv).

Definition ts_f : Scheme := MkScheme [(Lf, Rf)] [] (MkLTy Tree lfr).
Definition body_f : Expr := EData Leaf lfr [].
Definition fd_f : FunDecl := MkFunDecl vf ts_f [] body_f.
Definition FDf : list FunDecl := [fd_f].

Definition Θf : Theta := {[Rb := Tree; Rf := Tree]}.
Definition Nf : LocSet := {[lfr; lfrN]}.

Definition tbody : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θf (MkTyCtx ∅ ∅ ∅) (MkAlCtx Af Nf ∅) body_f (MkLTy Tree lfr) (MkAlCtx Af ∅ {[lfr]})).
Definition tfun : rtree TLabel := RNode (MkTLabel (RFunDef ∅) (JFun (MkFJ Θf fd_f))) [tbody].

Definition main_f : Expr := EApp vf [lr Lb] [].
Definition Ωm : AlCtx := MkAlCtx (Ac Lb) ∅ (∅ ∪ {[lr Lb]}).
Definition tmain : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ Θf (MkTyCtx ∅ ∅ C0) (MkAlCtx (Ac Lb) N0 ∅) main_f tT Ωm).
Definition prog_f : Top := MkTop DD FDf main_f.
Definition tprog_f : rtree TLabel := RNode (MkTLabel (RProgram Rb Lb) (JProg (MkPrJ Θf prog_f tT Ωm))) [tfun; tmain].

Lemma Θf_Rf : Θf !! Rf = Some Tree.
Proof. reflexivity. Qed.

Lemma Nf_iff x : x ∈ Nf ↔ ∃ π, PathsReg DD Θf Rf π ∧ x = MkLoc Lf (MkPos Rf π).
Proof.
  unfold Nf, PathsReg. rewrite Θf_Rf. split.
  - intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [MkKey Node 1]];
      (split; [|done]); exists Tree; (split; [done|]); apply paths_Tree; by (left + right).
  - intros (π & (τR & [= <-] & Hp%paths_Tree) & ->). destruct Hp as [->| ->]; set_solver.
Qed.

Lemma valid_tbody : TValid DD FDf tbody.
Proof.
  apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_Data. simpl. change (num_factored [] Tree) with 0. simpl. split_and!.
  - done.
  - apply InCtors_Tree_Leaf.
  - tyat.
  - done.
  - done.
  - done.
  - intros jj H1 H2. lia.
  - intros H. lia.
  - intros k H1 H2. lia.
  - unfold Nf. set_solver.
  - by apply notin_fieldlinks_none.
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold Nf in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lf. split_and!; [done|obs|unfold Nf; set_solver].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|apply const_support].
  - intros x. unfold Nf. split; [set_solver|].
    intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
    exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. split.
    + intros ->%elem_of_singleton. by right.
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_tfun : TValid DD FDf tfun.
Proof.
  apply adequacy_FunDef. split.
  - unfold Rule_FunDef. simpl. split_and!.
    + split_and!; [done| |].
      * intros i a Ha. done.
      * exists (Lf, Rf). split; done.
    + done.
    + apply NoDup_singleton.
    + constructor.
    + by exists Tree.
    + set_solver.
  - exists tbody. split_and!; [done|apply valid_tbody|]. simpl. split_and!; try done.
    + exists Tree. split; done.
    + intros x. apply Nf_iff.
    + exists Tree. split; done.
Qed.

Lemma FunctionLookup_f : FunctionLookup FDf vf ts_f [] body_f.
Proof.
  exists fd_f. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
Qed.

Lemma valid_tmain : TValid DD FDf tmain.
Proof.
  apply adequacy_App. split_and!; [|done|intros i v k Hv; done].
  unfold Rule_App. simpl. split_and!.
  - apply FunctionLookup_f.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - done.
  - done.
  - tyat.
  - unfold N0. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - obs.
  - intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
    + apply notin_fieldlinks_none. reflexivity.
    + intros (l1 & le & Hl1 & Hs). unfold C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
    + intros Lx Hin. unfold N0 in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
  - reflexivity.
  - intros x. unfold N0. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
    set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
  - done.
Qed.

Lemma valid_tprog_f : TValid DD FDf tprog_f.
Proof.
  apply adequacy_Program. split_and!.
  - unfold Rule_Program. simpl. split_and!.
    + done.
    + done.
    + apply DD_wf.
    + apply NoDup_singleton.
    + repeat constructor.
    + reflexivity.
    + by exists Tree.
    + set_solver.
    + intros x Hx. set_unfold in Hx. destruct Hx as [[]| ->]. done.
  - done.
  - intros [|i] fd k Hfd Hk; simpl in *; simplify_eq; try done. split; [apply valid_tfun|done].
  - exists tmain. split_and!; [done|apply valid_tmain|]. simpl. split_and!; try done.
    + exists Tree. split; [done|reflexivity].
    + exists Tree. split; [done|reflexivity].
    + intros x. unfold N0. split.
      * intros Hx. set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]];
          (split; [|done]); exists Tree; (split; [done|]); apply paths_Tree; by (left + right).
      * intros (π & (τR & [= <-] & Hp%paths_Tree) & ->). destruct Hp as [->| ->]; set_solver.
Qed.

(** The function, with its own root and one ordered premise, and the
    program, whose first child is the function judgment and whose second is
    the main expression. *)
Theorem ex_function_program :
  Derives DD FDf tprog_f (JProg (MkPrJ Θf prog_f tT Ωm)) ∧
  label_at tprog_f [0] = Some (MkTLabel (RFunDef ∅) (JFun (MkFJ Θf fd_f))) ∧
  role_at tprog_f [0] = Some RoleFunPrem ∧ role_at tprog_f [1] = Some RoleExprPrem ∧
  role_at tprog_f [0; 0] = Some RoleExprPrem ∧ role_at tprog_f [] = Some RoleRoot.
Proof. split_and!; try reflexivity. split; [apply valid_tprog_f|done]. Qed.

(** ** A call with two equal argument children *)

Notation R2 := (MkRegion 2).
Notation Lw := (MkAtom 6).
Notation vw := (MkVar 6).
Notation lw := (MkLoc Lw (MkPos R2 [])).
Notation tw := (MkLTy P lw).
Notation vg := (MkVar 11).

Definition ts_g : Scheme :=
  MkScheme [(MkAtom 11, MkRegion 6); (MkAtom 12, MkRegion 7); (MkAtom 13, MkRegion 8)]
    [MkLTy P (loc_root (MkAtom 11) (MkRegion 6)); MkLTy P (loc_root (MkAtom 12) (MkRegion 7))]
    (MkLTy Tree (loc_root (MkAtom 13) (MkRegion 8))).
Definition body_g : Expr := EVal (VVar (MkVar 12)).
Definition fd_g : FunDecl := MkFunDecl vg ts_g [MkVar 12; MkVar 13] body_g.
Definition FDg : list FunDecl := [fd_g].

Definition Θg : Theta := {[Rb := Tree; R2 := P]}.
Definition Γg : TEnv := {[vw := tw]}.
Definition Σg : LocSet := {[lw]}.
Definition Ωg : AlCtx := MkAlCtx (Ac Lb) N0 ∅.

Definition jw : EJ := MkEJ Θg (MkTyCtx Γg Σg C0) Ωg (EVal (VVar vw)) tw Ωg.
Definition tapp2 : rtree TLabel :=
  RNode (MkTLabel (RApp ts_g [MkVar 12; MkVar 13] body_g)
    (JExp (MkEJ Θg (MkTyCtx Γg Σg C0) Ωg (EApp vg [lw; lw; lr Lb] [VVar vw; VVar vw]) tT
       (MkAlCtx (Ac Lb) ∅ (∅ ∪ {[lr Lb]})))))
    [leaf RVar jw; leaf RVar jw].

Lemma valid_jw : TValid DD FDg (leaf RVar jw).
Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σg; set_solver|tyat|reflexivity]. Qed.

Lemma valid_tapp2 : TValid DD FDg tapp2.
Proof.
  apply adequacy_App. split_and!.
  - unfold Rule_App. simpl. split_and!.
    + exists fd_g. split_and!; [left|done|done|done|done|]. intros fd' Hfd' _. by apply elem_of_list_singleton in Hfd'.
    + split_and!; [done| |].
      * intros [|[|i]] a Ha; simpl in Ha; simplify_eq; by eexists.
      * by eexists.
    + done.
    + done.
    + intros i k qi qk li lk Hi Hk Hli Hlk Hr.
      destruct i as [|[|[|i]]], k as [|[|[|k]]]; simpl in *; simplify_eq; done.
    + done.
    + done.
    + tyat.
    + unfold N0. set_solver.
    + eapply notin_fieldlinks_other; [reflexivity|done].
    + obs.
    + intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|]. split_and!.
      * apply notin_fieldlinks_none. reflexivity.
      * intros (l1 & le & Hl1 & Hs). unfold C0 in Hl1. apply lookup_singleton_Some in Hl1 as [_ <-]. done.
      * intros Lx Hin. unfold N0 in Hin. set_unfold in Hin. simpl in Hin. destruct Hin as [[=]|[= ->]]. done.
    + reflexivity.
    + intros x. unfold N0. split; [set_solver|]. intros (Hx & Hn). exfalso. apply Hn.
      set_unfold in Hx. destruct Hx as [->| ->]; [exists []|exists [κN1]]; split; [constructor|done|apply PathOf_Tree_N1|done].
    + done.
  - done.
  - intros [|[|i]] v k Hv Hk; simpl in *; simplify_eq; split; try apply valid_jw.
    + exists (MkLTy P (loc_root (MkAtom 11) (MkRegion 6))), lw. split_and!; [done|done|]. eprem.
    + exists (MkLTy P (loc_root (MkAtom 12) (MkRegion 7))), lw. split_and!; [done|done|]. eprem.
Qed.

(** Two equal subderivations at addresses [[0]] and [[1]]: two nodes, both
    value premises. *)
Theorem ex_equal_children :
  TValid DD FDg tapp2 ∧
  subtree_at tapp2 [0] = subtree_at tapp2 [1] ∧ IsNode tapp2 [0] ∧ IsNode tapp2 [1] ∧ ([0] : NodeAddr) ≠ [1] ∧
  role_at tapp2 [0] = Some RoleValuePrem ∧ role_at tapp2 [1] = Some RoleValuePrem.
Proof. split_and!; try reflexivity; try (by eexists); [apply valid_tapp2|discriminate]. Qed.

(** ** A case with two clauses, and a case with none *)

Notation Ly := (MkAtom 5).
Notation ly := (MkLoc Ly pR).

Definition Γc : TEnv := {[vy := MkLTy Tree ly; vw := tw]}.
Definition Σc : LocSet := {[ly; lw]}.
Definition Gc : TyCtx := MkTyCtx Γc Σc ∅.
Definition Ωc : AlCtx := MkAlCtx ∅ ∅ ∅.
Definition sc : LTy := MkLTy Tree ly.

Definition bsN : list (Var * LTy) :=
  [(MkVar 7, MkLTy P (MkLoc (MkAtom 7) pRN)); (MkVar 8, MkLTy Tree (MkLoc (MkAtom 8) pR));
   (MkVar 9, MkLTy Tree (MkLoc (MkAtom 9) pR))].
Definition pLeaf : Pat := PClause Leaf [] (EVal (VVar vw)).
Definition pNode : Pat := PClause Node bsN (EVal (VVar vw)).
Definition ecase : Expr := ECase (VVar vy) [pLeaf; pNode].

Definition tscr : rtree TLabel := leaf RVar (MkEJ Θg Gc Ωc (EVal (VVar vy)) sc Ωc).
Definition tcl (p : Pat) (bs : list (Var * LTy)) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θg sc Gc Ωc p tw Ωc)))
    [leaf RVar (MkEJ Θg (MkTyCtx (bind_vars Γc bs) (bind_locs Σc bs) ∅) Ωc (EVal (VVar vw)) tw Ωc)].
Definition tcase : rtree TLabel :=
  RNode (MkTLabel (RCase sc) (JExp (MkEJ Θg Gc Ωc ecase tw Ωc))) [tscr; tcl pLeaf []; tcl pNode bsN].

Ltac unfold_c := unfold Γc, Σc, Γg, Σg in *.
Ltac fresh_set_c := apply Fresh_locset_iff; intros ?x ?Hx; unfold_c; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_c := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold_c; map_cases Hx; (split; [intros [=]|by_decide]).

Lemma fresh_c a : a = MkAtom 7 ∨ a = MkAtom 8 ∨ a = MkAtom 9 → FreshCtx (NAtom a) Gc Ωc.
Proof.
  intros Ha. unfold FreshCtx, Gc, Ωc. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [| |unfold Fresh; by_decide|apply AFresh_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
  - destruct Ha as [->|[->| ->]]; fresh_tenv_c.
  - destruct Ha as [->|[->| ->]]; fresh_set_c.
Qed.

Lemma valid_case_var Γ Σ x t : Γ !! x = Some t → lty_loc t ∈ Σ → TyAt DD Θg (loc_pos (lty_loc t)) (lty_ty t) →
  TValid DD [] (leaf RVar (MkEJ Θg (MkTyCtx Γ Σ ∅) Ωc (EVal (VVar x)) t Ωc)).
Proof. intros. apply adequacy_Var. split; [|done]. simpl. split_and!; try done; reflexivity. Qed.

Lemma valid_tcl1 : TValid DD [] (tcl pLeaf []).
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!.
    + apply InCtors_Tree_Leaf.
    + intros i b Hb. done.
    + constructor.
    + constructor.
    + intros i b Hb. done.
    + intros i b Hb. done.
  - eexists. split_and!; [done|apply valid_case_var; [reflexivity|unfold bind_locs, Σc; set_solver|tyat]|eprem].
Qed.

Lemma valid_tcl2 : TValid DD [] (tcl pNode bsN).
Proof.
  apply adequacy_Pattern. split.
  - unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
    + apply InCtors_Tree_Node.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; apply fresh_c; auto.
    + by_decide.
    + by_decide.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
    + intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
  - eexists. split_and!; [done|apply valid_case_var; [reflexivity|unfold bind_locs, Σc; set_solver|tyat]|eprem].
Qed.

Lemma valid_tcase : TValid DD [] tcase.
Proof.
  apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - exists tscr. split_and!; [done|apply valid_case_var; [reflexivity|unfold Σc; set_solver|tyat]|eprem].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [apply valid_tcl1|eprem].
    + split; [apply valid_tcl2|eprem].
Qed.

(** The scrutinee is child 0, a value premise; the clauses are children 1
    and 2, in order. The derivation is clause-complete. *)
Theorem ex_case_two :
  TValid DD [] tcase ∧ role_at tcase [0] = Some RoleValuePrem ∧
  role_at tcase [1] = Some RoleClausePrem ∧ role_at tcase [2] = Some RoleClausePrem ∧
  label_at tcase [1] = Some (MkTLabel RPattern (JPat (MkPJ Θg sc Gc Ωc pLeaf tw Ωc))) ∧
  ClauseComplete tcase.
Proof.
  split_and!; try reflexivity; [apply valid_tcase|].
  apply ClauseComplete_node. split; [intros n [= <-]; lia|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]);
    repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

(** A case with no clause, at a scrutinee type with no constructor (here an
    undeclared one): permitted, at any output, and not clause-complete. *)
Notation T7 := (MkTy 7).
Notation R3 := (MkRegion 3).
Notation vu := (MkVar 20).
Notation lu := (MkLoc (MkAtom 20) (MkPos R3 [])).

Definition Θz : Theta := {[R3 := T7]}.
Definition Gz : TyCtx := MkTyCtx {[vu := MkLTy T7 lu]} {[lu]} ∅.
Definition Ωany : AlCtx := MkAlCtx ∅ {[lw]} ∅.
Definition tzero : rtree TLabel :=
  RNode (MkTLabel (RCase (MkLTy T7 lu)) (JExp (MkEJ Θz Gz Ωc (ECase (VVar vu) []) tw Ωany)))
    [leaf RVar (MkEJ Θz Gz Ωc (EVal (VVar vu)) (MkLTy T7 lu) Ωc)].

Theorem ex_case_zero : TValid DD [] tzero ∧ ¬ ClauseComplete tzero.
Proof.
  split.
  - apply adequacy_Case. split_and!.
    + unfold Rule_Case. simpl. split; [constructor|]. intros K' τs' H. exfalso. ctors_inv H.
    + done.
    + eexists. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
      split_and!; [reflexivity|set_solver| |reflexivity]. exists T7. split; [reflexivity|constructor].
    + intros i p k Hp. done.
  - intros Hc. specialize (Hc [] _ 0 eq_refl eq_refl). lia.
Qed.

(** ** A runtime location value *)

Theorem ex_concrete_loc : TValid DD [] (leaf RConcLoc (MkEJ Θg Gc Ωc (EVal (VLoc lw)) tw Ωc)).
Proof. apply adequacy_ConcLoc. split; [|done]. simpl. split_and!; [done|unfold Σc; set_solver|tyat|reflexivity]. Qed.

(** ** A local region: the body is read at the extended [Θ]

    [letregion R5 : P in letloc L5^{R5} = start R5 : P in
     let q : P@L5^{R5} = MkP L5^{R5} in w]. *)

Notation R5 := (MkRegion 5).
Notation L5 := (MkAtom 15).
Notation vq := (MkVar 15).
Notation l5 := (MkLoc L5 (MkPos R5 [])).

Definition Θd' : Theta := <[R5 := P]> Θg.
Definition Γd : TEnv := {[vw := tw]}.
Definition Σd : LocSet := {[lw]}.
Definition C5 : CEnv := <[l5 := LStart R5 P]> ∅.
Definition U5 : LocSet := {[l5]}.

Section region.
  (** The family representative at [R5] is a parameter: any family
      pointwise equal to the constant one. *)
  Context (F5 : Family).
  Notation A5 := ({[R5 := Started F5]} : AEnv).

  Definition elet : Expr := ELet vq (MkLTy P l5) (EData MkP l5 []) (EVal (VVar vw)).
  Definition estart : Expr := ELetLoc l5 (LStart R5 P) elet.
  Definition elr : Expr := ELetRegion R5 P estart.

  Definition tw2 : rtree TLabel :=
    leaf RVar (MkEJ Θd' (MkTyCtx (<[vq := MkLTy P l5]> Γd) (Σd ∪ {[l5]}) C5) (MkAlCtx A5 ∅ U5) (EVal (VVar vw)) tw
      (MkAlCtx A5 ∅ U5)).
  Definition tmkp : rtree TLabel :=
    leaf (RData [] [] []) (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx A5 {[l5]} ∅) (EData MkP l5 []) (MkLTy P l5)
      (MkAlCtx A5 ∅ U5)).
  Definition tlet5 : rtree TLabel :=
    RNode (MkTLabel (RLet (MkAlCtx A5 ∅ U5)) (JExp (MkEJ Θd' (MkTyCtx Γd Σd C5) (MkAlCtx A5 {[l5]} ∅) elet tw
      (MkAlCtx A5 ∅ U5)))) [tmkp; tw2].
  Definition tst : rtree TLabel :=
    RNode (MkTLabel RStart (JExp (MkEJ Θd' (MkTyCtx Γd Σd ∅) (MkAlCtx {[R5 := Unstarted]} ∅ ∅) estart tw
      (MkAlCtx A5 ∅ U5)))) [tlet5].
  Definition tlr : rtree TLabel :=
    RNode (MkTLabel (RLetRegion A5 U5) (JExp (MkEJ Θg (MkTyCtx Γd Σd ∅) Ωc elr tw Ωc))) [tst].

  Lemma A5_eq (HF5 : FamEq F5 (fam_const DD P L5)) : AEnvEq A5 {[R5 := Started (fam_const DD P L5)]}.
  Proof.
    intros R. destruct (decide (R = R5)) as [->|]; [rewrite !lookup_singleton; exact HF5|by rewrite !lookup_singleton_ne].
  Qed.

  Lemma Θd'_R5 : Θd' !! R5 = Some P.
  Proof. reflexivity. Qed.

  Lemma valid_tmkp (HF5 : FamEq F5 (fam_const DD P L5)) : TValid DD [] tmkp.
  Proof.
    apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
    unfold Rule_Data. simpl. change (num_factored [] P) with 0. simpl. split_and!.
    - done.
    - apply InCtors_P_MkP.
    - tyat.
    - done.
    - done.
    - done.
    - intros jj H1 H2. lia.
    - intros H. lia.
    - intros k H1 H2. lia.
    - set_solver.
    - eapply notin_fieldlinks_other; [reflexivity|done].
    - intros jj a H1 H2. lia.
    - intros π' Lx Hp Hne. apply paths_P in Hp. done.
    - intros H. lia.
    - intros _. exists L5. split_and!; [done| |set_solver].
      unfold ObsAt. rewrite (A5_eq HF5). apply observe_spec. reflexivity.
    - intros jj H1 H2. lia.
    - intros tt a Ha. done.
    - rewrite (A5_eq HF5). etrans; [apply desc_const_singleton; [reflexivity|constructor]|]. by rewrite <-(A5_eq HF5).
    - intros x. split; [set_solver|]. intros (Hx & Hne & _). set_solver.
    - intros x. unfold U5. split; [intros ->%elem_of_singleton; by right|intros [(Hx & _ & _)| ->]; set_solver].
  Qed.

  Lemma valid_tw2 : TValid DD [] tw2.
  Proof. apply adequacy_Var. split; [|done]. simpl. split_and!; [reflexivity|unfold Σd; set_solver|tyat|reflexivity]. Qed.

  Lemma valid_tlet5 (HF5 : FamEq F5 (fam_const DD P L5)) : TValid DD [] tlet5.
  Proof. apply adequacy_Let. exists tmkp, tw2. split_and!; [done|apply (valid_tmkp HF5)|apply valid_tw2|eprem|eprem]. Qed.

  Lemma valid_tst (HF5 : FamEq F5 (fam_const DD P L5)) : TValid DD [] tst.
  Proof.
    apply adequacy_Start. split.
    - unfold Rule_Start. simpl. split_and!.
      + done.
      + obs.
      + reflexivity.
      + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
        split_and!; [| |unfold Fresh; by_decide| |unfold Fresh; by_decide|unfold Fresh; by_decide].
        * apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|by_decide].
        * apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->. by_decide.
        * apply AFresh_atom. intros R f π L' HA. apply lookup_singleton_Some in HA as [_ [=]].
      + set_solver.
      + done.
    - exists tlet5. split_and!; [done|apply (valid_tlet5 HF5)|]. simpl. split_and!; try done.
      + etrans; [apply start_unstarted, Θd'_R5|]. symmetry. apply (A5_eq HF5).
      + intros x. split.
        * intros ->%elem_of_singleton. right. exists []. split; [|done]. exists P. split; [done|constructor].
        * intros [Hx|(π & (τR & [= <-] & Hp%paths_P) & ->)]; [set_solver|subst; set_solver].
  Qed.

  Lemma valid_tlr (HF5 : FamEq F5 (fam_const DD P L5)) : TValid DD [] tlr.
  Proof.
    apply adequacy_LetRegion. split.
    - unfold Rule_LetRegion. simpl. split_and!.
      + reflexivity.
      + unfold FreshCtx. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
        split_and!; [| |unfold Fresh; by_decide|apply AFresh_region_empty|unfold Fresh; by_decide|unfold Fresh; by_decide].
        * apply Fresh_tenv_iff. intros x t Hx. unfold Γd in Hx. map_cases Hx. split; [intros [=]|by_decide].
        * apply Fresh_locset_iff. intros x Hx. unfold Σd in Hx. apply elem_of_singleton in Hx as ->. by_decide.
      + done.
      + set_solver.
      + intros x Hx _. unfold U5 in Hx. by apply elem_of_singleton in Hx as ->.
      + unfold a_remove. by rewrite delete_singleton.
      + unfold U5. apply set_eq. intros x. rewrite elem_of_filter. set_solver.
    - exists tst. split_and!; [done|apply (valid_tst HF5)|]. simpl. split_and!; try done.
  Qed.

  (** The local region's body is read at [Θ[R5 ↦ P]]; the [letregion] node
      itself at [Θ], which has no entry at [R5]. *)
  Theorem ex_local_region (HF5 : FamEq F5 (fam_const DD P L5)) :
    TValid DD [] tlr ∧ judg_theta (tconcl tlr) = Θg ∧ Θg !! R5 = None ∧
    judg_theta (tconcl tst) = <[R5 := P]> Θg ∧ label_at tlr [0] = Some (rlabel tst).
  Proof. split_and!; try reflexivity. by apply valid_tlr. Qed.
End region.

(** The constant family itself, and the override a descendant update
    computes literally, are two representatives; both derivations are
    valid, and the two trees are equivalent. *)
Definition F5c : Family := fam_const DD P L5.
Definition F5d : Family := fam_desc DD P [] L5 (fam_const DD P L5).

Lemma F5d_eq : FamEq F5d (fam_const DD P L5).
Proof.
  intros π. unfold F5d, fam_desc, fam_const.
  destruct (decide (Desc DD P [] π)) as [Hd|Hd]; [by rewrite decide_True by (by apply Desc_root)|].
  by rewrite decide_False by (by rewrite <-Desc_root).
Qed.

Theorem ex_representatives :
  TValid DD [] (tlr F5c) ∧ TValid DD [] (tlr F5d) ∧ rtree_rel LabelEq (tlr F5c) (tlr F5d).
Proof.
  split_and!; [apply valid_tlr; done|apply valid_tlr, F5d_eq|].
  assert (HA : AEnvEq {[R5 := Started F5c]} {[R5 := Started F5d]}).
  { intros R. destruct (decide (R = R5)) as [->|]; [rewrite !lookup_singleton; simpl; symmetry; apply F5d_eq|].
    by rewrite !lookup_singleton_ne. }
  assert (HΩ : AlCtxEq (MkAlCtx {[R5 := Started F5c]} ∅ U5) (MkAlCtx {[R5 := Started F5d]} ∅ U5)) by (by rewrite HA).
  assert (HΩ' : AlCtxEq (MkAlCtx {[R5 := Started F5c]} {[l5]} ∅) (MkAlCtx {[R5 := Started F5d]} {[l5]} ∅)) by (by rewrite HA).
  apply rtree_rel_node. split; [split; [split; [done|done]|split_and!; done || reflexivity]|].
  constructor; [|constructor].
  apply rtree_rel_node. split; [split; [done|split_and!; done || reflexivity]|].
  constructor; [|constructor].
  apply rtree_rel_node. split; [split; [done|split_and!; done || reflexivity]|].
  constructor; [|constructor; [|constructor]].
  - apply rtree_rel_node. split; [split; [done|split_and!; done || reflexivity]|constructor].
  - apply rtree_rel_node. split; [split; [done|split_and!; done || reflexivity]|constructor].
Qed.

(** ** A value judgment in an expression-premise position keeps that role

    [let q : P@L_w^{R2} = w in w]: T-Let's first premise concludes a value
    judgment, and is an expression premise, not a value premise. *)
Definition tletv : rtree TLabel :=
  RNode (MkTLabel (RLet Ωc) (JExp (MkEJ Θg (MkTyCtx Γd Σd ∅) Ωc (ELet vq tw (EVal (VVar vw)) (EVal (VVar vw))) tw Ωc)))
    [leaf RVar (MkEJ Θg (MkTyCtx Γd Σd ∅) Ωc (EVal (VVar vw)) tw Ωc);
     leaf RVar (MkEJ Θg (MkTyCtx (<[vq := tw]> Γd) (Σd ∪ {[lw]}) ∅) Ωc (EVal (VVar vw)) tw Ωc)].

Theorem ex_value_expr_premise :
  TValid DD [] tletv ∧ role_at tletv [0] = Some RoleExprPrem ∧
  (∃ j, label_at tletv [0] = Some (MkTLabel RVar (JExp j)) ∧ ∃ v, ej_e j = EVal v).
Proof.
  split_and!; [|reflexivity|eexists; split; [reflexivity|by eexists]].
  apply adequacy_Let. eexists _, _. split_and!; [done| | |eprem|eprem].
  - apply valid_case_var; [reflexivity|unfold Σd; set_solver|tyat].
  - apply valid_case_var; [reflexivity|unfold Σd; set_solver|tyat].
Qed.
