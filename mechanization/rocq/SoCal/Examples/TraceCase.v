(** * Valid case derivations for traces and their effects

    These are valid typing derivations, at the acyclic declarations of
    [Examples.Foundations], with [f : ∀_{L_f^{R_f}}. → Tree@L_f^{R_f}],
    [f () = Leaf L_f^{R_f}] in scope. The scrutinee is [y : Tree@L_y^R],
    the result [Tree@L^R], at input [A = {R ↦ L_const}],
    [N = {L^R, L^{R.(Node,1)}}].

    - [tasym]: [case y of Leaf → Leaf L^R | Node … → f [L^R] ()]. The
      constructor writes [Desc(R, ε)] with [L], which the input already
      holds there; the call only reads [R.ε]. Both clauses reach the same
      output, and the derivation is clause-complete. Its two traces differ
      at [R.ε], so [W ∋ R.ε] and [W_all ∌ R.ε] ([ex_asym_W]).
    - [tsame]: both clauses build [Leaf L^R]. Its two traces are equal
      as unannotated traces, and their witnesses name different
      occurrences ([ex_same_events]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names Results.Names Traversal Deriv Results.Deriv
  Chains Results.Chains Typing Results.Typing Results.AllocDomain Flow Results.Flow Traces Results.Traces
  Effects Results.Effects Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore.

Definition Gs (Γ : TEnv) (Σ : LocSet) : TyCtx := MkTyCtx Γ Σ C0.
Definition Ωi : AlCtx := MkAlCtx (Ac Lb) N0 ∅.

(** The two bodies, at any [Γ], [Σ]; the constructor also at any input
    family [f] observing [L] at [R.ε] and supported on [paths(Tree)]. *)
Definition bleaf_in (f : Family) (Γ : TEnv) (Σ : LocSet) : rtree TLabel :=
  leaf (RData [] [] []) (MkEJ Θf (Gs Γ Σ) (MkAlCtx {[Rb := Started f]} N0 ∅) (EData Leaf (lr Lb) []) tT Ωm).
Definition bleaf (Γ : TEnv) (Σ : LocSet) : rtree TLabel := bleaf_in (fam_const DD Tree Lb) Γ Σ.
Definition bcall (Γ : TEnv) (Σ : LocSet) : rtree TLabel :=
  leaf (RApp ts_f [] body_f) (MkEJ Θf (Gs Γ Σ) Ωi main_f tT Ωm).

Lemma valid_bleaf_in f Γ Σ :
  f [] = Some Lb → (∀ π L', f π = Some L' → PathOf DD Tree π) → TValid DD FDf (bleaf_in f Γ Σ).
Proof.
  intros Hf0 Hsupp. apply adequacy_Data. split_and!; [|done|intros i v k Hv; done].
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
  - unfold N0. set_solver.
  - eapply notin_fieldlinks_other; [reflexivity|done].
  - intros jj a H1 H2. lia.
  - intros π' Lx Hp Hne Hin. apply paths_Tree in Hp as [->| ->]; [done|]. simpl in Hin.
    unfold N0 in Hin. set_unfold in Hin. destruct Hin as [[=]|[= ->]].
    split; [done|]. by exists Node, 1, [].
  - intros H. lia.
  - intros _. exists Lb. split_and!; [done| |unfold N0; set_solver].
    apply Observe_loc_iff. exists Tree, f, Lb. split_and!; [reflexivity|apply paths_Tree; by left|
      apply lookup_singleton|done|done].
  - intros jj H1 H2. lia.
  - intros tt a Ha. done.
  - apply desc_root_singleton; [reflexivity|done].
  - intros x. unfold N0. split; [set_solver|].
    intros (Hx & Hne & _ & Hn). set_unfold in Hx. destruct Hx as [->| ->]; [done|].
    exfalso. apply Hn. exists Node, 1, []. split_and!; [apply PathOf_Tree_N1|done|done].
  - intros x. split.
    + intros [?%elem_of_empty| ->%elem_of_singleton]%elem_of_union; [done|by right].
    + intros [(Hx & _ & _)| ->]; set_solver.
Qed.

Lemma valid_bleaf Γ Σ : TValid DD FDf (bleaf Γ Σ).
Proof.
  apply valid_bleaf_in; [|apply const_support]. unfold fam_const. rewrite decide_True; [done|].
  apply paths_Tree. by left.
Qed.

Lemma valid_bcall Γ Σ : TValid DD FDf (bcall Γ Σ).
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

(** ** The case *)

Definition Gk : TyCtx := Gs Γc Σc.

Definition cleaf (b : rtree TLabel) (e : Expr) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θf sc Gk Ωi (PClause Leaf [] e) tT Ωm))) [b].
Definition cnode (b : rtree TLabel) (e : Expr) : rtree TLabel :=
  RNode (MkTLabel RPattern (JPat (MkPJ Θf sc Gk Ωi (PClause Node bsN e) tT Ωm))) [b].
Definition tscrf : rtree TLabel := leaf RVar (MkEJ Θf Gk Ωi (EVal (VVar vy)) sc Ωi).

Definition mkcase (e1 e2 : Expr) (b1 b2 : rtree TLabel) : rtree TLabel :=
  RNode (MkTLabel (RCase sc) (JExp (MkEJ Θf Gk Ωi (ECase (VVar vy) [PClause Leaf [] e1; PClause Node bsN e2]) tT Ωm)))
    [tscrf; cleaf b1 e1; cnode b2 e2].

Definition tasym : rtree TLabel :=
  mkcase (EData Leaf (lr Lb) []) main_f (bleaf Γc Σc) (bcall (bind_vars Γc bsN) (bind_locs Σc bsN)).
Definition tsame : rtree TLabel :=
  mkcase (EData Leaf (lr Lb) []) (EData Leaf (lr Lb) []) (bleaf Γc Σc) (bleaf (bind_vars Γc bsN) (bind_locs Σc bsN)).

Ltac fresh_set_k := apply Fresh_locset_iff; intros ?x ?Hx; unfold Γc, Σc, N0 in *; set_unfold in Hx;
  repeat match type of Hx with _ ∨ _ => destruct Hx as [Hx|Hx] end; try contradiction; subst; by_decide.
Ltac fresh_tenv_k := apply Fresh_tenv_iff; intros ?x ?t ?Hx; unfold Γc in *; map_cases Hx; (split; [intros [=]|by_decide]).

Lemma fresh_k a : a = MkAtom 7 ∨ a = MkAtom 8 ∨ a = MkAtom 9 → FreshCtx (NAtom a) Gk Ωi.
Proof.
  intros Ha. unfold FreshCtx, Gk, Gs, Ωi. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
  split_and!; [| | | | |unfold Fresh; by_decide].
  - destruct Ha as [->|[->| ->]]; fresh_tenv_k.
  - destruct Ha as [->|[->| ->]]; fresh_set_k.
  - apply Fresh_cenv_iff. intros x le Hx. unfold C0 in Hx. apply lookup_singleton_Some in Hx as [<- <-].
    destruct Ha as [->|[->| ->]]; split; by_decide.
  - destruct Ha as [->|[->| ->]]; apply AFresh_atom_const; done.
  - destruct Ha as [->|[->| ->]]; fresh_set_k.
Qed.

Lemma valid_case_clauses e1 e2 b1 b2 :
  TValid DD FDf b1 → tconcl b1 = JExp (MkEJ Θf (MkTyCtx (bind_vars Γc []) (bind_locs Σc []) C0) Ωi e1 tT Ωm) →
  TValid DD FDf b2 → tconcl b2 = JExp (MkEJ Θf (MkTyCtx (bind_vars Γc bsN) (bind_locs Σc bsN) C0) Ωi e2 tT Ωm) →
  TValid DD FDf (mkcase e1 e2 b1 b2).
Proof.
  intros Hv1 Hc1 Hv2 Hc2. apply adequacy_Case. split_and!.
  - unfold Rule_Case. simpl. split; [by_decide|]. intros K' τs' H. apply Ctors_Tree in H as [->| ->]; set_solver.
  - done.
  - exists tscrf. split_and!; [done| |eprem]. apply adequacy_Var. split; [|done]. simpl.
    split_and!; [reflexivity|unfold Σc; set_solver|tyat|reflexivity].
  - intros [|[|i]] p k Hp Hk; simpl in *; simplify_eq.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [] Tree) with 0. split_and!.
        -- apply InCtors_Tree_Leaf.
        -- intros i b Hb. done.
        -- constructor.
        -- constructor.
        -- intros i b Hb. done.
        -- intros i b Hb. done.
      * exists b1. split_and!; [done|done|]. rewrite Hc1. simpl. split_and!; done || reflexivity.
    + split; [|eprem]. apply adequacy_Pattern. split.
      * unfold Rule_Pattern. simpl. change (num_factored [P; Tree; Tree] Tree) with 1. split_and!.
        -- apply InCtors_Tree_Node.
        -- intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; apply fresh_k; auto.
        -- by_decide.
        -- by_decide.
        -- intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
        -- intros [|[|[|i]]] b Hb; simpl in Hb; simplify_eq; done.
      * exists b2. split_and!; [done|done|]. rewrite Hc2. simpl. split_and!; done || reflexivity.
Qed.

Lemma valid_tasym : TValid DD FDf tasym.
Proof. apply valid_case_clauses; [apply valid_bleaf|reflexivity|apply valid_bcall|reflexivity]. Qed.

Lemma valid_tsame : TValid DD FDf tsame.
Proof. apply valid_case_clauses; [apply valid_bleaf|reflexivity|apply valid_bleaf|reflexivity]. Qed.

(** ** Traces *)

Lemma tasym_cc : ClauseComplete tasym.
Proof.
  apply ClauseComplete_node. split; [intros n [= <-]; simpl; lia|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]);
    repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

Lemma tsame_cc : ClauseComplete tsame.
Proof.
  apply ClauseComplete_node. split; [intros n [= <-]; simpl; lia|].
  repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|]);
    repeat constructor; apply ClauseComplete_node; (split; [intros n Hn; discriminate|constructor]).
Qed.

(** The constructor's write block, and the call's read. *)
Definition trw : Trace := [BRead pR; BWrite (desc_set DD Θf pR)].
Definition trr : Trace := [BRead pR].

Lemma desc_pR : desc_set DD Θf pR pR = true.
Proof.
  unfold desc_set. apply bool_decide_eq_true. split; [done|]. exists Tree. split; [reflexivity|].
  exists Tree, []. split_and!; [constructor|apply paths_Tree; by left|done].
Qed.

Lemma desc_other_region q : pos_region q ≠ Rb → desc_set DD Θf pR q = false.
Proof. intros H. unfold desc_set. apply bool_decide_eq_false. by intros [? _]. Qed.

Lemma tasym_trace_w : IsTrace DD tasym trw.
Proof.
  eapply (IT_case DD _ _ 1); [done|lia|reflexivity|]. apply IT_pattern; [done|].
  apply (IT_leaf DD (rlabel (bleaf Γc Σc)) []). by right; right; right.
Qed.

Lemma tasym_trace_r : IsTrace DD tasym trr.
Proof.
  eapply (IT_case DD _ _ 2); [done|lia|reflexivity|]. apply IT_pattern; [done|].
  apply (IT_leaf DD (rlabel (bcall _ _)) []). by right; right; left.
Qed.

Lemma writes_trw : writes pR trw.
Proof. unfold trw. rewrite writes_read, writes_write. left. apply desc_pR. Qed.

Lemma not_writes_trr q : ¬ writes q trr.
Proof. unfold trr. rewrite writes_read. apply writes_nil. Qed.

(** [W_all ⊊ W] at a valid, clause-complete derivation: the key [R.ε] is
    written on the constructor clause's trace and not on the call's. *)
Theorem ex_asym_W :
  TValid DD FDf tasym ∧ ClauseComplete tasym ∧
  W DD tasym pR ∧ ¬ W_all DD tasym pR ∧ Asym DD (rkids tasym) pR ∧ MustAgree DD tasym pR ∧
  (∀ q, W_all DD tasym q → W DD tasym q).
Proof.
  assert (HW1 : W DD (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) [])) pR).
  { exists trw. split; [|apply writes_trw]. apply IT_pattern; [done|].
    apply (IT_leaf DD (rlabel (bleaf Γc Σc)) []). by right; right; right. }
  assert (HW2 : ¬ W DD (cnode (bcall (bind_vars Γc bsN) (bind_locs Σc bsN)) main_f) pR).
  { intros (tr & Ht & Hq). inversion Ht as [| | ? k tr' _ Hk| | |]; subst;
      try match goal with H : leaf_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
      try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end;
      try discriminate.
    inversion Hk; subst; try discriminate;
      try match goal with H : prefix_rule _ |- _ => destruct H as [|[|[|]]]; discriminate end.
    by apply (not_writes_trr pR). }
  assert (Ha : Asym DD (rkids tasym) pR).
  { split; [exists 1; eexists; split_and!; [lia|reflexivity|exact HW1]|].
    intros Hall. apply HW2, (Hall 2); [lia|reflexivity]. }
  split_and!.
  - apply valid_tasym.
  - apply tasym_cc.
  - exists trw. split; [apply tasym_trace_w|apply writes_trw].
  - intros Hall. by apply (not_writes_trr pR), Hall, tasym_trace_r.
  - done.
  - simpl. by right.
  - intros q. apply (W_all_sub_W (FD := FDf)); [apply valid_tasym|apply tasym_cc|done].
Qed.

(** The input's observation at [R.ε]. *)
Lemma obs_pR : obs_at DD Θf (Ac Lb) pR = Some (OLoc (lr Lb)).
Proof. apply observe_spec. obs. Qed.

Lemma obs_Rf : obs_at DD Θf (Ac Lb) (MkPos Rf []) = None.
Proof. apply observe_None. intros o. apply Observe_no_entry. by rewrite lookup_singleton_ne. Qed.

(** The last write on the constructor clause's trace fixes the output at
    [R.ε]. On the call's trace [R.ε] is read and not written, and keeps
    its defined observation. [R_f.ε], a position of [Θ] the environment
    does not key, is written on neither trace and stays undefined. Here
    the node's input and output are equal environments, so the two
    preservation conjuncts check that [trace_silent] applies;
    [ex_read_after_last_write] has input and output that differ. *)
Theorem ex_asym_effects :
  (∀ wtr, IsWTrace DD tasym wtr → wforget wtr = trw →
     ∃ p lab o, last_writer pR wtr = Some p ∧ label_at tasym p = Some lab ∧
       installed DD lab pR = Some o ∧ obs_at DD Θf (Ac Lb) pR = Some o) ∧
  (∀ A A', jin (tconcl tasym) = Some A → jout (tconcl tasym) = Some A' →
     obs_at DD Θf A pR = obs_at DD Θf A' pR ∧ obs_at DD Θf A pR = Some (OLoc (lr Lb))) ∧
  (∀ A A', jin (tconcl tasym) = Some A → jout (tconcl tasym) = Some A' →
     obs_at DD Θf A (MkPos Rf []) = None ∧ obs_at DD Θf A' (MkPos Rf []) = None) ∧
  ¬ writes (MkPos Rf []) trw ∧ ¬ writes (MkPos Rf []) trr ∧ ¬ writes pR trr.
Proof.
  assert (HRf : ¬ writes (MkPos Rf []) trw).
  { unfold trw. rewrite writes_read, writes_write, desc_other_region by done. intros [|H]; [done|]. by apply writes_nil in H. }
  split_and!.
  - intros wtr Hw Hf.
    destruct (lem_trace_last_write (FD := FDf) tasym trw pR DD_wf valid_tasym tasym_cc I tasym_trace_w writes_trw)
      as (A' & Ho & _ & H). simpl in Ho. injection Ho as <-. by apply H.
  - intros A A' HA HA'. split.
    + apply (trace_silent (FD := FDf) tasym trr pR valid_tasym tasym_trace_r (not_writes_trr pR) A A' HA HA').
    + simpl in HA. injection HA as <-. apply obs_pR.
  - intros A A' HA HA'.
    pose proof (trace_silent (FD := FDf) tasym trw _ valid_tasym tasym_trace_w HRf A A' HA HA') as Hs.
    simpl in HA, Hs. injection HA as <-. split; [apply obs_Rf|]. rewrite <-Hs. apply obs_Rf.
  - done.
  - apply not_writes_trr.
  - apply not_writes_trr.
Qed.

(** ** Identical events, distinct occurrences *)

Definition wtr1 : WTrace := [WRead pR; WWrite (desc_set DD Θf pR) [1; 0]].
Definition wtr2 : WTrace := [WRead pR; WWrite (desc_set DD Θf pR) [2; 0]].

Theorem ex_same_events :
  TValid DD FDf tsame ∧ ClauseComplete tsame ∧
  IsWTrace DD tsame wtr1 ∧ IsWTrace DD tsame wtr2 ∧ wforget wtr1 = wforget wtr2 ∧ wtr1 ≠ wtr2 ∧
  last_writer pR wtr1 = Some [1; 0] ∧ last_writer pR wtr2 = Some [2; 0] ∧
  label_at tsame [1; 0] ≠ label_at tsame [2; 0] ∧
  ∀ wtr, IsWTrace DD tsame wtr → wforget wtr = trw →
    ∃ p lab o, last_writer pR wtr = Some p ∧ label_at tsame p = Some lab ∧ installed DD lab pR = Some o ∧
      obs_at DD Θf (Ac Lb) pR = Some o.
Proof.
  assert (H1 : IsWTrace DD tsame wtr1).
  { apply (WT_case DD _ _ 1 (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) [])) [WRead pR; WWrite (desc_set DD Θf pR) [0]]);
      [done|lia|reflexivity|].
    apply (WT_pattern DD _ _ [WRead pR; WWrite (desc_set DD Θf pR) []]); [done|].
    apply (WT_leaf DD (rlabel (bleaf Γc Σc)) []). by right; right; right. }
  assert (H2 : IsWTrace DD tsame wtr2).
  { apply (WT_case DD _ _ 2 (cnode (bleaf (bind_vars Γc bsN) (bind_locs Σc bsN)) (EData Leaf (lr Lb) []))
      [WRead pR; WWrite (desc_set DD Θf pR) [0]]); [done|lia|reflexivity|].
    apply (WT_pattern DD _ _ [WRead pR; WWrite (desc_set DD Θf pR) []]); [done|].
    apply (WT_leaf DD (rlabel (bleaf (bind_vars Γc bsN) (bind_locs Σc bsN))) []). by right; right; right. }
  split_and!.
  - apply valid_tsame.
  - apply tsame_cc.
  - done.
  - done.
  - done.
  - intros [=].
  - unfold wtr1. cbn [last_writer]. by rewrite desc_pR.
  - unfold wtr2. cbn [last_writer]. by rewrite desc_pR.
  - intros [=].
  - intros wtr Hw Hf.
    destruct (lem_trace_last_write (FD := FDf) tsame trw pR DD_wf valid_tsame tsame_cc I
      ltac:(rewrite <-Hf; by apply IsWTrace_forget) writes_trw) as (A' & Ho & _ & H).
    simpl in Ho. injection Ho as <-. by apply H.
Qed.

(** ** lem:write-fixed at two instances with different inputs

    The constructor [Leaf L^R] at input [{R ↦ L_const}] and at input
    [{R ↦ L_const[(Node,1) ↦ L1]}]: the two instances share everything
    but the allocation environments, and the inputs disagree at
    [R.(Node,1)]. Both updates install [L^{R.(Node,1)}] there. *)
Definition f1 : Family := fam_point (fam_const DD Tree Lb) [κN1] L1.

Lemma f1_support π L' : f1 π = Some L' → PathOf DD Tree π.
Proof.
  unfold f1, fam_point. destruct (decide (π = [κN1])) as [->|]; [intros _; apply PathOf_Tree_N1|apply const_support].
Qed.

Lemma desc_pRN : desc_set DD Θf pR pRN = true.
Proof.
  unfold desc_set. apply bool_decide_eq_true. split; [done|]. exists Tree. split; [reflexivity|].
  exists Tree, [κN1]. split_and!; [constructor|apply PathOf_Tree_N1|done].
Qed.

Theorem ex_write_fixed :
  TValid DD FDf (bleaf Γc Σc) ∧ TValid DD FDf (bleaf_in f1 Γc Σc) ∧
  SameButA (rlabel (bleaf Γc Σc)) (rlabel (bleaf_in f1 Γc Σc)) ∧
  obs_at DD Θf (Ac Lb) pRN = Some (OLoc (MkLoc Lb pRN)) ∧
  obs_at DD Θf {[Rb := Started f1]} pRN = Some (OLoc (MkLoc L1 pRN)) ∧
  installed DD (rlabel (bleaf Γc Σc)) pRN = Some (OLoc (MkLoc Lb pRN)) ∧
  installed DD (rlabel (bleaf_in f1 Γc Σc)) pRN = Some (OLoc (MkLoc Lb pRN)).
Proof.
  assert (Hv2 : TValid DD FDf (bleaf_in f1 Γc Σc)).
  { apply valid_bleaf_in; [reflexivity|apply f1_support]. }
  assert (Hs : SameButA (rlabel (bleaf Γc Σc)) (rlabel (bleaf_in f1 Γc Σc))).
  { split; [done|]. do 2 eexists. split_and!; reflexivity. }
  assert (Ho : OwnWrite DD (rlabel (bleaf Γc Σc)) pRN).
  { apply (OwnWrite_two_r DD _ pR (desc_set DD Θf pR)); [reflexivity|apply desc_pRN]. }
  pose proof (valid_bleaf Γc Σc) as Hv1. pose proof Hv1 as Hv1'. pose proof Hv2 as Hv2'.
  apply TValid_node in Hv1 as [[Hr1 _] _]. apply TValid_node in Hv2 as [[Hr2 _] _].
  destruct (lem_write_fixed (FD := FDf) _ _ pRN Hs Hr1 Hr2 ltac:(by right) Ho) as (o & Hi1 & Hi2).
  destruct (installed_own (FD := FDf) _ pRN Hr1 ltac:(by right) Ho) as (L & HL & Hi). simpl in HL. injection HL as <-.
  assert (Heq : Some o = Some (OLoc (MkLoc Lb pRN))) by (rewrite <-Hi1; exact Hi). injection Heq as ->.
  split_and!; try done; reflexivity.
Qed.

(** A structural test, not a valid derivation: two clause occurrences
    with equal labels and equal subtrees keep distinct witnesses. *)
Definition tdup : rtree TLabel :=
  RNode (rlabel tsame) [tscrf; cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) []); cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) [])].

Theorem ex_dup_occurrences :
  subtree_at tdup [1] = subtree_at tdup [2] ∧ label_at tdup [1; 0] = label_at tdup [2; 0] ∧
  IsWTrace DD tdup wtr1 ∧ IsWTrace DD tdup wtr2 ∧ wforget wtr1 = wforget wtr2 ∧
  last_writer pR wtr1 = Some [1; 0] ∧ last_writer pR wtr2 = Some [2; 0].
Proof.
  split_and!; try reflexivity.
  - apply (WT_case DD _ _ 1 (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) [])) [WRead pR; WWrite (desc_set DD Θf pR) [0]]);
      [done|lia|reflexivity|].
    apply (WT_pattern DD _ _ [WRead pR; WWrite (desc_set DD Θf pR) []]); [done|].
    apply (WT_leaf DD (rlabel (bleaf Γc Σc)) []). by right; right; right.
  - apply (WT_case DD _ _ 2 (cleaf (bleaf Γc Σc) (EData Leaf (lr Lb) [])) [WRead pR; WWrite (desc_set DD Θf pR) [0]]);
      [done|lia|reflexivity|].
    apply (WT_pattern DD _ _ [WRead pR; WWrite (desc_set DD Θf pR) []]); [done|].
    apply (WT_leaf DD (rlabel (bleaf Γc Σc)) []). by right; right; right.
  all: first [unfold wtr1; cbn [last_writer]; by rewrite desc_pR | unfold wtr2; cbn [last_writer]; by rewrite desc_pR].
Qed.
