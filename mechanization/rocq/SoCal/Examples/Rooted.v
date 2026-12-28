(** * Inert restriction, restoration and rootedness: examples

    Each example is labelled by what it is checked at:
    - full derivation: an actual valid derivation (every node checked by
      [TValid]), and where stated a configuration witness;
    - store-level: an actual [StoreWF] witness read off a configuration
      witness, no derivation-level claim beyond it;
    - predicate-only: a predicate evaluated on chosen data, no derivation.

    1. [exr_restriction] (full derivation): [D₀ = tn1], the body premise
       of [Examples.Coherent]'s outer T-LetRegion [letregion R6 : P in
       letregion R7 : P in w] ([tn0]). Its input allocation environment is
       [{R6 ↦ φ}], and its subject [letregion R7 : P in w] does not mention
       [R6]. With [Q = {R6}] and [M = {L_w^{R2} ↦ ⟨0⟩}],
       [InertRestriction DD [] Q M (rs_tree Q tn1) tn1] holds.
       [exr_restriction_nodes]: at the root the T-LetRegion rule datum
       [A''] loses [R6] (the rule name is unchanged); at the non-root node
       [[0]] (the T-Var leaf, input [{R6 ↦ φ, R7 ↦ φ}]) the restricted label
       has the same rule [RVar] and subject [w], and its environments are
       [{R7 ↦ φ}] ([R6] removed, [R7] kept), both computed and through
       [restriction_node_exp].
    2. [exr_restore_tree] (full derivation): [a_restore Q] of the restricted
       root input (and of the [[0]] input) is the original.
       [exr_cfg_restore] (store-level, at an actual configuration witness):
       [prog_f]'s initial configuration, through [lem_initial_cfgwf_at] at
       [ex_admitted_f], has witness input [A = {R_b ↦ started(F_{L_b})}];
       [R_f ∈ dom Θ_f] is not a key of [A] and [M_f] resolves nothing at
       [R_f]; [lem_inert_restore] gives [StoreWF] at
       [a_restore {R_f} A], which holds [R_f ↦ φ] and observes [φ] at
       [R_f.ε]. [exr_four_readings] (predicate-only, on [tn1]'s
       environments at [Θ_n1]): a missing region ([observe_missing]), an
       unstarted entry observing [φ] ([observe_unstarted]), an off-path
       undefined observation at an unstarted key ([observe_off_paths]),
       and unresolvedness a fact about [M] alone: at the same [A],
       [R6] is unresolved by [M] and resolved by [M₂ = {L_b^{R6} ↦ ⟨0⟩}].
    3. [exr_annotation_accepted] (predicate-only): an [advanceField] entry
       whose annotation's location is at [R6], key and predecessor at
       [R_b], satisfies [CEntryAvoids R6], and [CtxInert R6] holds of a
       typing context whose [C] is [C₀] with that entry added.
    4. [exr_recorded_rejected] (predicate-only): [CEntryAvoids R6] fails at
       a key at [R6], at an [advanceField] or [advanceTags] predecessor at
       [R6], at an [after] whose located type is at [R6], and at
       [start(R6, _)]; and [CtxInert R6] fails for a context holding the
       [advanceField] entry.
    5. [exr_rooted_tN] (full derivation): [Examples.Descent]'s [tN]
       ([let vp = (let vxN = MkP lf in vxN) in e₂]): [LetPath tN [0; 0]],
       the subtree at [[0; 0]] is [t1leaf], [letpath_inputs] gives its [Θ],
       typing context and input up to [AlCtxEq], the root is discharged
       outright and singly bound against [[]] and [b_N], and
       [RootedAt DD [] bN M₀ t1leaf tN t1leaf ∅ [0; 0]] holds
       ([restriction_empty]), [M₀] the initial map.
    6. [exr_unkeyed_tinner] (full derivation): [unkeyed_keyed] at [tN]'s
       inner [let] ([tinner], valid and clause-complete), whose output
       pending set [N₁ = {L_b^{R_b}}] is nonempty: the output environment
       keys [R_b]. [exr_rooted_keyed] (full derivation):
       [cor_rooted_nursery_keyed] at item 5's rooted node, input
       [N₀ = {L_b^{R_b}, L_b^{R_b.(Node,1)}}], output [N₁], both keyed.
    7. [exr_cfg_rooted] (full configuration: [CfgWF] and an actual
       [BasicStep]): [dapp_package_rooted] at [prog_f]'s initial
       configuration ([ex_cfgwf_f]) and its D-App step [step_f], as
       [Examples.DAppPackage.ex_cfg_package] reads [dapp_package_cfg]: the
       focused T-App node is rooted in the witness at [[]] with [Q = ∅],
       the step data is concretely [dapp_sd (L_b^{R_b}) Tree []]
       ([DAppStepOf], read off the redex, [FDf] and the reduct), and the
       reduct package holds there.

    Limitations: item 1's [Q] is a single region; the restricted tree is
    the restriction itself ([rs_tree]), not another tree related to it by
    [LabelEq]. Item 5 has [Q = ∅] (no nonempty-[Q] rooted node at a
    nontrivial let-descent is built: [tN]'s input holds no unstarted key).
    Item 7 is the empty context, as in [ex_cfg_package]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Resolve StoreView Traversal Deriv Results.Deriv Chains Typing Results.Typing
  Rename Coherent Results.Coherent Admission Results.Admission Alloc StoreWF Results.StoreWF Results.AllocDomain
  Results.InitCfg Results.Descent Results.CfgClause Results.UnkeyedPending Results.Restriction Results.InertRestore
  Package Results.DAppPackage Dynamic Results.Dynamic Results.DAppCfg Results.Rooted
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg Examples.Coherent Examples.Descent.

Notation exr_Rq := (MkRegion 31).
Notation exr_R7 := (MkRegion 32).

Ltac exr_cc_tac := repeat lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

(** ** 1. A nonempty restriction on an actual tree (full derivation) *)

Definition exr_M1 : MEnv := {[lw := zero_cursor DD P]}.

Lemma exr_An1_q : An1 !! exr_Rq = Some Unstarted.
Proof. unfold An1. apply lookup_insert. Qed.

Lemma exr_An2_q : An2 !! exr_Rq = Some Unstarted.
Proof. unfold An2. rewrite lookup_insert_ne by done. apply exr_An1_q. Qed.

Lemma exr_An2_7 : An2 !! exr_R7 = Some Unstarted.
Proof. unfold An2. apply lookup_insert. Qed.

Lemma exr_valid_tn1 : TValid DD [] tn1.
Proof. apply (TValid_subtree (DD := DD) (FD := []) tn0 [0]); [apply valid_tn0|reflexivity]. Qed.

Lemma exr_unresolved_M1 Θ : Unresolved DD Θ exr_M1 exr_Rq.
Proof.
  intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold exr_M1 in HM. simpl in HM.
  apply lookup_singleton_Some in HM as [Hl _]. discriminate Hl.
Qed.

Lemma exr_inert_tn1 : InertJ exr_Rq (tconcl tn1).
Proof.
  cbn [tconcl rlabel lconcl tn1 InertJ]. unfold AlInert, CtxInert.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region]. split_and!.
  - apply exr_An1_q.
  - intros l Hl. set_solver.
  - intros l Hl. set_solver.
  - by_decide.
  - intros x s Hx. cbn in Hx. apply lookup_singleton_Some in Hx as [_ <-]. done.
  - intros l Hl. cbn in Hl. apply elem_of_singleton in Hl as ->. done.
  - intros k le Hk. cbn in Hk. by rewrite lookup_empty in Hk.
  - done.
Qed.

Theorem exr_restriction : InertRestriction DD [] {[exr_Rq]} exr_M1 (rs_tree {[exr_Rq]} tn1) tn1.
Proof.
  split_and!.
  - apply exr_valid_tn1.
  - by eexists.
  - intros R ->%elem_of_singleton. split; [apply exr_inert_tn1|apply exr_unresolved_M1].
  - apply rtree_rel_refl. intros a. reflexivity.
Qed.

(** The restricted labels: at the root, T-LetRegion's rule datum [A''] and
    the input lose [R6]; at [[0]], the T-Var leaf keeps its rule and
    subject, its environments losing [R6] and keeping [R7]. *)
Example exr_restriction_nodes :
  label_at (rs_tree {[exr_Rq]} tn1) [] =
    Some (MkTLabel (RLetRegion (a_drop {[exr_Rq]} An2) ∅)
      (JExp (MkEJ Θn1 Gn (MkAlCtx (a_drop {[exr_Rq]} An1) ∅ ∅) (ELetRegion exr_R7 P (EVal (VVar vw))) tw
        (MkAlCtx (a_drop {[exr_Rq]} (a_remove An2 exr_R7)) ∅ ∅)))) ∧
  label_at (rs_tree {[exr_Rq]} tn1) [0] =
    Some (MkTLabel RVar (JExp (MkEJ Θn2 Gn (MkAlCtx (a_drop {[exr_Rq]} An2) ∅ ∅) (EVal (VVar vw)) tw
      (MkAlCtx (a_drop {[exr_Rq]} An2) ∅ ∅)))) ∧
  label_at tn1 [0] = Some (MkTLabel RVar (JExp (MkEJ Θn2 Gn (MkAlCtx An2 ∅ ∅) (EVal (VVar vw)) tw (MkAlCtx An2 ∅ ∅)))) ∧
  An2 !! exr_Rq = Some Unstarted ∧ a_drop {[exr_Rq]} An2 !! exr_Rq = None ∧
  a_drop {[exr_Rq]} An2 !! exr_R7 = Some Unstarted ∧ An1 !! exr_Rq = Some Unstarted ∧
  a_drop {[exr_Rq]} An1 !! exr_Rq = None ∧
  (* the same through the node correspondence *)
  ∃ r' Ω1' Ω1'', label_at (rs_tree {[exr_Rq]} tn1) [0] = Some (MkTLabel r' (JExp (MkEJ Θn2 Gn Ω1' (EVal (VVar vw)) tw Ω1''))) ∧
    rule_name r' = rule_name RVar ∧ AlCtxEq Ω1' (rs_al {[exr_Rq]} (MkAlCtx An2 ∅ ∅)) ∧
    ac_A Ω1' !! exr_Rq = None ∧ ac_A Ω1' !! exr_R7 = Some Unstarted.
Proof.
  pose proof exr_An2_q as H2q. pose proof exr_An2_7 as H27.
  assert (Hdq : a_drop {[exr_Rq]} An2 !! exr_Rq = None) by (apply a_drop_in; set_solver).
  assert (Hd7 : a_drop {[exr_Rq]} An2 !! exr_R7 = Some Unstarted) by (rewrite a_drop_out; [done|set_solver]).
  pose proof exr_An1_q as H1q.
  assert (Hd1 : a_drop {[exr_Rq]} An1 !! exr_Rq = None) by (apply a_drop_in; set_solver).
  split_and!; try reflexivity; try done.
  destruct (restriction_node_exp (DD := DD) (FD := []) {[exr_Rq]} exr_M1 (rs_tree {[exr_Rq]} tn1) tn1 [0] RVar Θn2 Gn
      (MkAlCtx An2 ∅ ∅) (EVal (VVar vw)) tw (MkAlCtx An2 ∅ ∅) exr_restriction eq_refl)
    as (r' & Ω1' & Ω1'' & Hl & _ & Hn & HΩ & _).
  exists r', Ω1', Ω1''. split_and!; try done.
  - destruct HΩ as (HA & _). specialize (HA exr_Rq). cbn in HA. rewrite Hdq in HA.
    by destruct (ac_A Ω1' !! exr_Rq).
  - destruct HΩ as (HA & _). apply (proj2 (AEnvEq_unstarted _ _ exr_R7 HA)). done.
Qed.

(** ** 2. Restoration *)

(** On the tree (full derivation): restoring [R6] at the restricted inputs
    gives back the originals. *)
Example exr_restore_tree :
  a_restore {[exr_Rq]} (a_drop {[exr_Rq]} An1) = An1 ∧ a_restore {[exr_Rq]} (a_drop {[exr_Rq]} An2) = An2 ∧
  ∃ Ω, tconcl (rs_tree {[exr_Rq]} tn1) = JExp (MkEJ Θn1 Gn Ω (ELetRegion exr_R7 P (EVal (VVar vw))) tw
         (MkAlCtx (a_drop {[exr_Rq]} (a_remove An2 exr_R7)) ∅ ∅)) ∧
    AEnvEq (a_restore {[exr_Rq]} (ac_A Ω)) An1.
Proof.
  split_and!.
  - apply a_restore_drop. intros R ->%elem_of_singleton. apply exr_An1_q.
  - apply a_restore_drop. intros R ->%elem_of_singleton. apply exr_An2_q.
  - eexists. split; [reflexivity|]. apply a_restore_eq; [done|]. intros R ->%elem_of_singleton. apply exr_An1_q.
Qed.

Lemma exr_unresolved_Mf_Rf Θ : Unresolved DD Θ Mf Rf.
Proof.
  intros L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold Mf, init_menv in HM. simpl in HM.
  apply lookup_singleton_Some in HM as [Hl _]. discriminate Hl.
Qed.

(** At an actual configuration witness (store-level): [prog_f]'s initial
    configuration, its witness input [{R_b ↦ started(F_{L_b})}] read off
    [lem_initial_cfgwf_at]; [R_f], a region of [Θ_f] (the function's), is
    restored. *)
Theorem exr_cfg_restore :
  ∃ k G Oc,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree k G (MkAlCtx (Ac Lb) N0 ∅) (lr Lb) Oc ∧
    StoreWF DD Θf (tc_S G) (tc_C G) (Ac Lb) N0 ∅ Mf [] ∧
    Θf !! Rf = Some Tree ∧ Ac Lb !! Rf = None ∧ Unresolved DD Θf Mf Rf ∧
    StoreWF DD Θf (tc_S G) (tc_C G) (a_restore {[Rf]} (Ac Lb)) N0 ∅ Mf [] ∧
    a_restore {[Rf]} (Ac Lb) !! Rf = Some Unstarted ∧ a_restore {[Rf]} (Ac Lb) !! Rb = Ac Lb !! Rb ∧
    Observe DD Θf (a_restore {[Rf]} (Ac Lb)) Rf [] OPhi.
Proof.
  destruct (lem_initial_cfgwf_at prog_f bN Θf tprog_f tT Ωm ex_admitted_f) as (ks & k & A0 & N0' & Oc & Ht & Hk & Hw & _).
  unfold tprog_f in Ht. injection Ht as <-. simpl in Hk. injection Hk as <-.
  pose proof Hw as (_ & _ & Hc & _). cbn in Hc. injection Hc as <- <-.
  pose proof Hw as (_ & _ & _ & _ & _ & _ & (Hlog & Hwf & Hs & _) & _).
  assert (HRf : Ac Lb !! Rf = None) by (by rewrite lookup_singleton_ne).
  assert (Hres : StoreWF DD Θf (tc_S (MkTyCtx ∅ ∅ {[loc_root Lb Rb := LStart Rb Tree]}))
                   (tc_C (MkTyCtx ∅ ∅ {[loc_root Lb Rb := LStart Rb Tree]})) (a_restore {[Rf]} (Ac Lb)) N0 ∅ Mf []).
  { apply (lem_inert_restore DD Θf _ _ _ _ _ _ _ {[Rf]} Hwf Hlog Hs).
    - intros R ->%elem_of_singleton. done.
    - intros R ->%elem_of_singleton. apply unresolved_paths, exr_unresolved_Mf_Rf. }
  assert (Hnew : a_restore {[Rf]} (Ac Lb) !! Rf = Some Unstarted) by (apply a_restore_new; [done|set_solver]).
  assert (Hold : a_restore {[Rf]} (Ac Lb) !! Rb = Ac Lb !! Rb) by (apply a_restore_out; set_solver).
  assert (Hobs : Observe DD Θf (a_restore {[Rf]} (Ac Lb)) Rf [] OPhi).
  { apply observe_unstarted; [done|]. exists Tree. split; [done|]. apply paths_Tree. by left. }
  pose proof (exr_unresolved_Mf_Rf Θf) as Hun.
  exists tmain, (MkTyCtx ∅ ∅ {[loc_root Lb Rb := LStart Rb Tree]}), Oc. split_and!; done.
Qed.

Definition exr_M2 : MEnv := {[MkLoc Lb (MkPos exr_Rq []) := zero_cursor DD P]}.

(** The four readings, kept apart (predicate-only, on [tn1]'s
    environments at [Θ_n1 = {R2 ↦ P, R6 ↦ P}]). *)
Example exr_four_readings :
  (* a region missing from A: every observation undefined *)
  a_drop {[exr_Rq]} An1 !! exr_Rq = None ∧ (∀ π, ¬ ∃ o, Observe DD Θn1 (a_drop {[exr_Rq]} An1) exr_Rq π o) ∧
  (* an unstarted entry: the map's value φ, observing φ at the paths *)
  An1 !! exr_Rq = Some Unstarted ∧ Observe DD Θn1 An1 exr_Rq [] OPhi ∧
  (* an undefined observation off the paths, at the unstarted key *)
  (¬ ∃ o, Observe DD Θn1 An1 exr_Rq [κN1] o) ∧
  (* unresolvedness: a fact about M, at the same A *)
  Unresolved DD Θn1 exr_M1 exr_Rq ∧ ¬ Unresolved DD Θn1 exr_M2 exr_Rq.
Proof.
  pose proof exr_An1_q as H1.
  assert (HΘ : Θn1 !! exr_Rq = Some P) by (unfold Θn1; by rewrite lookup_insert).
  split_and!.
  - apply a_drop_in. set_solver.
  - intros π. apply observe_missing, a_drop_in. set_solver.
  - done.
  - apply observe_unstarted; [done|]. exists P. split; [done|]. by apply paths_P.
  - apply observe_off_paths. intros (τR & HR & Hp). rewrite HΘ in HR. injection HR as <-. by apply paths_P in Hp.
  - apply exr_unresolved_M1.
  - intros H. apply (H Lb []). exists (zero_cursor DD P), [], [], P, P, (zero_cursor DD P). split_and!.
    + unfold exr_M2. simpl. by rewrite lookup_singleton.
    + done.
    + done.
    + constructor.
    + by apply paths_P.
    + done.
Qed.

(** ** 3. The annotation exception (predicate-only) *)

Definition exr_le_ann : LocExpr := LAdvField (lr Lb) Node 1 (MkLTy P (MkLoc Lb (MkPos exr_Rq []))).
Definition exr_G_ann : TyCtx := MkTyCtx ∅ ∅ (<[lr L1 := exr_le_ann]> C0).

Example exr_annotation_accepted :
  pos_region (loc_pos (lty_loc (MkLTy P (MkLoc Lb (MkPos exr_Rq []))))) = exr_Rq ∧
  CEntryAvoids exr_Rq (lr L1) exr_le_ann ∧ CtxInert exr_Rq exr_G_ann.
Proof.
  split_and!; [done|split; done|].
  split_and!.
  - intros x s Hx. cbn in Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. cbn in Hl. set_solver.
  - intros k le Hk. cbn in Hk. apply lookup_insert_Some in Hk as [[<- <-]|[_ Hk]]; [split; done|].
    unfold C0 in Hk. apply lookup_singleton_Some in Hk as [<- <-]. split; done.
Qed.

(** ** 4. Rejection at a key or a recorded argument (predicate-only) *)

Example exr_recorded_rejected :
  ¬ CEntryAvoids exr_Rq (MkLoc L1 (MkPos exr_Rq [])) (LStart Rb Tree) ∧
  ¬ CEntryAvoids exr_Rq (lr L1) (LAdvField (MkLoc Lb (MkPos exr_Rq [])) Node 1 (MkLTy P lf)) ∧
  ¬ CEntryAvoids exr_Rq (lr L1) (LAdvTags (MkLoc Lb (MkPos exr_Rq [])) Node) ∧
  ¬ CEntryAvoids exr_Rq (lr L1) (LAfter (MkLTy Tree (MkLoc Lb (MkPos exr_Rq [])))) ∧
  ¬ CEntryAvoids exr_Rq (lr L1) (LStart exr_Rq Tree) ∧
  ¬ CtxInert exr_Rq (MkTyCtx ∅ ∅ (<[lr L1 := LAdvField (MkLoc Lb (MkPos exr_Rq [])) Node 1 (MkLTy P lf)]> C0)).
Proof.
  split_and!.
  - intros [H _]. by apply H.
  - intros [_ H]. by apply H.
  - intros [_ H]. by apply H.
  - intros [_ H]. by apply H.
  - intros [_ H]. by apply H.
  - intros (_ & _ & HC). destruct (HC (lr L1) (LAdvField (MkLoc Lb (MkPos exr_Rq [])) Node 1 (MkLTy P lf)))
      as [_ H]; [cbn; by rewrite lookup_insert|]. by apply H.
Qed.

(** ** 5. Nested first-premise descent, rooted with [Q = ∅] (full derivation) *)

Lemma exr_letpath_tN : LetPath tN [0; 0].
Proof.
  cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|].
  cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|]. done.
Qed.

Lemma exr_cc_tN : ClauseComplete tN.
Proof. unfold tN, tinner, tvar, t1leaf, t2, t3, t4, t4leaf, t5, t6, t6leaf, t7, leaf. exr_cc_tac. Qed.

Lemma exr_root_tN :
  ∃ j, tconcl tN = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) [] (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split.
  - split; [cbn; set_solver|]. intros l Hl. cbn in Hl. apply elem_of_singleton in Hl as ->. done.
  - sb_ok.
Qed.

Theorem exr_rooted_tN :
  LetPath tN [0; 0] ∧ subtree_at tN [0; 0] = Some t1leaf ∧
  (TValid DD [] t1leaf ∧ ∃ Ω00 e00 τ00 Ω00',
     tconcl t1leaf = JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω00 e00 τ00 Ω00') ∧ AlCtxEq Ω00 Ω0) ∧
  RootedAt DD [] bN (init_menv DD bN) t1leaf tN t1leaf ∅ [0; 0] ∧
  Rooted DD [] bN (init_menv DD bN) t1leaf tN.
Proof.
  assert (Hs : subtree_at tN [0; 0] = Some t1leaf) by reflexivity.
  pose proof (letpath_inputs DD [] [0; 0] tN t1leaf Θb (MkTyCtx ∅ ∅ C0) Ω0 eN tT Ωf valid_tN concl_tN exr_letpath_tN Hs)
    as Hin.
  assert (Hr : RootedAt DD [] bN (init_menv DD bN) t1leaf tN t1leaf ∅ [0; 0]).
  { split_and!; [apply exr_letpath_tN|done| |apply exr_root_tN].
    apply restriction_empty; [apply valid_t1leaf|by eexists]. }
  split_and!; [apply exr_letpath_tN|done|apply Hin|apply Hin|done|]. by exists t1leaf, ∅, [0; 0].
Qed.

(** ** 6. Output pending-keyedness (full derivation) *)

Theorem exr_unkeyed_tinner :
  TValid DD [] tinner ∧ ClauseComplete tinner ∧
  tconcl tinner = JExp (MkEJ Θb (MkTyCtx ∅ ∅ C0) Ω0 einner (MkLTy P lf) Ω1) ∧
  lr Lb ∈ ac_N Ω1 ∧ is_Some (ac_A Ω1 !! pos_region (loc_pos (lr Lb))) ∧ ac_A Ω1 !! Rb = Some (Started (fam_const DD Tree Lb)).
Proof.
  assert (Hv : TValid DD [] tinner) by (apply (TValid_subtree (DD := DD) (FD := []) tN [0]); [apply valid_tN|reflexivity]).
  assert (Hcc : ClauseComplete tinner) by (apply (ClauseComplete_subtree tN [0]); [apply exr_cc_tN|reflexivity]).
  assert (Hmem : lr Lb ∈ ac_N Ω1) by (cbn; unfold N1; set_solver).
  assert (Hk : is_Some (ac_A Ω1 !! pos_region (loc_pos (lr Lb)))).
  { assert (HK : ∀ x, x ∈ N0 → is_Some (Ac Lb !! pos_region (loc_pos x))).
    { intros x Hx. unfold N0 in Hx. set_unfold in Hx. destruct Hx as [->| ->]; cbn; by rewrite lookup_singleton. }
    exact (unkeyed_keyed (DD := DD) (FD := []) tinner Hv Hcc (Ac Lb) N0 (Ac Lb) N1 eq_refl eq_refl eq_refl eq_refl HK
      (lr Lb) Hmem). }
  assert (HR : ac_A Ω1 !! Rb = Some (Started (fam_const DD Tree Lb))) by (cbn; by rewrite lookup_singleton).
  split_and!; done.
Qed.

(** cor:rooted-nursery-keyed at item 5's rooted node. *)
Theorem exr_rooted_keyed :
  (∀ x, x ∈ N0 → is_Some (Ac Lb !! pos_region (loc_pos x))) ∧
  (∀ x, x ∈ N1 → is_Some (Ac Lb !! pos_region (loc_pos x))) ∧ lr Lb ∈ N1 ∧ lf ∈ N0.
Proof.
  destruct exr_rooted_tN as (_ & _ & _ & _ & Hr).
  destruct (cor_rooted_nursery_keyed (DD := DD) (FD := []) bN (init_menv DD bN) t1leaf tN Θb (MkTyCtx ∅ ∅ C0) Ω0
    (EData MkP lf []) (MkLTy P lf) Ω1 DD_wf valid_tN exr_cc_tN Hr eq_refl) as (Hin & Hout & _).
  split_and!; [exact Hin|exact Hout|unfold N1; set_solver|unfold N0; set_solver].
Qed.

(** ** 7. The configuration's focused node, [Q = ∅] (full configuration) *)

Theorem exr_cfg_rooted :
  ∃ t G Ω l Ω' Dstep J,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧
    subtree_at t [] = Some Dstep ∧ tconcl Dstep = JExp J ∧ ej_e J = main_f ∧
    RootedAt DD FDf bN Mf Dstep t Dstep ∅ [] ∧ Rooted DD FDf bN Mf Dstep t ∧
    DAppStepOf FDf main_f (EData Leaf (lr Lb) []) (dapp_sd (lr Lb) Tree []) ∧
    ReductPackage DD FDf bN Dstep J (ac_N Ω') (ac_U Ω') [] Mf Θf [] Mf (EData Leaf (lr Lb) []) CHole CHole
      (dapp_sd (lr Lb) Tree []).
Proof.
  destruct (dapp_package_rooted DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & t & G & Ω & l & Ω' & Dstep & J & sd & Hw & Hs & Hc & Hr & Hsd & Hpkg).
  rewrite reduct_f_eq in Hsd, Hpkg.
  assert (Hsd' : DAppStepOf FDf main_f (EData Leaf (lr Lb) []) (dapp_sd (lr Lb) Tree [])).
  { exists vf, [lr Lb], [], ts_f, [], body_f, (lr Lb). split_and!; [reflexivity|apply FunctionLookup_f|reflexivity|reflexivity]. }
  pose proof (DAppStepOf_unique _ _ _ _ _ Hsd Hsd') as ->.
  assert (HJ : ej_e J = main_f).
  { pose proof Hw as (_ & _ & Hct & _). simpl in Hs. injection Hs as ->. rewrite Hct in Hc. injection Hc as <-. done. }
  exists t, G, Ω, l, Ω', Dstep, J. split_and!; try done. by exists Dstep, ∅, [].
Qed.
