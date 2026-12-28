(** * lem:preservation-ap: examples

    Each example is labelled by what it is checked at:
    - full derivation: actual valid trees (every node checked by [TValid]);
    - full step: an actual [BasicStep], with every hypothesis of the
      general theorem discharged at actual trees;
    - predicate-only: a predicate evaluated on chosen data.

    The program is [Examples.TypingMore]'s [prog_f]: [f () = Leaf L_f^{R_f}],
    [Θ_f = {R_b ↦ Tree, R_f ↦ Tree}], main [f [L_b^{R_b}] ()], whose
    configuration witness main premise is [tmain] (the T-App leaf), read
    off [lem_initial_cfgwf_at] ([exap_cfg_at]).

    1. [exap_preservation] (full step), stated once for every finite
       [Q] with [R_b ∉ Q]: the whole expression is
       [let x : Tree@L_b^{R_b} = f [L_b^{R_b}] () in x] ([exap_e]), its
       derivation [exap_tlet] T-Let with first child [tmain] and second a
       T-Var leaf at the call's outputs (so the root is discharged outright
       as [prog_f]'s is). [D_root = rq_tree Q exap_tlet] (valid by
       [TValid_rq]), [D₀ = rq_tree Q tmain] at [p = [0]], and
       [D_step = rs_tree Q D₀], which is [tmain] itself ([exap_Dstep_eq]).
       [E_out = let x = □ in x]. Every [APHyps] field is discharged
       ([exap_ap_hyps]): the invariant, discharge, containment, binder
       discipline and function world from the configuration witness at
       [tmain]'s own components; [RootedAt] with the [InertRestriction]
       at [Q]; the root's validity, clause-completeness and input sort;
       [ap_tgt] at the root's output pair [(∅, {L_b^{R_b}})]. The actual
       D-App step at [E_out] ([exap_step], empty supply) is then fed to
       [lem_preservation_ap]: the step data is [dapp_sd (L_b^{R_b}) Tree []]
       and [ReductPackageAt] holds at [D_step] under [E_out].
       [exap_preservation_Rf] instantiates [Q = {R_f}] (with [R_f ∈ dom Θ_f],
       unstarted at the root input, absent from [D_step]'s).
    2. [exap_preservation_two] (full step): the same at
       [Q = {R_f, R_9}], [R_9 ∉ dom Θ_f]; both are unstarted at the root
       input and absent from [D_step]'s.
    3. [exap_restricted_not_restored] (full step, at item 1's [Q = {R_f}]):
       the package's root agreement is asked at [D_step]'s own keys, and
       [R_f] is not one ([D_step]'s input is [{R_b ↦ …}]); the package's
       [A'''] ([B]) does agree at [R_b.ε] with the output environment, but
       it does not agree at [R_f.ε] with the restored root input
       [a_restore {R_f} A], which observes [φ] there: [B]'s observation at
       [R_f.ε] is undefined ([A₁ = call_aenv(A, L_b^{R_b})] observes as [A]
       off [R_b]'s cone, and [A] has no key [R_f]).
    4. [exap_context_freshness] (predicate-only): the name [x], bound by
       [E_out], is fresh for the transition at the empty context (the bare
       redex [f [L_b^{R_b}] ()]) and not at [E_out]; the same for the
       one-name supply [[x]] ([FreshPicks]).
    5. [exap_cfg_q_empty] (full step, a configuration): [dapp_package_cfg_of_ap]
       at [prog_f]'s initial configuration and its D-App step [step_f]:
       the [Q = ∅] instance of the general theorem, as
       [Examples.DAppPackage.ex_cfg_package] reads [dapp_package_cfg]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst Prepare Results.Prepare Admission Results.Admission
  Dynamic Results.Dynamic StoreWF Results.StoreWF Alloc Resolve Results.InitCfg Results.Descent Results.CfgClause
  Traces Effects Results.TransportDefs Results.CallTransport Results.DAppCfg Package Results.DAppPackage
  Results.DAppCensus Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Results.ApRooted Results.PreservationAP
  Examples.Foundations Examples.TypingLib Examples.Typing Examples.TypingMore Examples.Admission Examples.StoreWF
  Examples.DAppCfg.

Notation exap_x := (MkVar 77).
Notation exap_R9 := (MkRegion 9).

Ltac exap_cc_tac := repeat lazymatch goal with
  | |- ClauseComplete (RNode _ _) => apply ClauseComplete_node; split; [intros ? Hn; discriminate Hn|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

(** ** The configuration witness at [tmain] *)

Definition exap_G : TyCtx := MkTyCtx ∅ ∅ C0.

Lemma exap_cfg_at : CfgWFAt DD FDf bN Θf [] Mf main_f Tree tmain exap_G Ω0 (lr Lb) Ωm.
Proof.
  destruct (lem_initial_cfgwf_at prog_f bN Θf tprog_f tT Ωm ex_admitted_f) as (ks & k & A0 & N0' & Oc & Ht & Hk & Hw & _).
  unfold tprog_f in Ht. injection Ht as <-. simpl in Hk. injection Hk as <-.
  pose proof Hw as (_ & _ & Hc & _). cbn in Hc. injection Hc as <- <- <-. exact Hw.
Qed.

(** ** The whole expression and its derivation (full derivation) *)

Definition exap_e : Expr := ELet exap_x tT main_f (EVal (VVar exap_x)).
Definition exap_E : Ctx := CLet exap_x tT CHole (EVal (VVar exap_x)).

Lemma exap_fill : fill exap_E main_f = exap_e.
Proof. reflexivity. Qed.

Definition exap_tvar : rtree TLabel :=
  leaf RVar (MkEJ Θf (MkTyCtx (<[exap_x := tT]> ∅) (∅ ∪ {[lr Lb]}) C0) Ωm (EVal (VVar exap_x)) tT Ωm).
Definition exap_tlet : rtree TLabel :=
  RNode (MkTLabel (RLet Ωm) (JExp (MkEJ Θf exap_G Ω0 exap_e tT Ωm))) [tmain; exap_tvar].

Lemma exap_valid_tlet : TValid DD FDf exap_tlet.
Proof.
  unfold exap_tlet, exap_G, exap_e. apply adequacy_Let. exists tmain, exap_tvar. split_and!.
  - done.
  - apply valid_tmain.
  - apply adequacy_Var. split; [|done]. simpl. split_and!; [by rewrite lookup_insert|set_solver|tyat|reflexivity].
  - cbn. split_and!; done.
  - cbn. split_and!; done.
Qed.

Lemma exap_cc_tlet : ClauseComplete exap_tlet.
Proof. unfold exap_tlet, tmain, exap_tvar, leaf. exap_cc_tac. Qed.

Lemma exap_cc_tmain : ClauseComplete tmain.
Proof. unfold tmain, leaf. exap_cc_tac. Qed.

(** The region names of the whole expression: [R_b] only. *)
Lemma exap_regions_e R : NRegion R ∈ expr_names exap_e → R = Rb.
Proof.
  intros Hin. cbn in Hin.
  repeat (apply elem_of_cons in Hin as [Hin|Hin]; [first [discriminate Hin|by injection Hin]|]).
  by apply elem_of_nil in Hin.
Qed.

Lemma exap_regions_main R : NRegion R ∈ expr_names main_f → R = Rb.
Proof.
  intros Hin. cbn in Hin.
  repeat (apply elem_of_cons in Hin as [Hin|Hin]; [first [discriminate Hin|by injection Hin]|]).
  by apply elem_of_nil in Hin.
Qed.

(** ** The inert set, the trees *)

Definition exap_Droot (Q : gset Region) : rtree TLabel := rq_tree Q exap_tlet.
Definition exap_D0 (Q : gset Region) : rtree TLabel := rq_tree Q tmain.
Definition exap_Dstep (Q : gset Region) : rtree TLabel := rs_tree Q (exap_D0 Q).

Lemma exap_drop_Ac Q : Rb ∉ Q → a_drop Q (Ac Lb) = Ac Lb.
Proof.
  intros HQ. apply map_eq. intros R. rewrite a_drop_lookup. destruct (decide (R ∈ Q)) as [HR|]; [|done].
  symmetry. apply lookup_singleton_ne. intros Heq. apply HQ. by rewrite Heq.
Qed.

(** [D_step] is [tmain] itself: removing [Q] after adding it, from an
    environment that has no key of [Q]. *)
Lemma exap_Dstep_eq Q : Rb ∉ Q → exap_Dstep Q = tmain.
Proof.
  intros HQ. unfold exap_Dstep, exap_D0. rewrite rs_rq_tree. unfold tmain, leaf. rewrite rs_tree_node.
  cbn [fmap list_fmap]. unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg]. unfold rs_al, Ωm, Ω0.
  cbn [ac_A ac_N ac_U]. by rewrite exap_drop_Ac.
Qed.

Lemma exap_unresolved Θ R : R ≠ Rb → Unresolved DD Θ Mf R.
Proof.
  intros HR L π (c & π0 & π1 & τR & τ0 & c0 & HM & _). unfold Mf, init_menv in HM. simpl in HM.
  apply lookup_singleton_Some in HM as [Hl _]. apply HR. injection Hl. intros. congruence.
Qed.

Lemma exap_subj Q t e : Rb ∉ Q → (∀ R, NRegion R ∈ expr_names e → R = Rb) →
  (∃ Θ G Ω τ Ω', tconcl t = JExp (MkEJ Θ G Ω e τ Ω')) → SubjAvoid Q (tconcl t).
Proof.
  intros HQ He (Θ & G & Ω & τ & Ω' & ->) R HR Hin. simpl in Hin. apply He in Hin as ->. by apply HQ.
Qed.

Lemma exap_valid_D0 Q : Rb ∉ Q → TValid DD FDf (exap_D0 Q).
Proof.
  intros HQ. apply TValid_rq; [apply valid_tmain|]. apply (exap_subj Q tmain main_f); [done|apply exap_regions_main|].
  by do 5 eexists.
Qed.

Lemma exap_valid_Droot Q : Rb ∉ Q → TValid DD FDf (exap_Droot Q).
Proof.
  intros HQ. apply TValid_rq; [apply exap_valid_tlet|]. apply (exap_subj Q exap_tlet exap_e); [done|apply exap_regions_e|].
  by do 5 eexists.
Qed.

Lemma exap_inert Q R : Rb ∉ Q → R ∈ Q → InertJ R (tconcl (exap_D0 Q)).
Proof.
  intros HQ HR. assert (HRb : R ≠ Rb) by (intros ->; by apply HQ).
  cbn [exap_D0 tconcl rq_tree tmap rlabel rq_lab lconcl tmain leaf rq_judg InertJ]. unfold AlInert, CtxInert, rq_al.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region exap_G Ω0 tT]. split_and!.
  - apply a_restore_new; [by rewrite lookup_singleton_ne|done].
  - intros l Hl. unfold N0 in Hl. set_unfold in Hl. destruct Hl as [->| ->]; simpl; congruence.
  - intros l Hl. set_solver.
  - intros Hin. by apply exap_regions_main in Hin.
  - intros x s Hx. by rewrite lookup_empty in Hx.
  - intros l Hl. set_solver.
  - intros k le Hk. unfold C0 in Hk. apply lookup_singleton_Some in Hk as [<- <-]. split; simpl; congruence.
  - simpl. congruence.
Qed.

Lemma exap_restriction Q : Rb ∉ Q → InertRestriction DD FDf Q Mf (exap_Dstep Q) (exap_D0 Q).
Proof.
  intros HQ. split_and!.
  - by apply exap_valid_D0.
  - by eexists.
  - intros R HR. split; [by apply exap_inert|]. apply exap_unresolved. intros ->. by apply HQ.
  - apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exap_root_j Q :
  ∃ j, tconcl (exap_Droot Q) = JExp j ∧ DischargedOutright j ∧
    SinglyBoundAgainst (ej_e j) FDf (b_atom bN) (b_reg bN).
Proof.
  eexists. split; [reflexivity|]. split.
  - split; [cbn; set_solver|]. intros l Hl. cbn in Hl. set_unfold in Hl. destruct Hl as [[]| ->]. done.
  - sb_ok.
Qed.

Lemma exap_rooted Q : Rb ∉ Q → RootedAt DD FDf bN Mf (exap_Dstep Q) (exap_Droot Q) (exap_D0 Q) Q [0].
Proof.
  intros HQ. split_and!.
  - cbn. split; [done|]. split; [by eexists|]. eexists. split; [reflexivity|done].
  - unfold exap_Droot, exap_D0. rewrite subtree_at_rq. reflexivity.
  - by apply exap_restriction.
  - apply exap_root_j.
Qed.

Lemma exap_sort_restore Q A : AOfSort DD Θf A → AOfSort DD Θf (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & [=])]. by apply H. Qed.

(** ** The step at the nonempty context (full step) *)

Lemma exap_step : BasicStep DD FDf Θf [] Mf exap_E (EApp vf [lr Lb] []) Θf [] Mf reduct_f.
Proof.
  apply (D_App DD FDf Θf [] Mf exap_E vf [lr Lb] [] ts_f [] body_f [(Lf, Rf)] [] (MkLTy Tree lfr) [] body_f ∅).
  - apply FunctionLookup_f.
  - done.
  - split_and!; [done|intros i a Ha; done|]. exists (Lf, Rf). split; done.
  - done.
  - done.
  - done.
  - intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - apply dapp_sigma_wf; [done|apply NoDup_singleton|].
    intros [|i] [|k] qi qk li lk Hi Hk Hli Hlk _; simpl in *; simplify_eq; done.
  - split; constructor.
  - reflexivity.
  - reflexivity.
  - by_decide.
Qed.

(** ** 1. The source contract, every field discharged *)

Theorem exap_ap_hyps Q : Rb ∉ Q →
  APHyps DD FDf bN Θf [] Mf exap_E (exap_Dstep Q) (exap_Droot Q) (exap_D0 Q) Q [0]
    exap_G Ω0 vf [lr Lb] [] tT Ωm ∅ (∅ ∪ {[lr Lb]}).
Proof.
  intros HQ. pose proof exap_cfg_at as Hw.
  destruct Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & Hinv & Hboot & (HMk & Hu & Hsort & _)).
  constructor.
  - (* ap_concl *) rewrite exap_Dstep_eq by done. reflexivity.
  - (* ap_valid *) rewrite exap_Dstep_eq by done. apply valid_tmain.
  - (* ap_inv *) exact Hinv.
  - (* ap_dis *) exact Hdis.
  - (* ap_gr *) intros a Ha Ho. specialize (Hgr a Ha Ho).
    change (expr_names (fill exap_E (EApp vf [lr Lb] []))) with (NVar exap_x :: lty_names tT ++ expr_names main_f ++ expr_names (EVal (VVar exap_x))).
    rewrite !elem_of_app in Hgr |- *. rewrite elem_of_cons, !elem_of_app. tauto.
  - (* ap_locs *) intros z s Hz. unfold exap_G in Hz. simpl in Hz. by rewrite lookup_empty in Hz.
  - (* ap_sb *) exact Hsb.
  - (* ap_rooted *) by apply exap_rooted.
  - (* ap_root_valid *) by apply exap_valid_Droot.
  - (* ap_root *) exists exap_G, (rq_al Q Ω0), tT, (rq_al Q Ωm). split; [reflexivity|].
    apply exap_sort_restore. exact Hsort.
  - (* ap_root_cc *) apply ClauseComplete_rq, exap_cc_tlet.
  - (* ap_msort *) by split.
  - (* ap_boot *) exact Hboot.
  - (* ap_tgt *) intros x Hx. set_solver.
  - (* ap_fun *) intros fd Hfd _. exact (cfg_fun_trees DD FDf bN Θf [] Mf main_f Tree ex_cfgwf_f fd Hfd).
Qed.

Lemma exap_sd : DAppStepOf FDf main_f reduct_f (dapp_sd (lr Lb) Tree []).
Proof.
  exists vf, [lr Lb], [], ts_f, [], body_f, (lr Lb). split_and!; [reflexivity|apply FunctionLookup_f|reflexivity|].
  by rewrite reduct_f_eq.
Qed.

Theorem exap_preservation Q : Rb ∉ Q →
  APHyps DD FDf bN Θf [] Mf exap_E (exap_Dstep Q) (exap_Droot Q) (exap_D0 Q) Q [0]
    exap_G Ω0 vf [lr Lb] [] tT Ωm ∅ (∅ ∪ {[lr Lb]}) ∧
  BasicStep DD FDf Θf [] Mf exap_E (EApp vf [lr Lb] []) Θf [] Mf reduct_f ∧
  exap_Dstep Q = tmain ∧ fill exap_E main_f = exap_e ∧
  tconcl (exap_Droot Q) = JExp (MkEJ Θf exap_G (rq_al Q Ω0) exap_e tT (rq_al Q Ωm)) ∧
  ∃ F A1 t5 B,
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧
    call_aenv (DD := DD) Θf (Ac Lb) (lr Lb) = Some A1 ∧ AEnvEq B A1 ∧ ClauseComplete t5 ∧
    ReductPackageAt DD FDf bN (exap_Dstep Q) (MkEJ Θf exap_G Ω0 main_f tT Ωm) ∅ (∅ ∪ {[lr Lb]}) [] Mf Θf [] Mf
      reduct_f exap_E CHole (dapp_sd (lr Lb) Tree []) (tc_S exap_G) (tc_C exap_G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) B ∅ t5.
Proof.
  intros HQ. pose proof (exap_ap_hyps Q HQ) as H. pose proof exap_step as Hst.
  destruct (lem_preservation_ap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (_ & _ & _ & F & A1 & t5 & B & sd & HF & HA1 & _ & _ & HB & _ & _ & _ & Hcc5 & _ & Hsd & Hpkg).
  pose proof (DAppStepOf_unique _ _ _ _ _ Hsd exap_sd) as ->.
  split_and!; [done|done|by apply exap_Dstep_eq|done|reflexivity|].
  exists F, A1, t5, B. split_and!; done.
Qed.

Lemma exap_Ω0_none R : R ≠ Rb → ac_A Ω0 !! R = None.
Proof. intros HR. unfold Ω0. simpl. by apply lookup_singleton_ne. Qed.

(** [Q = {R_f}]: [R_f ∈ dom Θ_f], unstarted at the root input, no key of
    [D_step]'s. *)
Theorem exap_preservation_Rf :
  Θf !! Rf = Some Tree ∧ ac_A (rq_al {[Rf]} Ω0) !! Rf = Some Unstarted ∧ ac_A Ω0 !! Rf = None ∧
  APHyps DD FDf bN Θf [] Mf exap_E (exap_Dstep {[Rf]}) (exap_Droot {[Rf]}) (exap_D0 {[Rf]}) {[Rf]} [0]
    exap_G Ω0 vf [lr Lb] [] tT Ωm ∅ (∅ ∪ {[lr Lb]}) ∧
  ∃ F A1 t5 B,
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧
    call_aenv (DD := DD) Θf (Ac Lb) (lr Lb) = Some A1 ∧ AEnvEq B A1 ∧ ClauseComplete t5 ∧
    ReductPackageAt DD FDf bN (exap_Dstep {[Rf]}) (MkEJ Θf exap_G Ω0 main_f tT Ωm) ∅ (∅ ∪ {[lr Lb]}) [] Mf Θf [] Mf
      reduct_f exap_E CHole (dapp_sd (lr Lb) Tree []) (tc_S exap_G) (tc_C exap_G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) B ∅ t5.
Proof.
  assert (HQ : Rb ∉ ({[Rf]} : gset Region)) by (rewrite elem_of_singleton; discriminate).
  destruct (exap_preservation _ HQ) as (H & _ & _ & _ & _ & Hrest).
  split_and!; [reflexivity| |by apply exap_Ω0_none|done|exact Hrest].
  apply a_restore_new; [by apply exap_Ω0_none|set_solver].
Qed.

(** ** 2. Two inert regions *)

Theorem exap_preservation_two :
  Θf !! exap_R9 = None ∧
  ac_A (rq_al {[Rf; exap_R9]} Ω0) !! Rf = Some Unstarted ∧
  ac_A (rq_al {[Rf; exap_R9]} Ω0) !! exap_R9 = Some Unstarted ∧
  ac_A Ω0 !! Rf = None ∧ ac_A Ω0 !! exap_R9 = None ∧
  APHyps DD FDf bN Θf [] Mf exap_E (exap_Dstep {[Rf; exap_R9]}) (exap_Droot {[Rf; exap_R9]})
    (exap_D0 {[Rf; exap_R9]}) {[Rf; exap_R9]} [0] exap_G Ω0 vf [lr Lb] [] tT Ωm ∅ (∅ ∪ {[lr Lb]}) ∧
  ∃ F A1 t5 B,
    (∀ x, x ∈ F ↔ OutFam DD (lr Lb) Tree x) ∧
    call_aenv (DD := DD) Θf (Ac Lb) (lr Lb) = Some A1 ∧ AEnvEq B A1 ∧ ClauseComplete t5 ∧
    ReductPackageAt DD FDf bN (exap_Dstep {[Rf; exap_R9]}) (MkEJ Θf exap_G Ω0 main_f tT Ωm) ∅ (∅ ∪ {[lr Lb]}) [] Mf
      Θf [] Mf reduct_f exap_E CHole (dapp_sd (lr Lb) Tree []) (tc_S exap_G) (tc_C exap_G) A1 (ac_N Ω0 ∪ F)
      (ac_U Ω0) B ∅ t5.
Proof.
  assert (HQ : Rb ∉ ({[Rf; exap_R9]} : gset Region)).
  { rewrite elem_of_union, !elem_of_singleton. intros [H|H]; discriminate H. }
  destruct (exap_preservation _ HQ) as (H & _ & _ & _ & _ & Hrest).
  split_and!; [reflexivity| | |by apply exap_Ω0_none|by apply exap_Ω0_none|done|exact Hrest].
  - apply a_restore_new; [by apply exap_Ω0_none|set_solver].
  - apply a_restore_new; [by apply exap_Ω0_none|set_solver].
Qed.

(** ** 3. Measured against the restricted state, not the restored root *)

Lemma exap_desc_Rf : desc_set DD Θf (loc_pos (lr Lb)) (MkPos Rf []) = false.
Proof. unfold desc_set. apply bool_decide_eq_false. intros [H _]. discriminate H. Qed.

Theorem exap_restricted_not_restored :
  ∃ F A1 t5 B,
    ReductPackageAt DD FDf bN (exap_Dstep {[Rf]}) (MkEJ Θf exap_G Ω0 main_f tT Ωm) ∅ (∅ ∪ {[lr Lb]}) [] Mf Θf [] Mf
      reduct_f exap_E CHole (dapp_sd (lr Lb) Tree []) (tc_S exap_G) (tc_C exap_G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) B ∅ t5 ∧
    (* the root agreement's keys: D_step's own, R_b only *)
    (∀ R, is_Some (ac_A Ω0 !! R) → R = Rb) ∧ ac_A Ω0 !! Rf = None ∧
    AgreeAt DD Θf B (rn_aenv (sd_ren (dapp_sd (lr Lb) Tree [])) (ac_A Ωm)) (MkPos Rb []) ∧
    (* the restored root input observes φ at R_f.ε; B does not agree with it there *)
    ac_A (rq_al {[Rf]} Ω0) = a_restore {[Rf]} (Ac Lb) ∧
    Observe DD Θf (a_restore {[Rf]} (Ac Lb)) Rf [] OPhi ∧
    obs_at DD Θf B (MkPos Rf []) = None ∧
    ¬ AgreeAt DD Θf B (a_restore {[Rf]} (Ac Lb)) (MkPos Rf []).
Proof.
  destruct exap_preservation_Rf as (_ & HRf & _ & H & F & A1 & t5 & B & HF & HA1 & HB & Hcc & Hpkg).
  assert (Hroot := Hpkg). destruct Hroot as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hagr & _).
  assert (HA1Rf : obs_at DD Θf A1 (MkPos Rf []) = None).
  { rewrite (call_aenv_out Θf (Ac Lb) (lr Lb) A1 (MkPos Rf []) HA1 exap_desc_Rf).
    unfold obs_at. simpl. destruct (observe DD Θf (Ac Lb) Rf []) as [o|] eqn:E; [|done].
    apply observe_spec in E. exfalso. apply (observe_missing DD Θf (Ac Lb) Rf []); [by rewrite lookup_singleton_ne|].
    by exists o. }
  assert (HBRf : obs_at DD Θf B (MkPos Rf []) = None).
  { destruct (obs_at DD Θf B (MkPos Rf [])) as [o|] eqn:E; [|done]. exfalso. unfold obs_at in E. simpl in E.
    apply observe_spec in E. apply (Observe_proper_1 B A1) in E; [|done]. apply observe_complete in E.
    unfold obs_at in HA1Rf. simpl in HA1Rf. congruence. }
  assert (Hobs : Observe DD Θf (a_restore {[Rf]} (Ac Lb)) Rf [] OPhi).
  { apply observe_unstarted; [apply a_restore_new; [by rewrite lookup_singleton_ne|set_solver]|].
    exists Tree. split; [reflexivity|]. apply paths_Tree. by left. }
  exists F, A1, t5, B. split_and!.
  - done.
  - intros R [s Hs]. unfold Ω0 in Hs. simpl in Hs. apply lookup_singleton_Some in Hs as [<- _]. done.
  - by apply exap_Ω0_none.
  - apply Hagr. simpl. rewrite lookup_singleton. by eexists.
  - reflexivity.
  - done.
  - done.
  - intros (o & Ho & _). unfold AgreeAt, ObsAgree in Ho. simpl in Ho. apply observe_complete in Ho. unfold obs_at in HBRf. simpl in HBRf. congruence.
Qed.

(** ** 4. The outer context's names constrain freshness (predicate-only) *)

Lemma exap_loc_names_var y l : NVar y ∉ loc_names l.
Proof. destruct l as [a [R π]]. unfold loc_names, pos_names. simpl. set_solver. Qed.

Lemma exap_menv_names_var y M : NVar y ∉ menv_names M.
Proof.
  unfold menv_names. intros (ns & Hy & Hns)%elem_of_list_join. apply elem_of_list_fmap in Hns as (l & -> & _).
  by apply (exap_loc_names_var y l).
Qed.

Theorem exap_context_freshness :
  FreshForTransition Θf [] Mf CHole main_f FDf (NVar exap_x) ∧
  ¬ FreshForTransition Θf [] Mf exap_E main_f FDf (NVar exap_x) ∧
  FreshPicks Θf [] Mf CHole main_f FDf [NVar exap_x] ∧
  ¬ FreshPicks Θf [] Mf exap_E main_f FDf [NVar exap_x].
Proof.
  assert (H1 : FreshForTransition Θf [] Mf CHole main_f FDf (NVar exap_x)).
  { split; [|intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
    intros [Hs|[Hm|[He|Hf]]].
    - cbn in Hs. by apply elem_of_nil in Hs.
    - by apply exap_menv_names_var in Hm.
    - cbn in He. repeat (apply elem_of_cons in He as [He|He]; [discriminate He|]). by apply elem_of_nil in He.
    - cbn in Hf. repeat (apply elem_of_cons in Hf as [Hf|Hf]; [discriminate Hf|]). by apply elem_of_nil in Hf. }
  assert (H2 : ¬ FreshForTransition Θf [] Mf exap_E main_f FDf (NVar exap_x)).
  { intros [H _]. apply H. unfold transition_names. rewrite !elem_of_app. right. right. left.
    rewrite exap_fill. cbn. by left. }
  split_and!; [done|done| |].
  - split; [apply NoDup_singleton|]. by apply Forall_singleton.
  - intros [_ Hf]. rewrite Forall_singleton in Hf. exact (H2 Hf).
Qed.

(** ** 5. The [Q = ∅] connection: the configuration's focused call *)

Theorem exap_cfg_q_empty :
  ∃ t G Ω l Ω' Dstep Ω0' t0 Ωc F A1 t5 B,
    CfgWFAt DD FDf bN Θf [] Mf main_f Tree t G Ω l Ω' ∧
    subtree_at t [] = Some Dstep ∧ AlCtxEq Ω0' Ω ∧
    RootedAt DD FDf bN Mf Dstep t Dstep ∅ [] ∧
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    call_aenv (DD := DD) Θf (ac_A Ω0') (lty_loc t0) = Some A1 ∧ AEnvEq B A1 ∧ ClauseComplete t5 ∧
    ReductPackageAt DD FDf bN Dstep (MkEJ Θf G Ω0' main_f t0 Ωc) (ac_N Ω') (ac_U Ω') [] Mf Θf [] Mf reduct_f
      CHole CHole (dapp_sd (lr Lb) Tree []) (tc_S G) (tc_C G) A1 (ac_N Ω0' ∪ F) (ac_U Ω0') B ∅ t5.
Proof.
  destruct (dapp_package_cfg_of_ap DD FDf bN Θf [] Mf CHole vf [lr Lb] [] Tree Θf [] Mf reduct_f ex_cfgwf_f step_f)
    as (_ & _ & _ & t & G & Ω & l & Ω' & Dstep & Ω0' & t0 & Ωc & F & A1 & t5 & B & sd & ts0 & xs0 & ef0 & ks & Hw & Hs &
      _ & HΩ & Hr & HF & HA1 & HB & Hcc & _ & Hsd & Hpkg).
  pose proof (DAppStepOf_unique _ _ _ _ _ Hsd exap_sd) as ->.
  exists t, G, Ω, l, Ω', Dstep, Ω0', t0, Ωc, F, A1, t5, B. split_and!; done.
Qed.
