(** * lem:preservation-le, carrying the continuation: examples

    Labels. "complete application": [le_carry_rename] or [le_carry]
    ([Results.LECarry], [Results.LEWeaken]) applied at an actual
    [BasicStep] at the composed context [E_out ∘ (let x = E' in e₂)] and the
    actual valid, clause-complete T-Let of [let x = E'[r] in e₂], every
    hypothesis discharged ([WfDecl], [SinglyBoundAgainst] of the [let],
    [Grounded] at the whole expression); the renaming [k] pinned by
    [step_ren_unique] against the step's own [L], [L_f] or [R], [R_f]; the
    existential [mid], [D₁], [D₂] pinned by the T-Let's tree. "component": a
    result lemma of [Results.LEKeyRestrict] ([CRootOK_of_fresh]) applied
    alone; "predicate-only": a computed fact, no theorem applied. [FD = []]
    except item 6 ([FDh]).

    1. [exlc_atom] (complete application, [le_carry_rename]; witness
       [exls_troot]/[exls_step] of [Examples.PreservationLS]: [let z : tT =
       (letloc L_T^{R_T} = start R_T Tree in …) in letloc L₂^{R₂} = start R₂ P
       in let q = MkP L₂^{R₂} in z], [E_out = E' = □]): [k = SR_atom L_T L_f];
       the continued subject is exactly [e₂ = exlv_k3]; root environments
       [Γ[z ↦ tT]], [Σ ∪ {L_b^{R_b}}], [C] unchanged, the input
       [sr_alctx k] of [D₁]'s output [mid = exls_Ω2] (pinned), whose [N] is
       [∅] while the T-Let's input [N] is [{L_P^{R_P}}] (a nontrivial
       intermediate state); in the renamed input [L_T^{R_T}] leaves [U] and
       [L_f^{R_T}] enters, and [A(R_T)]'s family has root atom [L_f]; the
       continuation's [start R₂] reads [R₂.ε] ([MustAgree], an actual read),
       carried to the renamed tree.
    2. [exlc_identity] (complete application; [tBz]/[exdr_step], the actual
       D-DataConstructor under [let z = □ in eBw]): [k = SR_id], the renamed
       tree is [tBw] itself, its conclusion [tBw]'s, [MustAgree] unchanged.
    3. [exlc_region] (complete application; [exlr_troot]/[exlr_stepB] of
       [Examples.PreservationLR], the actual D-LetRegion of the first
       subject [letregion R : P in …]): [k = SR_region R R_f],
       [Θ'' = Θ[R_f ↦ P]] ([R_f ∉ dom Θ]), the renamed tree is
       [ww_tree Θ'' (subst_reg_tree R R_f exlv_tk)], valid and
       clause-complete, concluded at [Θ''] with subject [e₂]; the
       continuation's read of [R₂.ε] carried.
    4. [exlc_local_region] (complete application; new T-Let [exlc_troot]:
       [let z : tT = exls_e in letregion R_U : P in z], under
       [E_out = let x : tT = □ in L₂^{R₂}], the actual D-LetLoc-Start
       [exlc_step] at [E_out ∘ (let z = □ in e₂)]): the continuation binds
       the local region [R_U]; [k = SR_atom L_T L_f]; the renamed
       continuation is valid at the T-Let's [mid] (renamed), its root rule
       the action's image of [RLetRegion], its body node [[0]] a T-Var.
    5. [exlc_weaken] (complete application, [le_carry], at [exls_troot]):
       [fa = [L_f]], [fr = []], [Σ₁ = Σ ∪ {L_f^{R_T}} ⊋ Σ],
       [C₁ = C[L_f^{R_T} ↦ start R_T Tree] ⊋ C] (the entry the actual inner
       package adds, [exls_main]), below the continuation's [letloc L₂]; the
       T-App restriction on [D₂] discharged (no T-App node,
       [exlc_tk_noapp]); the weakened renamed tree is valid,
       clause-complete, concluded at [Σ₁ ∪ {L_b^{R_b}}] and [C₁], keeps the
       read of [R₂.ε] and the node [[0; 0]].
    6. [exlc_tapp] (component: [CRootOK_of_fresh]; [tapp_h] of
       [Examples.ResultRoot], output [Tree @ L_o^{R_o.(MkBox,1)}]): an added
       [after] entry whose predecessor is the output itself satisfies
       [TAppNoPred], and [CRootOK] follows; an added [after] entry whose
       predecessor is the family's non-root position
       [L_o^{R_o.(MkBox,1).(Node,1)}] satisfies every other hypothesis of
       [CRootOK_of_fresh] (its key's atom off the root's [C] and subject),
       while [TAppNoPred] and [CRootOK] (at the T-App node's [NoPred]) both
       fail.
    7. [exlc_outer_name] (step relation; with item 4's data): [L₂] occurs
       only in [E_out]. Fresh for the [let] alone, where a D-LetLoc-Start
       picking it exists, it is not [FreshForTransition] at the actual
       context and no step of the redex there binds it; [L_f] is.

    Gaps.
    - The weakening (item 5) uses [le_carry] only at the vacuous T-App
      case; the T-App restriction at an actual T-App node (item 6) is a
      component application at a standalone call, not inside a [let]'s
      continuation, and no [le_carry] application has a T-App node.
    - Item 5's [Σ₁]: the actual inner package of [exls_main] leaves [Σ]
      unchanged; the extra member [L_f^{R_T}] is chosen here (it satisfies
      rp:local) to exercise [Σ ⊊ Σ₁]. [C₁] is the package's own.
    - Item 5 reads the weakened tree at its root only: the node-level [C]
      below the [letloc] (the overlay of [C₁] on the node's own entries) is
      not computed.
    - The local region (item 4) is carried by an atom renaming; no region
      renaming of a continuation that binds its own region is built, so the
      "[Θ''] extended by the [letregion]s above" reading is not exercised.
    - Item 4/7's whole expression is not typed: [E_out]'s body [L₂^{R₂}]
      (an unstarted region) has no derivation and no configuration
      ([CfgWF]) is built; [le_carry_rename] reads only the inner T-Let, its
      step and [Grounded] at the whole expression.
    - Item 3's continuation stands entirely at [R₂], so [sr_pos] moves none
      of its positions; [W] is not read concretely anywhere (only
      [MustAgree], through the continuation's own reads). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare Flow Chains Traces Results.Traces
  AtomMap Results.AtomMap RegionMap Results.RegionMap Results.WorldWeaken Results.TransportDefs Results.Weaken
  Results.LSBridge Results.LEScope Results.LECarry Results.LEKeyRestrict Results.LEWeaken
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot
  Examples.PreservationLV Examples.PreservationLS Examples.PreservationLR.

(** ** 1. An atom renaming at a D-LetLoc-Start contraction *)

(** The step at the let's context: [E_out = □], [E' = □]. *)
Lemma exlc_ls_step :
  BasicStep DD [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e
    exls_Θ exlv_S exls_M' exls_r.
Proof. exact exls_step. Qed.

Lemma exlc_ls_sb : SinglyBoundAgainst (ELet exlv_z tT (fill CHole exls_e) exlv_k3) [] (b_atom bN) (b_reg bN).
Proof. sb_ok. Qed.

Lemma exlc_ls_gr : Grounded (MkTyCtx ∅ exlv_Σ exls_C) exls_Ω exls_M (fill CHole (ELet exlv_z tT (fill CHole exls_e) exlv_k3)) [].
Proof. apply exls_grounded; by_decide. Qed.

(** The step's renaming, read off the step: [L_T ↦ L_f]. *)
Lemma exlc_ls_ren :
  StepRenOf [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exls_M' exls_r
    (SR_atom LT LF).
Proof.
  split; [done|]. exists (MkPos RT []), (LStart RT Tree), exls_k, (cTree 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|exact exls_freshF].
Qed.

(** The continuation's [start R₂] reads [R₂.ε] (its own read): an actual
    read of [e₂]. *)
Lemma exlc_ma_tk : MustAgree DD exls_tk (MkPos exlv_R2 []).
Proof.
  unfold exls_tk, exlv_k3. cbn [MustAgree lrule rule_name]. left.
  unfold OwnRead, own_block. cbn [lrule lconcl ej_e]. apply elem_of_cons. by left.
Qed.

Lemma exlc_lF_U : lF ∈ am_locset (repl LT LF) exls_U2.
Proof. unfold am_locset. apply elem_of_map. exists lT. split; [reflexivity|]. unfold exls_U2, exls_U1. set_solver. Qed.

Lemma exlc_lT_U : lT ∉ am_locset (repl LT LF) exls_U2.
Proof.
  unfold am_locset. rewrite elem_of_map. intros (y & Hy & Hin). unfold exls_U2, exls_U1, exlv_U in Hin. set_unfold in Hin.
  destruct Hin as [[-> | ->] | ->]; revert Hy; unfold am_loc, repl; cbn; repeat case_decide; congruence.
Qed.

Example exlc_atom :
  (* the renaming is the step's own *)
  (∀ k, StepRenOf [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exls_M' exls_r k →
     k = SR_atom LT LF) ∧
  (* the T-Let's intermediate state is not its input *)
  ac_N exls_Ω = {[lP]} ∧ ac_N exls_Ω2 = ∅ ∧
  (* the renamed continuation: subject e₂, Γ[z ↦ tT], Σ ∪ {L_b}, C unchanged, input sr_alctx of D₁'s output *)
  TValid DD [] (sr_tree (SR_atom LT LF) exls_Θ exls_tk) ∧ ClauseComplete (sr_tree (SR_atom LT LF) exls_Θ exls_tk) ∧
  tconcl (sr_tree (SR_atom LT LF) exls_Θ exls_tk) =
    JExp (MkEJ exls_Θ (MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exls_C) (sr_alctx (SR_atom LT LF) exls_Ω2)
      exlv_k3 tT (sr_alctx (SR_atom LT LF) exls_Ωd)) ∧
  (* the renamed input: L_T's location becomes L_f's, in U and in A's family *)
  lT ∈ ac_U exls_Ω2 ∧ lF ∈ ac_U (sr_alctx (SR_atom LT LF) exls_Ω2) ∧ lT ∉ ac_U (sr_alctx (SR_atom LT LF) exls_Ω2) ∧
  ac_N (sr_alctx (SR_atom LT LF) exls_Ω2) = ∅ ∧
  exls_AS !! RT = Some (Started (fam_const DD Tree LT)) ∧
  (∃ F, ac_A (sr_alctx (SR_atom LT LF) exls_Ω2) !! RT = Some (Started F) ∧ F [] = Some LF) ∧
  (* an actual read of the continuation, carried *)
  MustAgree DD exls_tk (MkPos exlv_R2 []) ∧ MustAgree DD (sr_tree (SR_atom LT LF) exls_Θ exls_tk) (MkPos exlv_R2 []).
Proof.
  destruct (le_carry_rename DD [] DD_wf exls_Θ exlv_S exls_M CHole exlv_z tT CHole exls_e exlv_k3 exls_Θ exlv_S exls_M'
    exls_r ∅ exlv_Σ exls_C exls_Ω tT exls_Ωd exls_troot (b_atom bN) (b_reg bN) exlc_ls_step exls_valid_troot
    exls_cc_troot eq_refl exlc_ls_sb exlc_ls_gr)
    as (k & mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & Hk & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hv & Hcc & Hc & HW & HWa
        & HF & HMA & HN & Hlab).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ls_ren) as ->.
  unfold exls_troot in HD. injection HD; intros; subst mid D1 D2.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *.
  split_and!.
  - intros k' Hk'. exact (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk' exlc_ls_ren).
  - reflexivity.
  - reflexivity.
  - exact Hv.
  - exact Hcc.
  - rewrite Hc. reflexivity.
  - unfold exls_Ω2, exls_U2, exls_U1. cbn [ac_U]. set_solver.
  - exact exlc_lF_U.
  - exact exlc_lT_U.
  - reflexivity.
  - exact exls_AS_RT.
  - eexists. split.
    + unfold sr_alctx, sr_aenv, am_aenv. cbn [ac_A exls_Ω2]. rewrite lookup_fmap, exls_AS_RT. reflexivity.
    + unfold am_fam. assert (H0 : fam_const DD Tree LT [] = Some LT) by (apply fam_const_Some; split; [done|constructor]).
      rewrite H0. reflexivity.
  - exact exlc_ma_tk.
  - apply HMA. exists (MkPos exlv_R2 []). split; [reflexivity|exact exlc_ma_tk].
Qed.

(** ** 2. The identity renaming at a D-DataConstructor contraction *)

Lemma exlc_dc_sb :
  SinglyBoundAgainst (ELet vzB (MkLTy Tree lc3) (fill CHole (EData Leaf lc3 [])) eBw) [] (b_atom exdr_bO) (b_reg exdr_bO).
Proof. by_decide. Qed.

Lemma exlc_dc_ren :
  StepRenOf [] Θh St4 M4 (ctx_comp CHole (CLet vzB (MkLTy Tree lc3) CHole eBw)) (EData Leaf lc3 []) Θh M4
    (EVal (VLoc lc3)) SR_id.
Proof. split_and!; [done|by intros ???|by intros ???]. Qed.

Example exlc_identity :
  (∀ k, StepRenOf [] Θh St4 M4 (ctx_comp CHole (CLet vzB (MkLTy Tree lc3) CHole eBw)) (EData Leaf lc3 []) Θh M4
          (EVal (VLoc lc3)) k → k = SR_id) ∧
  sr_tree SR_id Θh tBw = tBw ∧ sr_alctx SR_id ΩBz = ΩBz ∧ sr_lty SR_id tBx = tBx ∧
  lc3 ∈ ac_N ΩB0 ∧ lc3 ∉ ac_N ΩBz ∧
  TValid DD [] (sr_tree SR_id Θh tBw) ∧ ClauseComplete (sr_tree SR_id Θh tBw) ∧
  tconcl (sr_tree SR_id Θh tBw) = JExp (MkEJ Θh (MkTyCtx ΓBz ΣBz CBr) ΩBz eBw tBx ΩBe) ∧
  (∀ q, MustAgree DD (sr_tree SR_id Θh tBw) q ↔ MustAgree DD tBw q).
Proof.
  destruct (le_carry_rename DD [] DD_wf Θh St4 M4 CHole vzB (MkLTy Tree lc3) CHole (EData Leaf lc3 []) eBw Θh S4'' M4
    (EVal (VLoc lc3)) ∅ ΣB0 CBr ΩB0 tBx ΩBe tBz (b_atom exdr_bO) (b_reg exdr_bO) exdr_step valid_tBz cc_tBz eq_refl
    exlc_dc_sb exdr_grounded)
    as (k & mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & Hk & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hv & Hcc & Hc & HW & HWa
        & HF & HMA & HN & Hlab).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_dc_ren) as ->.
  unfold tBz in HD. injection HD; intros; subst mid D1 D2.
  unfold tBw in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold tBw in *.
  split_and!.
  - intros k' Hk'. exact (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk' exlc_dc_ren).
  - reflexivity.
  - by destruct ΩBz.
  - reflexivity.
  - cbn. unfold NB0. set_solver.
  - cbn. unfold NBz. set_solver.
  - exact Hv.
  - exact Hcc.
  - rewrite Hc. reflexivity.
  - intros q. rewrite HMA. split; [intros (q' & -> & H); exact H|intros H; by exists q].
Qed.

(** ** 3. A region renaming at a D-LetRegion contraction *)

Lemma exlc_lr_sb : SinglyBoundAgainst (ELet exlv_z tT (fill CHole exlr_eB) exlv_k3) [] (b_atom bN) (b_reg bN).
Proof. sb_ok. Qed.

Lemma exlc_lr_gr : Grounded (MkTyCtx exlv_Γ3 exlv_Σ ∅) exlv_Ω3 exlv_M (fill CHole (ELet exlv_z tT (fill CHole exlr_eB) exlv_k3)) [].
Proof. apply exlv_grounded; [apply exlv_ΓOk_one|exact exlv_AOk_A2|intros _; by_decide]. Qed.

Lemma exlc_lr_ren :
  StepRenOf [] exlv_Θ exlv_S exlv_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exlr_eB (<[Rfr := P]> exlv_Θ)
    exlv_M (region_rename Rr Rfr exlr_eN) (SR_region Rr Rfr).
Proof. exists P, exlr_eN. split_and!; [reflexivity|reflexivity|reflexivity|exact exlr_freshB]. Qed.

Example exlc_region :
  (∀ k, StepRenOf [] exlv_Θ exlv_S exlv_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exlr_eB (<[Rfr := P]> exlv_Θ)
          exlv_M (region_rename Rr Rfr exlr_eN) k → k = SR_region Rr Rfr) ∧
  sr_tree (SR_region Rr Rfr) (<[Rfr := P]> exlv_Θ) exlv_tk =
    ww_tree (<[Rfr := P]> exlv_Θ) (subst_reg_tree Rr Rfr exlv_tk) ∧
  exlv_Θ !! Rfr = None ∧
  TValid DD [] (sr_tree (SR_region Rr Rfr) (<[Rfr := P]> exlv_Θ) exlv_tk) ∧
  ClauseComplete (sr_tree (SR_region Rr Rfr) (<[Rfr := P]> exlv_Θ) exlv_tk) ∧
  tconcl (sr_tree (SR_region Rr Rfr) (<[Rfr := P]> exlv_Θ) exlv_tk) =
    JExp (MkEJ (<[Rfr := P]> exlv_Θ) (MkTyCtx (<[exlv_z := tT]> exlv_Γ3) (exlv_Σ ∪ {[lr Lb]}) ∅)
      (sr_alctx (SR_region Rr Rfr) exlv_Ω3) exlv_k3 tT (sr_alctx (SR_region Rr Rfr) exlv_Ωd)) ∧
  MustAgree DD (sr_tree (SR_region Rr Rfr) (<[Rfr := P]> exlv_Θ) exlv_tk) (MkPos exlv_R2 []).
Proof.
  destruct (le_carry_rename DD [] DD_wf exlv_Θ exlv_S exlv_M CHole exlv_z tT CHole exlr_eB exlv_k3 (<[Rfr := P]> exlv_Θ)
    exlv_S exlv_M (region_rename Rr Rfr exlr_eN) exlv_Γ3 exlv_Σ ∅ exlv_Ω3 tT exlv_Ωd exlr_troot (b_atom bN) (b_reg bN)
    exlr_stepB exlr_valid_troot exlr_cc_troot eq_refl exlc_lr_sb exlc_lr_gr)
    as (k & mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & Hk & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hv & Hcc & Hc & HW & HWa
        & HF & HMA & HN & Hlab).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_lr_ren) as ->.
  unfold exlr_troot in HD. injection HD; intros; subst mid D1 D2.
  unfold exlv_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exlv_tk in *.
  assert (Hma : MustAgree DD exlv_tk (MkPos exlv_R2 [])).
  { unfold exlv_tk, exlv_k3. cbn [MustAgree lrule rule_name]. left.
    unfold OwnRead, own_block. cbn [lrule lconcl ej_e]. apply elem_of_cons. by left. }
  split_and!.
  - intros k' Hk'. exact (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk' exlc_lr_ren).
  - reflexivity.
  - reflexivity.
  - exact Hv.
  - exact Hcc.
  - rewrite Hc. reflexivity.
  - apply HMA. exists (MkPos exlv_R2 []). split; [reflexivity|exact Hma].
Qed.

(** ** 4 and 7. A continuation with a local region, under a surrounding context naming [L₂]

    [let x : tT = (let z : tT = exls_e in letregion R_U : P in z) in L₂^{R₂}]:
    the inner [let] is the T-Let; [E_out = let x : tT = □ in L₂^{R₂}]
    holds the only occurrence of [L₂]. *)

Notation exlc_RU := (MkRegion 420).

Definition exlc_e2 : Expr := ELetRegion exlc_RU P (EVal (VVar exlv_z)).
Definition exlc_Eout : Ctx := CLet exlv_x tT CHole (EVal (VLoc exlv_l2)).
Definition exlc_E : Ctx := ctx_comp exlc_Eout (CLet exlv_z tT CHole exlc_e2).

Definition exlc_AU : AEnv := <[exlc_RU := Unstarted]> exls_AS.
Definition exlc_ΩU : AlCtx := MkAlCtx exlc_AU ∅ exls_U2.
Definition exlc_tbody : rtree TLabel :=
  leaf RVar (MkEJ (<[exlc_RU := P]> exls_Θ) exls_Gc exlc_ΩU (EVal (VVar exlv_z)) tT exlc_ΩU).
Definition exlc_tk : rtree TLabel :=
  RNode (MkTLabel (RLetRegion exlc_AU exls_U2) (JExp (MkEJ exls_Θ exls_Gc exls_Ω2 exlc_e2 tT exls_Ω2))) [exlc_tbody].
Definition exlc_troot : rtree TLabel :=
  RNode (MkTLabel (RLet exls_Ω2) (JExp (MkEJ exls_Θ exls_G exls_Ω (ELet exlv_z tT exls_e exlc_e2) tT exls_Ω2)))
    [exls_tstep; exlc_tk].

Lemma exlc_AS_RU : exls_AS !! exlc_RU = None.
Proof. reflexivity. Qed.

Lemma exlc_AFresh_RU : AFresh (NRegion exlc_RU) exls_AS.
Proof.
  intros (R & s & HR & [H|H]).
  - injection H as <-. by rewrite exlc_AS_RU in HR.
  - destruct s as [|F]; [done|]. destruct H as (π & L & _ & [=]).
Qed.

Lemma exlc_filter_U2 : filter (λ x, pos_region (loc_pos x) ≠ exlc_RU) exls_U2 = exls_U2.
Proof.
  apply set_eq. intros x. rewrite elem_of_filter. split; [tauto|]. intros Hx. split; [|done].
  unfold exls_U2, exls_U1, exlv_U in Hx. set_unfold in Hx. by destruct Hx as [[-> | ->] | ->].
Qed.

Lemma exlc_valid_tbody : TValid DD [] exlc_tbody.
Proof. unfold exlc_tbody, exls_Gc. exlv_var. Qed.


Lemma exlc_valid_tk : TValid DD [] exlc_tk.
Proof.
  apply adequacy_LetRegion. split.
  - unfold Rule_LetRegion, exlc_e2. cbn [ej_e]. split_and!.
    + reflexivity.
    + unfold FreshCtx, exls_Gc, exls_Ω2. cbn [tc_G tc_S tc_C ac_A ac_N ac_U].
      split_and!; [fresh_lists|fresh_lists|
        apply Fresh_cenv_iff; intros l le Hx; unfold exls_C in Hx; map_cases Hx; split; by_decide|exact exlc_AFresh_RU|exls_fresh_set|exls_fresh_set].
    + discriminate.
    + intros x Hx. set_solver.
    + intros x Hx _. unfold exls_U2, exls_U1, exlv_U in Hx. set_unfold in Hx. by destruct Hx as [[-> | ->] | ->].
    + unfold a_remove, exlc_AU. rewrite delete_insert by exact exlc_AS_RU. done.
    + symmetry. exact exlc_filter_U2.
  - exists exlc_tbody. split_and!; [done|exact exlc_valid_tbody|]. simpl. unfold a_insert. rewrite exlc_AS_RU.
    split_and!; try done.
Qed.
Lemma exlc_valid_troot : TValid DD [] exlc_troot.
Proof.
  unfold exlc_troot, exls_G. apply adequacy_Let. eexists _, _.
  split_and!; [done|exact exls_valid_tstep|exact exlc_valid_tk|eprem|eprem].
Qed.

Lemma exlc_cc_troot : ClauseComplete exlc_troot.
Proof.
  unfold exlc_troot, exlc_tk, exlc_tbody, exls_tstep, exls_tlet1, exls_tlet2, exls_tleaf, exls_tmkp, exls_tval, leaf.
  exlv_cc_tac.
Qed.

(** The step at the composed context: [L_f] is fresh for the whole
    expression, [E_out] included. *)
Lemma exlc_freshF : FreshForTransition exls_Θ exlv_S exls_M exlc_E exls_e [] (NAtom LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exls_fresh_M in H as [? _]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma exlc_step : BasicStep DD [] exls_Θ exlv_S exls_M exlc_E exls_e exls_Θ exlv_S exls_M' exls_r.
Proof. rewrite <-exls_r_eq. apply D_Start; [reflexivity|exact zero_Tree|exact exlc_freshF]. Qed.

Lemma exlc_sb : SinglyBoundAgainst (ELet exlv_z tT (fill CHole exls_e) exlc_e2) [] (b_atom bN) (b_reg bN).
Proof. sb_ok. Qed.

Lemma exlc_gr : Grounded (MkTyCtx ∅ exlv_Σ exls_C) exls_Ω exls_M (fill exlc_Eout (ELet exlv_z tT (fill CHole exls_e) exlc_e2)) [].
Proof. apply exls_grounded; by_decide. Qed.

Lemma exlc_ren : StepRenOf [] exls_Θ exlv_S exls_M exlc_E exls_e exls_Θ exls_M' exls_r (SR_atom LT LF).
Proof.
  split; [done|]. exists (MkPos RT []), (LStart RT Tree), exls_k, (cTree 0 0).
  split_and!; [reflexivity|reflexivity|reflexivity|exact exlc_freshF].
Qed.

Example exlc_local_region :
  exlc_E ≠ CLet exlv_z tT CHole exlc_e2 ∧
  NRegion exlc_RU ∈ expr_binders exlc_e2 ∧
  (∀ k, StepRenOf [] exls_Θ exlv_S exls_M exlc_E exls_e exls_Θ exls_M' exls_r k → k = SR_atom LT LF) ∧
  ac_N exls_Ω = {[lP]} ∧ ac_N exls_Ω2 = ∅ ∧
  TValid DD [] (sr_tree (SR_atom LT LF) exls_Θ exlc_tk) ∧ ClauseComplete (sr_tree (SR_atom LT LF) exls_Θ exlc_tk) ∧
  tconcl (sr_tree (SR_atom LT LF) exls_Θ exlc_tk) =
    JExp (MkEJ exls_Θ exls_Gc (sr_alctx (SR_atom LT LF) exls_Ω2) exlc_e2 tT (sr_alctx (SR_atom LT LF) exls_Ω2)) ∧
  lF ∈ ac_U (sr_alctx (SR_atom LT LF) exls_Ω2) ∧ lT ∉ ac_U (sr_alctx (SR_atom LT LF) exls_Ω2) ∧
  (* the local region's body node, read below the letregion *)
  IsNode (sr_tree (SR_atom LT LF) exls_Θ exlc_tk) [0] ∧
  (∃ lab, label_at (sr_tree (SR_atom LT LF) exls_Θ exlc_tk) [] = Some lab ∧
     lrule lab = RLetRegion (am_aenv (repl LT LF) exlc_AU) (am_locset (repl LT LF) exls_U2)) ∧
  (∃ lab, label_at (sr_tree (SR_atom LT LF) exls_Θ exlc_tk) [0] = Some lab ∧ lrule lab = RVar).
Proof.
  destruct (le_carry_rename DD [] DD_wf exls_Θ exlv_S exls_M exlc_Eout exlv_z tT CHole exls_e exlc_e2 exls_Θ exlv_S
    exls_M' exls_r ∅ exlv_Σ exls_C exls_Ω tT exls_Ω2 exlc_troot (b_atom bN) (b_reg bN) exlc_step exlc_valid_troot
    exlc_cc_troot eq_refl exlc_sb exlc_gr)
    as (k & mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & Hk & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hv & Hcc & Hc & HW & HWa
        & HF & HMA & HN & Hlab).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ren) as ->.
  unfold exlc_troot in HD. injection HD; intros; subst mid D1 D2.
  unfold exlc_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exlc_tk in *.
  split_and!.
  - discriminate.
  - by_decide.
  - intros k' Hk'. exact (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk' exlc_ren).
  - reflexivity.
  - reflexivity.
  - exact Hv.
  - exact Hcc.
  - rewrite Hc. reflexivity.
  - exact exlc_lF_U.
  - exact exlc_lT_U.
  - apply HN. by eexists.
  - destruct (Hlab [] (rlabel exlc_tk) eq_refl) as (lab' & Hl' & Hr & _). exists lab'. split; [exact Hl'|]. rewrite Hr. reflexivity.
  - destruct (Hlab [0] (rlabel exlc_tbody) eq_refl) as (lab' & Hl' & Hr & _). exists lab'. split; [exact Hl'|]. rewrite Hr. reflexivity.
Qed.

(** Item 7: [L₂] occurs only in [E_out]. Fresh for the [let] alone (and a
    step at the [let]'s own context picks it), it is not fresh at the
    actual context, and no step of the redex there binds it. *)
Example exlc_outer_name :
  NAtom exlv_L2 ∈ expr_names (fill exlc_E exls_e) ∧
  NAtom exlv_L2 ∉ expr_names (ELet exlv_z tT exls_e exlc_e2) ∧
  NAtom exlv_L2 ∉ store_names exlv_S ∧ NAtom exlv_L2 ∉ menv_names exls_M ∧
  FreshForTransition exls_Θ exlv_S exls_M (CLet exlv_z tT CHole exlc_e2) exls_e [] (NAtom exlv_L2) ∧
  BasicStep DD [] exls_Θ exlv_S exls_M (CLet exlv_z tT CHole exlc_e2) exls_e exls_Θ exlv_S
    (<[MkLoc exlv_L2 (MkPos RT []) := cTree 0 0]> exls_M) (atom_rename LT exlv_L2 exls_k) ∧
  ¬ FreshForTransition exls_Θ exlv_S exls_M exlc_E exls_e [] (NAtom exlv_L2) ∧
  (∀ Θ' S' M' r', BasicStep DD [] exls_Θ exlv_S exls_M exlc_E exls_e Θ' S' M' r' →
     ∀ c, M' ≠ <[MkLoc exlv_L2 (MkPos RT []) := c]> exls_M) ∧
  FreshForTransition exls_Θ exlv_S exls_M exlc_E exls_e [] (NAtom LF).
Proof.
  assert (HM : NAtom exlv_L2 ∉ menv_names exls_M) by (intros H; by apply exls_fresh_M in H as [_ ?]).
  assert (Hf : FreshForTransition exls_Θ exlv_S exls_M (CLet exlv_z tT CHole exlc_e2) exls_e [] (NAtom exlv_L2)).
  { split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
    intros [H|[H|[H|H]]]; [revert H; by_decide|by apply HM|revert H; by_decide|revert H; by_decide]. }
  assert (Hnf : ¬ FreshForTransition exls_Θ exlv_S exls_M exlc_E exls_e [] (NAtom exlv_L2)).
  { intros [Hf' _]. apply Hf'. unfold transition_names. rewrite !elem_of_app. right. right. left. by_decide. }
  split_and!; [by_decide|by_decide|by_decide|exact HM|exact Hf| |exact Hnf| |exact exlc_freshF].
  - apply D_Start; [reflexivity|exact zero_Tree|exact Hf].
  - intros Θ' S' M' r' Hst c ->.
    destruct (StartStepOf_step DD [] exls_Θ exlv_S exls_M exlc_E LT RT Tree exls_k _ _ _ _ Hst)
      as (Lf' & c' & Hfr & _ & _ & _ & _ & HM' & _).
    assert (HN : exls_M !! MkLoc exlv_L2 (MkPos RT []) = None) by reflexivity.
    destruct (exls_pick_unique exls_M RT Lf' exlv_L2 c' c HN HM') as [-> _]. exact (Hnf Hfr).
Qed.

(** ** 5. Weakening: an added constraint entry at the freshened atom, below the continuation's [letloc] *)

(** The value restriction at a tree, node by node. *)
Lemma exlc_tapp_node C1 C lab ks :
  TAppNoPred DD C1 C (RNode lab []) → Forall (TAppNoPred DD C1 C) ks → TAppNoPred DD C1 C (RNode lab ks).
Proof.
  intros H0 Hks [|i p] lab' Hl; [exact (H0 [] lab' Hl)|].
  unfold label_at in Hl. cbn in Hl. destruct (ks !! i) as [k|] eqn:Hk; cbn in Hl; [|discriminate].
  rewrite Forall_lookup in Hks. exact (Hks i k Hk p lab' Hl).
Qed.

Lemma exlc_root_noapp C1 C lab : (∀ ts xs ef, lrule lab ≠ RApp ts xs ef) → TAppNoPred DD C1 C (RNode lab []).
Proof.
  intros H [|i p] lab' Hl; unfold label_at in Hl; simpl in Hl; [|discriminate]. injection Hl as <-.
  destruct lab as [r J]. destruct r; try exact I. exfalso. by eapply H.
Qed.

Lemma exlc_root_app C1 C ts xs ef Θn Gn Ωn fn locs args τo Ωn' :
  (∀ πc, PathOf DD (lty_ty τo) πc → πc ≠ [] →
     NoPred C1 C (MkLoc (loc_atom (lty_loc τo)) (pos_extend (loc_pos (lty_loc τo)) πc))) →
  TAppNoPred DD C1 C (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θn Gn Ωn (EApp fn locs args) τo Ωn'))) []).
Proof. intros H [|i p] lab' Hl; unfold label_at in Hl; simpl in Hl; [|discriminate]. injection Hl as <-. exact H. Qed.

Ltac exlc_noapp := repeat lazymatch goal with
  | |- TAppNoPred _ _ _ (RNode _ _) => apply exlc_tapp_node; [apply exlc_root_noapp; intros ??? [=]|]
  | |- Forall _ [] => apply Forall_nil_2
  | |- Forall _ (_ :: _) => apply Forall_cons_2
  end.

Lemma exlc_tk_noapp C1 C : TAppNoPred DD C1 C exls_tk.
Proof. unfold exls_tk, exls_tlk, exls_tdata, leaf. exlc_noapp. Qed.

Definition exlc_Σ1 : LocSet := exlv_Σ ∪ {[lF]}.
Definition exlc_C1 : CEnv := <[lF := LStart RT Tree]> exls_C.

Lemma exlc_C_lF : exls_C !! lF = None.
Proof. reflexivity. Qed.

Example exlc_weaken :
  lF ∈ exlc_Σ1 ∧ lF ∉ exlv_Σ ∧ exls_C ⊆ exlc_C1 ∧ exlc_C1 !! lF = Some (LStart RT Tree) ∧ exls_C !! lF = None ∧
  NAtom exlv_L2 ∈ expr_binders exlv_k3 ∧
  TValid DD [] (wk_tree (MkWk ∅ (exlc_Σ1 ∪ {[lr Lb]}) exlc_C1 ∅) (sr_tree (SR_atom LT LF) exls_Θ exls_tk)) ∧
  ClauseComplete (wk_tree (MkWk ∅ (exlc_Σ1 ∪ {[lr Lb]}) exlc_C1 ∅) (sr_tree (SR_atom LT LF) exls_Θ exls_tk)) ∧
  tconcl (wk_tree (MkWk ∅ (exlc_Σ1 ∪ {[lr Lb]}) exlc_C1 ∅) (sr_tree (SR_atom LT LF) exls_Θ exls_tk)) =
    JExp (MkEJ exls_Θ (MkTyCtx (<[exlv_z := tT]> ∅) (exlc_Σ1 ∪ {[lr Lb]}) exlc_C1) (sr_alctx (SR_atom LT LF) exls_Ω2)
      exlv_k3 tT (sr_alctx (SR_atom LT LF) exls_Ωd)) ∧
  MustAgree DD (wk_tree (MkWk ∅ (exlc_Σ1 ∪ {[lr Lb]}) exlc_C1 ∅) (sr_tree (SR_atom LT LF) exls_Θ exls_tk))
    (MkPos exlv_R2 []) ∧
  IsNode (wk_tree (MkWk ∅ (exlc_Σ1 ∪ {[lr Lb]}) exlc_C1 ∅) (sr_tree (SR_atom LT LF) exls_Θ exls_tk)) [0; 0].
Proof.
  destruct (le_carry DD [] DD_wf exls_Θ exlv_S exls_M CHole exlv_z tT CHole exls_e exlv_k3 exls_Θ exlv_S exls_M'
    exls_r ∅ exlv_Σ exls_C exls_Ω tT exls_Ωd exls_troot (b_atom bN) (b_reg bN) exlc_Σ1 exlc_C1 [LF] []
    exlc_ls_step exls_valid_troot exls_cc_troot eq_refl exlc_ls_sb exlc_ls_gr)
    as (k & mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & Hk & HD & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 & Hv & Hcc & Hc & HW & HWa
        & HF & HMA & HN).
  - intros a Ha. apply elem_of_list_singleton in Ha as ->. exact exls_freshF.
  - intros R HR. by apply elem_of_nil in HR.
  - unfold exlc_Σ1. set_solver.
  - intros l Hl Hn. unfold exlc_Σ1 in Hl. apply elem_of_union in Hl as [Hl| ->%elem_of_singleton]; [done|].
    split; [right; by apply elem_of_list_singleton|left; by_decide].
  - unfold exlc_C1. by apply insert_subseteq, exlc_C_lF.
  - intros kk le H1 H2. unfold exlc_C1 in H1. apply lookup_insert_Some in H1 as [[<- <-]|[_ H1]]; [|by rewrite H1 in H2].
    split_and!; [by apply elem_of_list_singleton|left; by_decide|].
    intros n Hn. cbn in Hn. apply elem_of_list_singleton in Hn as ->. split; [by intros a [=]|]. intros R [= <-]. left. by_decide.
  - intros D2 HD2. cbn in HD2. injection HD2 as <-. apply exlc_tk_noapp.
  - pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ls_ren) as ->.
    unfold exls_troot in HD. injection HD; intros; subst mid D1 D2.
    unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
    fold exls_tk in *.
    split_and!.
    + unfold exlc_Σ1. set_solver.
    + unfold exlv_Σ. intros H%elem_of_singleton. discriminate H.
    + unfold exlc_C1. by apply insert_subseteq, exlc_C_lF.
    + unfold exlc_C1. by rewrite lookup_insert.
    + exact exlc_C_lF.
    + by_decide.
    + exact Hv.
    + exact Hcc.
    + refine (eq_trans Hc _). reflexivity.
    + apply HMA. exists (MkPos exlv_R2 []). split; [reflexivity|exact exlc_ma_tk].
    + apply HN. by eexists.
Qed.

(** ** 6. The proper-descendant T-App restriction at an actual T-App node

    [tapp_h] ([Examples.ResultRoot]): [h(L_a, L_o^{R_o.(MkBox,1)})] with
    output [Tree @ L_o^{R_o.(MkBox,1)}], its family's one non-root
    position [L_o^{R_o.(MkBox,1).(Node,1)}]. *)

Notation exlc_lq := (MkLoc (MkAtom 430) (MkPos Ro [κB2])).
(** An added [after] entry whose predecessor is the output itself (the family's root). *)
Definition exlc_Cok : CEnv := {[exlc_lq := LAfter (MkLTy Tree lout)]}.
(** An added [after] entry whose predecessor is the family's non-root position. *)
Definition exlc_Cbad : CEnv := {[exlc_lq := LAfter (MkLTy P loutN)]}.

Lemma exlc_keys_fresh (C1 : CEnv) (le0 : LocExpr) :
  C1 = {[exlc_lq := le0]} →
  ∀ k le, C1 !! k = Some le → (∅ : CEnv) !! k = None →
    NAtom (loc_atom k) ∉ cenv_names (∅ : CEnv) ∧ NAtom (loc_atom k) ∉ expr_names main_h.
Proof.
  intros -> k le Hk _. apply lookup_singleton_Some in Hk as [<- _]. split; [|by_decide].
  change (cenv_names (∅ : CEnv)) with (@nil Name). apply not_elem_of_nil.
Qed.

Example exlc_tapp :
  (* positive: the restriction holds, and CRootOK follows *)
  TAppNoPred DD exlc_Cok ∅ tapp_h ∧ CRootOK DD exlc_Cok tapp_h ∧
  (* rejection: every other hypothesis of CRootOK_of_fresh holds, the restriction and CRootOK fail *)
  (∀ k le, exlc_Cbad !! k = Some le → (∅ : CEnv) !! k = None →
     NAtom (loc_atom k) ∉ cenv_names (∅ : CEnv) ∧ NAtom (loc_atom k) ∉ expr_names main_h) ∧
  le_source (LAfter (MkLTy P loutN)) = Some loutN ∧ PathOf DD Tree [κN1] ∧
  ¬ TAppNoPred DD exlc_Cbad ∅ tapp_h ∧ ¬ CRootOK DD exlc_Cbad tapp_h.
Proof.
  assert (Hok : TAppNoPred DD exlc_Cok ∅ tapp_h).
  { unfold tapp_h, main_h, leaf. apply exlc_tapp_node.
    - apply exlc_root_app. intros πc Hp Hne. apply paths_Tree in Hp as [->| ->]; [done|].
      intros k' le H1 _. unfold exlc_Cok in H1. apply lookup_singleton_Some in H1 as [<- <-]. cbn. discriminate.
    - exlc_noapp. }
  assert (Hbad : ¬ CRootOK DD exlc_Cbad tapp_h).
  { intros H. specialize (H [] _ eq_refl). unfold NodeCOK, tapp_h, main_h in H.
    cbn [rlabel lrule lconcl lty_ty lty_loc loc_atom loc_pos tc_C] in H.
    destruct H as [_ H]. destruct (H [κN1] PathOf_Tree_N1 ltac:(done)) as [_ Hn].
    by apply (Hn exlc_lq _ (lookup_singleton _ _) eq_refl). }
  split_and!.
  - exact Hok.
  - apply (CRootOK_of_fresh DD FDh tapp_h _ _ _ _ _ _ exlc_Cok valid_tapp_h eq_refl); [|exact Hok].
    apply (exlc_keys_fresh _ _ eq_refl).
  - apply (exlc_keys_fresh _ _ eq_refl).
  - reflexivity.
  - exact PathOf_Tree_N1.
  - intros Hnp. apply Hbad.
    apply (CRootOK_of_fresh DD FDh tapp_h _ _ _ _ _ _ exlc_Cbad valid_tapp_h eq_refl); [|exact Hnp].
    apply (exlc_keys_fresh _ _ eq_refl).
  - exact Hbad.
Qed.
