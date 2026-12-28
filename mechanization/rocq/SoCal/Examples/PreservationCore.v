(** * lem:preservation-core: examples

    Labels. "complete application": the recursive theorem
    ([lem_preservation_core], [lem_preservation_core_focus], so [core_ctx]
    and, at the hole, [core_hole]) applied with every hypothesis
    discharged: a fully discharged [PresHyps] at an actual valid,
    clause-complete derivation (an existing one from the let-layer
    examples [SoCal.Examples.LERemoval] to [SoCal.Examples.LEOuter], or
    one built here); [FunWorld] (vacuous at [FD = []], read off a
    configuration witness by [cfg_fun_trees] at [FD = [f]]); [MDef] of the
    bootstrap location; core:bound, core:callout and the freshness
    condition; the actual [BasicStep] at [E_out ∘ E]. The returned data
    [sd] is then identified with the known linked data ([core_out_meta]
    against an existing [StepMeta]; none of these steps is D-Case, so it
    is equality), and the conclusion is read. Nothing is assumed: no
    [Admitted], no axiom ([Print Assumptions]: closed). "component": a
    helper. "rejection": a contradiction test. "Vacuous": [N_tgt = ∅], so
    core:bound, core:callout and the freshness condition hold trivially.

    0. Components: [excore_fw_nil], [excore_bound_empty],
       [excore_callout_empty], [excore_fresh_empty], [excore_not_freshens]
       (an atom outside the linked data's [sd_atoms] is not freshened),
       [excore_sd_eq], [excore_cfg_boot], [excore_ls_boot],
       [excore_lr_boot], [excore_ren_keep], [excore_retarget] ([PresHyps]
       reads its target pair only through discharge).
    1. [excore_ls_let] (complete application, depth 1, vacuous): the
       D-LetLoc-Start T-Let [exls_troot] ([exle_hyps_ls]), outer
       [Q = {R₉}], the recursion's [Q′ = {R₂}]. Read: [sd = ls_sd L_T L_f
       R_T Tree], ρ = [L_T ↦ L_f]; the whole expression's [Step]; the
       focus [[0]] is [exls_tstep]; rp:pending pins
       [N'' = {L_P^{R_P}, L_f^{R_T}, L_f^{R_T.(Node,1)}}]; rp:aenv
       agreement at the restored key's root [R₂.ε].
    2. [excore_ls_nested] (complete application, depth 2, vacuous): the
       root T-Let [exsm_Droot] ([exlo_root_hyps], [Q = ∅]), [E = let x =
       (let z = □ in k3) in x], the actual step [exsm_stepO]. Replaces the
       manual [exlo_nested_package] ([SoCal.Examples.LEOuter]): the root
       restores [Q″ = ∅], the inner layer [Q′ = {R₂}]; focus [[0; 0]] is
       the redex node [exls_tstep]; the reduct's node there is valid with
       the reduct [exls_r] as subject; [N''] concretely two links deep.
    3. [excore_ls_hole_tgt] (complete application, depth 0, NONEMPTY
       target): the redex node [exls_tstep] ([exls_hyps],
       [E_out = let z = □ in k3], [Q = {R₉}], [p = [0]]) against
       [N_tgt = {L₂^{R₂}}], disjoint from [N = {L_P^{R_P}}]; core:bound,
       core:callout and freshness are discharged by deciding [L₂ ∉ ab e],
       [app_outs e = []], [L₂ ∉ sd_atoms = [L_f]] (no member triggers
       them). Read: rp:settled against the renamed target ([L₂^{R₂}] is
       its own image; it is not in [N'']); and why the freshness
       hypothesis is needed: [L_f] is freshened, [L_f^{R_T} ∈ N''], so no
       discharge against [{L_f^{R_T}}] holds.
       [excore_reject_bound_root] (rejection): the same target fails
       core:bound one layer up ([L₂] is bound by [k3]'s [letloc], the root's
       [N_o = ∅]).
    4. [excore_ls_let_tgt] (complete application, depth 1, NONEMPTY
       target): [exle_hyps_ls] retargeted to [N_tgt = {L_b^{R_b}}]
       ([excore_hyps_tB], discharge re-proved). [core_conditions_let]
       applied concretely at [exls_troot]: [mid] is the tree's own
       [exls_Ω2] and both conditions hold at [exls_e] against it. Read:
       rp:settled, [N'' ∩ ρ(N_tgt) = ∅], [L_b^{R_b} ∉ N''].
    5. [excore_lr_let] (complete application, depth 1, vacuous):
       D-LetRegion at [exlr_troot] ([exrc_lr_hyps], [Q = {R₉}],
       [Q′ = {R₂}]). Read: [sd = lr_sd R R_f], [sd_QB = sd_regions = [R_f]],
       [Θ'' = Θ[R_f ↦ P]] extending [Θ] (rp:theta), every member of the
       returned [𝒱] a root of [R_f] (rp:outputs (a)) and a consumable of the
       typed reduct (rp:typing), focus [[0]] the letregion node [exlr_tB].
    6. [excore_dc_let] (complete application, depth 1, vacuous):
       D-DataConstructor [Leaf Lc3^ρB] under [let z = □ in eBw] at [tBz]
       ([exle_hz], the actual [exdr_step]). Read: [sd = dc_sd Lc3^ρB],
       [sd_wdest = Some Lc3^ρB]; the package's rp:forward at that
       destination is the step's own appended event
       [S''[3] = (ρB[2], Leaf)], [|S| = 3], with [M(Lc3^ρB) = ⟨2⟩(⟨1⟩)];
       focus [[0]] is [tBleaf]; rp:pending pins [N'' = N_o = NBz], which
       drops the written [Lc3^ρB ∈ NB0].
    7. D-App, the dispatcher's call path, [FD = [f]] ([excore_fw_f] from
       [ex_cfgwf_f], [excore_ap_boot] from the configuration witness):
       - [excore_ap_hole] (complete application, depth 0, vacuous):
         [aphyps_pres (exap_ap_hyps {R_f})], [E_out = let x = □ in x],
         [Q = {R_f}] (unstarted at the root input). Read:
         [sd = dapp_sd L_b^{R_b} Tree []], [sd_callOut = Some L_b^{R_b}],
         ρ = id, the focus is [D_step = tmain], and the cone clause
         instantiated at the call output with [ΩB = Ω₀].
       - [excore_reject_callout_ap] (rejection): [app_outs = [L_b]], and a
         target on [L_b] fails core:callout (T-App's [N_o = ∅]).
       - [excore_adq_subj], [excore_adq_e], [excore_ap_root_hyps]
         (components): a new [PresHyps] at the root T-Let [exap_tlet]
         ([let x = f [L_b^{R_b}] () in x], [E_out = □], [Q = ∅], [p = ε]),
         every field from [exap_cfg_at] and [exap_ap_hyps ∅].
       - [excore_ap_let] (complete application, depth 1, vacuous): the call
         reached through the recursion; [Q′ = ∅]; the package at the root
         with the exact reduct subject [let x = reduct_f in x]; focus
         [[0]] is [tmain].
    8. D-LetLoc-Advance-Tags with [FD = [f]] ([excore_fw_lv2],
       [excore_fw_lv2B] from [lem_initial_cfgwf] at the admitted programs):
       - [excore_lt_let] (complete application, depth 1, vacuous):
         [exlv2_main], whose continuation holds the call
         [f [L_w^{ρ₂}] ()] ([app_outs = [L_w]]). Read: [sd = exlv2_sd],
         ρ = [L₁ ↦ L_F], row [PR_Tags L_F ρ₁], focus [[0]] [exlv2_ttags].
       - [excore_reject_callout_lv2] (rejection): a target on [L_w] fails
         core:callout (the root's [N_o = ∅]).
       - [excore_lt_nested] (complete application, depth 2, vacuous):
         [exlv2_mainB] with [E = let x = (let u = □ in u) in e₂]; the step
         at that context is built here ([excore_lv2_stepB]); focus [[0; 0]]
         is [exlv2_ttags]; the reduct's node there is valid; [PendUp] of row
         [PR_Tags L_F ρ₁] at the actual node against [N''].
    9. [excore_bound_vacuous] (component) and [excore_bound_vacuous_ls]:
       under [PresHyps], core:bound holds iff no member of [N_tgt] is on an
       atom [e] binds ([core_bound_excl]); it constrains no member of any
       target that satisfies it.

    Gaps.
    - core:bound can never hold through a member it constrains (item 9:
      [bound_not_pending] puts no location of [N_o] on a bound atom). The
      nonempty targets of items 3 and 4 satisfy both conditions with no
      member triggering them.
    - core:callout with a triggering member (a target location on a call's
      output atom that is still pending in [N_o]) is not exhibited: in every
      available derivation with a call ([prog_f], [exlv2]) the root's [N_o]
      is empty, so such a target is rejected (items 7, 8 rejections). The
      transfer [core_conditions_let] is shown concretely (item 4) only for a
      target no member of which triggers it.
    - [𝒱 ≠ ∅] (item 5): [CoreOut] returns [𝒱] existentially; the examples
      read its bound ([𝒱 ⊆] roots of [R_f], [𝒱 ⊆] the typed reduct's
      consumables) but not that it is nonempty. Pinning it needs inverting
      the returned derivation down to the [MkP L^{R_f}] write plus a
      consumable-monotonicity lemma, which does not exist.
      [exlo_lr_package] ([SoCal.Examples.LEOuter]) (direct
      [lem_preservation_le]) has [𝒱 = {L^{R_f}}] at the same T-Let.
    - That [R₂] is restored at the outer input (item 1) is read only
      through rp:aenv agreement at [R₂.ε]; [CoreOut] returns the input
      [A''] existentially, so [a_restore {R₂} …] is not visible.
    - The cone clause (item 7) is instantiated at the call output but not
      evaluated (no [q] in the proper cone is exhibited).
    - No D-Case, D-Let-Val, D-LetLoc-Advance-Field or D-LetLoc-After step is
      run through the recursion here (the dispatcher's other cases). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs FinEnvs Results.FinEnvs Subst Resolve Results.Resolve Traversal
  Results.Traversal Results.VWFMeta Deriv Results.Deriv Chains Results.Chains Typing Results.Typing Coherent
  Results.Coherent Alloc Results.Alloc Admission Results.Admission Rename Dynamic Results.Dynamic StoreWF
  Results.AllocDomain Results.StoreWF Package Prepare Results.Prepare Flow Results.Flow Traces Results.Traces
  Results.OutputAtoms Results.ClaimFlow Results.Adequacy Results.MapFresh
  Effects KeyImage Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv
  Results.WorldWeaken Results.TransportDefs Results.Weaken Results.Inversion Results.TraceDom
  Results.Descent Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Results.PreservationLV
  Results.PreservationLS Results.PreservationLR Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge
  Results.LRBridge Results.CABridge Results.ChainWalk Results.DCStep Results.CtorOutEntry Results.ConstructorRestores
  Results.ClaimDescends Results.ConstructorClaimBelow Results.AncestryBound Results.AncestorClear Results.DCRoot
  Results.PreservationDC Results.LEScope Results.LECarry Results.LEWeaken
  Results.LERemoval Results.StepMeta Results.LELinked Results.PackageFocus Results.LEValue Results.ReductNames
  Results.LERestore Results.LEReconcile Results.ConeBlock Results.CallCone Results.LEKeyRestrict Results.TraceMap
  Results.TraceChain Results.LEInterface Results.LERestoreWF Results.LERebuild Results.PreservationLT
  Results.LEOuterStatic Results.LEOuterSingly Results.LEOuterAenv Results.LEOuter
  Results.InitCfg Results.DAppCfg Results.DAppPackage Results.ApRooted Results.PreservationAP
  Results.PendingOut Results.PairConditions Results.CoreHole Results.PreservationCore
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot Examples.PreservationDC
  Examples.PreservationLV Examples.PreservationLT Examples.PreservationLS Examples.PreservationLR Examples.LERemoval
  Examples.LECarry Examples.StepMeta Examples.DAppPackage Examples.LEReconcile Examples.PreservationLA Examples.LEValue
  Examples.LERebuild Examples.LEOuter Examples.StoreWF Examples.DAppCfg Examples.PreservationAP.

(** ** 0. Components *)

(** No declaration: the function world is vacuous. *)
Lemma excore_fw_nil DD' Θ : FunWorld DD' [] Θ.
Proof. intros fd Hfd. by apply elem_of_nil in Hfd. Qed.

(** The empty target set: core:bound, core:callout and the freshness
    condition hold vacuously. *)
Lemma excore_bound_empty e Ωo : CoreBound ∅ e Ωo.
Proof. intros x Hx. by apply elem_of_empty in Hx. Qed.

Lemma excore_callout_empty e Ωo : CoreCallout ∅ e Ωo.
Proof. intros x Hx. by apply elem_of_empty in Hx. Qed.

Lemma excore_fresh_empty {DD' FD Θ S M E r Θ' S' M' r'} :
  ∀ x, x ∈ (∅ : LocSet) → ¬ StepFreshens DD' FD Θ S M E r Θ' S' M' r' (loc_atom x).
Proof. intros x Hx. by apply elem_of_empty in Hx. Qed.

(** An atom outside the linked data's freshened atoms is not freshened. *)
Lemma excore_not_freshens {DD' FD Θ S M E r Θ' S' M' r' sd0 a} :
  StepMeta DD' FD Θ S M E r Θ' S' M' r' sd0 → a ∉ sd_atoms sd0 → ¬ StepFreshens DD' FD Θ S M E r Θ' S' M' r' a.
Proof. intros Hm Ha Hf. exact (Ha (step_freshens_all Hf Hm)). Qed.

(** The returned data is the known linked data, away from D-Case. *)
Lemma excore_sd_eq {DD' FD Θ S M E r Θ' S' M' r' sd sd0} :
  StepMeta DD' FD Θ S M E r Θ' S' M' r' sd → StepMeta DD' FD Θ S M E r Θ' S' M' r' sd0 →
  (∀ L, sd0 ≠ ca_sd L) → sd = sd0.
Proof.
  intros H1 H2 Hn. destruct (core_out_meta H1 H2) as [->|(L1 & L2 & -> & _ & _)]; [done|]. by destruct (Hn L1).
Qed.

(** The bootstrap binding of a configuration witness. *)
Lemma excore_cfg_boot {DD' FD b Θ S M e τ t G Ω l Ω'} :
  CfgWFAt DD' FD b Θ S M e τ t G Ω l Ω' → MDef DD' Θ M (loc_root (b_atom b) (b_reg b)).
Proof. intros (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.

(** ** 1. One let layer, nonempty outer Q and nonempty Q′: D-LetLoc-Start at [exls_troot] *)

Lemma excore_ls_boot : MDef DD exls_Θ exls_M (loc_root (b_atom bN) (b_reg bN)).
Proof. exists (cTree 0 0). apply MRes_exact; [exact (proj1 exls_mwf)|reflexivity]. Qed.

Lemma excore_ls_meta1 :
  StepMeta DD [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e exls_Θ exlv_S exls_M'
    exls_r (ls_sd LT LF RT Tree).
Proof. exact exsm_ls_meta. Qed.

Lemma excore_ls_not_case L : ls_sd LT LF RT Tree ≠ ca_sd L.
Proof. intros H. apply (f_equal sd_row) in H. discriminate H. Qed.

Theorem excore_ls_let :
  (* outer Q = {R₉}; the recursion's Q′ = {R₂} *)
  exlv_R9 ∈ exlv_Q ∧ le_Q (ac_A exls_Ω) exls_e exlv_k3 = exrb_Q2 ∧
  (* the whole expression's reduction *)
  Step DD [] (MkCfg exls_Θ exlv_S exls_M (fill CHole exle_e))
    (MkCfg exls_Θ exlv_S exls_M' (fill CHole (ELet exlv_z tT exls_r exlv_k3))) ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    (* the returned data is the D-LetLoc-Start step's own: ρ = L_T ↦ L_f *)
    StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
    sd_ren (ls_sd LT LF RT Tree) = sr_ren (SR_atom LT LF) ∧
    (* the package at D_step = exls_troot, the exact reduct subject *)
    ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* the focused nodes at [0]: D_step's is the actual redex node *)
    subtree_at exls_troot (ctx_addr (CLet exlv_z tT CHole exlv_k3)) = Some exls_tstep ∧
    (* rp:pending read concretely: N'' = {L_P^{R_P}, L_f^{R_T}, L_f^{R_T.(Node,1)}} *)
    (∀ x, x ∈ N'' ↔ x = MkLoc LP (MkPos RP []) ∨ x = MkLoc LF (MkPos RT []) ∨ x = MkLoc LF (MkPos RT [κN1])) ∧
    (* rp:aenv agreement at the restored key's root R₂.ε (a key of the T-Let's input) *)
    exls_A !! exlv_R2 = Some Unstarted ∧
    AgreeAt DD exls_Θ A''' (rn_aenv (sd_ren (ls_sd LT LF RT Tree)) (ac_A exls_Ωd)) (MkPos exlv_R2 []) ∧
    AOfSort DD exls_Θ A'' ∧ AOfSort DD exls_Θ A''' ∧ MWF DD exls_Θ exls_M' ∧ ClauseComplete D''.
Proof.
  destruct (lem_preservation_core_focus (E := CLet exlv_z tT CHole exlv_k3) (r := exls_e)
    (excore_fw_nil DD exls_Θ) excore_ls_boot exle_hyps_ls (excore_bound_empty _ _) (excore_callout_empty _ _)
    (proj1 excore_ls_meta1) excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm excore_ls_meta1 excore_ls_not_case) as ->.
  assert (E0 : subtree_at exls_troot [0] = Some exls_tstep) by reflexivity.
  cbn [ctx_addr] in HDB. rewrite E0 in HDB. injection HDB as <-.
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HagK & _).
  destruct exle_ls_absent as (HA2 & _).
  assert (HR2 : is_Some (ac_A exls_Ω !! exlv_R2)) by (change (ac_A exls_Ω) with exls_A; rewrite HA2; by eexists).
  split_and!.
  - unfold exlv_Q. by rewrite elem_of_singleton.
  - exact exle_Q_ls.
  - exact (proj1 (lem_preservation_core (E := CLet exlv_z tT CHole exlv_k3) (r := exls_e)
      (excore_fw_nil DD exls_Θ) excore_ls_boot exle_hyps_ls (excore_bound_empty _ _) (excore_callout_empty _ _)
      (proj1 excore_ls_meta1) excore_fresh_empty)).
  - exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!.
    + exact Hm.
    + exact (step_meta_ren _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_ls_meta exlc_ls_ren).
    + exact Hpkg.
    + exact E0.
    + exact (exlo_pend_start N'' HP2).
    + exact HA2.
    + exact (HagK exlv_R2 HR2).
    + exact HsA.
    + exact HsA3.
    + exact HMs.
    + exact Hcc.
Qed.

(** ** 2. Two let layers: the root T-Let [exsm_Droot], replacing the manual composition of
          [SoCal.Examples.LEOuter] *)

Theorem excore_ls_nested :
  ctx_depth exlo_Eroot = 2 ∧ ctx_addr exlo_Eroot = [0; 0] ∧
  (* the root restores nothing; the inner layer's Q′ = {R₂} *)
  le_Q (ac_A exls_Ω) exle_e (EVal (VVar exsm_x)) = ∅ ∧ le_Q (ac_A exls_Ω) exls_e exlv_k3 = exrb_Q2 ∧
  Step DD [] (MkCfg exls_Θ exlv_S exls_M (fill CHole (fill exlo_Eroot exls_e)))
    (MkCfg exls_Θ exlv_S exls_M' (fill CHole (fill exlo_Eroot exls_r))) ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'' DB'',
    StepMeta DD [] exls_Θ exlv_S exls_M exlo_Eroot exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
    ReductPackageAt DD [] bN exsm_Droot (MkEJ exls_Θ exls_G exls_Ω exlo_eroot tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exsm_x tT (ELet exlv_z tT exls_r exlv_k3) (EVal (VVar exsm_x))) CHole exlo_Eroot
      (ls_sd LT LF RT Tree) Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* the focus two links deep: the actual redex node, and the reduct's node there *)
    subtree_at exsm_Droot (ctx_addr exlo_Eroot) = Some exls_tstep ∧
    subtree_at D'' (ctx_addr exlo_Eroot) = Some DB'' ∧ TValid DD [] DB'' ∧
    (∃ ΩB2 tB2 ΩB2', tconcl DB'' = JExp (MkEJ exls_Θ (MkTyCtx ∅ Σ'' C'') ΩB2 exls_r tB2 ΩB2') ∧ ac_N ΩB2 = N'') ∧
    (* rp:pending two links deep, read concretely *)
    (∀ x, x ∈ N'' ↔ x = MkLoc LP (MkPos RP []) ∨ x = MkLoc LF (MkPos RT []) ∨ x = MkLoc LF (MkPos RT [κN1])) ∧
    AOfSort DD exls_Θ A'' ∧ AOfSort DD exls_Θ A''' ∧ ClauseComplete D''.
Proof.
  pose proof (lem_preservation_core (E := exlo_Eroot) (r := exls_e) (excore_fw_nil DD exls_Θ) excore_ls_boot
    exlo_root_hyps (excore_bound_empty _ _) (excore_callout_empty _ _) exsm_stepO excore_fresh_empty) as (Hstep & _).
  destruct (lem_preservation_core_focus (E := exlo_Eroot) (r := exls_e)
    (excore_fw_nil DD exls_Θ) excore_ls_boot exlo_root_hyps (excore_bound_empty _ _) (excore_callout_empty _ _)
    exsm_stepO excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm exsm_metaO excore_ls_not_case) as ->.
  assert (E0 : subtree_at exsm_Droot [0; 0] = Some exls_tstep) by reflexivity.
  cbn [ctx_addr] in HDB, HDB''. rewrite E0 in HDB. injection HDB as <-.
  split_and!; [reflexivity|reflexivity|exact exlo_Q_root|exact exle_Q_ls|exact Hstep|].
  exists Σ'', C'', A'', N'', U'', A''', V, D'', DB''. split_and!.
  - exact Hm.
  - exact Hpkg.
  - exact E0.
  - exact HDB''.
  - exact HvB''.
  - exists ΩB2, tB2, ΩB2'. split; [exact HcB''|exact (proj1 (proj2 HΩB2))].
  - exact (exlo_pend_start N'' HP2).
  - exact HsA.
  - exact HsA3.
  - exact Hcc.
Qed.

(** ** 3. A nonempty target set at the empty context: [N_tgt = {L₂^{R₂}}] at the redex node [exls_tstep]

    [exls_hyps]: [E_out = let z = □ in k3], [Q = {R₉}], [p = [0]], the
    target [{L₂^{R₂}}] the continuation [k3] reads after its own
    [start R₂]. *)

Lemma excore_l2_not_ab : exlv_L2 ∉ ab exls_e.
Proof. by_decide. Qed.

Lemma excore_l2_ab_root : exlv_L2 ∈ ab exle_e.
Proof. by_decide. Qed.

Lemma excore_outs_ls : app_outs exle_e = [].
Proof. reflexivity. Qed.

Lemma excore_bound_l2 : CoreBound exls_Ntgt exls_e exls_Ω2.
Proof.
  intros x Hx Ha. unfold exls_Ntgt in Hx. apply elem_of_singleton in Hx as ->. by apply excore_l2_not_ab in Ha.
Qed.

Lemma excore_callout_l2 : CoreCallout exls_Ntgt exls_e exls_Ω2.
Proof. intros x _ Ha. cbn in Ha. by apply elem_of_nil in Ha. Qed.

Lemma excore_fresh_l2 :
  ∀ x, x ∈ exls_Ntgt → ¬ StepFreshens DD [] exls_Θ exlv_S exls_M (ctx_comp exlv_E3 CHole) exls_e exls_Θ exlv_S exls_M'
    exls_r (loc_atom x).
Proof.
  intros x Hx. unfold exls_Ntgt in Hx. apply elem_of_singleton in Hx as ->.
  apply (excore_not_freshens exsm_ls_meta). cbn. rewrite elem_of_list_singleton. discriminate.
Qed.

(** The renaming [L_T ↦ L_f] keeps a location on another atom. *)
Lemma excore_ren_keep X x : loc_atom x ≠ LT → x ∈ X → x ∈ rn_locset (sd_ren (ls_sd LT LF RT Tree)) X.
Proof.
  intros Ha H. cbn [sd_ren ls_sd ls_ren rn_locset]. unfold am_locset. apply elem_of_map. exists x. split; [|exact H].
  unfold am_loc, repl. rewrite decide_False by exact Ha. by destruct x.
Qed.

Theorem excore_ls_hole_tgt :
  exls_Ntgt = {[exlv_l2]} ∧ exlv_l2 ∉ exls_N ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
    (* the dispatcher's package, at D_step = exls_tstep, against the target pair ({L₂^{R₂}}, U_tgt) *)
    ReductPackageAt DD [] bN exls_tstep (MkEJ exls_Θ exls_G exls_Ω exls_e tT exls_Ω2) exls_Ntgt exls_Utgt exlv_S
      exls_M exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* N'' concretely, from rp:pending at D_step itself (ctx_addr □ = ε) *)
    (∀ x, x ∈ N'' ↔ x = MkLoc LP (MkPos RP []) ∨ x = MkLoc LF (MkPos RT []) ∨ x = MkLoc LF (MkPos RT [κN1])) ∧
    (* rp:settled against the renamed target: L₂^{R₂} is renamed to itself and is not pending *)
    exlv_l2 ∈ rn_locset (sd_ren (ls_sd LT LF RT Tree)) exls_Ntgt ∧ exlv_l2 ∉ N'' ∧
    (* why the freshness hypothesis is needed: L_f^{R_T} is pending after the step, and its atom is freshened *)
    StepFreshens DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r LF ∧
    MkLoc LF (MkPos RT []) ∈ N'' ∧
    (∀ U, ¬ Discharged N'' (rn_locset (sd_ren (ls_sd LT LF RT Tree)) {[MkLoc LF (MkPos RT [])]}) U).
Proof.
  destruct (lem_preservation_core_focus (E := CHole) (r := exls_e) (excore_fw_nil DD exls_Θ) excore_ls_boot
    exls_hyps excore_bound_l2 excore_callout_l2 exls_step excore_fresh_l2)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm exsm_ls_meta excore_ls_not_case) as ->.
  cbn [ctx_addr subtree_at] in HDB. injection HDB as <-.
  pose proof (exlo_pend_start N'' HP2) as HN.
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & (Hdis & _) & _).
  assert (Hl2 : exlv_l2 ∈ rn_locset (sd_ren (ls_sd LT LF RT Tree)) exls_Ntgt)
    by (apply excore_ren_keep; [discriminate|unfold exls_Ntgt; set_solver]).
  assert (HlF : MkLoc LF (MkPos RT []) ∈ N'') by (apply HN; right; left; reflexivity).
  split_and!; [reflexivity|unfold exls_N; rewrite elem_of_singleton; discriminate|].
  exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!.
  - exact Hm.
  - exact Hpkg.
  - exact HN.
  - exact Hl2.
  - intros Hin. assert (Hx : exlv_l2 ∈ N'' ∩ rn_locset (sd_ren (ls_sd LT LF RT Tree)) exls_Ntgt) by set_solver.
    rewrite Hdis in Hx. by apply elem_of_empty in Hx.
  - exists (ls_sd LT LF RT Tree). split; [exact exsm_ls_meta|]. cbn. by apply elem_of_list_singleton.
  - exact HlF.
  - intros U (Hd & _). assert (Hx : MkLoc LF (MkPos RT []) ∈ N'' ∩
      rn_locset (sd_ren (ls_sd LT LF RT Tree)) {[MkLoc LF (MkPos RT [])]}).
    { apply elem_of_intersection. split; [exact HlF|]. apply excore_ren_keep; [discriminate|set_solver]. }
    rewrite Hd in Hx. by apply elem_of_empty in Hx.
Qed.

(** core:bound rejects the same target one let layer up: [L₂] is bound by
    the continuation's [letloc], and the root's output pending set is empty. *)
Theorem excore_reject_bound_root : ¬ CoreBound exls_Ntgt exle_e exls_Ωd.
Proof.
  intros H. pose proof (H exlv_l2 ltac:(unfold exls_Ntgt; set_solver) excore_l2_ab_root) as Hin.
  cbn in Hin. by apply elem_of_empty in Hin.
Qed.

(** ** 4. A nonempty target set through a let layer, and the transfer [core_conditions_let] *)

(** Component: [PresHyps] reads its target pair only through discharge. *)
Lemma excore_retarget {DD' FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt Ntgt' Utgt'} :
  PresHyps DD' FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt → Discharged (ac_N Ω) Ntgt' Utgt' →
  PresHyps DD' FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt' Utgt'.
Proof. intros H Hd. destruct H. by constructor. Qed.

Notation excore_tB := ({[lr Lb]} : LocSet).

Lemma excore_hyps_tB :
  PresHyps DD [] bN exls_Θ exlv_S exls_M CHole exls_troot exls_Droot exls_Droot exlv_Q []
    exls_G exls_Ω exle_e tT exls_Ωd excore_tB exls_Utgt.
Proof.
  apply (excore_retarget exle_hyps_ls). split.
  - apply set_eq. intros x. unfold exls_Ω, exls_N. cbn [ac_N]. rewrite elem_of_intersection, !elem_of_singleton.
    split; [intros [-> H]; discriminate H|set_solver].
  - exact (proj2 (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exle_hyps_ls)).
Qed.

Lemma excore_Lb_not_ab : Lb ∉ ab exle_e.
Proof. by_decide. Qed.

Lemma excore_bound_tB : CoreBound excore_tB exle_e exls_Ωd.
Proof. intros x Hx Ha. apply elem_of_singleton in Hx as ->. by apply excore_Lb_not_ab in Ha. Qed.

Lemma excore_callout_tB : CoreCallout excore_tB exle_e exls_Ωd.
Proof. intros x _ Ha. rewrite excore_outs_ls in Ha. by apply elem_of_nil in Ha. Qed.

Lemma excore_fresh_tB :
  ∀ x, x ∈ excore_tB → ¬ StepFreshens DD [] exls_Θ exlv_S exls_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exls_e
    exls_Θ exlv_S exls_M' exls_r (loc_atom x).
Proof.
  intros x Hx. apply elem_of_singleton in Hx as ->.
  apply (excore_not_freshens excore_ls_meta1). cbn. rewrite elem_of_list_singleton. discriminate.
Qed.

Theorem excore_ls_let_tgt :
  lr Lb ∉ exls_N ∧
  (* the transfer at the T-Let: the same target, against the first premise's output (the tree's own mid) *)
  (∃ mid k0 k1, exls_troot = RNode (MkTLabel (RLet mid) (JExp (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd))) [k0; k1] ∧
     mid = exls_Ω2 ∧ CoreBound excore_tB exls_e mid ∧ CoreCallout excore_tB exls_e mid) ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD [] exls_Θ exlv_S exls_M exlv_E3 exls_e exls_Θ exlv_S exls_M' exls_r (ls_sd LT LF RT Tree) ∧
    ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) excore_tB exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (∀ x, x ∈ N'' ↔ x = MkLoc LP (MkPos RP []) ∨ x = MkLoc LF (MkPos RT []) ∨ x = MkLoc LF (MkPos RT [κN1])) ∧
    (* rp:settled against the renamed nonempty target *)
    N'' ∩ rn_locset (sd_ren (ls_sd LT LF RT Tree)) excore_tB = ∅ ∧ lr Lb ∉ N''.
Proof.
  destruct (core_conditions_let (DD := DD) (FD := []) exls_troot exls_Θ ∅ exlv_Σ exls_C exls_Ω exlv_z tT exls_e
    exlv_k3 tT exls_Ωd (b_atom bN) (b_reg bN) excore_tB exls_valid_troot exls_cc_troot eq_refl
    (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exle_hyps_ls) excore_bound_tB excore_callout_tB)
    as (mid & k0 & k1 & HD & Hb1 & Hco1).
  assert (Hmid : mid = exls_Ω2) by (unfold exls_troot in HD; injection HD; intros; subst; reflexivity).
  destruct (lem_preservation_core_focus (E := CLet exlv_z tT CHole exlv_k3) (r := exls_e)
    (excore_fw_nil DD exls_Θ) excore_ls_boot excore_hyps_tB excore_bound_tB excore_callout_tB
    (proj1 excore_ls_meta1) excore_fresh_tB)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm excore_ls_meta1 excore_ls_not_case) as ->.
  assert (E0 : subtree_at exls_troot [0] = Some exls_tstep) by reflexivity.
  cbn [ctx_addr] in HDB. rewrite E0 in HDB. injection HDB as <-.
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & (Hdis & _) & _).
  split_and!.
  - unfold exls_N. rewrite elem_of_singleton. discriminate.
  - exists mid, k0, k1. split_and!; [exact HD|exact Hmid|exact Hb1|exact Hco1].
  - exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!.
    + exact Hm.
    + exact Hpkg.
    + exact (exlo_pend_start N'' HP2).
    + exact Hdis.
    + intros Hin. assert (Hx : lr Lb ∈ N'' ∩ rn_locset (sd_ren (ls_sd LT LF RT Tree)) excore_tB).
      { apply elem_of_intersection. split; [exact Hin|]. apply excore_ren_keep; [discriminate|set_solver]. }
      rewrite Hdis in Hx. by apply elem_of_empty in Hx.
Qed.

(** ** 5. D-LetRegion through a let layer: [exlr_troot] ([exrc_lr_hyps], outer Q = {R₉}) *)

Lemma excore_lr_boot : MDef DD exlv_Θ exlv_M (loc_root (b_atom bN) (b_reg bN)).
Proof. exists (cTree 0 0). exact exlv_res. Qed.

Lemma excore_lr_not_case L : lr_sd Rr Rfr ≠ ca_sd L.
Proof. intros H. apply (f_equal sd_QB) in H. discriminate H. Qed.

Theorem excore_lr_let :
  le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3 = exrb_Q2 ∧ exlv_R9 ∈ exlv_Q ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    (* the returned data is the D-LetRegion step's own: it allocates R_f *)
    StepMeta DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB exrc_Θf exlv_S exlv_M exrb_rB (lr_sd Rr Rfr) ∧
    sd_QB (lr_sd Rr Rfr) = [Rfr] ∧ sd_regions (lr_sd Rr Rfr) = [Rfr] ∧
    ReductPackageAt DD [] bN exlr_troot (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (ELet exlv_z tT exlr_eB exlv_k3) tT exlv_Ωd) ∅
      exlv_Utgt exlv_S exlv_M exrc_Θf exlv_S exlv_M (ELet exlv_z tT exrb_rB exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3)
      (lr_sd Rr Rfr) Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* rp:theta: Θ'' = Θ[R_f ↦ P] extends Θ *)
    ThetaExt exlv_Θ exrc_Θf ∧
    (* rp:outputs (a): every member of 𝒱 is a root of R_f *)
    (∀ l, l ∈ V → pos_region (loc_pos l) = Rfr ∧ pos_path (loc_pos l) = []) ∧
    (* rp:typing: 𝒱 among the typed reduct's consumables *)
    (∃ J'', tconcl D'' = JExp J'' ∧ V ⊆ ac_U (ej_out J'')) ∧
    (* the focus: the actual letregion node *)
    subtree_at exlr_troot (ctx_addr (CLet exlv_z tT CHole exlv_k3)) = Some exlr_tB ∧
    AOfSort DD exrc_Θf A'' ∧ AOfSort DD exrc_Θf A''' ∧ MWF DD exrc_Θf exlv_M ∧ ClauseComplete D''.
Proof.
  destruct (lem_preservation_core_focus (E := CLet exlv_z tT CHole exlv_k3) (r := exlr_eB)
    (excore_fw_nil DD exlv_Θ) excore_lr_boot exrc_lr_hyps (excore_bound_empty _ _) (excore_callout_empty _ _)
    (proj1 exsm_lr_meta) excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm exsm_lr_meta excore_lr_not_case) as ->.
  pose proof Hpkg as (_ & Hth & _ & HcD & HVa & _).
  split_and!; [exact exrc_lr_Q|unfold exlv_Q; by rewrite elem_of_singleton|].
  exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!.
  - exact Hm.
  - reflexivity.
  - reflexivity.
  - exact Hpkg.
  - exact Hth.
  - intros l Hl. destruct (HVa l Hl) as [HR Hp]. split; [|exact Hp]. cbn in HR. by apply elem_of_list_singleton in HR.
  - eexists. split; [exact HcD|]. cbn [ej_out ac_U]. set_solver.
  - reflexivity.
  - exact HsA.
  - exact HsA3.
  - exact HMs.
  - exact Hcc.
Qed.

(** ** 6. A constructor step through a let layer: [Leaf Lc3^ρB] under [let z = □ in eBw] at [tBz] *)

Lemma excore_dc_not_case L : dc_sd lc3 ≠ ca_sd L.
Proof. intros H. apply (f_equal sd_row) in H. discriminate H. Qed.

Theorem excore_dc_let :
  sd_wdest (dc_sd lc3) = Some lc3 ∧ sd_callOut (dc_sd lc3) = None ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD [] Θh St4 M4 exdr_E exle_eL Θh S4'' M4 (EVal (VLoc lc3)) (dc_sd lc3) ∧
    ReductPackageAt DD [] exdr_bO tBz (MkEJ Θh GB0 ΩB0 (ELet vzB exle_tL exle_eL eBw) tBx ΩBe) ∅ {[lo0]} St4 M4
      Θh S4'' M4 (ELet vzB exle_tL (EVal (VLoc lc3)) eBw) CHole (CLet vzB exle_tL CHole eBw) (dc_sd lc3)
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* rp:forward, read at the step's own appended event (index 3, address ρB[2], Leaf) *)
    WritesForward DD Θh CBr St4 S4'' M4 (sd_wdest (dc_sd lc3)) ∧
    length St4 = 3 ∧ S4'' !! 3 = Some (MkAddr ρB 2, Leaf) ∧
    (MRes DD Θh M4 lc3 (cTree 2 1) ∧ ∀ c', proj (cTree 2 1) [] = Some c' → cur_idx c' ≤ 2) ∧
    (* the focus [0]: the actual T-DataConstructor node; rp:pending pins N'' to N_o, which drops Lc3^ρB *)
    subtree_at tBz (ctx_addr (CLet vzB exle_tL CHole eBw)) = Some tBleaf ∧
    N'' = NBz ∧ lc3 ∈ NB0 ∧ lc3 ∉ N'' ∧
    AOfSort DD Θh A'' ∧ AOfSort DD Θh A''' ∧ ClauseComplete D''.
Proof.
  destruct (lem_preservation_core_focus (E := CLet vzB exle_tL CHole eBw) (r := exle_eL)
    (excore_fw_nil DD Θh) (excore_cfg_boot exdr_cfg) exle_hz (excore_bound_empty _ _) (excore_callout_empty _ _)
    (proj1 exsm_dc_meta) excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm exsm_dc_meta excore_dc_not_case) as ->.
  assert (E0 : subtree_at tBz [0] = Some tBleaf) by reflexivity.
  cbn [ctx_addr] in HDB. rewrite E0 in HDB. injection HDB as <-.
  pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfw & _).
  destruct (expd_fw_leaf Hfw) as (Hlen & Hev & (_ & Hr3 & B3) & _).
  pose proof (expd_pend_leaf N'' HP2) as ->.
  split_and!; [reflexivity|reflexivity|].
  exists Σ'', C'', A'', NBz, U'', A''', V, D''. split_and!.
  - exact Hm.
  - exact Hpkg.
  - exact Hfw.
  - exact Hlen.
  - exact Hev.
  - exact Hr3.
  - exact B3.
  - exact E0.
  - reflexivity.
  - exact exlo_lc3_NB0.
  - exact exlo_lc3_NBz.
  - exact HsA.
  - exact HsA3.
  - exact Hcc.
Qed.

(** ** 7. D-App: the dispatcher's call path, with the function world [FD = [f]] *)

(** [prog_f]'s function world at [Θ_f], from its configuration witness. *)
Lemma excore_fw_f : FunWorld DD FDf Θf.
Proof. intros fd Hfd. exact (cfg_fun_trees DD FDf bN Θf [] Mf main_f Tree ex_cfgwf_f fd Hfd). Qed.

Lemma excore_ap_boot : MDef DD Θf Mf (loc_root (b_atom bN) (b_reg bN)).
Proof. exact (excore_cfg_boot exap_cfg_at). Qed.

Lemma excore_ap_meta : StepMeta DD FDf Θf [] Mf exap_E main_f Θf [] Mf reduct_f (dapp_sd (lr Lb) Tree []).
Proof. split; [exact exap_step|]. do 8 right. exact exap_sd. Qed.

Lemma excore_ap_not_case L : dapp_sd (lr Lb) Tree [] ≠ ca_sd L.
Proof. intros H. apply (f_equal sd_row) in H. discriminate H. Qed.

Lemma excore_Rf_notin : Rb ∉ ({[Rf]} : gset Region).
Proof. rewrite elem_of_singleton. discriminate. Qed.

(** 7a. Depth zero: the call is the redex, [E_out = let x = □ in x], [Q = {R_f}]. *)
Theorem excore_ap_hole :
  Rf ∈ ({[Rf]} : gset Region) ∧ ac_A (rq_al {[Rf]} Ω0) !! Rf = Some Unstarted ∧ FDf ≠ [] ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD FDf Θf [] Mf exap_E main_f Θf [] Mf reduct_f (dapp_sd (lr Lb) Tree []) ∧
    sd_callOut (dapp_sd (lr Lb) Tree []) = Some (lr Lb) ∧ sd_ren (dapp_sd (lr Lb) Tree []) = ren_id ∧
    ReductPackageAt DD FDf bN (exap_Dstep {[Rf]}) (MkEJ Θf exap_G Ω0 main_f tT Ωm) ∅ (∅ ∪ {[lr Lb]}) [] Mf Θf [] Mf
      reduct_f exap_E CHole (dapp_sd (lr Lb) Tree []) Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* the focus is D_step itself, which is the T-App leaf tmain *)
    subtree_at (exap_Dstep {[Rf]}) (ctx_addr CHole) = Some tmain ∧
    (* the cone clause, now with a call output: read at L_b^{R_b} *)
    ((∃ q, InConeProper DD Θf (loc_pos (lr Lb)) q ∧ ¬ ObsEq DD Θf A''' (rn_aenv ren_id (ac_A Ωm)) q) →
       ConeInv DD Θf (lr Lb) (ac_A Ω0) (rn_aenv ren_id (ac_A Ωm)) (rn_locset ren_id (ac_N Ωm))) ∧
    AOfSort DD Θf A'' ∧ AOfSort DD Θf A''' ∧ ClauseComplete D''.
Proof.
  pose proof (aphyps_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (exap_ap_hyps {[Rf]} excore_Rf_notin)) as H.
  destruct (lem_preservation_core_focus (E := CHole) (r := main_f) excore_fw_f excore_ap_boot H
    (excore_bound_empty _ _) (excore_callout_empty _ _) exap_step excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm excore_ap_meta excore_ap_not_case) as ->.
  cbn [ctx_addr subtree_at] in HDB. injection HDB as <-.
  assert (HDs : exap_Dstep {[Rf]} = tmain) by exact (exap_Dstep_eq _ excore_Rf_notin).
  assert (HcB0 : tconcl tmain = JExp (MkEJ Θf exap_G Ω0 main_f tT Ωm)) by reflexivity.
  rewrite HDs in HcB. rewrite HcB0 in HcB. assert (HΩ0 : ΩB = Ω0) by congruence. subst ΩB.
  destruct (exap_preservation_Rf) as (_ & HR & _).
  split_and!; [set_solver|exact HR|discriminate|].
  exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!.
  - exact Hm.
  - reflexivity.
  - reflexivity.
  - exact Hpkg.
  - cbn [ctx_addr subtree_at]. by rewrite HDs.
  - exact (Hcone (lr Lb) eq_refl).
  - exact HsA.
  - exact HsA3.
  - exact Hcc.
Qed.

(** core:callout rejects a target on the call's output atom: T-App's output
    pending set is empty here. *)
Theorem excore_reject_callout_ap : app_outs main_f = [Lb] ∧ ¬ CoreCallout {[lr Lb]} main_f Ωm.
Proof.
  split; [reflexivity|]. intros H. pose proof (H (lr Lb) ltac:(set_solver) ltac:(cbn; set_solver)) as Hin.
  cbn in Hin. by apply elem_of_empty in Hin.
Qed.

(** 7b. One let layer: the root T-Let [exap_tlet], [let x = f [L_b^{R_b}] () in x], [E_out = □]. *)

Lemma excore_adq_subj DD' Θ G Ω S M FD b e e' :
  Adequate DD' Θ (judg_frame G Ω None (Some e) S M FD b) → ExprAdq DD' Θ e' →
  Adequate DD' Θ (judg_frame G Ω None (Some e') S M FD b).
Proof.
  intros (H1 & H2 & _ & H4 & H5 & H6 & H7 & H8 & H9 & H10) He.
  split_and!; [exact H1|exact H2|by apply Forall_singleton|exact H4|exact H5|exact H6|exact H7|exact H8|exact H9|exact H10].
Qed.

Lemma excore_adq_e : ExprAdq DD Θf main_f → ExprAdq DD Θf exap_e.
Proof.
  intros Hm. split; [split|split; [exact Hm|exact I]].
  - destruct Hm as (Hl & _). by apply Forall_inv in Hl.
  - apply LtyCoherent_TyAt. tyat.
Qed.

Theorem excore_ap_root_hyps :
  PresHyps DD FDf bN Θf [] Mf CHole exap_tlet exap_tlet exap_tlet ∅ [] exap_G Ω0 exap_e tT Ωm ∅ (∅ ∪ {[lr Lb]}).
Proof.
  pose proof exap_cfg_at as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hwl & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (exap_ap_hyps ∅ ltac:(set_solver)) as [_ _ _ Hdis' Hgr' _ _ _ _ _ _ Hms _ _ _].
  assert (Hm : ExprAdq DD Θf main_f) by (destruct Hadq as (_ & _ & H3 & _); by apply Forall_inv in H3).
  constructor.
  - reflexivity.
  - exact exap_valid_tlet.
  - split_and!; [exact Hwl|exact Hwf|exact Hswf|]. exact (excore_adq_subj _ _ _ _ _ _ _ _ _ _ Hadq (excore_adq_e Hm)).
  - exact Hdis'.
  - exact Hgr'.
  - intros z s Hz. unfold exap_G in Hz. simpl in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!; [done|done|apply restriction_empty; [exact exap_valid_tlet|by eexists]|].
    eexists. split; [reflexivity|]. split; [exact Hdis|sb_ok].
  - exact exap_valid_tlet.
  - exists exap_G, Ω0, tT, Ωm. split; [reflexivity|exact Hsort].
  - exact exap_cc_tlet.
  - exact Hms.
Qed.

Theorem excore_ap_let :
  ctx_depth exap_E = 1 ∧ le_Q (ac_A Ω0) main_f (EVal (VVar exap_x)) = ∅ ∧
  Step DD FDf (MkCfg Θf [] Mf (fill CHole (fill exap_E main_f))) (MkCfg Θf [] Mf (fill CHole (fill exap_E reduct_f))) ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD FDf Θf [] Mf exap_E main_f Θf [] Mf reduct_f (dapp_sd (lr Lb) Tree []) ∧
    sd_callOut (dapp_sd (lr Lb) Tree []) = Some (lr Lb) ∧
    (* the package at the root T-Let, the exact reduct subject [let x = body[…] in x] *)
    ReductPackageAt DD FDf bN exap_tlet (MkEJ Θf exap_G Ω0 exap_e tT Ωm) ∅ (∅ ∪ {[lr Lb]}) [] Mf Θf [] Mf
      (ELet exap_x tT reduct_f (EVal (VVar exap_x))) CHole exap_E (dapp_sd (lr Lb) Tree []) Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* the focus [0]: the actual T-App node *)
    subtree_at exap_tlet (ctx_addr exap_E) = Some tmain ∧
    AOfSort DD Θf A'' ∧ AOfSort DD Θf A''' ∧ MWF DD Θf Mf ∧ ClauseComplete D''.
Proof.
  pose proof (lem_preservation_core (E := exap_E) (r := main_f) excore_fw_f excore_ap_boot excore_ap_root_hyps
    (excore_bound_empty _ _) (excore_callout_empty _ _) exap_step excore_fresh_empty) as (Hstep & _).
  destruct (lem_preservation_core_focus (E := exap_E) (r := main_f) excore_fw_f excore_ap_boot excore_ap_root_hyps
    (excore_bound_empty _ _) (excore_callout_empty _ _) exap_step excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc & _).
  pose proof (excore_sd_eq Hm excore_ap_meta excore_ap_not_case) as ->.
  split_and!; [reflexivity| |exact Hstep|].
  { apply set_eq. intros R. rewrite elem_of_le_Q. split; [|set_solver]. intros (HR & _). cbn in HR.
    apply elem_of_list_singleton in HR. discriminate HR. }
  exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!; [exact Hm|reflexivity|exact Hpkg|reflexivity|exact HsA|
    exact HsA3|exact HMs|exact Hcc].
Qed.

(** ** 8. D-LetLoc-Advance-Tags with a nonempty function world: [exlv2_main] and [exlv2_mainB] ([FD = [f]]) *)

Lemma excore_fw_lv2 : FunWorld exlv2_DD FDf exlv2_Θ.
Proof. intros fd Hfd. exact (cfg_fun_trees _ _ _ _ _ _ _ _ (lem_initial_cfgwf _ _ _ _ _ _ exlv2_admitted) fd Hfd). Qed.

Lemma excore_lv2_boot : MDef exlv2_DD exlv2_Θ exlv2_M0 (loc_root (b_atom exlv2_b) (b_reg exlv2_b)).
Proof. exact (excore_cfg_boot exlv2_cfg). Qed.

Lemma excore_lt_not_case L : exlv2_sd ≠ ca_sd L.
Proof. intros H. apply (f_equal sd_row) in H. discriminate H. Qed.

(** 8a. One let layer: the continuation holds the call [f [L_w^{ρ₂}] ()]. *)
Theorem excore_lt_let :
  FDf ≠ [] ∧ app_outs exlv2_main = [exlv2_Lw] ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta exlv2_DD FDf exlv2_Θ [] exlv2_M0 exlv2_E exlv2_r exlv2_Θ [] exlv2_M' exlv2_r' exlv2_sd ∧
    sd_ren exlv2_sd = sr_ren (SR_atom exlv2_L1 exlv2_LF) ∧ sd_row exlv2_sd = PR_Tags exlv2_LF exlv2_ρ1 ∧
    ReductPackageAt exlv2_DD FDf exlv2_b exlv2_tmain (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_main exlv2_tW exlv2_Ωf) ∅
      exlv2_Uf [] exlv2_M0 exlv2_Θ [] exlv2_M' (ELet exlv2_x exlv2_t1 exlv2_r' exlv2_e2) CHole
      (CLet exlv2_x exlv2_t1 CHole exlv2_e2) exlv2_sd Σ'' C'' A'' N'' U'' A''' V D'' ∧
    subtree_at exlv2_tmain (ctx_addr (CLet exlv2_x exlv2_t1 CHole exlv2_e2)) = Some exlv2_ttags ∧
    AOfSort exlv2_DD exlv2_Θ A'' ∧ AOfSort exlv2_DD exlv2_Θ A''' ∧ MWF exlv2_DD exlv2_Θ exlv2_M' ∧ ClauseComplete D''.
Proof.
  destruct (lem_preservation_core_focus (E := CLet exlv2_x exlv2_t1 CHole exlv2_e2) (r := exlv2_r) excore_fw_lv2
    excore_lv2_boot exlv2_hyps (excore_bound_empty _ _) (excore_callout_empty _ _) exlv2_step excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc & _).
  pose proof (excore_sd_eq Hm exlv2_meta excore_lt_not_case) as ->.
  split_and!; [discriminate|reflexivity|].
  exists Σ'', C'', A'', N'', U'', A''', V, D''. split_and!.
  - exact Hm.
  - exact (step_meta_ren _ _ _ _ _ _ _ _ _ _ _ _ _ exlv2_meta exlv2_ren).
  - reflexivity.
  - exact Hpkg.
  - reflexivity.
  - exact HsA.
  - exact HsA3.
  - exact HMs.
  - exact Hcc.
Qed.

(** core:callout rejects any target on the continuation's call output atom [L_w]: the root's output pending set is empty. *)
Theorem excore_reject_callout_lv2 : ¬ CoreCallout {[exlv2_l2]} exlv2_main exlv2_Ωf.
Proof.
  intros H. pose proof (H exlv2_l2 ltac:(set_solver) ltac:(cbn; set_solver)) as Hin. cbn in Hin.
  by apply elem_of_empty in Hin.
Qed.

(** 8b. Two let layers: [let x = (let u = r in u) in e₂] at [exlv2_tmainB]. *)

Definition excore_EB : Ctx := CLet exlv2_x exlv2_t1 exlv2_E' exlv2_e2.

Lemma excore_lv2_freshB : FreshForTransition exlv2_Θ [] exlv2_M0 (ctx_comp CHole excore_EB) exlv2_r FDf (NAtom exlv2_LF).
Proof.
  split; [|by intros R [=]]. unfold Fresh, transition_names. rewrite !elem_of_app.
  intros [H|[H|[H|H]]]; [revert H; by_decide|by apply exlv2_fresh_M in H as [?|?]|revert H; by_decide|revert H; by_decide].
Qed.

Lemma excore_lv2_stepB :
  BasicStep exlv2_DD FDf exlv2_Θ [] exlv2_M0 (ctx_comp CHole excore_EB) exlv2_r exlv2_Θ [] exlv2_M' exlv2_r'.
Proof. unfold exlv2_r, exlv2_M', exlv2_r'. apply D_Tags; [exact exlv2_mres|exact excore_lv2_freshB]. Qed.

Lemma excore_lv2_metaB :
  StepMeta exlv2_DD FDf exlv2_Θ [] exlv2_M0 (ctx_comp CHole excore_EB) exlv2_r exlv2_Θ [] exlv2_M' exlv2_r' exlv2_sd.
Proof. split; [exact excore_lv2_stepB|]. right; right; right; left. exact exlv2_tags_of. Qed.

Lemma excore_fw_lv2B : FunWorld exlv2_DD FDf exlv2_Θ.
Proof. intros fd Hfd. exact (cfg_fun_trees _ _ _ _ _ _ _ _ (lem_initial_cfgwf _ _ _ _ _ _ exlv2_admittedB) fd Hfd). Qed.

Lemma excore_lv2_bootB : MDef exlv2_DD exlv2_Θ exlv2_M0 (loc_root (b_atom exlv2_b) (b_reg exlv2_b)).
Proof. exact (excore_cfg_boot exlv2_cfgB). Qed.

Theorem excore_lt_nested :
  ctx_depth excore_EB = 2 ∧ ctx_addr excore_EB = [0; 0] ∧
  ∃ Σ'' C'' A'' N'' U'' A''' V D'' DB'',
    StepMeta exlv2_DD FDf exlv2_Θ [] exlv2_M0 excore_EB exlv2_r exlv2_Θ [] exlv2_M' exlv2_r' exlv2_sd ∧
    ReductPackageAt exlv2_DD FDf exlv2_b exlv2_tmainB (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_mainB exlv2_tW exlv2_Ωf) ∅
      exlv2_Uf [] exlv2_M0 exlv2_Θ [] exlv2_M'
      (ELet exlv2_x exlv2_t1 (ELet exlv2_u exlv2_t1 exlv2_r' (EVal (VVar exlv2_u))) exlv2_e2) CHole excore_EB exlv2_sd
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    (* the focus two links deep: the actual D-LetLoc-Advance-Tags node, and the reduct's node there *)
    subtree_at exlv2_tmainB (ctx_addr excore_EB) = Some exlv2_ttags ∧
    subtree_at D'' (ctx_addr excore_EB) = Some DB'' ∧ TValid exlv2_DD FDf DB'' ∧
    PendUp exlv2_DD (PR_Tags exlv2_LF exlv2_ρ1) exlv2_ttags N'' ∧
    AOfSort exlv2_DD exlv2_Θ A'' ∧ AOfSort exlv2_DD exlv2_Θ A''' ∧ ClauseComplete D''.
Proof.
  destruct (lem_preservation_core_focus (E := excore_EB) (r := exlv2_r) excore_fw_lv2B excore_lv2_bootB exlv2_hypsB
    (excore_bound_empty _ _) (excore_callout_empty _ _) excore_lv2_stepB excore_fresh_empty)
    as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc &
      DB & DB'' & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB'' & HvB & HvB'' & HcB & HcB'' & HΩB & HΩB2 &
      HP1 & HP2 & Hcone).
  pose proof (excore_sd_eq Hm excore_lv2_metaB excore_lt_not_case) as ->.
  assert (E0 : subtree_at exlv2_tmainB [0; 0] = Some exlv2_ttags) by reflexivity.
  cbn [ctx_addr excore_EB exlv2_E'] in HDB, HDB''. rewrite E0 in HDB. injection HDB as <-.
  split_and!; [reflexivity|reflexivity|].
  exists Σ'', C'', A'', N'', U'', A''', V, D'', DB''. split_and!.
  - exact Hm.
  - exact Hpkg.
  - exact E0.
  - exact HDB''.
  - exact HvB''.
  - exact HP2.
  - exact HsA.
  - exact HsA3.
  - exact Hcc.
Qed.

(** ** 9. core:bound is never triggered under the core's own hypotheses

    Under [PresHyps] no location of [N_o] is on an atom [e] binds
    ([bound_not_pending], via [core_bound_excl]), so core:bound holds
    exactly when no member of [N_tgt] is on such an atom: no target set
    satisfies it through a member it constrains. *)
Lemma excore_bound_vacuous {DD' FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt} :
  PresHyps DD' FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt →
  CoreBound Ntgt e Ωo ↔ ∀ x, x ∈ Ntgt → loc_atom x ∉ ab e.
Proof.
  intros H. split.
  - intros Hb x Hx Ha. exact (core_bound_excl H Hb Ha x Hx eq_refl).
  - intros Hn x Hx Ha. by destruct (Hn x Hx Ha).
Qed.

(** At item 3's contract: the target [{L₂^{R₂}}] passes core:bound at the redex node. *)
Example excore_bound_vacuous_ls : ∀ x, x ∈ exls_Ntgt → loc_atom x ∉ ab exls_e.
Proof. exact (proj1 (excore_bound_vacuous exls_hyps) excore_bound_l2). Qed.
