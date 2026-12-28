(** * lem:preservation-le, 𝒱 added and the T-Let rebuilt: examples

    Labels. "complete application": a theorem of [Results.LERebuild] /
    [Results.LEInterface] / [Results.LERestoreWF] applied with every
    hypothesis discharged at an actual valid, clause-complete T-Let with a
    fully discharged [PresHyps], the actual [BasicStep] with its linked
    [StepMeta], and an inner [ReductPackageAt] produced by a per-rule
    package theorem at the [le_Q]-restricted first premise ([le_inner_hyps]);
    the inner input's sort [AOfSort Θ'' A''] is the case theorem's own
    "the sorts" export (re-read in [exrb_lr_pkg], [exrb_ls_pkg],
    [exrb_outer_pkg], [exrb_lt_pkg]), never assumed; [e₁'' = E'[r'']] is
    [eq_refl]; the T-FunctionDef premise holds vacuously (no redex is a
    call). "component": a lemma or a partial reading used on the way.
    "rejection": a contradiction test.

    1. [exrb_lr_rebuild] (complete application of [le_rebuild],
       [le_restored_unresolved]): [SoCal.Examples.LEReconcile]'s D-LetRegion
       instance ([exrc_lr_hyps] at [exlr_troot], [exsm_lr_meta], [Θ'' =
       Θ[R_f ↦ P]]). [Q′ = {R₂}] is restored at the actual inner reduct
       (missing in the package's input and output environments, unstarted
       after [a_restore]); [𝒱 = {L^{R_f}}] is added to the continuation:
       [L^{R_f}] is in the mid interface's [U] and in the root output's [U],
       not in the carried [ρ(U)], and is not consumed by [D₂t]. The rebuilt
       T-Let [Dlet] is valid and clause-complete, with its root label, its
       root [J] (subject [let z : tT = r'' in k3] under the original
       annotation), both child roots and the one mid interface [mid =
       (a_restore {R₂} A₃, ρ(∅), ρ(U) ∪ 𝒱)], Leibniz. At the restored
       unstarted entry [R₂]: [Unresolved Θ'' M R₂], [Θ''(R₂) = P], and
       [AOfSort], [AllocWF], [StoreWF] at the rebuilt input.
    2. [exrb_ls_rebuild] (complete application of [le_rebuild],
       [le_restored_unresolved]): the D-LetLoc-Start instance of
       [SoCal.Examples.LERemoval] and [SoCal.Examples.StepMeta]
       ([exle_hyps_ls], [exsm_ls_meta]), outer [Q = {R₉}], [Q′ = {R₂}],
       [Q ## Q′], [𝒱 = ∅], [C'' = C[L_f^{R_T} ↦ start R_T Tree]]: the same
       readings, the rebuilt let at [C''].
    3. Continuation with a constructor.
       [exrb_lt_rebuild] (complete application of [le_rebuild] and
       [consumed_regions]; component for item 3's purpose):
       [Examples.LEValue]'s [exlv2_main] (initial configuration,
       [FD = [f]], D-LetLoc-Advance-Tags, [Q′ = ∅]); the transported
       continuation [D₂t] consumes [MkW]'s two factored fields
       [L_w^{ρ₁}], [L_w^{ρ₂}] (read through the transport relation,
       [exrb_TrLab_consumed]), each at [R_w], named by [e₂]. Here [𝒱 = ∅].
       [exrb_lr_census] (component, [le_V_facts] (c), (d) at item 1's
       data): [sd_QB = [R_f]], [R_f] is not named by [e₂], so no valid
       derivation of [e₂] consumes [L^{R_f}].
    4. Annotation stability, all complete applications of
       [le_annot_fixed] with [step_meta_ren]: identity
       ([exrb_annot_identity], D-DataConstructor at [exle_hz],
       [t₁ = Tree@Lc3^{ρB}]); atom renaming ([exrb_annot_atom],
       D-LetLoc-Advance-Tags [L₁ ↦ L_F] at [exlv2_hyps], [t₁ = Nat@L_w^{ρ₁}]
       at the renamed binder's own position, and D-LetLoc-Start at
       [exle_hyps_ls]); region renaming ([exrb_annot_region], D-LetRegion
       at [exrc_lr_hyps]). The atom and region cases also show the
       renaming moves an annotation naming the renamed atom / region.
    5. [exrb_outer_rebuild] (complete application of [le_rebuild]):
       [exsm_hyps_outer], [E_out = let x : tT = □ in x ≠ □], [p = [0]],
       [Q = ∅], [Q′ = {R₂}], the package at the two-link context; the
       rebuilt let sits in [E_out] ([E_out[let z = r'' in k3]] is the whole
       reduct).
    6. [exrb_reject_lr] (rejection, at item 1's data, via
       [le_cont_weakened]): without 𝒱 the restored first premise's output
       [mid] and the transported continuation's input disagree at
       [L^{R_f}] (no [AlCtxEq]); without the restoration the first premise
       would end at the package's output, which misses [R₂], and no valid
       derivation of [e₂] starts at any environment [AEnvEq] to it.

    Unmet.
    - Item 3 with [𝒱 ≠ ∅] and [consumed D₂t ≠ ∅] at one linked T-Let: the
      only D-LetRegion T-Let with an actual package ([exlr_troot]) has the
      continuation [k3], whose one constructor [MkP L₂^{R₂} []] has no field
      and no chain ([num_factored [] P = 0], [Ls' = []]), so every
      derivation of it consumes nothing; and [𝒱 = ∅] off D-LetRegion
      ([le_V_facts] (e)), so the consuming continuation of [exlv2_main]
      has [𝒱 = ∅]. A new admitted program
      [let x : Nat@L_w^{ρ₁} = (letregion R : P in letloc L^R = start R P in
       let q = MkP L^R in …) in exlv2_e2] would combine both; it needs the
      first premise re-derived at [Θ[R ↦ P]] with [R] keyed in every [A]
      (the [exlv2_ttags] subtree's five nodes redone), four new nodes, the
      program's admission, the D-LetRegion step at the initial
      configuration and its package — estimated beyond the ~700-line bound;
      not built. The two halves are shown separately (item 3).
    - A nonempty inner context [E' ≠ □]: every inner package here comes
      from a per-rule package theorem (focus [□]); the package at
      [E' ≠ □] is the let package, which needs the later recursive package
      theorem. None is manufactured.
    - [le_rebuild] does not export [tconcl D₂t] itself; item 6 reads it
      from [le_cont_weakened].
    - Item 5 has [Q = ∅]; nonempty outer [Q] is item 2 ([E_out = □]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Subst Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Alloc Results.Alloc Admission Results.Admission
  Rename Dynamic Results.Dynamic StoreWF Results.StoreWF Package Prepare Results.Prepare Flow Chains Traces Results.Traces
  Effects KeyImage Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv
  Results.WorldWeaken Results.TransportDefs Results.Weaken Results.Inversion Results.TraceDom
  Results.Descent Results.Restriction Results.InertRestore Results.InertWeaken Results.Rooted Results.PreservationLV
  Results.PreservationLS Results.PreservationLR Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge
  Results.LRBridge Results.CABridge Results.PreservationDC Results.LEScope Results.LECarry Results.LEWeaken
  Results.LERemoval Results.StepMeta Results.LELinked Results.PackageFocus Results.LEValue Results.ReductNames
  Results.LERestore Results.LEReconcile Results.ConeBlock Results.CallCone Results.LEKeyRestrict Results.TraceMap
  Results.TraceChain Results.LEInterface Results.LERestoreWF Results.LERebuild Results.PreservationLT
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot
  Examples.PreservationLV Examples.PreservationLT Examples.PreservationLS Examples.PreservationLR Examples.LERemoval
  Examples.LECarry Examples.StepMeta Examples.DAppPackage Examples.LEReconcile Examples.PreservationLA Examples.LEValue.

(** ** 1. The D-LetRegion instance *)

Notation exrb_Q2 := ({[exlv_R2]} : gset Region).
Notation exrb_A2 := (lrA (ac_A (rs_al {[exlv_R2]} exlv_Ω3)) Rr Rfr exlr_eN).
Notation exrb_rB := (region_rename Rr Rfr exlr_eN).

Lemma exrb_lr_pkg :
  ∃ A3 D'',
    A3 = rg_aenv (rrepl Rr Rfr) exrc_AN2 ∧ AOfSort DD exrc_Θf exrb_A2 ∧
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exlr_tB)
      (MkEJ exlv_Θ exlv_G3 (rs_al {[exlv_R2]} exlv_Ω3) exlr_eB tT (rs_al {[exlv_R2]} exlv_Ω3)) ∅ exlv_Utgt exlv_S exlv_M
      exrc_Θf exlv_S exlv_M exrb_rB exlv_E3 CHole (lr_sd Rr Rfr) exlv_Σ ∅ exrb_A2 ∅ exlv_U A3 (lr_V Rr Rfr exlr_UD) D''.
Proof.
  destruct (le_inner_hyps exrc_lr_hyps) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & _ & _ & _ & _ & _ & _ & Hph).
  unfold exlr_troot in HD. injection HD; intros; subst mid k0 k1.
  unfold exlr_tB in Hc0. cbn [tconcl rlabel lconcl] in Hc0. injection Hc0; intros; subst A0 O0.
  rewrite exrc_lr_Q in Hph.
  destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hph exlr_stepB)
    as (Rf & A2 & U2 & A3 & D'' & _ & HΘ & _ & _ & _ & _ & _ & Hl & HA3 & _ & _ & HsA & _ & _ & Hpkg).
  apply exlr_pick_unique in HΘ as ->; [|reflexivity].
  assert (Hl' : lrule (rlabel (rs_tree {[exlv_R2]} exlr_tB)) = RLetRegion exrc_AN2 exlr_UD) by reflexivity.
  rewrite Hl' in Hl. injection Hl as <- <-.
  assert (HRe : NRegion Rr ∈ expr_names exlr_eN) by by_decide.
  rewrite decide_True in HA3 by done.
  exists A3, D''. split_and!; [exact HA3|exact HsA|exact Hpkg].
Qed.

Lemma exrb_A2_R2 : exrb_A2 !! exlv_R2 = None.
Proof.
  unfold lrA. rewrite decide_True by by_decide. rewrite lookup_insert_ne by discriminate.
  cbn [rs_al ac_A]. rewrite a_drop_lookup, decide_True; [reflexivity|]. by rewrite elem_of_singleton.
Qed.

(** [L^{R_f}] is not in the carried input's [U]: it enters only through 𝒱. *)
Lemma exrb_lRf_U : lRf ∉ sr_locset exrc_kr exlv_U.
Proof.
  cbn [sr_locset]. unfold rg_locset, exlv_U. rewrite elem_of_map. intros (y & Hy & Hin).
  apply elem_of_singleton in Hin as ->. cbn in Hy. discriminate Hy.
Qed.

Theorem exrb_lr_rebuild :
  (* Q′ nonempty, 𝒱 nonempty *)
  le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3 = exrb_Q2 ∧ lr_V Rr Rfr exlr_UD = {[lRf]} ∧
  ∃ A3 D'' D2t A4 mid J Dlet,
    (* the inner package (lem_preservation_lr at the le_Q-restricted first premise), and its input sort, exported by
       lem_preservation_lr's "the sorts" conjunct *)
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exlr_tB)
      (MkEJ exlv_Θ exlv_G3 (rs_al {[exlv_R2]} exlv_Ω3) exlr_eB tT (rs_al {[exlv_R2]} exlv_Ω3)) ∅ exlv_Utgt exlv_S exlv_M
      exrc_Θf exlv_S exlv_M exrb_rB exlv_E3 CHole (lr_sd Rr Rfr) exlv_Σ ∅ exrb_A2 ∅ exlv_U A3 (lr_V Rr Rfr exlr_UD) D'' ∧
    AOfSort DD exrc_Θf exrb_A2 ∧
    (* Q′ = {R₂} restored at the actual inner reduct: missing in both package environments, unstarted after *)
    exrb_A2 !! exlv_R2 = None ∧ A3 !! exlv_R2 = None ∧
    a_restore exrb_Q2 exrb_A2 !! exlv_R2 = Some Unstarted ∧ a_restore exrb_Q2 A3 !! exlv_R2 = Some Unstarted ∧
    (* the rebuilt T-Let: its tree, validity, root label *)
    Dlet = le_let_tree mid J (rq_tree exrb_Q2 D'') (le_cont_wk {[lRf]} D2t) ∧
    TValid DD [] Dlet ∧ ClauseComplete Dlet ∧ rlabel Dlet = MkTLabel (RLet mid) (JExp J) ∧
    (* its root: the actual reduct under the original annotation, at Θ'' = Θ[R_f ↦ P] *)
    J = MkEJ exrc_Θf exlv_G3 (MkAlCtx (a_restore exrb_Q2 exrb_A2) ∅ exlv_U) (ELet exlv_z tT exrb_rB exlv_k3)
          (sr_lty exrc_kr tT) (MkAlCtx A4 (sr_locset exrc_kr (ac_N exlv_Ωd)) (sr_locset exrc_kr (ac_U exlv_Ωd) ∪ {[lRf]})) ∧
    (* the child roots and the matching mid interface *)
    subtree_at Dlet [0] = Some (rq_tree exrb_Q2 D'') ∧ subtree_at Dlet [1] = Some (le_cont_wk {[lRf]} D2t) ∧
    tconcl (rq_tree exrb_Q2 D'') =
      JExp (MkEJ exrc_Θf exlv_G3 (MkAlCtx (a_restore exrb_Q2 exrb_A2) ∅ exlv_U) exrb_rB tT mid) ∧
    tconcl (le_cont_wk {[lRf]} D2t) =
      JExp (MkEJ exrc_Θf (MkTyCtx (<[exlv_z := tT]> exlv_Γ3) (exlv_Σ ∪ {[lty_loc tT]}) ∅) mid exlv_k3
        (sr_lty exrc_kr tT) (MkAlCtx A4 (sr_locset exrc_kr (ac_N exlv_Ωd)) (sr_locset exrc_kr (ac_U exlv_Ωd) ∪ {[lRf]}))) ∧
    mid = MkAlCtx (a_restore exrb_Q2 A3) (sr_locset exrc_kr ∅) (sr_locset exrc_kr exlv_U ∪ {[lRf]}) ∧
    (* 𝒱 really added: in the mid interface's U, not in the transported continuation's, kept in the output *)
    lRf ∈ ac_U mid ∧ lRf ∉ sr_locset exrc_kr exlv_U ∧ lRf ∈ ac_U (ej_out J) ∧
    lRf ∉ consumed D2t ∧ Avd lRf (expr_binders exlv_k3) ∧
    (* the restored unstarted entry R₂ at the step's post-state (le_restored_wf, le_restored_unresolved) *)
    Unresolved DD exrc_Θf exlv_M exlv_R2 ∧ exrc_Θf !! exlv_R2 = Some P ∧
    AOfSort DD exrc_Θf (a_restore exrb_Q2 exrb_A2) ∧ AOfSort DD exrc_Θf A4 ∧
    AllocWF DD exrc_Θf exlv_S exlv_M (a_restore exrb_Q2 exrb_A2) ∅ ∧
    StoreWF DD exrc_Θf exlv_Σ ∅ (a_restore exrb_Q2 exrb_A2) ∅ exlv_U exlv_M exlv_S.
Proof.
  destruct exrb_lr_pkg as (A3 & D'' & HA3 & Hs & Hpkg).
  pose proof Hpkg as Hpkg'. rewrite <-exrc_lr_Q in Hpkg'.
  destruct (le_rebuild (Γ := exlv_Γ3) (Σ := exlv_Σ) (C := ∅) (E' := CHole) (r := exlr_eB) (e2 := exlv_k3)
    (D1 := exlr_tB) exrc_lr_hyps exsm_lr_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hann & Hmid & HJ & HDlet &
      Hv & Hcc & Hlab & Hcl & Hs0 & Hs1 & HJe & Hτ & HNo & HUo & Hsub & Hsub' & Hlk & Hlk' & Hc1r & Hc2r & Hout &
      HmA & HmN & HmU & Hvq & Hccq & Hvt & Hcct & Hrel & Hvw & Hccw & HV & Hcons & HWon & HWoff & Hdom & HW & HWD2 &
      HMD2 & HQin & HQout & HsR1 & HsR2 & Hs4 & Hawf & Hswf & Hlog & Hwfd).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exrc_lr_ren) as ->.
  assert (HD2' : subtree_at exlr_troot [1] = Some exlv_tk) by reflexivity.
  rewrite HD2' in HD2. injection HD2 as <-.
  unfold exlv_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exlv_tk in *.
  change (le_Q (ac_A exlv_Ω3) (fill CHole exlr_eB) exlv_k3) with (le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3) in *.
  rewrite exrc_lr_Q in *.
  pose proof (le_restored_unresolved (Γ := exlv_Γ3) (Σ := exlv_Σ) (C := ∅) (E' := CHole) (r := exlr_eB)
    (e2 := exlv_k3) exrc_lr_hyps exsm_lr_meta) as Hun. cbv zeta in Hun.
  change (le_Q (ac_A exlv_Ω3) (fill CHole exlr_eB) exlv_k3) with (le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3) in Hun.
  rewrite exrc_lr_Q in Hun.
  assert (HQ2 : exlv_R2 ∈ exrb_Q2) by (by rewrite elem_of_singleton).
  destruct (Hun exlv_R2 HQ2) as (_ & _ & HΘR2 & _ & HunR2).
  destruct (HQin exlv_R2 HQ2) as [HrA2 HrA3].
  assert (HA3R2 : A3 !! exlv_R2 = None).
  { rewrite HA3. assert (H : rg_aenv (rrepl Rr Rfr) exrc_AN2 = rg_aenv (rswp Rr Rfr) exrc_AN2)
      by (apply rg_aenv_swp; exact exrc_AN2_Rfr).
    rewrite H, rg_aenv_swp_other by discriminate. exact exrc_AN2_R2. }
  rewrite exlr_V in *.
  assert (HlV : lRf ∈ ({[lRf]} : LocSet)) by (by rewrite elem_of_singleton).
  split_and!; [done|exact exlr_V|].
  exists A3, D'', D2t, A4, mid, J, Dlet. split_and!.
  - exact Hpkg.
  - exact Hs.
  - exact exrb_A2_R2.
  - exact HA3R2.
  - exact HrA2.
  - exact HrA3.
  - exact HDlet.
  - exact Hv.
  - exact Hcc.
  - exact Hlab.
  - rewrite HJe. reflexivity.
  - exact Hs0.
  - exact Hs1.
  - rewrite Hc1r. reflexivity.
  - rewrite Hc2r. reflexivity.
  - rewrite Hmid. reflexivity.
  - rewrite HmU. set_solver.
  - exact exrb_lRf_U.
  - rewrite HJe. cbn [ej_out ac_U]. set_solver.
  - exact (proj2 (HV lRf HlV)).
  - exact (proj1 (HV lRf HlV)).
  - exact HunR2.
  - rewrite HΘR2. reflexivity.
  - exact HsR1.
  - exact Hs4.
  - exact Hawf.
  - exact Hswf.
Qed.

(** ** 2. The D-LetLoc-Start instance: outer [Q = {R₉}], [Q′ = {R₂}] *)

Notation exrb_AS := (<[RT := Started (fam_const DD Tree LF)]> (ac_A (rs_al {[exlv_R2]} exls_Ω))).

Lemma exrb_ls_pkg :
  ∃ N'' D'',
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) exlv_Σ exsm_C1 exrb_AS N''
      (ac_U (rs_al {[exlv_R2]} exls_Ω)) exrc_A3 ∅ D'' ∧
    AOfSort DD exls_Θ exrb_AS.
Proof.
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_inner_hyps exls_step
    exsm_tgt1 exsm_tgt2)
    as (Lf & c & N'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & _ & HA & HsA & _ & _ & Hpkg).
  unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> ->].
  subst A'''. exists N'', D''. split; [exact Hpkg|exact HsA].
Qed.

Lemma exrb_AS_R2 : exrb_AS !! exlv_R2 = None.
Proof.
  rewrite lookup_insert_ne by discriminate. cbn [rs_al ac_A]. rewrite a_drop_lookup, decide_True; [reflexivity|].
  by rewrite elem_of_singleton.
Qed.

Theorem exrb_ls_rebuild :
  (* outer Q and the [le_Q] set Q′: distinct, both nonempty; 𝒱 empty *)
  exlv_R9 ∈ exlv_Q ∧ le_Q (ac_A exls_Ω) exls_e exlv_k3 = exrb_Q2 ∧ exlv_Q ## exrb_Q2 ∧
  ∃ N'' D'' D2t A4 mid J Dlet,
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) exlv_Σ exsm_C1 exrb_AS N''
      (ac_U (rs_al {[exlv_R2]} exls_Ω)) exrc_A3 ∅ D'' ∧
    AOfSort DD exls_Θ exrb_AS ∧
    (* Q′ restored at the actual inner reduct *)
    exrb_AS !! exlv_R2 = None ∧ exrc_A3 !! exlv_R2 = None ∧
    a_restore exrb_Q2 exrb_AS !! exlv_R2 = Some Unstarted ∧ a_restore exrb_Q2 exrc_A3 !! exlv_R2 = Some Unstarted ∧
    (* the rebuilt T-Let, at C'' = C[L_f^{R_T} ↦ start R_T Tree] *)
    Dlet = le_let_tree mid J (rq_tree exrb_Q2 D'') (le_cont_wk ∅ D2t) ∧
    TValid DD [] Dlet ∧ ClauseComplete Dlet ∧ rlabel Dlet = MkTLabel (RLet mid) (JExp J) ∧
    J = MkEJ exls_Θ (MkTyCtx ∅ exlv_Σ exsm_C1) (MkAlCtx (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)))
          (ELet exlv_z tT exls_r exlv_k3) (sr_lty exrc_k tT)
          (MkAlCtx A4 (sr_locset exrc_k (ac_N exls_Ωd)) (sr_locset exrc_k (ac_U exls_Ωd) ∪ ∅)) ∧
    subtree_at Dlet [0] = Some (rq_tree exrb_Q2 D'') ∧ subtree_at Dlet [1] = Some (le_cont_wk ∅ D2t) ∧
    tconcl (rq_tree exrb_Q2 D'') =
      JExp (MkEJ exls_Θ (MkTyCtx ∅ exlv_Σ exsm_C1)
        (MkAlCtx (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω))) exls_r tT mid) ∧
    tconcl (le_cont_wk ∅ D2t) =
      JExp (MkEJ exls_Θ (MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lty_loc tT]}) exsm_C1) mid exlv_k3
        (sr_lty exrc_k tT) (MkAlCtx A4 (sr_locset exrc_k (ac_N exls_Ωd)) (sr_locset exrc_k (ac_U exls_Ωd) ∪ ∅))) ∧
    mid = MkAlCtx (a_restore exrb_Q2 exrc_A3) (sr_locset exrc_k (ac_N exls_Ω2)) (sr_locset exrc_k (ac_U exls_Ω2) ∪ ∅) ∧
    (* the restored region at the post-state, and the rebuilt input's well-formedness *)
    Unresolved DD exls_Θ exls_M' exlv_R2 ∧
    AOfSort DD exls_Θ (a_restore exrb_Q2 exrb_AS) ∧ AOfSort DD exls_Θ A4 ∧
    AllocWF DD exls_Θ exlv_S exls_M' (a_restore exrb_Q2 exrb_AS) N'' ∧
    StoreWF DD exls_Θ exlv_Σ exsm_C1 (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)) exls_M' exlv_S.
Proof.
  destruct exrb_ls_pkg as (N'' & D'' & Hpkg & Hs).
  pose proof Hpkg as Hpkg'. rewrite <-exle_Q_ls in Hpkg'.
  destruct (le_rebuild (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e) (e2 := exlv_k3)
    (D1 := exls_tstep) exle_hyps_ls exsm_ls_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hann & Hmid & HJ & HDlet &
      Hv & Hcc & Hlab & Hcl & Hs0 & Hs1 & HJe & Hτ & HNo & HUo & Hsub & Hsub' & Hlk & Hlk' & Hc1r & Hc2r & Hout &
      HmA & HmN & HmU & Hvq & Hccq & Hvt & Hcct & Hrel & Hvw & Hccw & HV & Hcons & HWon & HWoff & Hdom & HW & HWD2 &
      HMD2 & HQin & HQout & HsR1 & HsR2 & Hs4 & Hawf & Hswf & Hlog & Hwfd).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ls_ren) as ->.
  assert (HD2' : subtree_at exls_troot [1] = Some exls_tk) by reflexivity.
  rewrite HD2' in HD2. injection HD2 as <-.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *.
  change (le_Q (ac_A exls_Ω) (fill CHole exls_e) exlv_k3) with (le_Q (ac_A exls_Ω) exls_e exlv_k3) in *.
  rewrite exle_Q_ls in *.
  pose proof (le_restored_unresolved (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e)
    (e2 := exlv_k3) exle_hyps_ls exsm_ls_meta) as Hun. cbv zeta in Hun.
  change (le_Q (ac_A exls_Ω) (fill CHole exls_e) exlv_k3) with (le_Q (ac_A exls_Ω) exls_e exlv_k3) in Hun.
  rewrite exle_Q_ls in Hun.
  assert (HQ2 : exlv_R2 ∈ exrb_Q2) by (by rewrite elem_of_singleton).
  destruct (Hun exlv_R2 HQ2) as (_ & _ & _ & _ & HunR2).
  destruct (HQin exlv_R2 HQ2) as [HrA2 HrA3].
  split_and!.
  - unfold exlv_Q. by rewrite elem_of_singleton.
  - exact exle_Q_ls.
  - unfold exlv_Q. apply disjoint_singleton_l, not_elem_of_singleton. discriminate.
  - exists N'', D'', D2t, A4, mid, J, Dlet. split_and!.
    + exact Hpkg.
    + exact Hs.
    + exact exrb_AS_R2.
    + exact exrc_A3_R2.
    + exact HrA2.
    + exact HrA3.
    + exact HDlet.
    + exact Hv.
    + exact Hcc.
    + exact Hlab.
    + rewrite HJe. reflexivity.
    + exact Hs0.
    + exact Hs1.
    + rewrite Hc1r. reflexivity.
    + rewrite Hc2r. reflexivity.
    + rewrite Hmid. reflexivity.
    + exact HunR2.
    + exact HsR1.
    + exact Hs4.
    + exact Hawf.
    + exact Hswf.
Qed.

(** ** 5. A nonempty outer context: [E_out = let x : tT = □ in x], [p = [0]], [Q′ = {R₂}] *)

Lemma exrb_outer_pkg :
  ∃ N'' A''' D'',
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) CHole (ls_sd LT LF RT Tree)
      exlv_Σ exsm_C1 exrb_AS N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)) A''' ∅ D'' ∧
    AOfSort DD exls_Θ exrb_AS.
Proof.
  destruct exsm_inner_outer as (D01 & Qo & po & _ & _ & _ & H).
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H exsm_stepO exsm_tgt1 exsm_tgt2)
    as (Lf & c & N'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & _ & _ & HsA & _ & _ & Hpkg).
  unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> ->].
  exists N'', A''', D''. split; [exact Hpkg|exact HsA].
Qed.

Theorem exrb_outer_rebuild :
  exsm_Eo ≠ CHole ∧
  ∃ A''' D'' D2t A4 mid J Dlet,
    TValid DD [] Dlet ∧ ClauseComplete Dlet ∧ rlabel Dlet = MkTLabel (RLet mid) (JExp J) ∧
    Dlet = le_let_tree mid J (rq_tree exrb_Q2 D'') (le_cont_wk ∅ D2t) ∧
    ej_e J = ELet exlv_z tT exls_r exlv_k3 ∧
    (* the rebuilt let sits in the outer context: E_out[let x = e₁'' in e₂] is the whole reduct *)
    fill exsm_Eo (ej_e J) = fill (ctx_comp exsm_Eo (CLet exlv_z tT CHole exlv_k3)) exls_r ∧
    fill exsm_Eo (ej_e J) = ELet exsm_x tT (ELet exlv_z tT exls_r exlv_k3) (EVal (VVar exsm_x)) ∧
    ac_A (ej_in J) = a_restore exrb_Q2 exrb_AS ∧ a_restore exrb_Q2 exrb_AS !! exlv_R2 = Some Unstarted ∧
    ac_A mid = a_restore exrb_Q2 A''' ∧ a_restore exrb_Q2 A''' !! exlv_R2 = Some Unstarted ∧
    subtree_at Dlet [0] = Some (rq_tree exrb_Q2 D'') ∧ subtree_at Dlet [1] = Some (le_cont_wk ∅ D2t) ∧
    AOfSort DD exls_Θ (a_restore exrb_Q2 exrb_AS) ∧ AOfSort DD exls_Θ A4.
Proof.
  destruct exrb_outer_pkg as (N'' & A''' & D'' & Hpkg & Hs).
  pose proof Hpkg as Hpkg'. rewrite <-exle_Q_ls in Hpkg'.
  destruct (le_rebuild (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e) (e2 := exlv_k3)
    (D1 := exls_tstep) exsm_hyps_outer exsm_metaO eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hann & Hmid & HJ & HDlet &
      Hv & Hcc & Hlab & Hcl & Hs0 & Hs1 & HJe & Hτ & HNo & HUo & Hsub & Hsub' & Hlk & Hlk' & Hc1r & Hc2r & Hout &
      HmA & HmN & HmU & Hvq & Hccq & Hvt & Hcct & Hrel & Hvw & Hccw & HV & Hcons & HWon & HWoff & Hdom & HW & HWD2 &
      HMD2 & HQin & HQout & HsR1 & HsR2 & Hs4 & Hawf & Hswf & Hlog & Hwfd).
  change (le_Q (ac_A exls_Ω) (fill CHole exls_e) exlv_k3) with (le_Q (ac_A exls_Ω) exls_e exlv_k3) in *.
  rewrite exle_Q_ls in *.
  assert (HQ2 : exlv_R2 ∈ exrb_Q2) by (by rewrite elem_of_singleton).
  destruct (HQin exlv_R2 HQ2) as [HrA2 HrA3].
  split; [discriminate|].
  exists A''', D'', D2t, A4, mid, J, Dlet. split_and!.
  - exact Hv.
  - exact Hcc.
  - exact Hlab.
  - exact HDlet.
  - exact Hsub.
  - exact Hlk'.
  - rewrite Hsub. reflexivity.
  - rewrite HJe. reflexivity.
  - exact HrA2.
  - exact HmA.
  - exact HrA3.
  - exact Hs0.
  - exact Hs1.
  - exact HsR1.
  - exact Hs4.
Qed.

(** ** 3. A continuation that consumes: [Examples.LEValue]'s [exlv2_main] *)

(** Transport keeps a node's consumed set: it keeps the rule's data, the
    subject and the type. *)
Lemma exrb_TrLab_consumed ΔN lab lab' : TrLab ΔN lab lab' → node_consumed lab' = node_consumed lab.
Proof.
  destruct lab as [r J], lab' as [r' J']. intros [Hr HJ]. cbn [lrule lconcl] in Hr, HJ. unfold node_consumed.
  cbn [lrule lconcl].
  destruct r; cbn in Hr; try (destruct Hr as (? & -> & _)); try (destruct Hr as (? & ->)); try subst r'; try reflexivity.
  destruct J as [j|j|j|j]; cbn in HJ; [|destruct HJ as (j' & -> & _); reflexivity|done|done].
  destruct HJ as (j' & -> & _ & _ & He & Ht & _). destruct j, j'. cbn in He, Ht. by subst.
Qed.

Lemma exrb_lt_pkg :
  ∃ N'' A'' A''' D'',
    ReductPackageAt exlv2_DD FDf exlv2_b (rs_tree exlv2_Q' exlv2_ttags)
      (MkEJ exlv2_Θ exlv2_G0 (rs_al exlv2_Q' exlv2_Ω0) exlv2_r exlv2_t1 (rs_al exlv2_Q' exlv2_Ω1)) ∅ exlv2_Uf [] exlv2_M0
      exlv2_Θ [] exlv2_M' exlv2_r' exlv2_E CHole exlv2_sd ∅ exlv2_C1 A'' N'' ∅ A''' ∅ D'' ∧
    AOfSort exlv2_DD exlv2_Θ A''.
Proof.
  destruct (lem_preservation_lt exlv2_DD FDf exlv2_b exlv2_Θ [] exlv2_M0 exlv2_E _ _ _ _ _ exlv2_G0 _ exlv2_L1 exlv2_Lw
    exlv2_ρ1 Succ exlv2_e0 exlv2_t1 _ ∅ exlv2_Uf exlv2_Θ [] exlv2_M' exlv2_r' exlv2_inner_hyps exlv2_step
    (λ x Hx, exlv2_tgt_empty _ x Hx) (λ Lf c _ _ x Hx, exlv2_tgt_empty _ x Hx))
    as (Lf & c & L0 & N'' & A'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & _ & _ & _ & _ & HsA & _ & _ & Hpkg).
  unfold exlv2_M' in HM.
  destruct (SoCal.Examples.PreservationLT.pick_unique exlv2_M0 exlv2_ρ1 Lf exlv2_LF (tag_next c) (tag_next exlv2_c) exlv2_M0_kF HM)
    as [-> _].
  exists N'', A'', A''', D''. split; [exact Hpkg|exact HsA].
Qed.

Lemma exrb_lt_Q : exlv2_Q' = ∅.
Proof.
  apply set_eq. intros R. unfold exlv2_Q'. rewrite elem_of_le_Q. split; [|set_solver].
  intros (_ & HA & _). cbn in HA. unfold exlv2_A0 in HA. apply lookup_singleton_Some in HA as [_ [=]].
Qed.

Theorem exrb_lt_rebuild :
  exlv2_Q' = ∅ ∧
  ∃ A'' A''' D'' D2t mid J Dlet,
    AOfSort exlv2_DD exlv2_Θ A'' ∧
    (* the rebuilt T-Let at the actual Tags step, FD = [f] *)
    Dlet = le_let_tree mid J (rq_tree exlv2_Q' D'') (le_cont_wk ∅ D2t) ∧
    TValid exlv2_DD FDf Dlet ∧ ClauseComplete Dlet ∧ rlabel Dlet = MkTLabel (RLet mid) (JExp J) ∧
    ej_e J = ELet exlv2_x exlv2_t1 exlv2_r' exlv2_e2 ∧ ac_A mid = a_restore exlv2_Q' A''' ∧
    (* the transported continuation consumes MkW's two factored fields *)
    exlv2_l1 ∈ consumed D2t ∧ exlv2_l2 ∈ consumed D2t ∧ consumed (le_cont_wk ∅ D2t) = consumed D2t ∧
    (* each at the region R_w named by e₂ (consumed_regions); 𝒱 is empty off D-LetRegion *)
    (∀ x, x ∈ consumed D2t → NRegion (pos_region (loc_pos x)) ∈ expr_names exlv2_e2) ∧
    NRegion exlv2_Rw ∈ expr_names exlv2_e2.
Proof.
  destruct exrb_lt_pkg as (N'' & A'' & A''' & D'' & Hpkg & Hs).
  destruct (le_rebuild (Γ := ∅) (Σ := ∅) (C := exlv2_C0) (x := exlv2_x) (t1 := exlv2_t1) (E' := CHole) (r := exlv2_r)
    (e2 := exlv2_e2) (D1 := exlv2_ttags) (Ωin := exlv2_Ω0) (O1 := exlv2_Ω1) exlv2_hyps exlv2_meta eq_refl eq_refl Hpkg
    eq_refl ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hann & Hmid & HJ & HDlet &
      Hv & Hcc & Hlab & Hcl & Hs0 & Hs1 & HJe & Hτ & HNo & HUo & Hsub & Hsub' & Hlk & Hlk' & Hc1r & Hc2r & Hout &
      HmA & HmN & HmU & Hvq & Hccq & Hvt & Hcct & Hrel & Hvw & Hccw & HV & Hcons & HWon & HWoff & Hdom & HW & HWD2 &
      HMD2 & HQin & HQout & HsR1 & HsR2 & Hs4 & Hawf & Hswf & Hlog & Hwfd).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlv2_ren) as ->.
  assert (HD2' : subtree_at exlv2_tmain [1] = Some exlv2_tlety) by reflexivity.
  rewrite HD2' in HD2. injection HD2 as <-.
  assert (Hmem : ∀ x, x = exlv2_l1 ∨ x = exlv2_l2 → x ∈ consumed D2t).
  { intros x Hx. apply consumed_occurrences.
    destruct (rtree_rel_label_at (TrLab ∅) _ _ [1; 0; 0] _ Hrel eq_refl) as (lab' & Hl' & Htr).
    exists [1; 0; 0], lab'. split; [exact Hl'|]. rewrite (exrb_TrLab_consumed _ _ _ Htr).
    apply elem_of_union_l, elem_of_list_to_set, elem_of_list_fmap.
    destruct Hx as [->| ->]; [exists 1|exists 2]; (split; [reflexivity|apply elem_of_seq; cbn; rewrite ?decide_True by discriminate; cbn; lia]). }
  assert (Hreg : ∀ x, x ∈ consumed D2t → NRegion (pos_region (loc_pos x)) ∈ expr_names exlv2_e2).
  { intros x Hx. rewrite <-Hcons in Hx. exact (consumed_regions _ _ _ _ _ _ _ _ _ x Hvw Hc2r Hx). }
  split; [exact exrb_lt_Q|].
  exists A'', A''', D'', D2t, mid, J, Dlet. split_and!.
  - exact Hs.
  - exact HDlet.
  - exact Hv.
  - exact Hcc.
  - exact Hlab.
  - exact Hsub.
  - exact HmA.
  - apply Hmem. by left.
  - apply Hmem. by right.
  - exact Hcons.
  - exact Hreg.
  - exact (Hreg exlv2_l1 (Hmem exlv2_l1 (or_introl eq_refl))).
Qed.

(** Component, at item 1's D-LetRegion data: the census half of the
    side condition. 𝒱's region [R_f] is not named by [e₂], so no valid
    derivation of [e₂] consumes [L^{R_f}] ([le_V_facts] (c), (d)). Here
    [e₂]'s only constructor is [MkP L₂^{R₂} []], which consumes nothing. *)
Theorem exrb_lr_census :
  sd_QB (lr_sd Rr Rfr) = [Rfr] ∧ NRegion Rfr ∉ expr_names exlv_k3 ∧
  (∀ t Θ2 G2 Ω2 τ2 Ω2', TValid DD [] t → tconcl t = JExp (MkEJ Θ2 G2 Ω2 exlv_k3 τ2 Ω2') → lRf ∉ consumed t).
Proof.
  destruct exrb_lr_pkg as (A3 & D'' & _ & _ & Hpkg).
  pose proof Hpkg as Hpkg'. rewrite <-exrc_lr_Q in Hpkg'.
  destruct (le_V_facts (Γ := exlv_Γ3) (Σ := exlv_Σ) (C := ∅) (E' := CHole) (r := exlr_eB) (e2 := exlv_k3)
    (D1 := exlr_tB) exrc_lr_hyps exsm_lr_meta Hpkg') as (_ & _ & Hc & Hd & _ & _).
  rewrite exlr_V in Hc, Hd.
  assert (HlV : lRf ∈ ({[lRf]} : LocSet)) by (by rewrite elem_of_singleton).
  split_and!; [reflexivity|exact (Hc lRf HlV)|].
  intros t Θ2 G2 Ω2 τ2 Ω2' Hv Hct. exact (Hd t Θ2 G2 Ω2 τ2 Ω2' Hv Hct lRf HlV).
Qed.

(** ** 4. Annotation stability: identity, atom renaming, region renaming *)

(** Identity: D-DataConstructor [Leaf Lc3^ρB] under [let z : Tree@Lc3^ρB = □ in eBw]. *)
Theorem exrb_annot_identity :
  sd_ren (dc_sd lc3) = sr_ren SR_id ∧ rn_lty (sd_ren (dc_sd lc3)) exle_tL = exle_tL.
Proof.
  split.
  - exact (step_meta_ren DD [] _ _ _ _ _ _ _ _ _ _ _ exsm_dc_meta exsm_dc_ren).
  - exact (le_annot_fixed (E' := CHole) (r := exle_eL) exle_hz exsm_dc_meta).
Qed.

(** Atom renaming: D-LetLoc-Advance-Tags [L₁ ↦ L_F] at [exlv2_main], whose
    annotation [Nat@L_w^{ρ₁}] sits at the renamed binder's own position
    [ρ₁]; and D-LetLoc-Start [L_T ↦ L_f] at [exls_troot]. The renaming does
    move an annotation naming the binder's atom. *)
Theorem exrb_annot_atom :
  sd_ren exlv2_sd = sr_ren (SR_atom exlv2_L1 exlv2_LF) ∧ rn_lty (sd_ren exlv2_sd) exlv2_t1 = exlv2_t1 ∧
  loc_pos (lty_loc exlv2_t1) = exlv2_ρ1 ∧ sr_lty (SR_atom exlv2_L1 exlv2_LF) (MkLTy Nat exlv2_k1) = MkLTy Nat exlv2_kF ∧
  sd_ren (ls_sd LT LF RT Tree) = sr_ren (SR_atom LT LF) ∧ rn_lty (sd_ren (ls_sd LT LF RT Tree)) tT = tT.
Proof.
  split_and!.
  - exact (step_meta_ren _ _ _ _ _ _ _ _ _ _ _ _ _ exlv2_meta exlv2_ren).
  - exact (le_annot_fixed (G := exlv2_G0) (x := exlv2_x) (t1 := exlv2_t1) (E' := CHole) (r := exlv2_r) (e2 := exlv2_e2)
      exlv2_hyps exlv2_meta).
  - reflexivity.
  - cbn [sr_lty]. unfold am_lty, am_loc, repl. cbn [lty_ty lty_loc loc_atom loc_pos].
    rewrite decide_True by reflexivity. reflexivity.
  - exact (step_meta_ren _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_ls_meta exlc_ls_ren).
  - exact (le_annot_fixed (E' := CHole) (r := exls_e) exle_hyps_ls exsm_ls_meta).
Qed.

(** Region renaming: D-LetRegion [R ↦ R_f] at [exlr_troot]. *)
Theorem exrb_annot_region :
  sd_ren (lr_sd Rr Rfr) = sr_ren (SR_region Rr Rfr) ∧ rn_lty (sd_ren (lr_sd Rr Rfr)) tT = tT ∧
  sr_lty (SR_region Rr Rfr) (MkLTy P lR) = MkLTy P lRf.
Proof.
  split_and!.
  - exact (step_meta_ren _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_lr_meta exrc_lr_ren).
  - exact (le_annot_fixed (E' := CHole) (r := exlr_eB) exrc_lr_hyps exsm_lr_meta).
  - cbn [sr_lty]. unfold rg_lty, rg_loc, rg_pos, rrepl. cbn [lty_ty lty_loc loc_atom loc_pos pos_region pos_path].
    rewrite decide_True by reflexivity. reflexivity.
Qed.

(** ** 6. Rejection: neither the restoration of Q′ nor the addition of 𝒱 can be dropped (item 1's data) *)

Theorem exrb_reject_lr :
  ∃ A3 D'' D2t mid Ωin2,
    (* the restored first premise ends at mid; the transported continuation, before 𝒱, starts at Ωin2 *)
    (∃ G e t, tconcl (rq_tree exrb_Q2 D'') = JExp (MkEJ exrc_Θf G (MkAlCtx (a_restore exrb_Q2 exrb_A2) ∅ exlv_U) e t mid)) ∧
    TValid DD [] D2t ∧ (∃ G τ Ωo, tconcl D2t = JExp (MkEJ exrc_Θf G Ωin2 exlv_k3 τ Ωo)) ∧
    (* without 𝒱 the interfaces disagree at L^{R_f} *)
    lRf ∈ ac_U mid ∧ lRf ∉ ac_U Ωin2 ∧ ¬ AlCtxEq mid Ωin2 ∧
    (* without the restoration the first premise would end at A''' itself, missing R₂; no derivation of e₂ starts
       at any environment equivalent to it *)
    A3 !! exlv_R2 = None ∧ ac_A mid = a_restore exrb_Q2 A3 ∧ ac_A mid ≠ A3 ∧
    (∀ t Θ G A N U τ Ωo, AEnvEq A A3 → TValid DD [] t → tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) exlv_k3 τ Ωo) → False).
Proof.
  destruct exrb_lr_pkg as (A3 & D'' & HA3 & Hs & Hpkg).
  pose proof Hpkg as Hpkg'. rewrite <-exrc_lr_Q in Hpkg'.
  destruct (le_cont_weakened (Γ := exlv_Γ3) (Σ := exlv_Σ) (C := ∅) (E' := CHole) (r := exlr_eB) (e2 := exlv_k3)
    (D1 := exlr_tB) exrc_lr_hyps exsm_lr_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hvq & Hccq & Hcq & HmA & HmN & HmU & Hv2t &
      Hcc2t & Hrel & Hc2t & _).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exrc_lr_ren) as ->.
  assert (HD2' : subtree_at exlr_troot [1] = Some exlv_tk) by reflexivity.
  rewrite HD2' in HD2. injection HD2 as <-.
  unfold exlv_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  change (le_Q (ac_A exlv_Ω3) (fill CHole exlr_eB) exlv_k3) with (le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3) in *.
  rewrite exrc_lr_Q in *. rewrite exlr_V in *.
  assert (HA3R2 : A3 !! exlv_R2 = None).
  { rewrite HA3. assert (H : rg_aenv (rrepl Rr Rfr) exrc_AN2 = rg_aenv (rswp Rr Rfr) exrc_AN2)
      by (apply rg_aenv_swp; exact exrc_AN2_Rfr).
    rewrite H, rg_aenv_swp_other by discriminate. exact exrc_AN2_R2. }
  assert (Hr2 : a_restore exrb_Q2 A3 !! exlv_R2 = Some Unstarted) by (apply a_restore_new; [done|set_solver]).
  exists A3, D'', D2t, (le_mid exrc_kr exrb_Q2 A3 exlv_Ω3 {[lRf]}),
    (MkAlCtx (a_restore exrb_Q2 A3) (sr_locset exrc_kr (ac_N exlv_Ω3)) (sr_locset exrc_kr (ac_U exlv_Ω3))).
  assert (HU : lRf ∉ sr_locset exrc_kr (ac_U exlv_Ω3)) by exact exrb_lRf_U.
  split_and!.
  - do 3 eexists. exact Hcq.
  - exact Hv2t.
  - do 3 eexists. exact Hc2t.
  - cbn [le_mid ac_U]. set_solver.
  - exact HU.
  - intros (_ & _ & HU'). cbn [le_mid ac_U] in HU'. apply HU. rewrite <-HU'. set_solver.
  - exact HA3R2.
  - reflexivity.
  - cbn [le_mid ac_A]. intros Heq. rewrite Heq, HA3R2 in Hr2. discriminate Hr2.
  - intros t Θ G A N U τ Ωo HAe Hvt Hct.
    assert (HA : A !! exlv_R2 = None).
    { specialize (HAe exlv_R2). rewrite HA3R2 in HAe. destruct (A !! exlv_R2); [destruct HAe|done]. }
    destruct exrc_reject_unrestored as (_ & _ & _ & _ & Hno). exact (Hno t Θ G A N U τ Ωo HA Hvt Hct).
Qed.
