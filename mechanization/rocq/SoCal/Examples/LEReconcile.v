(** * lem:preservation-le, restoring Q′ and transporting the carried continuation: examples

    Labels. "complete application": a theorem of [Results.CallCone] /
    [Results.LEReconcile] applied with every hypothesis discharged at an
    actual valid, clause-complete T-Let with a fully discharged [PresHyps],
    the actual [BasicStep] with its linked [StepMeta], and an inner
    [ReductPackageAt] produced by a per-rule package theorem at the
    [le_Q]-restricted first premise (from [le_inner_hyps]); the three exposed
    premises of [le_transport_cont_nc] are discharged there ([e₁'' = E'[r'']]
    by [eq_refl]; the T-FunctionDef premise vacuously, the redex being no
    call; [AOfSort Θ'' A'''] from the package theorem's own sort clause).
    "derivation-level": a theorem applied at an actual valid,
    clause-complete derivation, no configuration, step or package.
    "rejection": a contradiction test. "component": a lemma used on the
    way.

    1. [exrc_ls_transport] (complete application of [le_transport_cont_nc]):
       [exle_hyps_ls] ([SoCal.Examples.LERemoval]) at [exls_troot]
       ([let z = (letloc L_T^{R_T} = start R_T Tree in …) in
         letloc L₂^{R₂} = start R₂ P in let q = MkP L₂^{R₂} in z]),
       outer [Q = {R₉}], [Q' = le_Q … = {R₂}], [Q ## Q']; the linked
       [exsm_ls_meta] ([SoCal.Examples.StepMeta]); [lem_preservation_ls] at
       [exsm_inner_hyps] ([exrc_ls_pkg], component); the carried
       continuation [exsm_D2w]. [R₂] is unstarted at the T-Let's input and
       in [D₁]'s output, and is NOT a key of the package's output [A''' =
       (A_S ∖ R₂)[L_T ↦ L_f]]; [a_restore {R₂} A'''] has [R₂ ↦ φ]; that
       restored environment is the restored first premise's output and the
       transported continuation [D₂t]'s input (Leibniz). Item 2's reading:
       the continuation starts [R₂]: [R₂.ε ∈ MustAgree(D₂w)], with the
       common defined observation [φ] read at both sides. The output
       characterization on and off [W(D₂w)] is restated. (Here the
       replacement observes as the carried input everywhere.)
    2. [exrc_lr_transport] (complete application of [le_transport_cont_nc];
       [exrc_lr_hyps]: new [PresHyps] at the T-Let [exlr_troot] itself,
       every field discharged; [exrc_lr_pkg]: [lem_preservation_lr] at
       [le_inner_hyps]' contract, component): [exlr_troot =
       let z = (letregion R : P in letregion R' : P in letloc L^R = start R
       in …) in letloc L₂^{R₂} = start R₂ P in …], [Q = {R₉}], [Q' = {R₂}],
       the D-LetRegion step with fresh [R_f]. Items 1, 2 again ([R₂]
       restored from a missing key; [R₂.ε ∈ MustAgree], common [φ]);
       item 5: [sd_QB = [R_f]], [Θ'' = Θ[R_f ↦ P] ≠ Θ], [R_f] in no
       [MustAgree] position (from [MustAgree_dom]: the carried input keys
       no [R_f]); item 3: the replacement differs observably from the
       carried input at [R_f.ε] (carried: no key, undefined; replacement:
       [L^{R_f.ε}], the reduct's now-global [R_f] family), and transport is
       still allowed because [R_f.ε ∉ MustAgree], [R_f] and [L] are no
       binders of [e₂], and [TAvoid] holds; [𝒱 = {L^{R_f}}] stays visible,
       not added to [D₂t]'s [U], with its binder avoidance.
    3. [exrc_call_cone] (derivation-level application of
       [cor_call_cone_agreement]; degenerate, see below): [Examples.ClaimBelow]'s [tCz],
       [let z = f [Lc3^ρ] () in eBw], [ρ = R_o.(MkBox,1)]: [𝒞° ∋ ρ.(Node,1)]
       (nonempty, [π₀ ≠ []]), the three cone conditions at the
       continuation's input relative to the call's input (derived from the
       T-App's premises in [ex_ctx_call]), and the corollary's agreement
       on [MustAgree(D₂) ∩ 𝒞°].
    4. [exrc_reject_unrestored] (rejection, at item 1's data): without the
       restoration, [A'''] observes as [a_restore {R₂} A'''] off [R₂] but
       nothing at [R₂.ε ∈ MustAgree(D₂w)], so no common defined
       observation exists there; and no valid derivation of the
       continuation [k3] has an input lacking [R₂] (its T-LetLoc-Start reads
       [A(R₂.ε) = φ], [tinv_start]).

    Unmet / not constructed.
    - The D-App cone exception inside the transport itself
      ([le_transport_cont_nc] at a D-App step): no T-Let contract whose
      first premise's redex is a call has an actual package here.
      [Examples.PreservationAP]'s package is at the call under
      [E_out = let x = □ in x], not at a T-Let contract; a T-Let-level
      [PresHyps] for [exap_tlet] (or a configuration whose main is that
      let) and the conversion of its inner contract to [APHyps] were not
      built. Its call has [π₀ = []], so the cone part there would be
      vacuous. Item 3 is therefore at derivation level only, and it is
      degenerate: [D₁] is the T-App itself (the corollary is read at
      address [[]]), so [A_•] is [D₂]'s own input, the cone conditions are
      [T-App]'s where-clause facts ([ConeInv … AB0 AB0 …], cone-agree
      reflexive), and its conclusion at the one [𝒞°] position is proved
      directly as well; the case the TeX says needs the inner package (the
      call not [D₁]'s last rule) and [ConeInv_transfer] are not exercised.
    - [MustAgree(tBw) ∩ 𝒞°] is not shown nonempty (nor empty): [tBw]'s
      reads are its constructors' destinations and the field links' bound
      positions, none exhibited in [𝒞°]; the agreement conclusion is
      stated for all such positions without a witness.
    - A nonempty inner focus [E' ≠ □]: every inner package here comes from
      a per-rule package theorem (focus [□]); a package at [E' ≠ □] would
      be a let package, which is not available. None is manufactured.
    - [FD = []] in items 1, 2 and the rejection; [FD = [f]] in item 3. *)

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
  Results.LERestore Results.LEReconcile Results.ConeBlock Results.CallCone
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot
  Examples.PreservationLV Examples.PreservationLT Examples.PreservationLS Examples.PreservationLR Examples.LERemoval
  Examples.LECarry Examples.StepMeta Examples.DAppPackage.

(** ** Helpers *)

(** An absent key observes nothing, at every position of its region. *)
Lemma exrc_obs_absent Θ A q : A !! pos_region q = None → obs_at DD Θ A q = None.
Proof.
  destruct q as [R π]. unfold obs_at, observe. cbn [pos_region pos_path]. intros HA.
  destruct (Θ !! R) as [τR|]; simpl; [|done]. case_decide; [|done]. by rewrite HA.
Qed.

(** ** 1, 2, 6. The LS instance: [exls_troot], outer [Q = {R₉}], [Q' = {R₂}]

    [let z : tT = (letloc L_T^{R_T} = start R_T Tree in …) in
     letloc L₂^{R₂} = start R₂ P in let q = MkP L₂^{R₂} in z]; the step is
    D-LetLoc-Start at [L_T] ([L_f = LF]); the contract [exle_hyps_ls]
    ([SoCal.Examples.LERemoval]) at the T-Let; the linked metadata
    [exsm_ls_meta]; the inner package [lem_preservation_ls] at the
    [le_Q]-restricted first premise ([exsm_inner_hyps]), with its [A''']
    equation and sort kept. *)

Lemma exrc_ls_pkg :
  ∃ N'' D'',
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) exlv_Σ exsm_C1
      (<[RT := Started (fam_const DD Tree LF)]> (ac_A (rs_al {[exlv_R2]} exls_Ω))) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω))
      (am_aenv (repl LT LF) (ac_A (rs_al {[exlv_R2]} exls_Ω2))) ∅ D'' ∧
    AOfSort DD exls_Θ (am_aenv (repl LT LF) (ac_A (rs_al {[exlv_R2]} exls_Ω2))).
Proof.
  destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_inner_hyps exls_step
    exsm_tgt1 exsm_tgt2)
    as (Lf & c & N'' & A''' & D'' & _ & _ & _ & _ & HM & _ & _ & _ & _ & HA & _ & Hs & _ & Hpkg).
  unfold exls_M' in HM. destruct (exls_pick_unique exls_M RT Lf LF c (cTree 0 0) exls_M_LF HM) as [-> ->].
  subst A'''. exists N'', D''. split; [exact Hpkg|exact Hs].
Qed.

Notation exrc_A3 := (am_aenv (repl LT LF) (ac_A (rs_al {[exlv_R2]} exls_Ω2))).
Notation exrc_k := (SR_atom LT LF).

Lemma exrc_A3_R2 : exrc_A3 !! exlv_R2 = None.
Proof. unfold am_aenv. rewrite lookup_fmap. cbn [rs_al ac_A]. rewrite a_drop_lookup, decide_True by set_solver. done. Qed.

Lemma exrc_paths_P : PathOf DD P [].
Proof. constructor. Qed.

(** The complete application. *)
Theorem exrc_ls_transport :
  (* the outer rooted set and the [le_Q] removal set: distinct, both nonempty *)
  exlv_R9 ∈ exlv_Q ∧ le_Q (ac_A exls_Ω) exls_e exlv_k3 = {[exlv_R2]} ∧ exlv_Q ## {[exlv_R2]} ∧
  (* R₂ is unstarted at the T-Let's input and in the first premise's output, keyed nowhere in the package's output *)
  exls_A !! exlv_R2 = Some Unstarted ∧ exls_AS !! exlv_R2 = Some Unstarted ∧ exrc_A3 !! exlv_R2 = None ∧
  ∃ N'' D'' D2t A4,
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exls_tstep)
      (MkEJ exls_Θ exls_G (rs_al {[exlv_R2]} exls_Ω) exls_e tT (rs_al {[exlv_R2]} exls_Ω2)) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' exls_r exlv_E3 CHole (ls_sd LT LF RT Tree) exlv_Σ exsm_C1
      (<[RT := Started (fam_const DD Tree LF)]> (ac_A (rs_al {[exlv_R2]} exls_Ω))) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω))
      exrc_A3 ∅ D'' ∧
    (* restored: the missing key becomes an unstarted entry *)
    a_restore {[exlv_R2]} exrc_A3 !! exlv_R2 = Some Unstarted ∧
    (* the restored first premise ends at the restored output … *)
    TValid DD [] (rq_tree {[exlv_R2]} D'') ∧ ClauseComplete (rq_tree {[exlv_R2]} D'') ∧
    (∃ J, tconcl (rq_tree {[exlv_R2]} D'') = JExp J ∧ ac_A (ej_out J) = a_restore {[exlv_R2]} exrc_A3) ∧
    (* … which is the transported continuation's input *)
    TValid DD [] D2t ∧ ClauseComplete D2t ∧ rtree_rel (TrLab ∅) exsm_D2w D2t ∧
    tconcl D2t = JExp (MkEJ exls_Θ (MkTyCtx (<[exlv_z := tT]> ∅) (exlv_Σ ∪ {[lr Lb]}) exsm_C1)
        (MkAlCtx (a_restore {[exlv_R2]} exrc_A3) (sr_locset exrc_k (ac_N exls_Ω2)) (sr_locset exrc_k (ac_U exls_Ω2)))
        exlv_k3 (sr_lty exrc_k tT)
        (MkAlCtx A4 (sr_locset exrc_k (ac_N exls_Ωd)) (sr_locset exrc_k (ac_U exls_Ωd)))) ∧
    (* the continuation starts the restored region: R₂.ε ∈ MustAgree(D₂w), with the common defined observation φ *)
    MustAgree DD exsm_D2w (MkPos exlv_R2 []) ∧
    obs_at DD exls_Θ (sr_aenv exrc_k exls_AS) (MkPos exlv_R2 []) = Some OPhi ∧
    obs_at DD exls_Θ (a_restore {[exlv_R2]} exrc_A3) (MkPos exlv_R2 []) = Some OPhi ∧
    (* the transport output off W(D₂w) is the restored output; on W, the renamed original output *)
    (∀ q, ¬ W DD exsm_D2w q → obs_at DD exls_Θ A4 q = obs_at DD exls_Θ (a_restore {[exlv_R2]} exrc_A3) q) ∧
    (∀ q, W DD exsm_D2w q → obs_at DD exls_Θ A4 q = obs_at DD exls_Θ (sr_aenv exrc_k exls_A3) q).
Proof.
  destruct exrc_ls_pkg as (N'' & D'' & Hpkg & Hs).
  pose proof Hpkg as Hpkg'. rewrite <-exle_Q_ls in Hpkg'.
  destruct (le_transport_cont_nc (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e) (e2 := exlv_k3)
    (D1 := exls_tstep) exle_hyps_ls exsm_ls_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlc_ls_ren) as ->.
  assert (HD2' : subtree_at exls_troot [1] = Some exls_tk) by reflexivity.
  rewrite HD2' in HD2. injection HD2 as <-.
  unfold exls_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exls_tk in *. cbv zeta in Hrest. change (fill CHole exls_e) with exls_e in Hrest. rewrite exle_Q_ls in Hrest.
  destruct Hrest as (Hv2 & Hcc2 & Hc2w & HW & HMA & Hvr & Hccr & Hcr & HQf & Hag & Hav & Hsr & Hvt & Hcct & Hrel & Hct &
    HT1 & HT2 & Hdom & Hs4 & HV).
  fold exsm_D2w in *.
  assert (HQ2 : exlv_R2 ∈ ({[exlv_R2]} : gset Region)) by set_solver.
  destruct (HQf exlv_R2 HQ2) as [Hc_un Hr_un].
  assert (HMA2 : MustAgree DD exsm_D2w (MkPos exlv_R2 [])).
  { apply HMA. exists (MkPos exlv_R2 []). split; [reflexivity|exact exlc_ma_tk]. }
  assert (Hphi_c : obs_at DD exls_Θ (sr_aenv exrc_k exls_AS) (MkPos exlv_R2 []) = Some OPhi).
  { exact (obs_at_unstarted DD exls_Θ _ exlv_R2 [] P eq_refl exrc_paths_P Hc_un). }
  split_and!.
  - unfold exlv_Q. set_solver.
  - exact exle_Q_ls.
  - unfold exlv_Q. apply disjoint_singleton_l, not_elem_of_singleton. discriminate.
  - reflexivity.
  - reflexivity.
  - exact exrc_A3_R2.
  - exists N'', D'', D2t, A4. split_and!.
    + exact Hpkg.
    + exact Hr_un.
    + exact Hvr.
    + exact Hccr.
    + eexists. split; [exact Hcr|reflexivity].
    + exact Hvt.
    + exact Hcct.
    + exact Hrel.
    + exact Hct.
    + exact HMA2.
    + exact Hphi_c.
    + destruct (Hag _ HMA2) as (o & Ho1 & Ho2). pose proof (eq_trans (eq_sym Ho1) Hphi_c) as Ho. injection Ho as ->. exact Ho2.
    + exact HT2.
    + exact HT1.
Qed.

(** Rejection: the inner output without the restoration. [A'''] observes
    as [a_restore {R₂} A'''] at every position off [R₂], but at [R₂.ε] —
    the carried continuation's [start R₂], in [MustAgree(D₂w)] — it
    observes nothing, so the agreement [le_reconcile_r] requires fails
    there; and no valid derivation of the continuation [k3] reads any
    input lacking [R₂] (its T-LetLoc-Start reads [A(R₂.ε) = φ]). *)
Theorem exrc_reject_unrestored :
  (∀ q, pos_region q ≠ exlv_R2 → obs_at DD exls_Θ exrc_A3 q = obs_at DD exls_Θ (a_restore {[exlv_R2]} exrc_A3) q) ∧
  MustAgree DD exsm_D2w (MkPos exlv_R2 []) ∧ obs_at DD exls_Θ exrc_A3 (MkPos exlv_R2 []) = None ∧
  ¬ (∃ o, obs_at DD exls_Θ (sr_aenv exrc_k exls_AS) (MkPos exlv_R2 []) = Some o ∧
          obs_at DD exls_Θ exrc_A3 (MkPos exlv_R2 []) = Some o) ∧
  (∀ t Θ G A N U τ Ωo, A !! exlv_R2 = None → TValid DD [] t →
     tconcl t = JExp (MkEJ Θ G (MkAlCtx A N U) exlv_k3 τ Ωo) → False).
Proof.
  assert (HN : obs_at DD exls_Θ exrc_A3 (MkPos exlv_R2 []) = None) by exact (exrc_obs_absent exls_Θ exrc_A3 (MkPos exlv_R2 []) exrc_A3_R2).
  destruct exrc_ls_transport as (_ & _ & _ & _ & _ & _ & N'' & D'' & D2t & A4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HMA & _).
  split_and!.
  - intros q Hq. apply obs_at_region. symmetry. apply a_restore_out. by rewrite not_elem_of_singleton.
  - exact HMA.
  - exact HN.
  - intros (o & _ & Ho). rewrite HN in Ho. discriminate.
  - intros t Θ [Γ Σ C] A N U τ Ωo HA Hv Hc.
    destruct (tinv_start (DD := DD) (FD := []) t Θ Γ Σ C A N U exlv_l2 exlv_R2 P _ τ Ωo Hv Hc) as (k & _ & Hr & _).
    destruct Hr as (_ & (τR & _ & _ & [[HA' _]|(f & L & HA' & _)]) & _); cbn [ac_A pos_region] in HA'; congruence.
Qed.

(** ** 1, 2, 3, 5. The LR instance: a local region, its extended [Θ''], and an observable difference

    [Examples.PreservationLR]'s [exlr_troot]:
    [let z : tT = (letregion R : P in letregion R' : P in
       letloc L^R = start R in let q = MkP L^R in L_b^{R_b}) in
     letloc L₂^{R₂} = start R₂ P in let q = MkP L₂^{R₂} in z],
    [A = {R₂ ↦ φ}], outer [Q = {R₉}]; the step is D-LetRegion with the
    fresh [R_f = Rfr], [Θ'' = Θ[R_f ↦ P]]. The [le_Q] set is [Q' = {R₂}].
    The contract at the T-Let itself ([exrc_lr_hyps], new: every field
    discharged as in [exle_hyps_ls]); the inner contract by
    [le_inner_hyps]; the inner package by [lem_preservation_lr] at it and
    the actual step [exlr_stepB]; the linked metadata [exsm_lr_meta]. *)

Lemma exrc_lr_rs_troot : rs_tree exlv_Q exlr_troot = exlr_troot.
Proof.
  unfold exlr_troot, exlr_tB, exlr_tnB, exlr_tsB, exlr_tlB, exlr_tdB, exlr_tvB, exlv_tk, exlv_tdata, leaf.
  repeat (rewrite !rs_tree_node; cbn [fmap list_fmap]).
  unfold rs_lab. cbn [lrule lconcl rs_rule rs_judg].
  unfold rs_al, exlr_ΩS, exlr_ΩD, exlr_ΩN, exlv_Ω3, exlv_Ωs, exlv_Ωd. cbn [ac_A ac_N ac_U].
  repeat (rewrite exlr_drop9 by reflexivity). reflexivity.
Qed.

Lemma exrc_lr_inert_root : InertJ exlv_R9 (tconcl exlr_Droot).
Proof.
  cbn [exlr_Droot tconcl rq_tree tmap rlabel rq_lab lconcl exlr_troot rq_judg InertJ]. unfold AlInert, CtxInert, rq_al.
  cbn [ac_A ac_N ac_U tc_G tc_S tc_C lty_loc loc_pos pos_region exlv_G3 exlv_Ω3 tT]. split_and!.
  - apply a_restore_new; [by apply lookup_singleton_ne|set_solver].
  - intros l Hl. set_solver.
  - intros l Hl. unfold exlv_U in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - by_decide.
  - intros x s Hx. unfold exlv_Γ3 in Hx. apply lookup_singleton_Some in Hx as [_ <-]. discriminate.
  - intros l Hl. unfold exlv_Σ in Hl. apply elem_of_singleton in Hl as ->. discriminate.
  - intros k le Hk. by rewrite lookup_empty in Hk.
  - discriminate.
Qed.

Lemma exrc_lr_restriction_root : InertRestriction DD [] exlv_Q exlv_M exlr_troot exlr_Droot.
Proof.
  split_and!.
  - exact exlr_valid_Droot.
  - by eexists.
  - intros R HR. unfold exlv_Q in HR. apply elem_of_singleton in HR as ->.
    split; [exact exrc_lr_inert_root|apply exlv_unresolved].
  - unfold exlr_Droot. rewrite rs_rq_tree, exrc_lr_rs_troot. apply rtree_rel_refl. intros a. reflexivity.
Qed.

Lemma exrc_lr_rooted_root : RootedAt DD [] bN exlv_M exlr_troot exlr_Droot exlr_Droot exlv_Q [].
Proof. split_and!; [done|reflexivity|exact exrc_lr_restriction_root|exact exlr_root_j]. Qed.

Lemma exrc_adq_k3 : ExprAdq DD exlv_Θ exlv_k3.
Proof.
  assert (HP : ∀ l, exlv_Θ !! pos_region (loc_pos l) = Some P → LocAdq DD exlv_Θ l)
    by (intros l H; exists P; split; [done|exact exlv_declared_P]).
  cbn. split_and!; try (apply HP; reflexivity); try apply Forall_nil_2; try reflexivity; try exact exlv_declared_P.
  all: try (split; [apply HP; reflexivity|]; exists P; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
Qed.

(** The contract at the T-Let [exlr_troot] itself: [E_out = □], [p = ε],
    [D_step = exlr_troot], [D_root = D₀ = rq_tree {R₉} exlr_troot],
    [Q = {R₉}], target pair the root's own outputs. *)
Theorem exrc_lr_hyps :
  PresHyps DD [] bN exlv_Θ exlv_S exlv_M CHole exlr_troot exlr_Droot exlr_Droot exlv_Q []
    exlv_G3 exlv_Ω3 (ELet exlv_z tT exlr_eB exlv_k3) tT exlv_Ωd ∅ exlv_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exlr_valid_troot.
  - apply exlv_wfinv; [apply exlv_ΓOk_one|exact exlv_AOk_A2|].
    split_and!; [exact exlv_adq_tT|exact exlr_adq_eB|exact exrc_adq_k3].
  - split; [set_solver|]. intros l Hl. unfold exlv_Utgt, exlv_U in Hl. set_unfold in Hl. by destruct Hl as [->| ->].
  - apply exlv_grounded; [apply exlv_ΓOk_one|exact exlv_AOk_A2|intros _; by_decide].
  - intros z s Hz. cbn in Hz. unfold exlv_Γ3 in Hz. apply lookup_singleton_Some in Hz as [_ <-]. unfold exlv_Σ. set_solver.
  - sb_ok.
  - exact exrc_lr_rooted_root.
  - exact exlr_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. apply exlv_sort_restore, exlv_aofsort, exlv_AOk_A2.
  - apply ClauseComplete_rq, exlr_cc_troot.
  - exact exlv_mwf.
Qed.

(** The [le_Q] removal set at [exlr_troot]: [R₂] (unstarted, named by the
    continuation only). *)
Lemma exrc_lr_Q : le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3 = {[exlv_R2]}.
Proof.
  apply set_eq. intros R. rewrite elem_of_le_Q, elem_of_singleton. split.
  - intros (_ & HA & _). cbn in HA. unfold exlv_A2 in HA. by apply lookup_singleton_Some in HA as [<- _].
  - intros ->. split_and!; [by_decide|reflexivity|by_decide].
Qed.

Notation exrc_Θf := (<[Rfr := P]> exlv_Θ).
Notation exrc_kr := (SR_region Rr Rfr).
Definition exrc_AN2 : AEnv := a_drop {[exlv_R2]} exlr_AN.

(** The inner package: [lem_preservation_lr] at [le_inner_hyps]' contract
    (the restricted first premise [rs_tree {R₂} exlr_tB]). [A''' = A₂ρ] for
    the restricted body output [A₂ = exlr_AN ∖ R₂]. *)
Lemma exrc_lr_pkg :
  ∃ A3 D'',
    A3 = rg_aenv (rrepl Rr Rfr) exrc_AN2 ∧ AOfSort DD exrc_Θf A3 ∧
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exlr_tB)
      (MkEJ exlv_Θ exlv_G3 (rs_al {[exlv_R2]} exlv_Ω3) exlr_eB tT (rs_al {[exlv_R2]} exlv_Ω3)) ∅ exlv_Utgt exlv_S exlv_M
      exrc_Θf exlv_S exlv_M (region_rename Rr Rfr exlr_eN) exlv_E3 CHole (lr_sd Rr Rfr) exlv_Σ ∅
      (lrA (ac_A (rs_al {[exlv_R2]} exlv_Ω3)) Rr Rfr exlr_eN) ∅ exlv_U A3 (lr_V Rr Rfr exlr_UD) D''.
Proof.
  destruct (le_inner_hyps exrc_lr_hyps) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & _ & _ & _ & _ & _ & _ & Hph).
  unfold exlr_troot in HD. injection HD; intros; subst mid k0 k1.
  unfold exlr_tB in Hc0. cbn [tconcl rlabel lconcl] in Hc0. injection Hc0; intros; subst A0 O0.
  rewrite exrc_lr_Q in Hph.
  destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hph exlr_stepB)
    as (Rf & A2 & U2 & A3 & D'' & _ & HΘ & _ & _ & _ & _ & _ & Hl & HA3 & _ & _ & _ & Hs & _ & Hpkg).
  apply exlr_pick_unique in HΘ as ->; [|reflexivity].
  assert (Hl' : lrule (rlabel (rs_tree {[exlv_R2]} exlr_tB)) = RLetRegion exrc_AN2 exlr_UD) by reflexivity.
  rewrite Hl' in Hl. injection Hl as <- <-.
  assert (HRe : NRegion Rr ∈ expr_names exlr_eN) by by_decide.
  rewrite decide_True in HA3 by done.
  exists A3, D''. split_and!; [exact HA3|exact Hs|exact Hpkg].
Qed.

Lemma exrc_lr_ren :
  StepRenOf [] exlv_Θ exlv_S exlv_M (ctx_comp CHole (CLet exlv_z tT CHole exlv_k3)) exlr_eB exrc_Θf exlv_M
    (region_rename Rr Rfr exlr_eN) exrc_kr.
Proof. exists P, exlr_eN. split_and!; [reflexivity|reflexivity|reflexivity|exact exlr_freshB]. Qed.

Lemma exrc_ma_tk : MustAgree DD exlv_tk (MkPos exlv_R2 []).
Proof.
  unfold exlv_tk, exlv_k3. cbn [MustAgree lrule rule_name]. left.
  unfold OwnRead, own_block. cbn [lrule lconcl ej_e]. apply elem_of_cons. by left.
Qed.

Lemma exrc_AN2_Rfr : exrc_AN2 !! Rfr = None.
Proof. unfold exrc_AN2. rewrite a_drop_lookup, decide_False; [reflexivity|]. rewrite elem_of_singleton. discriminate. Qed.

Lemma exrc_AN2_Rr : exrc_AN2 !! Rr = Some (Started (fam_desc DD P [] Lr (fam_const DD P Lr))).
Proof. unfold exrc_AN2. rewrite a_drop_lookup, decide_False; [reflexivity|]. rewrite elem_of_singleton. discriminate. Qed.

Lemma exrc_AN2_R2 : exrc_AN2 !! exlv_R2 = None.
Proof. unfold exrc_AN2. rewrite a_drop_lookup, decide_True; [reflexivity|]. by rewrite elem_of_singleton. Qed.

Lemma exrc_desc_P : fam_desc DD P [] Lr (fam_const DD P Lr) [] = Some Lr.
Proof.
  unfold fam_desc. rewrite decide_True; [done|].
  exists P, []. split_and!; [apply type_at_exact_spec; reflexivity|constructor|reflexivity].
Qed.

(** The carried input [ρ(A₁) = A] keys no [R_f]. *)
Lemma exrc_Ac_Rfr : sr_aenv exrc_kr exlv_A2 !! Rfr = None.
Proof.
  cbn [sr_aenv]. assert (H : rg_aenv (rrepl Rr Rfr) exlv_A2 = rg_aenv (rswp Rr Rfr) exlv_A2) by (by apply rg_aenv_swp).
  rewrite H, rg_aenv_swp_Rf. reflexivity.
Qed.

Notation exrc_D2w_lr := (wk_tree (MkWk ∅ (exlv_Σ ∪ {[lty_loc tT]}) ∅ ∅) (sr_tree exrc_kr exrc_Θf exlv_tk)).

(** The complete application. *)
Theorem exrc_lr_transport :
  (* the fresh region and the extended Θ'' *)
  sd_QB (lr_sd Rr Rfr) = [Rfr] ∧ exlv_Θ !! Rfr = None ∧ exrc_Θf !! Rfr = Some P ∧ exrc_Θf ≠ exlv_Θ ∧
  (* outer Q and the [le_Q] set Q′ *)
  exlv_R9 ∈ exlv_Q ∧ le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3 = {[exlv_R2]} ∧ exlv_Q ## {[exlv_R2]} ∧
  ∃ A3 D'' D2t A4,
    ReductPackageAt DD [] bN (rs_tree {[exlv_R2]} exlr_tB)
      (MkEJ exlv_Θ exlv_G3 (rs_al {[exlv_R2]} exlv_Ω3) exlr_eB tT (rs_al {[exlv_R2]} exlv_Ω3)) ∅ exlv_Utgt exlv_S exlv_M
      exrc_Θf exlv_S exlv_M (region_rename Rr Rfr exlr_eN) exlv_E3 CHole (lr_sd Rr Rfr) exlv_Σ ∅
      (lrA (ac_A (rs_al {[exlv_R2]} exlv_Ω3)) Rr Rfr exlr_eN) ∅ exlv_U A3 (lr_V Rr Rfr exlr_UD) D'' ∧
    (* Q′ restored from a missing key *)
    A3 = rg_aenv (rrepl Rr Rfr) exrc_AN2 ∧ A3 !! exlv_R2 = None ∧ a_restore {[exlv_R2]} A3 !! exlv_R2 = Some Unstarted ∧
    (∃ J, tconcl (rq_tree {[exlv_R2]} D'') = JExp J ∧ ac_A (ej_out J) = a_restore {[exlv_R2]} A3) ∧
    (* the transported continuation, at Θ'', from the restored output *)
    TValid DD [] D2t ∧ ClauseComplete D2t ∧ rtree_rel (TrLab ∅) exrc_D2w_lr D2t ∧
    tconcl D2t = JExp (MkEJ exrc_Θf (MkTyCtx (<[exlv_z := tT]> exlv_Γ3) (exlv_Σ ∪ {[lty_loc tT]}) ∅)
        (MkAlCtx (a_restore {[exlv_R2]} A3) (sr_locset exrc_kr (ac_N exlv_Ω3)) (sr_locset exrc_kr (ac_U exlv_Ω3)))
        exlv_k3 (sr_lty exrc_kr tT)
        (MkAlCtx A4 (sr_locset exrc_kr (ac_N exlv_Ωd)) (sr_locset exrc_kr (ac_U exlv_Ωd)))) ∧
    (* the restored region is used: R₂.ε ∈ MustAgree, common defined observation φ *)
    MustAgree DD exrc_D2w_lr (MkPos exlv_R2 []) ∧
    obs_at DD exrc_Θf (sr_aenv exrc_kr exlv_A2) (MkPos exlv_R2 []) = Some OPhi ∧
    obs_at DD exrc_Θf (a_restore {[exlv_R2]} A3) (MkPos exlv_R2 []) = Some OPhi ∧
    (* the replacement differs observably from the carried input at R_f.ε *)
    sr_aenv exrc_kr exlv_A2 !! Rfr = None ∧
    obs_at DD exrc_Θf (sr_aenv exrc_kr exlv_A2) (MkPos Rfr []) = None ∧
    obs_at DD exrc_Θf (a_restore {[exlv_R2]} A3) (MkPos Rfr []) = Some (OLoc (MkLoc Lr (MkPos Rfr []))) ∧
    (* why the transport is allowed there: R_f is off MustAgree; neither R_f nor its entry's atom is a binder of e₂ *)
    (∀ q, MustAgree DD exrc_D2w_lr q → pos_region q ≠ Rfr) ∧
    NRegion Rfr ∉ expr_binders exlv_k3 ∧ NAtom Lr ∉ expr_binders exlv_k3 ∧
    TAvoid DD exrc_Θf (sr_aenv exrc_kr exlv_A2) (a_restore {[exlv_R2]} A3) (expr_binders exlv_k3) ∧
    (* 𝒱 = {L^{R_f}}, kept visible (not added to D₂t's U), avoiding e₂'s binders *)
    lr_V Rr Rfr exlr_UD = {[lRf]} ∧ (∀ l, l ∈ lr_V Rr Rfr exlr_UD → Avd l (expr_binders exlv_k3)).
Proof.
  destruct exrc_lr_pkg as (A3 & D'' & HA3 & Hs & Hpkg).
  pose proof Hpkg as Hpkg'. rewrite <-exrc_lr_Q in Hpkg'.
  destruct (le_transport_cont_nc (Γ := exlv_Γ3) (Σ := exlv_Σ) (C := ∅) (E' := CHole) (r := exlr_eB) (e2 := exlv_k3)
    (D1 := exlr_tB) exrc_lr_hyps exsm_lr_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hrest).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exrc_lr_ren) as ->.
  assert (HD2' : subtree_at exlr_troot [1] = Some exlv_tk) by reflexivity.
  rewrite HD2' in HD2. injection HD2 as <-.
  unfold exlv_tk in Hc2. cbn [tconcl rlabel lconcl] in Hc2. injection Hc2; intros; subst Ω1 Ωo2.
  fold exlv_tk in *. cbv zeta in Hrest. change (fill CHole exlr_eB) with exlr_eB in Hrest. rewrite exrc_lr_Q in Hrest.
  destruct Hrest as (Hv2 & Hcc2 & Hc2w & HW & HMA & Hvr & Hccr & Hcr & HQf & Hag & Hav & Hsr & Hvt & Hcct & Hrel & Hct &
    HT1 & HT2 & Hdom & Hs4 & HV).
  assert (HQ2 : exlv_R2 ∈ ({[exlv_R2]} : gset Region)) by set_solver.
  destruct (HQf exlv_R2 HQ2) as [Hc_un Hr_un].
  assert (HMA2 : MustAgree DD exrc_D2w_lr (MkPos exlv_R2 [])).
  { apply HMA. exists (MkPos exlv_R2 []). split; [reflexivity|exact exrc_ma_tk]. }
  assert (Hphi_c : obs_at DD exrc_Θf (sr_aenv exrc_kr exlv_A2) (MkPos exlv_R2 []) = Some OPhi).
  { exact (obs_at_unstarted DD exrc_Θf _ exlv_R2 [] P eq_refl exrc_paths_P Hc_un). }
  assert (HA3' : A3 = rg_aenv (rswp Rr Rfr) exrc_AN2) by (rewrite HA3; apply rg_aenv_swp; exact exrc_AN2_Rfr).
  assert (HA3Rf : A3 !! Rfr = Some (Started (fam_desc DD P [] Lr (fam_const DD P Lr)))).
  { rewrite HA3', rg_aenv_swp_Rf. exact exrc_AN2_Rr. }
  assert (HA3R2 : A3 !! exlv_R2 = None).
  { rewrite HA3', rg_aenv_swp_other by discriminate. exact exrc_AN2_R2. }
  assert (HRfQ : Rfr ∉ ({[exlv_R2]} : gset Region)) by (rewrite not_elem_of_singleton; discriminate).
  split_and!.
  - reflexivity.
  - reflexivity.
  - apply lookup_insert.
  - intros H. pose proof (f_equal (lookup Rfr) H) as H'. rewrite lookup_insert in H'. discriminate H'.
  - unfold exlv_Q. set_solver.
  - exact exrc_lr_Q.
  - unfold exlv_Q. apply disjoint_singleton_l, not_elem_of_singleton. discriminate.
  - exists A3, D'', D2t, A4. split_and!.
    + exact Hpkg.
    + exact HA3.
    + exact HA3R2.
    + exact Hr_un.
    + eexists. split; [exact Hcr|reflexivity].
    + exact Hvt.
    + exact Hcct.
    + exact Hrel.
    + exact Hct.
    + exact HMA2.
    + exact Hphi_c.
    + destruct (Hag _ HMA2) as (o & Ho1 & Ho2). pose proof (eq_trans (eq_sym Ho1) Hphi_c) as Ho.
      injection Ho as ->. exact Ho2.
    + exact exrc_Ac_Rfr.
    + exact (exrc_obs_absent exrc_Θf _ (MkPos Rfr []) exrc_Ac_Rfr).
    + rewrite (obs_at_region DD exrc_Θf _ A3 (MkPos Rfr [])) by (by apply a_restore_out).
      rewrite (obs_at_started DD exrc_Θf A3 Rfr [] P _ (lookup_insert _ _ _) exrc_paths_P HA3Rf), exrc_desc_P. reflexivity.
    + intros q HM Hq. pose proof (MustAgree_dom exrc_D2w_lr Hv2 Hcc2 (sr_aenv exrc_kr exlv_A2)) as Hd.
      rewrite Hc2w in Hd. destruct (Hd eq_refl q HM) as [s' Hs']. rewrite Hq, exrc_Ac_Rfr in Hs'. discriminate.
    + by_decide.
    + by_decide.
    + exact Hav.
    + exact exlr_V.
    + exact HV.
Qed.

(** ** 4. The D-App cone: cor:call-cone-agreement read at an actual call

    [Examples.ClaimBelow]'s [tCz]: [let z : Tree@Lc3^ρ = f [Lc3^ρ] () in eBw]
    ([ρ = R_o.(MkBox,1)]), valid and clause-complete; its first premise is
    the T-App [tCapp] (output [Lc3^ρ], input [A_• = AB0]), the
    continuation [tBw] reads the call's outputs ([ΩBz]). The call's cone
    [𝒞 = {ρ, ρ.(Node,1)}] has the proper part [𝒞° = {ρ.(Node,1)}], with
    [π₀ = (MkBox,1) ≠ []]. The three cone conditions at the continuation's
    input relative to [A_•] are [Examples.DAppPackage.ex_ctx_call]'s
    (derived there from the T-App's premises, [dapp_cone_inv]), not
    assumed; [cor_call_cone_agreement] is applied to them. *)
Example exrc_call_cone :
  (* the cone's proper part is nonempty, and the call's input observes L_out there *)
  InConeProper DD Θh ρB (MkPos Ro [κB1; κN1]) ∧ ObsAt DD Θh AB0 (MkPos Ro [κB1; κN1]) (OLoc (MkLoc Lc3 (MkPos Ro [κB1; κN1]))) ∧
  pos_path ρB ≠ [] ∧
  (* the three cone conditions at the continuation's own input, relative to the call's input *)
  ConeInv DD Θh lc3 AB0 AB0 NBz ∧
  (* cor:call-cone-agreement at the actual T-Let: agreement on MustAgree(D₂) ∩ 𝒞° *)
  (∀ q, MustAgree DD tBw q → InConeProper DD Θh ρB q → ObsAt DD Θh AB0 q (OLoc (MkLoc Lc3 q))).
Proof.
  destruct ex_ctx_call as (_ & _ & _ & Hv & Hcc & _ & _ & _ & A1 & _ & _ & Hci & _).
  assert (Hsb : SinglyBoundAgainst eCz FDf (MkAtom 120) (MkRegion 120)) by by_decide.
  destruct (cor_call_cone_agreement DD FDf DD_wf ΩBz Θh (MkTyCtx ∅ ΣB0 CBr) ΩB0 vzB (MkLTy Tree lc3) eCapp eBw tBx ΩBe
    tCapp tBw (MkAtom 120) (MkRegion 120) Hv Hcc Hsb [] tCapp _ _ eq_refl eq_refl eq_refl eq_refl Hci) as [Hag _].
  assert (Hd : DescAt DD Θh ρB [κB1; κN1]) by (exists Box; split; [reflexivity|apply desc_B1; by right]).
  split_and!.
  - split; [split; [reflexivity|exact Hd]|]. intros [=].
  - exists Box. split_and!; [reflexivity|apply paths_Box; tauto|]. right. exists fB, Lc3. split_and!; [reflexivity| |reflexivity].
    unfold fB, fam_point. by rewrite decide_True.
  - discriminate.
  - exact Hci.
  - exact Hag.
Qed.
