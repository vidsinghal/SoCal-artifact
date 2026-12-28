(** * lem:preservation-le, the assembled outer package: examples

    Labels. "complete application": [le_package], [le_package_ex],
    [le_package_focus] or [lem_preservation_le] ([Results.LEOuter]) applied
    with all eight inputs discharged: a fully discharged [PresHyps] at an
    actual valid, clause-complete T-Let; the actual [BasicStep] with its
    linked [StepMeta]; the first premise read off the tree; an inner
    [ReductPackageAt] produced by a per-rule package theorem (or by
    [le_package] itself, item 6) at the [le_Q]-restricted first premise; the
    inner input's sort exported by that theorem (never assumed);
    [e₁'' = E'[r'']] by [eq_refl]; the T-FunctionDef premise vacuous (no
    redex is a call). The outer package is then read clause by clause.
    "component": a helper. "rejection": a contradiction test.

    1. [exlo_ls_package] (complete application of [le_package]): the
       D-LetLoc-Start T-Let [exls_troot] ([exle_hyps_ls]), outer
       [Q = {R₉}], the [le_Q] set [Q′ = {R₂}], [Q ## Q′], inner package
       [exrb_ls_pkg]. The outer input is [a_restore {R₂} A''] ([R₂] keyed
       [φ] in the T-Let's input, missing from [A''], [Unstarted] after);
       rp:aenv agreement at [R₂.ε] (a key of [Ω]); atom renaming
       [L_T ↦ L_f] ([sd_ren = sr_ren (SR_atom L_T L_f)]): the typed
       reduct's output [U] contains [L_f^{R_T}] and not [L_T^{R_T}], which
       is in the original output [U]; sorts and clause-completeness.
    2. [exlo_lr_package] (complete application of [lem_preservation_le]):
       the D-LetRegion T-Let [exlr_troot] ([exrc_lr_hyps], [Q = {R₉}],
       [Q′ = {R₂}], [Θ'' = Θ[R_f ↦ P]]), inner package [exrb_lr_pkg] with
       [𝒱 = {L^{R_f}}]; the outer package carries the same [𝒱]. Read off
       it: rp:outputs (a) at [L^{R_f}] ([R_f ∈ sd_QB = [R_f]], path [ε]);
       rp:typing ([L^{R_f}] in the typed reduct's output [U]); rp:outputs
       (b); rp:settled with [𝒱] among the consumables; rp:local's
       loc:revealed at [L^{R_f}], local through [sd_regions = [R_f]] since
       [R_f] is not named by the subject.
    3. Atom renaming: item 1, and [exlo_lt_package] (complete application
       of [le_package_ex]): D-LetLoc-Advance-Tags at [exlv2_main] ([FD =
       [f]], initial configuration, [Q′ = ∅], the consuming continuation of
       [SoCal.Examples.LERebuild]'s item 3), [k = SR_atom L₁ L_F] pinned by
       [step_ren_unique]; the package with the source's components, sorts,
       clause-completeness.
    4. A constructor step: [exlo_dc_inner] (complete application of
       [le_inner_hyps] at [exle_hz] and [lem_preservation_dc] at the actual
       [exdr_step]: the inner package at [rs_tree Q′ tBleaf], [Q′ = ∅]
       kept as computed) and [exlo_dc_package] (complete application of
       [le_package] at [tBz], [let z = Leaf Lc3^ρB in eBw]):
       [sd_wdest = Some Lc3^ρB], the appended event [St4[3] = (ρB[2],
       Leaf)]; the outer rp:forward read at it ([expd_fw_leaf]): the
       reflexive ancestor [M(Lc3^ρB) = ⟨2⟩(⟨1⟩)], [2 ≤ 2], and the
       proper-prefix ancestor [L_o^{R_o}], projection [⟨0⟩(⟨0⟩)],
       [0 ≤ 2]; the restored input is [AB0] again; rp:settled against the
       root's pair [(∅, {L_o^{R_o}})], which differs from the redex's
       outputs [(N_o, U_o)] ([N_o ∋ L_o^{R_o}]).
    5. Focused nodes and pending rows (complete applications of
       [le_package_focus]): [exlo_dc_focus] (at item 4): the focus [[0]];
       [D_step]'s node is [tBleaf], [Dlet]'s the restored T-Concrete-Loc
       derivation of [Lc3^ρB], both valid; row [PR_Data]: the pending set
       at the reduct node's input is [N_o] (the only set the row allows,
       [expd_pend_leaf]), which drops the written [Lc3^ρB ∈ N]
       ([exlo_lc3_NB0], [exlo_lc3_NBz]). [exlo_ls_focus] (at item 1): the
       node [exls_tstep] and [rq_tree {R₂} D'']; row [PR_Start L_f R_T]
       read concretely ([exlo_pend_start]):
       [N'' = {L_P^{R_P}, L_f^{R_T}, L_f^{R_T.(Node,1)}}], also at the
       restricted node [rs_tree {R₂} exls_tstep].
    6. A deeper inner context, by composition: [exlo_root_hyps] (new
       [PresHyps] at the root T-Let [exsm_Droot],
       [let x : tT = (let z : tT = exls_e in k3) in x], [Q = ∅], [p = ε]);
       [exlo_mid_pkg] (complete application of [le_package] at
       [exsm_hyps_outer], [E_out = let x = □ in x], the inner package
       [exrb_outer_pkg]); [exlo_nested_package] (complete application of
       [le_package] at the root with that package as its inner package:
       [Q″ = ∅] ([exlo_Q_root]), the empty restriction is the identity on
       the nose ([exlo_rs_tree_empty], [exlo_pkg_rs_empty]),
       [E' = let z = □ in k3 ≠ □], focus [[0; 0]]; [R₂] stays restored);
       [exlo_nested_focus] (complete application of [le_package_focus]
       there): the node at [[0; 0]] is the actual redex node [exls_tstep],
       [Dlet]'s is [rq_tree ∅ (rq_tree {R₂} D'')], the [PR_Start] row read
       concretely two links deep.
    7. [exlo_reject_unrestored] (rejection, at item 1): the rebuilt tree
       pins the outer input to [a_restore {R₂} A'']; no package at the
       same tree has the unrestored [A''].

    Unmet / gaps.
    - The cone clauses (rp:aenv (c), [le_package_focus]'s cone
      conditions) are vacuous in every instance: no step is a call
      ([sd_callOut = None]); no T-Let whose first premise's redex is a
      call has a linked inner package here.
    - [𝒱 ≠ ∅] with a consuming continuation: as in
      [SoCal.Examples.LERebuild], the two halves are separate (item 2:
      [𝒱 ≠ ∅], [k3] consumes nothing; item 3: consuming continuation, [𝒱
      = ∅]).
    - Item 6 composes [le_package] on [le_package]; the root level
      restores [Q″ = ∅] only (the continuation [x] names no region), so
      only the inner level restores a nonempty set. An [E' ≠ □] package
      from the recursive preservation-core theorem does not exist yet.
    - Item 3's [PR_Tags] row and item 4's output [A₄] are not computed;
      [A₄] is read only through rp:aenv agreement at [R₂.ε] (item 1),
      stated, not reduced to observations.
    - Item 4 has [Q = Q′ = ∅]; nonempty [Q] is items 1, 2. *)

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
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.Flow Examples.ClaimFlow Examples.ClaimDescends Examples.EntryFollows
  Examples.ClaimBelow Examples.ClaimBelowWrapper Examples.ChainWalk Examples.ConstructorClaimBelow
  Examples.FrontierClear Examples.ConstructorRestores Examples.DCRoot Examples.PreservationDC
  Examples.PreservationLV Examples.PreservationLT Examples.PreservationLS Examples.PreservationLR Examples.LERemoval
  Examples.LECarry Examples.StepMeta Examples.DAppPackage Examples.LEReconcile Examples.PreservationLA Examples.LEValue
  Examples.LERebuild.

Local Notation exlo_lT := (MkLoc LT (MkPos RT [])).
Local Notation exlo_lF := (MkLoc LF (MkPos RT [])).
Local Notation exlo_lFN := (MkLoc LF (MkPos RT [κN1])).
Local Notation exlo_lP := (MkLoc LP (MkPos RP [])).

(** ** 0. Helpers *)

(** The empty restriction is the identity, on the nose. *)
Lemma exlo_rs_al_empty O : rs_al ∅ O = O.
Proof. destruct O as [A N U]. unfold rs_al. cbn [ac_A ac_N ac_U]. by rewrite a_drop_empty. Qed.

Lemma exlo_rs_tree_empty t : rs_tree ∅ t = t.
Proof.
  induction t as [[r J] ks IH] using rtree_ind'. rewrite rs_tree_node. f_equal.
  - unfold rs_lab. cbn [lrule lconcl]. f_equal.
    + destruct r; cbn [rs_rule]; try reflexivity; first [by rewrite exlo_rs_al_empty|by rewrite a_drop_empty].
    + destruct J as [[]|[]| |]; cbn [rs_judg]; try reflexivity; by rewrite !exlo_rs_al_empty.
  - rewrite (Forall_fmap_ext_1 (rs_tree ∅) id ks IH). apply list_fmap_id.
Qed.

Lemma exlo_a_restore_empty A : a_restore ∅ A = A.
Proof. apply map_eq. intros R. apply a_restore_out. set_solver. Qed.

(** The D-LetLoc-Start renaming [L_T ↦ L_f] moves [L_T^{R_T}] to [L_f^{R_T}] and
    leaves no location at atom [L_T]. *)
Lemma exlo_ren_lF X : exlo_lT ∈ X → exlo_lF ∈ rn_locset (sd_ren (ls_sd LT LF RT Tree)) X.
Proof.
  intros H. cbn [sd_ren ls_sd ls_ren rn_locset]. unfold am_locset. apply elem_of_map. exists exlo_lT. split; [|exact H].
  unfold am_loc, repl. cbn [loc_atom loc_pos]. rewrite decide_True by reflexivity. reflexivity.
Qed.

Lemma exlo_ren_not_lT X : exlo_lT ∉ rn_locset (sd_ren (ls_sd LT LF RT Tree)) X.
Proof.
  cbn [sd_ren ls_sd ls_ren rn_locset]. unfold am_locset. rewrite elem_of_map. intros (y & Hy & _).
  unfold am_loc, repl in Hy. destruct (decide (loc_atom y = LT)) as [E|E]; injection Hy as Ha Hb; [discriminate Ha|congruence].
Qed.

(** Concrete memberships, each in an empty context. *)
Lemma exlo_lT_Ωd : exlo_lT ∈ ac_U exls_Ωd.
Proof. unfold exls_Ωd, exls_U2, exls_U1. cbn [ac_U]. set_solver. Qed.

Lemma exlo_lF_N : exlo_lF ∉ exls_N.
Proof. unfold exls_N. intros Hin. apply elem_of_singleton in Hin. discriminate Hin. Qed.

Lemma exlo_R2_Q2 : exlv_R2 ∈ exrb_Q2.
Proof. by apply elem_of_singleton. Qed.

Lemma exlo_lo0_NBz : lo0 ∈ NBz.
Proof. unfold NBz. set_solver. Qed.

Lemma exlo_lc3_NB0 : lc3 ∈ NB0.
Proof. unfold NB0. set_solver. Qed.

Lemma exlo_lc3_NBz : lc3 ∉ NBz.
Proof. unfold NBz. set_solver. Qed.

Lemma exlo_Rfr_names : NRegion Rfr ∉ expr_names (ELet exlv_z tT exlr_eB exlv_k3).
Proof. by_decide. Qed.

(** ** 1. Nonempty Q′, atom renaming, nonempty outer Q: the D-LetLoc-Start T-Let [exls_troot] *)

Theorem exlo_ls_package :
  (* outer Q = {R₉}, the [le_Q] set Q′ = {R₂}, disjoint; the step renames the atom L_T to L_f *)
  exlv_R9 ∈ exlv_Q ∧ le_Q (ac_A exls_Ω) exls_e exlv_k3 = exrb_Q2 ∧ exlv_Q ## exrb_Q2 ∧
  sd_ren (ls_sd LT LF RT Tree) = sr_ren (SR_atom LT LF) ∧
  ∃ N'' A4 Dlet,
    (* the assembled outer package at the actual T-Let, its target pair (∅, U₂ ∪ {L₂^{R₂}}) *)
    ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
      exlv_Σ exsm_C1 (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)) A4 ∅ Dlet ∧
    (* Q′ restored at the outer input: keyed in the T-Let's input, missing from the inner package's, unstarted *)
    exls_A !! exlv_R2 = Some Unstarted ∧ exrb_AS !! exlv_R2 = None ∧
    a_restore exrb_Q2 exrb_AS !! exlv_R2 = Some Unstarted ∧
    (* rp:aenv agreement at the restored key's root (a key of Ω) *)
    AgreeAt DD exls_Θ A4 (rn_aenv (sd_ren (ls_sd LT LF RT Tree)) (ac_A exls_Ωd)) (MkPos exlv_R2 []) ∧
    (* rp:typing: the typed reduct's output U holds L_f^{R_T} in place of L_T^{R_T} *)
    (∃ J'', tconcl Dlet = JExp J'' ∧ ej_e J'' = ELet exlv_z tT exls_r exlv_k3 ∧
       exlo_lT ∈ ac_U exls_Ωd ∧ exlo_lF ∈ ac_U (ej_out J'') ∧ exlo_lT ∉ ac_U (ej_out J'')) ∧
    (* beside it *)
    AOfSort DD exls_Θ (a_restore exrb_Q2 exrb_AS) ∧ AOfSort DD exls_Θ A4 ∧ ClauseComplete Dlet.
Proof.
  destruct exrb_ls_pkg as (N'' & D'' & Hpkg & Hs).
  pose proof Hpkg as Hpkg'. rewrite <-exle_Q_ls in Hpkg'.
  destruct (le_package (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e) (e2 := exlv_k3)
    (D1 := exls_tstep) exle_hyps_ls exsm_ls_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hv2t & Hcc2t & Hrel &
      Hmid & HJ & HDlet & HP & Hs1 & Hs4 & Hcc & Hlink & HDl0 & Hcq & HmA & HWon & HWoff).
  change (le_Q (ac_A exls_Ω) (fill CHole exls_e) exlv_k3) with (le_Q (ac_A exls_Ω) exls_e exlv_k3) in *.
  rewrite exle_Q_ls in *.
  pose proof HP as (_ & _ & _ & HcD & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HagK & _).
  destruct exle_ls_absent as (HA2 & _).
  assert (HR2 : is_Some (ac_A exls_Ω !! exlv_R2)) by (change (ac_A exls_Ω) with exls_A; rewrite HA2; by eexists).
  pose proof exlo_lT_Ωd as HlT.
  split_and!.
  - unfold exlv_Q. by rewrite elem_of_singleton.
  - exact exle_Q_ls.
  - unfold exlv_Q. apply disjoint_singleton_l, not_elem_of_singleton. discriminate.
  - exact (step_meta_ren _ _ _ _ _ _ _ _ _ _ _ _ _ exsm_ls_meta exlc_ls_ren).
  - exists N'', A4, Dlet. split_and!.
    + exact HP.
    + exact HA2.
    + exact exrb_AS_R2.
    + apply a_restore_new; [exact exrb_AS_R2|exact exlo_R2_Q2].
    + exact (HagK exlv_R2 HR2).
    + eexists. split; [exact HcD|]. cbn [ej_e ej_out ac_U]. split_and!; [reflexivity|exact HlT| |].
      * apply elem_of_union_l. apply exlo_ren_lF. exact HlT.
      * intros Hin. apply elem_of_union in Hin as [Hin|Hin]; [exact (exlo_ren_not_lT _ Hin)|].
        apply elem_of_empty in Hin. exact Hin.
    + exact Hs1.
    + exact Hs4.
    + exact Hcc.
Qed.

(** ** 2. D-LetRegion with 𝒱 = {L^{R_f}}: the source-form theorem at [exlr_troot] *)

Theorem exlo_lr_package :
  le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3 = exrb_Q2 ∧ lr_V Rr Rfr exlr_UD = {[lRf]} ∧ exlv_R9 ∈ exlv_Q ∧
  sd_QB (lr_sd Rr Rfr) = [Rfr] ∧
  ∃ A4 D',
    (* lem_preservation_le's package: the same 𝒱 as the inner package's *)
    ReductPackageAt DD [] bN exlr_troot (MkEJ exlv_Θ exlv_G3 exlv_Ω3 (ELet exlv_z tT exlr_eB exlv_k3) tT exlv_Ωd) ∅
      exlv_Utgt exlv_S exlv_M exrc_Θf exlv_S exlv_M (ELet exlv_z tT exrb_rB exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3)
      (lr_sd Rr Rfr) exlv_Σ ∅ (a_restore exrb_Q2 exrb_A2) ∅ exlv_U A4 {[lRf]} D' ∧
    (* rp:outputs (a) at L^{R_f}: a root of an allocated region *)
    (Rfr ∈ sd_QB (lr_sd Rr Rfr) ∧ pos_path (loc_pos lRf) = []) ∧
    (* rp:typing: L^{R_f} in the typed reduct's output U *)
    (∃ J'', tconcl D' = JExp J'' ∧ lRf ∈ ac_U (ej_out J'')) ∧
    (* rp:outputs (b): no renamed original output consumable is in an allocated region *)
    (∀ l, l ∈ rn_locset (sd_ren (lr_sd Rr Rfr)) (ac_U exlv_Ωd) → pos_region (loc_pos l) ∉ sd_QB (lr_sd Rr Rfr)) ∧
    (* rp:settled, 𝒱 among the consumables *)
    Discharged ∅ (rn_locset (sd_ren (lr_sd Rr Rfr)) ∅) (rn_locset (sd_ren (lr_sd Rr Rfr)) exlv_Utgt ∪ {[lRf]}) ∧
    (* rp:local, loc:revealed at L^{R_f}: local by the freshened region, not by the subject *)
    LocLocal (ELet exlv_z tT exlr_eB exlv_k3) (sd_atoms (lr_sd Rr Rfr)) (sd_regions (lr_sd Rr Rfr)) lRf ∧
    Rfr ∈ sd_regions (lr_sd Rr Rfr) ∧ NRegion Rfr ∉ expr_names (ELet exlv_z tT exlr_eB exlv_k3) ∧
    (* beside it: the restored input and the output are of their sort *)
    AOfSort DD exrc_Θf (a_restore exrb_Q2 exrb_A2) ∧ AOfSort DD exrc_Θf A4 ∧ ClauseComplete D'.
Proof.
  destruct exrb_lr_pkg as (A3 & D'' & HA3 & Hs & Hpkg).
  pose proof Hpkg as Hpkg'. rewrite <-exrc_lr_Q in Hpkg'.
  destruct (lem_preservation_le (Γ := exlv_Γ3) (Σ := exlv_Σ) (C := ∅) (E' := CHole) (r := exlr_eB) (e2 := exlv_k3)
    (D1 := exlr_tB) exrc_lr_hyps exsm_lr_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs) as (A4 & D' & HP & Hs1 & Hs4 & Hcc & _ & _).
  change (le_Q (ac_A exlv_Ω3) (fill CHole exlr_eB) exlv_k3) with (le_Q (ac_A exlv_Ω3) exlr_eB exlv_k3) in *.
  rewrite exrc_lr_Q in *. rewrite exlr_V in *.
  pose proof HP as (_ & _ & _ & HcD & HVa & HVb & Hdis & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hloc).
  destruct Hloc as (Hrev & _).
  assert (HlV : lRf ∈ ({[lRf]} : LocSet)) by (by rewrite elem_of_singleton).
  split_and!; [exact exrc_lr_Q|exact exlr_V|unfold exlv_Q; by rewrite elem_of_singleton|reflexivity|].
  exists A4, D'. split_and!.
  - exact HP.
  - exact (proj1 (HVa lRf HlV)).
  - exact (proj2 (HVa lRf HlV)).
  - eexists. split; [exact HcD|]. cbn [ej_out ac_U]. apply elem_of_union_r. exact HlV.
  - exact HVb.
  - exact Hdis.
  - exact (Hrev lRf HlV).
  - cbn [sd_regions lr_sd]. by apply elem_of_list_singleton.
  - exact exlo_Rfr_names.
  - exact Hs1.
  - exact Hs4.
  - exact Hcc.
Qed.

(** ** 3. Atom renaming with a consuming continuation: D-LetLoc-Advance-Tags at [exlv2_main], [FD = [f]] *)

Theorem exlo_lt_package :
  sd_ren exlv2_sd = sr_ren (SR_atom exlv2_L1 exlv2_LF) ∧ FDf ≠ [] ∧ exlv2_Q' = ∅ ∧
  ∃ N'' A'' A3 D',
    (* le_package_ex's package, its components as the source names them *)
    ReductPackageAt exlv2_DD FDf exlv2_b exlv2_tmain (MkEJ exlv2_Θ exlv2_G0 exlv2_Ω0 exlv2_main exlv2_tW exlv2_Ωf) ∅
      exlv2_Uf [] exlv2_M0 exlv2_Θ [] exlv2_M' (ELet exlv2_x exlv2_t1 exlv2_r' exlv2_e2) CHole
      (CLet exlv2_x exlv2_t1 CHole exlv2_e2) exlv2_sd ∅ exlv2_C1 (a_restore exlv2_Q' A'') N'' ∅ A3 ∅ D' ∧
    AOfSort exlv2_DD exlv2_Θ (a_restore exlv2_Q' A'') ∧ AOfSort exlv2_DD exlv2_Θ A3 ∧ ClauseComplete D' ∧
    (* A₃ is transport's output along the step's own renaming *)
    (∃ k D2, k = SR_atom exlv2_L1 exlv2_LF ∧ sd_ren exlv2_sd = sr_ren k ∧ subtree_at exlv2_tmain [1] = Some D2).
Proof.
  destruct exrb_lt_pkg as (N'' & A'' & A''' & D'' & Hpkg & Hs).
  destruct (le_package_ex (Γ := ∅) (Σ := ∅) (C := exlv2_C0) (x := exlv2_x) (t1 := exlv2_t1) (E' := CHole)
    (r := exlv2_r) (e2 := exlv2_e2) (D1 := exlv2_ttags) (Ωin := exlv2_Ω0) (O1 := exlv2_Ω1) exlv2_hyps exlv2_meta
    eq_refl eq_refl Hpkg eq_refl ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (Σ1 & C1 & A1 & N1 & U1 & A3 & D' & -> & -> & -> & -> & -> & HP & Hs1 & Hs3 & Hcc & _ & Htr).
  destruct Htr as (k & D2 & Hk & Hρ & HD2 & _ & _).
  pose proof (step_ren_unique _ _ _ _ _ _ _ _ _ _ _ Hk exlv2_ren) as ->.
  split_and!; [exact Hρ|discriminate|exact exrb_lt_Q|].
  exists N'', A'', A3, D'. split_and!; [exact HP|exact Hs1|exact Hs3|exact Hcc|].
  exists (SR_atom exlv2_L1 exlv2_LF), D2. split_and!; [reflexivity|exact Hρ|exact HD2].
Qed.

(** ** 4. A constructor step: D-DataConstructor [Leaf Lc3^ρB] under [let z = □ in eBw] at [tBz] *)

Local Notation exlo_Qz := (le_Q (ac_A ΩB0) exle_eL eBw).

(** The inner package: lem:preservation-dc at the [le_Q]-restricted first
    premise ([le_inner_hyps] at [exle_hz], Q′ kept as computed) and the
    actual step [exdr_step]. *)
Lemma exlo_dc_inner :
  ReductPackageAt DD [] exdr_bO (rs_tree exlo_Qz tBleaf)
    (MkEJ Θh GB0 (rs_al exlo_Qz ΩB0) exle_eL exle_tL (rs_al exlo_Qz ΩBz)) ∅ {[lo0]} St4 M4 Θh S4'' M4
    (EVal (VLoc lc3)) exdr_E CHole (dc_sd lc3) (ΣB0 ∪ {[lc3]}) CBr (a_drop exlo_Qz AB0) NBz UBz (a_drop exlo_Qz AB0) ∅
    (dc_tree Θh GB0 (rs_al exlo_Qz ΩBz) lc3 exle_tL) ∧
  AOfSort DD Θh (a_drop exlo_Qz AB0).
Proof.
  destruct (le_inner_hyps exle_hz) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & _ & _ & _ & _ & _ & _ & Hph).
  unfold tBz in HD. injection HD; intros; subst k0 k1 mid.
  cbn in Hc0. injection Hc0; intros; subst A0 O0.
  destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hph exdr_step)
    as (_ & _ & _ & i & CF & _ & _ & _ & _ & _ & _ & HsAo & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  split; [exact Hpkg|exact HsAo].
Qed.

Lemma exlo_Qz_restore : a_restore exlo_Qz (a_drop exlo_Qz AB0) = AB0.
Proof. rewrite exle_Q_tBz, a_drop_empty. apply exlo_a_restore_empty. Qed.

Theorem exlo_dc_package :
  exlo_Qz = ∅ ∧ sd_wdest (dc_sd lc3) = Some lc3 ∧ sd_callOut (dc_sd lc3) = None ∧
  length St4 = 3 ∧ S4'' !! 3 = Some (MkAddr ρB 2, Leaf) ∧
  ∃ A4 Dlet,
    (* the assembled outer package at the T-Let tBz, the restored input being AB0 again *)
    ReductPackageAt DD [] exdr_bO tBz (MkEJ Θh GB0 ΩB0 (ELet vzB exle_tL exle_eL eBw) tBx ΩBe) ∅ {[lo0]} St4 M4
      Θh S4'' M4 (ELet vzB exle_tL (EVal (VLoc lc3)) eBw) CHole (CLet vzB exle_tL CHole eBw) (dc_sd lc3)
      (ΣB0 ∪ {[lc3]}) CBr (a_restore exlo_Qz (a_drop exlo_Qz AB0)) NBz UBz A4 ∅ Dlet ∧
    a_restore exlo_Qz (a_drop exlo_Qz AB0) = AB0 ∧
    (* rp:forward, read at the one appended event (index 3, address ρB[2]) *)
    WritesForward DD Θh CBr St4 S4'' M4 (Some lc3) ∧
    (* the reflexive ancestor: M(Lc3^ρB) = ⟨2⟩(⟨1⟩), bound 2 ≤ 2 *)
    (MRes DD Θh M4 lc3 (cTree 2 1) ∧ ∀ c', proj (cTree 2 1) [] = Some c' → cur_idx c' ≤ 2) ∧
    (* the proper-prefix ancestor L_o^{R_o}: projection ⟨0⟩(⟨0⟩), bound 0 ≤ 2 *)
    (ConstrAncestor CBr lo0 lc3 ∧ proj (cBox 0 0 0 0) [κB1] = Some (cTree 0 0) ∧
     ∀ c', proj (cBox 0 0 0 0) [κB1] = Some c' → cur_idx c' ≤ 2) ∧
    (* rp:settled against the root's pair (∅, {L_o^{R_o}}), not the redex's (N_o, U_o) *)
    Discharged NBz ∅ ({[lo0]} ∪ ∅) ∧ ((∅ : LocSet), ({[lo0]} : LocSet)) ≠ (NBz, UBz) ∧
    AOfSort DD Θh A4 ∧ ClauseComplete Dlet.
Proof.
  destruct exlo_dc_inner as (Hpkg & Hs).
  destruct (le_package (Γ := ∅) (Σ := ΣB0) (C := CBr) (x := vzB) (t1 := exle_tL) (E' := CHole) (r := exle_eL)
    (e2 := eBw) (D1 := tBleaf) (Ωin := ΩB0) (O1 := ΩBz) exle_hz exsm_dc_meta eq_refl eq_refl Hpkg eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hv2t & Hcc2t & Hrel &
      Hmid & HJ & HDlet & HP & Hs1 & Hs4 & Hcc & Hlink & HDl0 & Hcq & HmA & HWon & HWoff).
  pose proof HP as (_ & _ & _ & _ & _ & _ & Hdis & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfw & _).
  destruct (expd_fw_leaf Hfw) as (Hlen & Hev & (_ & Hr3 & B3) & _ & _ & _ & (Hao & _ & _ & Hpj & Bo)).
  pose proof exlo_lo0_NBz as Hlo.
  split_and!; [exact exle_Q_tBz|reflexivity|reflexivity|exact Hlen|exact Hev|].
  exists A4, Dlet. split_and!.
  - exact HP.
  - exact exlo_Qz_restore.
  - exact Hfw.
  - exact Hr3.
  - exact B3.
  - exact Hao.
  - exact Hpj.
  - exact Bo.
  - exact Hdis.
  - intros Heq. assert (HN : NBz = ∅) by exact (eq_sym (f_equal fst Heq)). rewrite HN in Hlo.
    by apply not_elem_of_empty in Hlo.
  - exact Hs4.
  - exact Hcc.
Qed.

(** ** 5. The focused nodes and the pending rows *)

(** At the constructor: the focus [let z = □ in eBw] is [[0]]; [D_step]'s
    node there is the T-DataConstructor [tBleaf] itself, [Dlet]'s the
    restored T-Concrete-Loc derivation of [Lc3^ρB]. Row [PR_Data]: the
    pending set is the redex's output [N_o], which drops the written
    destination [Lc3^ρB]. *)
Theorem exlo_dc_focus :
  ctx_addr (CLet vzB exle_tL CHole eBw) = [0] ∧ sd_row (dc_sd lc3) = PR_Data ∧
  ∃ Dlet DB DB'' ΩB2 tB2 ΩB2',
    subtree_at tBz [0] = Some DB ∧ DB = tBleaf ∧
    subtree_at Dlet [0] = Some DB'' ∧ DB'' = rq_tree exlo_Qz (dc_tree Θh GB0 (rs_al exlo_Qz ΩBz) lc3 exle_tL) ∧
    TValid DD [] DB ∧ TValid DD [] DB'' ∧
    tconcl DB'' = JExp (MkEJ Θh (MkTyCtx ∅ (ΣB0 ∪ {[lc3]}) CBr) ΩB2 (EVal (VLoc lc3)) tB2 ΩB2') ∧
    AlCtxEq ΩB2 (MkAlCtx (a_restore exlo_Qz (a_drop exlo_Qz AB0)) NBz UBz) ∧
    (* the pending row at the actual node, against the actual reduct node's input *)
    PendUp DD PR_Data tBleaf (ac_N ΩB2) ∧ ac_N ΩB2 = NBz ∧ (∀ N, PendUp DD PR_Data tBleaf N → N = NBz) ∧
    lc3 ∈ NB0 ∧ lc3 ∉ NBz.
Proof.
  destruct exlo_dc_inner as (Hpkg & Hs).
  destruct (le_package_focus (Γ := ∅) (Σ := ΣB0) (C := CBr) (x := vzB) (t1 := exle_tL) (E' := CHole) (r := exle_eL)
    (e2 := eBw) (D1 := tBleaf) (Ωin := ΩB0) (O1 := ΩBz) exle_hz exsm_dc_meta eq_refl eq_refl Hpkg eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & HΩ1 & HΩo2 & Hmid & HJ & HDlet & HP & Hlk &
      DB & DB'' & w & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB1 & HDB'' & Hw & HDBw & HvB & HvB'' & HcB & HcB'' &
      HΩB & HΩB2 & HP1 & HP2 & HP3 & Hcone).
  assert (E0 : subtree_at tBz [0] = Some tBleaf) by reflexivity.
  cbn [ctx_addr] in HDB, HDB'', Hw. cbn [subtree_at] in Hw. rewrite E0 in HDB. injection HDB as <-.
  injection Hw as <-.
  assert (HN : ac_N ΩB2 = NBz) by exact (proj1 (proj2 HΩB2)).
  split_and!; [reflexivity|reflexivity|].
  exists Dlet, tBleaf, DB'', ΩB2, tB2, ΩB2'. split_and!.
  - exact E0.
  - reflexivity.
  - exact HDB''.
  - exact HDBw.
  - exact HvB.
  - exact HvB''.
  - exact HcB''.
  - exact HΩB2.
  - exact HP1.
  - exact HN.
  - exact expd_pend_leaf.
  - exact exlo_lc3_NB0.
  - exact exlo_lc3_NBz.
Qed.

(** The pending row read at a set: [PR_Start L_f R_T] at [exls_tstep] adds
    exactly [L_f^{R_T.π}] for the paths [π ∈ {ε, (Node,1)}] of [Tree] to
    the node's input [N = {L_P^{R_P}}]. *)
Lemma exlo_pend_start N :
  PendUp DD (PR_Start LF RT) exls_tstep N → ∀ x, x ∈ N ↔ x = exlo_lP ∨ x = exlo_lF ∨ x = exlo_lFN.
Proof.
  intros (j & Hj & HN).
  assert (Hj' : tconcl exls_tstep = JExp (MkEJ exls_Θ exls_G exls_Ω exls_e tT exls_Ω2)) by reflexivity.
  rewrite Hj' in Hj. injection Hj as <-. cbn [ej_theta ej_in] in HN.
  intros x. rewrite HN. unfold exls_Ω, exls_N. cbn [ac_N]. rewrite elem_of_singleton. split.
  - intros [->|(π & Hπ & ->)]; [by left|]. apply exls_paths_T in Hπ as [->| ->]; [right; left|right; right]; reflexivity.
  - intros [->|[->| ->]]; [by left| |].
    + right. exists []. split; [apply exls_paths_T; by left|reflexivity].
    + right. exists [κN1]. split; [apply exls_paths_T; by right|reflexivity].
Qed.

(** At the D-LetLoc-Start T-Let: [D_step]'s focused node is the first
    premise [exls_tstep], [Dlet]'s the restored inner reduct derivation;
    row [PR_Start L_f R_T]: the outer package's [N''] is
    [{L_P^{R_P}, L_f^{R_T}, L_f^{R_T.(Node,1)}}]. *)
Theorem exlo_ls_focus :
  ctx_addr (CLet exlv_z tT CHole exlv_k3) = [0] ∧ sd_row (ls_sd LT LF RT Tree) = PR_Start LF RT ∧
  ∃ N'' A4 Dlet D'' DB'' ΩB2 tB2 ΩB2',
    ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
      exlv_Σ exsm_C1 (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)) A4 ∅ Dlet ∧
    subtree_at exls_troot [0] = Some exls_tstep ∧ subtree_at Dlet [0] = Some DB'' ∧ DB'' = rq_tree exrb_Q2 D'' ∧
    TValid DD [] exls_tstep ∧ TValid DD [] DB'' ∧
    tconcl DB'' = JExp (MkEJ exls_Θ (MkTyCtx ∅ exlv_Σ exsm_C1) ΩB2 exls_r tB2 ΩB2') ∧ ac_N ΩB2 = N'' ∧
    (* the row, at the actual nodes *)
    PendUp DD (PR_Start LF RT) exls_tstep N'' ∧ PendUp DD (PR_Start LF RT) (rs_tree exrb_Q2 exls_tstep) N'' ∧
    (∀ x, x ∈ N'' ↔ x = exlo_lP ∨ x = exlo_lF ∨ x = exlo_lFN) ∧ exlo_lF ∉ exls_N.
Proof.
  destruct exrb_ls_pkg as (N'' & D'' & Hpkg & Hs).
  pose proof Hpkg as Hpkg'. rewrite <-exle_Q_ls in Hpkg'.
  destruct (le_package_focus (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e) (e2 := exlv_k3)
    (D1 := exls_tstep) exle_hyps_ls exsm_ls_meta eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & HΩ1 & HΩo2 & Hmid & HJ & HDlet & HP & Hlk &
      DB & DB'' & w & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB1 & HDB'' & Hw & HDBw & HvB & HvB'' & HcB & HcB'' &
      HΩB & HΩB2 & HP1 & HP2 & HP3 & Hcone).
  change (le_Q (ac_A exls_Ω) (fill CHole exls_e) exlv_k3) with (le_Q (ac_A exls_Ω) exls_e exlv_k3) in *.
  rewrite exle_Q_ls in *.
  assert (E0 : subtree_at exls_troot [0] = Some exls_tstep) by reflexivity.
  cbn [ctx_addr] in HDB, HDB'', Hw. cbn [subtree_at] in Hw. rewrite E0 in HDB. injection HDB as <-.
  injection Hw as <-.
  assert (HN : ac_N ΩB2 = N'') by exact (proj1 (proj2 HΩB2)).
  split_and!; [reflexivity|reflexivity|].
  exists N'', A4, Dlet, D'', DB'', ΩB2, tB2, ΩB2'. split_and!.
  - exact HP.
  - exact E0.
  - exact HDB''.
  - exact HDBw.
  - exact HvB.
  - exact HvB''.
  - exact HcB''.
  - exact HN.
  - exact HP2.
  - exact HP3.
  - exact (exlo_pend_start N'' HP2).
  - exact exlo_lF_N.
Qed.

(** ** 6. A deeper inner context: the outer package composed on itself

    [exsm_Droot] ([Examples.StepMeta]): the root T-Let
    [let x : tT = (let z : tT = exls_e in k3) in x] with item 1's T-Let
    [exls_troot] as its first premise. Its own contract at the root
    ([exlo_root_hyps], built here, [Q = ∅], [p = ε]);
    [exsm_hyps_outer] is the contract one link deeper ([E_out = let x = □ in x]).
    [le_package] at [exsm_hyps_outer] gives the let's package at
    [E_out ≠ □]; with [Q″ = le_Q … = ∅] at the root (the continuation [x]
    names no region) its restriction is the identity, so it IS the inner
    package [le_package] needs at the root, with [E' = let z = □ in k3 ≠ □]. *)

Notation exlo_eroot := (ELet exsm_x tT exle_e (EVal (VVar exsm_x))).
Notation exlo_Eroot := (CLet exsm_x tT (CLet exlv_z tT CHole exlv_k3) (EVal (VVar exsm_x))).

Lemma exlo_adq_root : ExprAdq DD exls_Θ exlo_eroot.
Proof.
  assert (HP : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some P → LocAdq DD exls_Θ l)
    by (intros l H; exists P; split; [done|exact exlv_declared_P]).
  assert (HT : ∀ l, exls_Θ !! pos_region (loc_pos l) = Some Tree → LocAdq DD exls_Θ l)
    by (intros l H; exists Tree; split; [done|exact exlv_declared_Tree]).
  cbn. split_and!; try (apply HT; reflexivity); try (apply HP; reflexivity); try apply Forall_nil_2;
    try reflexivity; try exact exlv_declared_Tree; try exact exlv_declared_P.
  all: try (split; [apply HT; reflexivity|]; exists Tree; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
  all: try (split; [apply HP; reflexivity|]; exists P; split_and!; [reflexivity|constructor|apply type_at_exact_spec; reflexivity]).
Qed.

(** The contract at the root T-Let itself: [E_out = □], [D_step = D_root =
    D₀ = exsm_Droot], [Q = ∅], [p = ε], the same target pair. *)
Theorem exlo_root_hyps :
  PresHyps DD [] bN exls_Θ exlv_S exls_M CHole exsm_Droot exsm_Droot exsm_Droot ∅ []
    exls_G exls_Ω exlo_eroot tT exls_Ωd ∅ exls_Utgt.
Proof.
  constructor.
  - reflexivity.
  - exact exsm_valid_Droot.
  - split_and!; [exact exls_wlog|exact DD_wf|exact exls_swf|apply exls_adequate, exlo_adq_root].
  - split; [set_solver|].
    intros l Hl. unfold exls_Utgt, exls_U2, exls_U1, exlv_U in Hl. set_unfold in Hl.
    by destruct Hl as [[[->| ->]| ->]| ->].
  - apply exls_grounded; by_decide.
  - intros z s Hz. cbn in Hz. by rewrite lookup_empty in Hz.
  - sb_ok.
  - split_and!; [done|done|apply restriction_empty; [exact exsm_valid_Droot|by eexists]|].
    eexists. split; [reflexivity|]. split; [|sb_ok]. split; [cbn; set_solver|].
    intros l Hl. cbn in Hl. unfold exls_U2, exls_U1, exlv_U in Hl. set_unfold in Hl.
    by destruct Hl as [[[->| ->]| ->]| ->].
  - exact exsm_valid_Droot.
  - eexists _, _, _, _. split; [reflexivity|]. exact exls_sort_A.
  - exact exsm_cc_Droot.
  - exact exls_mwf.
Qed.

(** [Q″ = ∅] at the root: the continuation [x] names no region. *)
Lemma exlo_Q_root : le_Q (ac_A exls_Ω) exle_e (EVal (VVar exsm_x)) = ∅.
Proof.
  apply set_eq. intros R. rewrite elem_of_le_Q. split; [|set_solver].
  intros (HR & _). cbn in HR. apply elem_of_list_singleton in HR. discriminate HR.
Qed.

(** A package is one at its empty restriction. *)
Lemma exlo_pkg_rs_empty {DD' FD b Dstep Θ G Ω e t Ωo Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V
    D''} :
  ReductPackageAt DD' FD b Dstep (MkEJ Θ G Ω e t Ωo) Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' →
  ReductPackageAt DD' FD b (rs_tree ∅ Dstep) (MkEJ Θ G (rs_al ∅ Ω) e t (rs_al ∅ Ωo)) Ntgt Utgt S M Θ'' S'' M'' e'' Fout E
    sd Σ'' C'' A'' N'' U'' A''' V D''.
Proof. by rewrite exlo_rs_tree_empty, !exlo_rs_al_empty. Qed.

(** Item 1's let, one link deep: [le_package] at [exsm_hyps_outer] with
    [exrb_outer_pkg], the inner package at the two-link context. *)
Lemma exlo_mid_pkg :
  ∃ N'' A4 Dlet D'',
    ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) exsm_Eo (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
      exlv_Σ exsm_C1 (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)) A4 ∅ Dlet ∧
    AOfSort DD exls_Θ (a_restore exrb_Q2 exrb_AS) ∧ subtree_at Dlet [0] = Some (rq_tree exrb_Q2 D'').
Proof.
  destruct exrb_outer_pkg as (N'' & A''' & D'' & Hpkg & Hs).
  pose proof Hpkg as Hpkg'. rewrite <-exle_Q_ls in Hpkg'.
  destruct (le_package (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (E' := CHole) (r := exls_e) (e2 := exlv_k3)
    (D1 := exls_tstep) exsm_hyps_outer exsm_metaO eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hv2t & Hcc2t & Hrel &
      Hmid & HJ & HDlet & HP & Hs1 & Hs4 & Hcc & Hlink & HDl0 & Hcq & HmA & HWon & HWoff).
  change (le_Q (ac_A exls_Ω) (fill CHole exls_e) exlv_k3) with (le_Q (ac_A exls_Ω) exls_e exlv_k3) in *.
  rewrite exle_Q_ls in *.
  exists N'', A4, Dlet, D''. split_and!; [exact HP|exact Hs1|exact HDl0].
Qed.

Theorem exlo_nested_package :
  (* two links deep: E′ = let z = □ in k3 under the root's let *)
  CLet exlv_z tT CHole exlv_k3 ≠ CHole ∧ ctx_addr exlo_Eroot = [0; 0] ∧
  le_Q (ac_A exls_Ω) exle_e (EVal (VVar exsm_x)) = ∅ ∧ le_Q (ac_A exls_Ω) exls_e exlv_k3 = exrb_Q2 ∧
  ∃ N'' A4 Dlet,
    (* the package of the actual step at the root, composed from the let's package *)
    ReductPackageAt DD [] bN exsm_Droot (MkEJ exls_Θ exls_G exls_Ω exlo_eroot tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exsm_x tT (ELet exlv_z tT exls_r exlv_k3) (EVal (VVar exsm_x))) CHole exlo_Eroot
      (ls_sd LT LF RT Tree) exlv_Σ exsm_C1 (a_restore ∅ (a_restore exrb_Q2 exrb_AS)) N''
      (ac_U (rs_al {[exlv_R2]} exls_Ω)) A4 ∅ Dlet ∧
    (* the root restores nothing more; R₂ stays restored *)
    a_restore ∅ (a_restore exrb_Q2 exrb_AS) = a_restore exrb_Q2 exrb_AS ∧
    a_restore ∅ (a_restore exrb_Q2 exrb_AS) !! exlv_R2 = Some Unstarted ∧
    (* the whole reduct is the actual step's *)
    fill CHole (ELet exsm_x tT (ELet exlv_z tT exls_r exlv_k3) (EVal (VVar exsm_x))) = fill exlo_Eroot exls_r ∧
    AOfSort DD exls_Θ A4 ∧ ClauseComplete Dlet.
Proof.
  destruct exlo_mid_pkg as (N'' & A4m & Dm & D'' & Hpkg & Hs & HDm0).
  pose proof (exlo_pkg_rs_empty Hpkg) as Hpkg'. rewrite <-exlo_Q_root in Hpkg'.
  destruct (le_package (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (x := exsm_x) (t1 := tT)
    (E' := CLet exlv_z tT CHole exlv_k3) (r := exls_e) (e2 := EVal (VVar exsm_x)) (D1 := exls_troot)
    (Ωin := exls_Ω) (O1 := exls_Ωd) exlo_root_hyps exsm_metaO eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hv2t & Hcc2t & Hrel &
      Hmid & HJ & HDlet & HP & Hs1 & Hs4 & Hcc & Hlink & HDl0 & Hcq & HmA & HWon & HWoff).
  change (le_Q (ac_A exls_Ω) (fill (CLet exlv_z tT CHole exlv_k3) exls_e) (EVal (VVar exsm_x)))
    with (le_Q (ac_A exls_Ω) exle_e (EVal (VVar exsm_x))) in *.
  rewrite exlo_Q_root in *.
  split_and!; [discriminate|reflexivity|exact exlo_Q_root|exact exle_Q_ls|].
  exists N'', A4, Dlet. split_and!.
  - exact HP.
  - apply exlo_a_restore_empty.
  - rewrite exlo_a_restore_empty. apply a_restore_new; [exact exrb_AS_R2|exact exlo_R2_Q2].
  - exact Hlink.
  - exact Hs4.
  - exact Hcc.
Qed.

(** The focus two links deep: [D_step]'s node at [[0; 0]] is the actual
    D-LetLoc-Start redex node [exls_tstep]; [Dlet]'s is the root's (empty)
    restoration of the inner let's restored node [rq_tree {R₂} D''] (the
    derivation of the inner package [exrb_outer_pkg]); the row [PR_Start
    L_f R_T] at the actual node, read concretely. *)
Theorem exlo_nested_focus :
  ∃ N'' Dlet D'' DB'' w ΩB2 tB2 ΩB2',
    subtree_at exsm_Droot (ctx_addr exlo_Eroot) = Some exls_tstep ∧
    subtree_at Dlet (ctx_addr exlo_Eroot) = Some DB'' ∧ DB'' = rq_tree ∅ w ∧ w = rq_tree exrb_Q2 D'' ∧
    TValid DD [] exls_tstep ∧ TValid DD [] DB'' ∧
    tconcl DB'' = JExp (MkEJ exls_Θ (MkTyCtx ∅ exlv_Σ exsm_C1) ΩB2 exls_r tB2 ΩB2') ∧ ac_N ΩB2 = N'' ∧
    PendUp DD (PR_Start LF RT) exls_tstep N'' ∧ (∀ x, x ∈ N'' ↔ x = exlo_lP ∨ x = exlo_lF ∨ x = exlo_lFN).
Proof.
  destruct exlo_mid_pkg as (N'' & A4m & Dm & D'' & Hpkg & Hs & HDm0).
  pose proof (exlo_pkg_rs_empty Hpkg) as Hpkg'. rewrite <-exlo_Q_root in Hpkg'.
  destruct (le_package_focus (Γ := ∅) (Σ := exlv_Σ) (C := exls_C) (x := exsm_x) (t1 := tT)
    (E' := CLet exlv_z tT CHole exlv_k3) (r := exls_e) (e2 := EVal (VVar exsm_x)) (D1 := exls_troot)
    (Ωin := exls_Ω) (O1 := exls_Ωd) exlo_root_hyps exsm_metaO eq_refl eq_refl Hpkg' eq_refl
    ltac:(intros fn locs vs Hr; discriminate Hr) Hs)
    as (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & Hk & Hρ & HD2 & HΩ1 & HΩo2 & Hmid & HJ & HDlet & HP & Hlk &
      DB & DB'' & w & ΩB & tB & ΩB' & ΩB2 & tB2 & ΩB2' & HDB & HDB1 & HDB'' & Hw & HDBw & HvB & HvB'' & HcB & HcB'' &
      HΩB & HΩB2 & HP1 & HP2 & HP3 & Hcone).
  change (le_Q (ac_A exls_Ω) (fill (CLet exlv_z tT CHole exlv_k3) exls_e) (EVal (VVar exsm_x)))
    with (le_Q (ac_A exls_Ω) exle_e (EVal (VVar exsm_x))) in *.
  rewrite exlo_Q_root in *.
  assert (E0 : subtree_at exls_troot [0] = Some exls_tstep) by reflexivity.
  cbn [ctx_addr] in HDB1, Hw. rewrite E0 in HDB1. injection HDB1 as <-.
  rewrite HDm0 in Hw. injection Hw as <-.
  assert (HN : ac_N ΩB2 = N'') by exact (proj1 (proj2 HΩB2)).
  exists N'', Dlet, D'', DB'', (rq_tree exrb_Q2 D''), ΩB2, tB2, ΩB2'. split_and!.
  - exact HDB.
  - exact HDB''.
  - exact HDBw.
  - reflexivity.
  - exact HvB.
  - exact HvB''.
  - exact HcB''.
  - exact HN.
  - exact HP2.
  - exact (exlo_pend_start N'' HP2).
Qed.

(** ** 7. Rejection: the outer package cannot carry the unrestored input *)

(** At item 1's T-Let: the rebuilt tree pins the outer input to
    [a_restore {R₂} A''], which keys [R₂]; the inner package's own input
    [A''] does not, so no package at the same tree has it. *)
Theorem exlo_reject_unrestored :
  ∃ N'' A4 Dlet,
    ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
      exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
      exlv_Σ exsm_C1 (a_restore exrb_Q2 exrb_AS) N'' (ac_U (rs_al {[exlv_R2]} exls_Ω)) A4 ∅ Dlet ∧
    ∀ N1 U1 A3 V1,
      ¬ ReductPackageAt DD [] bN exls_troot (MkEJ exls_Θ exls_G exls_Ω exle_e tT exls_Ωd) ∅ exls_Utgt exlv_S exls_M
        exls_Θ exlv_S exls_M' (ELet exlv_z tT exls_r exlv_k3) CHole (CLet exlv_z tT CHole exlv_k3) (ls_sd LT LF RT Tree)
        exlv_Σ exsm_C1 exrb_AS N1 U1 A3 V1 Dlet.
Proof.
  destruct exlo_ls_package as (_ & _ & _ & _ & N'' & A4 & Dlet & HP & _ & HAS & Hr2 & _).
  exists N'', A4, Dlet. split; [exact HP|]. intros N1 U1 A3 V1 HQ.
  pose proof HP as (_ & _ & _ & Hc & _). pose proof HQ as (_ & _ & _ & Hc' & _).
  assert (HA : a_restore exrb_Q2 exrb_AS = exrb_AS).
  { exact (f_equal (λ j, match j with JExp e => ac_A (ej_in e) | _ => ∅ end) (eq_trans (eq_sym Hc) Hc')). }
  rewrite HA, HAS in Hr2. discriminate Hr2.
Qed.
