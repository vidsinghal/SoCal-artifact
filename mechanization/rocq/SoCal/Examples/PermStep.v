(** * thm:equivariance, item 3 and the type-safety corollary: examples

    Labels. "complete application": a theorem of [Results.PermStep] or
    [Results.PermSafety] applied at an actual step or run from a proved
    well-formed configuration, or at an admitted program, every hypothesis
    discharged; the permuted step's data read off concretely.
    "component application": [BasicStep_pm_gen] at an actual step whose
    configuration is not proved well formed here; the facts the
    configuration would supply (fixed calls, fixed declarations,
    [SubstSafe]) are discharged directly at the redex. Item 3 itself is
    stated at well-formed configurations only.

    Permutations (swaps, for concreteness; the theorems take arbitrary
    [NamePerm]s):
    - [pcd = swap(z,w)·swap(L_o,Lc3)·swap(R_o,R_b)] ([SoCal.Examples.PermCfg]) at the
      D-DataConstructor root configuration [⟨Θh; St4; M4; let z = Leaf Lc3^ρB in eBw⟩ : Box];
    - [pca = swap(x₂,v₂)·swap(L_{a2},L_{f2})·swap(R_x,R_y)] at the D-Case
      configuration [Examples.PreservationCA.exca_cfg]: a clause annotation
      atom exchanged with the step's own fresh pick;
    - [pf = swap(L_b,L_f)·swap(R_b,R_f)], fixing [f], at [prog_f];
    - [prr = swap(R_r,R_{fr})] at [Examples.PreservationLR]'s used local
      region: the binder exchanged with the step's fresh region;
    - [pk = swap(z₁',a)] at [Examples.ArgStage]'s call [k (a; L_a)]: a
      supply name exchanged with the caller's argument variable.

    Examples:
    - [ex_pstep_data] (complete application, [step_pm_fwd]): a
      store-changing step under the nonempty context [let w = □ in eBw]:
      the permuted step appends [Leaf] at [R_b.(MkBox,1)[2]], the moved
      address of the original's event, and keeps the context's shape.
    - [ex_pstep_letval] (complete application, from the configuration that
      step reaches, well formed by [thm_preservation]): D-Let-Val's exact
      reduct: [osub] is [vsub {z ↦ Lc3^ρB}] there, and the permuted step's
      own [osub] reduct is exactly the image, binder [z] moved to [w].
    - [ex_pstep_case] (complete application): D-Case on [Node] with three
      fields under a nonempty context; the permuted step's fresh atoms are
      [L_{f1}, L_{a2}, L_{f3}] (the original's, permuted), the permuted
      reduct is the image of [exca_r1], and the post map binds the permuted
      fresh locations to the original's cursors.
    - [ex_pstep_dapp] (complete application): [prog_f]'s D-App step; the
      permuted declaration's scheme quantifies [L_b^{R_b}], the call passes
      [L_f^{R_f}], and the permuted reduct [Leaf L_f^{R_f}] is the image.
    - [ex_pstep_args] (component application): a call with two arguments,
      a variable and a location, and the two-name supply [z₁', z₂']; the
      permuted supply [a, z₂'] is the original's, permuted, and the permuted
      reduct is the image.
    - [ex_pstep_letregion] (component application): a used local region
      ([letregion R_r in letregion R_n in letloc L_r^{R_r} = start R_r in …]):
      the reduct really renames ([region_rename R_r R_fr] changes [start R_r]
      and [L_r^{R_r}]); the permuted step binds [R_fr], picks [R_r] as its
      fresh region, and its reduct is the image.
    - [ex_pstep_reverse] (complete application, [step_pm_bwd]): a step
      built directly in the permuted world (D-DataConstructor at the
      permuted map's resolution) is pulled back to the original's step,
      whose result is pinned by injectivity.
    - [ex_pstep_runs] (complete applications, [steps_pm_fwd]): the run
      D-DataConstructor then D-Let-Val from the [pcd] configuration, and
      [prog_f]'s run D-App then D-DataConstructor; intermediate
      configurations are well formed by the theorems' internal use of
      [thm_preservation], not supplied.
    - [ex_pstep_program] (complete application of the corollary): at
      [prog_f]: the hypotheses at [b] and at [πb]; [Θ_{πP;πb} = πΘ_f]; the
      initial configuration's image, with the bootstrap binding
      [L_f^{R_f} ↦ zeroCursor(Tree)]; type safety of [P] and, by
      [TypeSafeAt_pm], of [πP]; the permuted run's final configuration is a
      well-formed value at [Tree].
    - [ex_pstep_open] (scope only): at an open D-Let-Val redex [SubstSafe]
      fails (a variable is no location), so [BasicStep_pm_gen] does not
      apply. This does not show that Rocq's [osub] is not equivariant there;
      the non-equivariance counterexample exists in Lean only
      ([Findings.EquivarianceOrder.letVal_not_equivariant]).

    [ex_pstep_args] and [ex_pstep_letregion] are component applications at
    actual steps of [Examples.ArgStage] and [Examples.PreservationLR], which
    have no configuration witnesses. Complete applications at well-formed
    configurations with a call that has an argument and a nonempty supply,
    and with a local region its body uses, are [Examples.PermCopy]'s
    [ex_pcopy_call] and [ex_pcopy_letregion], at [Examples.Copy]'s run. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Alloc Results.Alloc
  StoreWF Results.StoreWF Package Prepare Results.Prepare Rename Subst OpSubst Dynamic Results.Dynamic
  Results.LRBridge Results.PreservationLV Results.PreservationDC Results.Rooted Results.DAppPackage Results.CABridge
  Results.StepMeta Results.LELinked Results.CfgPreservation Results.SemanticsReadings Results.InitCfg
  Results.TypeSafety
  Perm Results.PermLaws Results.PermTyping Results.PermStore Results.PermStoreWF Results.PermCfg Results.PermOps
  Results.PermStep Results.PermSafety
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.StoreWF Examples.DAppCfg Examples.PartA Examples.PreservationLV
  Examples.PreservationLR Examples.PreservationAP Examples.ClaimDescends Examples.ChainWalk Examples.DCRoot
  Examples.PreservationDC Examples.CfgPreservation Examples.DCStoreWF Examples.Perm Examples.PermCfg
  Examples.PreservationCA Examples.ArgStage.

Lemma FixesFuns_nil pm : FixesFuns pm [].
Proof. intros fd Hfd. by apply elem_of_nil in Hfd. Qed.

(** ** D-DataConstructor under a nonempty context *)

Definition cdata : Cfg := MkCfg Θh St4 M4 (fill exdr_E expd_eL).
Definition cdata' : Cfg := MkCfg Θh S4'' M4 (fill exdr_E (EVal (VLoc lc3))).

Theorem ex_pstep_data :
  pm_ctx pcd exdr_E = CLet vbB (MkLTy Tree (pm_loc pcd lc3)) CHole (pm_expr pcd eBw) ∧
  pm_loc pcd lc3 = MkLoc Lo (MkPos Rb [κB1]) ∧
  Step DD [] (pm_cfg pcd cdata) (pm_cfg pcd cdata') ∧
  cf_store (pm_cfg pcd cdata') = snoc (pm_store pcd St4) (MkAddr (MkPos Rb [κB1]) 2) Leaf ∧
  MRes DD (pm_theta pcd Θh) (pm_menv pcd M4) (pm_loc pcd lc3) (cTree 2 1).
Proof.
  split_and!.
  - reflexivity.
  - reflexivity.
  - exact (step_pm_fwd pcd DD [] exdr_bO Θh St4 M4 _ Box cdata' (FixesFuns_nil pcd) expd_cfgwf excfg_data_step).
  - unfold cdata', pm_cfg. cbn [cf_store]. unfold S4''. by rewrite snoc_pm.
  - apply MRes_pm. exact M4_res_lc3.
Qed.

(** ** D-Let-Val's exact reduct *)

Definition clv : Cfg := MkCfg Θh S4'' M4 excfg_dc_e1.
Definition clv' : Cfg := MkCfg Θh S4'' M4 excfg_dc_r2.

Lemma clv_cfgwf : CfgWF DD [] exdr_bO Θh S4'' M4 excfg_dc_e1 Box.
Proof. destruct excfg_data_ctx as (_ & _ & _ & _ & H). exact H. Qed.

Theorem ex_pstep_letval :
  excfg_dc_r2 = vsub {[vzB := VLoc lc3]} eBw ∧
  Step DD [] (pm_cfg pcd clv) (pm_cfg pcd clv') ∧
  pm_expr pcd excfg_dc_e1 = ELet vbB (MkLTy Tree (pm_loc pcd lc3)) (EVal (VLoc (pm_loc pcd lc3))) (pm_expr pcd eBw) ∧
  osub (footprint [] (pm_theta pcd Θh) (pm_store pcd S4'') (pm_menv pcd M4) CHole (pm_expr pcd excfg_dc_e1))
    {[vbB := VLoc (pm_loc pcd lc3)]} (pm_expr pcd eBw) = pm_expr pcd excfg_dc_r2 ∧
  pm_expr pcd excfg_dc_r2 = vsub {[vbB := VLoc (pm_loc pcd lc3)]} (pm_expr pcd eBw).
Proof.
  destruct (cfg_letval_exact exdr_bO Θh S4'' M4 CHole vzB (MkLTy Tree lc3) (VLoc lc3) eBw Box Θh S4'' M4 excfg_dc_r2
    clv_cfgwf (D_LetVal DD [] _ _ _ CHole _ _ _ eBw ltac:(by_decide))) as (_ & _ & _ & _ & Hr).
  destruct (cfg_letval_safe DD [] exdr_bO Θh S4'' M4 CHole vzB (MkLTy Tree lc3) (VLoc lc3) eBw Box clv_cfgwf)
    as (_ & Hsafe).
  assert (Hl : ∀ x u, ({[vzB := VLoc lc3]} : gmap Var Val) !! x = Some u → ∃ l, u = VLoc l).
  { intros x u Hx. apply lookup_singleton_Some in Hx as [_ <-]. by eexists. }
  split_and!.
  - exact Hr.
  - exact (step_pm_fwd pcd DD [] exdr_bO Θh S4'' M4 excfg_dc_e1 Box clv' (FixesFuns_nil pcd) clv_cfgwf excfg_lv_after_dc).
  - reflexivity.
  - change ({[vbB := VLoc (pm_loc pcd lc3)]} : gmap Var Val) with ({[pv pcd vzB := pm_val pcd (VLoc lc3)]} : gmap Var Val).
    rewrite <-pm_vmap_singleton. apply osub_pm; [exact Hsafe|exact Hl].
  - rewrite Hr, (proj1 (vsub_pm pcd)), pm_vmap_singleton. reflexivity.
Qed.

(** ** D-Case on [Node], three fields, under a nonempty context *)

Definition pca : NamePerm := swap_perm exca_x2 exca_v2 exca_La2 exca_Lf2 exca_Rx exca_Ry.

Definition ccase : Cfg := MkCfg exca_Θ exca_S exca_M0 (fill exca_E (exca_case exca_ls)).
Definition ccase' : Cfg := MkCfg exca_Θ exca_S exca_M1 (fill exca_E exca_r1).

Lemma ccase_step : Step DD [] ccase ccase'.
Proof. exact (D_Ctx DD [] exca_Θ exca_S exca_M0 exca_E _ exca_Θ exca_S exca_M1 exca_r1 exca_step1). Qed.

Theorem ex_pstep_case :
  Step DD [] (pm_cfg pca ccase) (pm_cfg pca ccase') ∧
  (* the step's fresh atoms, permuted: the second is now the clause's former annotation atom *)
  pa pca <$> exca_Lfs = [exca_Lf1; exca_La2; exca_Lf3] ∧
  (* the permuted clause binds [L_{f2}] and the variable [v₂] *)
  pm_pat pca (PClause Node exca_bs exca_eN) =
    PClause Node [(exca_x1, exca_ta1); (exca_v2, MkLTy Tree exca_lf2); (exca_x3, exca_ta3)] (pm_expr pca exca_eN) ∧
  (* the exact reduct, permuted *)
  pm_expr pca exca_r1 =
    ELet exca_v0 exca_tv (EVal (VLoc exca_lv))
      (ELet exca_v1 (MkLTy P exca_lf1) (EVal (VLoc exca_lf1))
        (ELet exca_x2 (MkLTy Tree exca_la2) (EVal (VLoc exca_la2))
          (ELet exca_v3 (MkLTy Tree exca_lf3) (EVal (VLoc exca_lf3)) (pm_expr pca exca_edata)))) ∧
  (* the post map binds the permuted fresh location to the original's cursor *)
  pm_menv pca exca_M1 !! exca_la2 = exca_M1 !! exca_lf2.
Proof.
  split_and!.
  - exact (step_pm_fwd pca DD [] exca_b exca_Θ exca_S exca_M0 _ P ccase' (FixesFuns_nil pca) exca_cfg ccase_step).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change exca_la2 with (pm_loc pca exca_lf2). apply lookup_pm_menv.
Qed.

(** ** D-App at a well-formed configuration, the declared name fixed *)

Definition pf : NamePerm := swap_perm (MkVar 900) (MkVar 901) Lb Lf Rb Rf.

Lemma pf_fixes : FixesFuns pf FDf.
Proof. intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. reflexivity. Qed.

Theorem ex_pstep_dapp :
  FixesFuns pf FDf ∧ CallsFixed pf main_f ∧
  pm_funs pf FDf = [MkFunDecl vf (MkScheme [(Lb, Rb)] [] (MkLTy Tree (lr Lb))) [] (EData Leaf (lr Lb) [])] ∧
  pm_expr pf main_f = EApp vf [MkLoc Lf (MkPos Rf [])] [] ∧
  Step DD (pm_funs pf FDf) (pm_cfg pf (MkCfg Θf [] Mf main_f)) (pm_cfg pf (MkCfg Θf [] Mf (EData Leaf (lr Lb) []))) ∧
  pm_expr pf (EData Leaf (lr Lb) []) = EData Leaf (MkLoc Lf (MkPos Rf [])) [].
Proof.
  split_and!.
  - exact pf_fixes.
  - exact (proj1 (cfg_calls_fixed DD FDf pf bN Θf [] Mf main_f Tree pf_fixes excfg_cfgwf_f)).
  - reflexivity.
  - reflexivity.
  - exact (step_pm_fwd pf DD FDf bN Θf [] Mf main_f Tree _ pf_fixes excfg_cfgwf_f excfg_dapp_step).
  - reflexivity.
Qed.

(** ** A call with arguments and a nonempty supply (component application) *)

Definition pk : NamePerm := swap_perm z1' va2 Lx2 Lx2 Rx2 Rx2.

Lemma no_subst_app FD Θ S M E fn locs vs : SubstSafe FD Θ S M E (EApp fn locs vs).
Proof. split; intros; discriminate. Qed.

Theorem ex_pstep_args :
  pm_supply pk sup_k = [NVar va2; NVar z2'] ∧
  pm_expr pk main_k = EApp vk [la2; la2; lo2] [VVar z1'; VLoc la2] ∧
  BasicStep DD (pm_funs pk FDk) (pm_theta pk Θk) [] (pm_menv pk ∅) CHole (pm_expr pk main_k)
    (pm_theta pk Θk) [] (pm_menv pk ∅) (pm_expr pk (vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2')))) ∧
  pm_expr pk (vsub θk (dapp_stage2 ts_k [la2; la2; lo2] (body_k z1' z2'))) =
    vsub (pm_vmap pk θk) (ls_expr (dapp_sigma (pm_scheme pk ts_k) (pm_loc pk <$> [la2; la2; lo2]))
      (pm_expr pk (body_k z1' z2'))).
Proof.
  split_and!.
  - reflexivity.
  - reflexivity.
  - apply (BasicStep_pm_gen pk DD FDk Θk [] ∅ CHole main_k Θk [] ∅); [| | |exact step_k].
    + intros f Hf. cbn in Hf. apply elem_of_list_singleton in Hf as ->. reflexivity.
    + intros fd Hfd. apply elem_of_list_singleton in Hfd as ->. split; [reflexivity|].
      intros f Hf. cbn in Hf. by apply elem_of_nil in Hf.
    + apply no_subst_app.
  - unfold dapp_stage2. by rewrite (proj1 (vsub_pm pk)), (proj1 (ls_expr_pm pk)), dapp_sigma_pm.
Qed.

(** ** A used local region (component application) *)

Definition prr : NamePerm := swap_perm qB qB Lr Lr Rr Rfr.

Lemma no_subst_letregion FD Θ S M E R τ e : SubstSafe FD Θ S M E (ELetRegion R τ e).
Proof. split; intros; discriminate. Qed.

Theorem ex_pstep_letregion :
  region_rename Rr Rfr exlr_eN ≠ exlr_eN ∧
  pm_expr prr exlr_eB = ELetRegion Rfr P (pm_expr prr exlr_eN) ∧
  pm_theta prr (<[Rfr := P]> exlv_Θ) = <[Rr := P]> (pm_theta prr exlv_Θ) ∧
  pm_expr prr (region_rename Rr Rfr exlr_eN) = region_rename Rfr Rr (pm_expr prr exlr_eN) ∧
  BasicStep DD [] (pm_theta prr exlv_Θ) (pm_store prr exlv_S) (pm_menv prr exlv_M) (pm_ctx prr exlv_E3)
    (pm_expr prr exlr_eB) (pm_theta prr (<[Rfr := P]> exlv_Θ)) (pm_store prr exlv_S) (pm_menv prr exlv_M)
    (pm_expr prr (region_rename Rr Rfr exlr_eN)).
Proof.
  split_and!.
  - discriminate.
  - reflexivity.
  - apply pm_theta_insert.
  - apply region_rename_pm.
  - apply (BasicStep_pm_gen prr DD [] exlv_Θ exlv_S exlv_M exlv_E3 exlr_eB); [| | |exact exlr_stepB].
    + intros f Hf. cbn in Hf. set_solver.
    + intros fd Hfd. by apply elem_of_nil in Hfd.
    + apply no_subst_letregion.
Qed.

(** ** The converse: a step built in the permuted world *)

Definition cdata'' : Cfg :=
  MkCfg (pm_theta pcd Θh) (snoc (pm_store pcd St4) (MkAddr (MkPos Rb [κB1]) 2) Leaf) (pm_menv pcd M4)
    (fill (pm_ctx pcd exdr_E) (EVal (VLoc (pm_loc pcd lc3)))).

Lemma pstep_direct : Step DD [] (pm_cfg pcd cdata) cdata''.
Proof.
  assert (He : pm_expr pcd (fill exdr_E expd_eL) = fill (pm_ctx pcd exdr_E) (EData Leaf (pm_loc pcd lc3) []))
    by (rewrite fill_pm; reflexivity).
  unfold pm_cfg, cdata. cbn [cf_theta cf_store cf_menv cf_expr]. rewrite He. unfold cdata''.
  apply D_Ctx. apply (D_Data DD [] _ _ _ _ Leaf (pm_loc pcd lc3) [] 2 {[MkKey Node 1 := cP 1]}).
  apply MRes_pm. exact M4_res_lc3.
Qed.

Theorem ex_pstep_reverse :
  ∃ c', cdata'' = pm_cfg pcd c' ∧ Step DD [] cdata c' ∧ c' = cdata'.
Proof.
  destruct (step_pm_bwd pcd DD [] exdr_bO Θh St4 M4 _ Box cdata'' (FixesFuns_nil pcd) expd_cfgwf pstep_direct)
    as (c' & Heq & Hs).
  exists c'. split_and!; [exact Heq|exact Hs|].
  apply (inj (pm_cfg pcd)). rewrite <-Heq. unfold cdata'', cdata', pm_cfg. cbn [cf_theta cf_store cf_menv cf_expr].
  unfold S4''. rewrite snoc_pm, fill_pm. reflexivity.
Qed.

(** ** Runs *)

Definition cf_final : Cfg := MkCfg Θf excfg_Sf Mf (EVal (VLoc (lr Lb))).

Theorem ex_pstep_runs :
  Steps DD [] (pm_cfg pcd cdata) (pm_cfg pcd clv') ∧
  Steps DD (pm_funs pf FDf) (pm_cfg pf (MkCfg Θf [] Mf main_f)) (pm_cfg pf cf_final) ∧
  cf_store (pm_cfg pf cf_final) = [(MkAddr (MkPos Rf []) 0, Leaf)] ∧
  cf_expr (pm_cfg pf cf_final) = EVal (VLoc (MkLoc Lf (MkPos Rf []))).
Proof.
  split_and!.
  - exact (steps_pm_fwd pcd DD [] exdr_bO Box cdata clv' (FixesFuns_nil pcd) expd_cfgwf excfg_steps_dc).
  - exact (steps_pm_fwd pf DD FDf bN Tree (MkCfg Θf [] Mf main_f) cf_final pf_fixes excfg_cfgwf_f excfg_steps_f).
  - reflexivity.
  - reflexivity.
Qed.

(** ** The program-level corollary at [prog_f] *)

Lemma prog_f_hyps : TypeSafetyHyps prog_f bN Tree.
Proof.
  destruct ex_admitted_f as (Hc & Hd & Hs & HΘ & Hp). split_and!; [done|done|done|].
  exists Θf, tprog_f, (lr Lb), Ωm. split; [exact HΘ|exact Hp].
Qed.

Lemma prog_f_safe : TypeSafeAt prog_f bN Θf Tree.
Proof.
  intros [Θk Sk Mk ek] Hs. exact (thm_type_safety_at prog_f bN Θf tprog_f tT Ωm Θk Sk Mk ek ex_admitted_f Hs).
Qed.

Theorem ex_pstep_program :
  TypeSafetyHyps prog_f bN Tree ∧ TypeSafetyHyps (pm_top pf prog_f) (pm_boot pf bN) Tree ∧
  pm_boot pf bN = MkBoot Rf Lf Tree ∧
  program_theta (pm_top pf prog_f) (pm_boot pf bN) = Some (pm_theta pf Θf) ∧
  init_cfg (pm_top pf prog_f) (pm_boot pf bN) (pm_theta pf Θf) = pm_cfg pf (init_cfg prog_f bN Θf) ∧
  cf_menv (init_cfg (pm_top pf prog_f) (pm_boot pf bN) (pm_theta pf Θf)) =
    {[MkLoc Lf (MkPos Rf []) := zero_cursor DD Tree]} ∧
  TypeSafeAt prog_f bN Θf Tree ∧ TypeSafeAt (pm_top pf prog_f) (pm_boot pf bN) (pm_theta pf Θf) Tree ∧
  (* the permuted run's final configuration: a well-formed value at the unchanged datatype *)
  SafeCfg (pm_top pf prog_f) (pm_boot pf bN) (pm_theta pf Θf) Tree (pm_cfg pf cf_final).
Proof.
  pose proof (proj1 (TypeSafeAt_pm pf prog_f bN Θf Tree pf_fixes) prog_f_safe) as Hsafe'.
  split_and!.
  - exact prog_f_hyps.
  - exact (proj1 (type_safety_hyps_pm pf prog_f bN Tree) prog_f_hyps).
  - reflexivity.
  - rewrite program_theta_pm. by destruct ex_admitted_f as (_ & _ & _ & -> & _).
  - apply init_cfg_pm.
  - reflexivity.
  - exact prog_f_safe.
  - exact Hsafe'.
  - apply Hsafe'. rewrite init_cfg_pm. exact (proj1 (proj2 ex_pstep_runs)).
Qed.

(** ** Where the operation lemmas stop: an open D-Let-Val redex *)

Theorem ex_pstep_open FD Θ S M E x t z e2 : ¬ SubstSafe FD Θ S M E (ELet x t (EVal (VVar z)) e2).
Proof. intros [H _]. destruct (H x t (VVar z) e2 eq_refl) as ([l Hl] & _). discriminate. Qed.
