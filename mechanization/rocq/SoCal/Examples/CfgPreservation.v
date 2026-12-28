(** * thm:preservation and lem:preservation-compose: examples

    Complete applications of [Results.CfgPreservation]'s
    [thm_preservation_witnesses], [thm_preservation],
    [lem_preservation_compose] and [steps_all_wf] to concrete
    configurations. Every hypothesis is a proved fact about a concrete
    configuration ([CfgWF], or [CfgWFAt] with [WfDecl] and the function
    typing) and an actual step or step sequence; nothing is assumed. The
    configurations after the steps are not proved well formed by hand:
    their well-formedness is the theorems' conclusion, at the source's
    result type.

    The source configurations (none rebuilt except the one marked):
    - [prog_f]'s initial configuration [⟨Θ_f; ε; M_f; f [L_b^{R_b}] ()⟩ :
      Tree] ([Examples.StoreWF.ex_cfgwf_f], from lem:initial-cfgwf at the
      admitted [prog_f]; its witness [Examples.PreservationAP.exap_cfg_at]);
    - [⟨Θh; St4; M4; let z = Leaf Lc3^ρB in eBw⟩ : Box]
      ([Examples.PreservationDC.expd_cfgwf], witness
      [Examples.DCRoot.exdr_cfg]);
    - [⟨Θ; S; M; letregion R_U : P in let y = L_b^{R_b} in y⟩ : Tree] at
      [Examples.PreservationLV]'s state: its derivation, validity,
      clause-completeness and expression adequacy are
      [Examples.PreservationLR]'s ([exlr_tU]); the configuration witness
      [excfg_lr_at] is assembled here from the state's existing invariant,
      containment and formation lemmas (the same clauses as
      [Examples.PreservationLV.exlv_cfg1]).

    Examples (items: 1 a store-changing D-DataConstructor step; 2 a
    region-allocating D-LetRegion step changing [Θ]; 3 a step under a
    nonempty evaluation context; 4 a D-App step; 5 a zero-step sequence
    through [lem_preservation_compose]; 6 a sequence of at least two steps
    of at least two contraction kinds through [lem_preservation_compose]):
    - [excfg_data_ctx] (items 1, 3): [thm_preservation] at the D-Data step
      under [E = let z = □ in eBw]: [S' = St4 · (ρB[2], Leaf)] is one
      event longer, [Θ' = Θh], [CfgWF] at [Box].
    - [excfg_data_ctx_witness] (items 1, 3): [thm_preservation_witnesses]
      at [exdr_cfg]: the decomposition is [E = let z = □ in eBw],
      [r = Leaf Lc3^ρB], [r'' = Lc3^ρB]; the step data is [dc_sd Lc3^ρB]
      (identity renaming), so the new witness has result location [L_o^{R_o}]
      unchanged, type [Box], outputs [(N_o, U_o ∪ 𝒱)], [Σ ⊆ Σ''].
    - [excfg_letregion] (item 2): [thm_preservation] at the D-LetRegion
      step adding [R_f = MkRegion 301 ↦ P]: [R_f ∉ dom Θ], [Θ'(R_f) = P],
      [Θ ⊑ Θ'], [Θ' ≠ Θ], [CfgWF] at [Tree].
    - [excfg_letregion_witness] (item 2): [thm_preservation_witnesses] at
      [excfg_lr_at]: [E = □], the step data [lr_sd R_U R_f], the renamed
      result location [ρ(L_b^{R_b}) = L_b^{R_b}] ([R_b ≠ R_U]), the new
      witness at [Θ'] and [Tree], the declarations (none) at [Θ'].
    - [excfg_dapp] (item 4): [thm_preservation] at [prog_f]'s D-App step:
      the reduct [Leaf L_b^{R_b}], [Θ' = Θ_f], [CfgWF] at [Tree], [f]
      typed at [Θ_f].
    - [excfg_dapp_witness] (item 4): [thm_preservation_witnesses] at
      [exap_cfg_at]: [E = □], the step data [dapp_sd L_b^{R_b} Tree []],
      result location [L_b^{R_b}] unchanged, the new witness at [Tree]
      with target pending set [N_o] unchanged.
    - [excfg_refl] (item 5): [lem_preservation_compose] at [rtc_refl]
      from [prog_f]'s initial configuration.
    - [excfg_run_f] (items 1, 4, 6): [lem_preservation_compose] at the
      two-step run of [prog_f], D-App then D-DataConstructor, ending at
      [⟨Θ_f; [(R_b.ε[0], Leaf)]; M_f; L_b^{R_b}⟩ : Tree]; the intermediate
      configuration is well formed by [steps_all_wf].
    - [excfg_run_lr] (items 2, 6): [lem_preservation_compose] at
      D-LetRegion then D-Let-Val, ending at [L_b^{R_b}] under
      [Θ[R_f ↦ P]]: the extension across the sequence exposes the new key.
    - [excfg_run_data] (items 1, 3, 6): [lem_preservation_compose] at
      D-DataConstructor under [let z = □ in eBw] then D-Let-Val at the
      root, ending at [osub]'s exact reduct [excfg_dc_r2] (left as
      computed by the step, not normalized).

    Gaps.
    - The D-LetRegion examples use a region not occurring in the body
      ([R_U]), so the reduct is the body itself and the renaming moves no
      location of the result. The used-region term of
      [Examples.PreservationLR] ([exlr_eB]) is typed there only under
      [Γ = {w ↦ tT}] inside an open context, so it is no configuration;
      a closed used-region configuration would need a new derivation and is
      not built.
    - Of [thm_preservation_witnesses]' "moreover" relations only
      [Σ ⊆ Σ''] (at the D-Data step) and the renamed result location are
      stated; the [C''] clauses and the [ReductPackageAt] are not read.
      None of these steps binds a [C] key ([sd_bound = None]).
    - The witness examples pin the decomposition [(E, r, r'')], the step
      data and the result location; the derivation [D''] and the new
      components are left existential.
    - No D-Case or D-LetLoc-* step appears.
    - The only steps that change [Θ] have no declarations ([FD = []]), and
      the only configuration with a declaration ([prog_f]) keeps [Θ]; so
      retyping a declaration at a strictly larger [Θ] ([step_fun_typing])
      is never exercised concretely. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Alloc Results.Alloc
  StoreWF Results.StoreWF Package Prepare Results.Prepare Rename Subst OpSubst Dynamic Results.Dynamic
  Results.LRBridge Results.PreservationLV Results.PreservationDC Results.Rooted Results.DAppPackage Results.CABridge
  Results.StepMeta Results.LELinked Results.CfgPreservation
  Examples.Foundations Examples.Traversal Examples.TypingLib Examples.Typing Examples.Admission Examples.ResultRoot
  Examples.TypingMore Examples.StoreWF Examples.DAppCfg Examples.PartA Examples.PreservationLV
  Examples.PreservationLR Examples.PreservationAP Examples.ClaimDescends Examples.ChainWalk Examples.DCRoot
  Examples.PreservationDC.

(** ** Decompositions of the redexes used here *)

Lemma excfg_fill_app E r fn locs vs : fill E r = EApp fn locs vs → E = CHole ∧ r = EApp fn locs vs.
Proof. intros H. destruct E; simpl in H; [by split|discriminate]. Qed.

Lemma excfg_fill_letregion E r R τ e : fill E r = ELetRegion R τ e → E = CHole ∧ r = ELetRegion R τ e.
Proof. intros H. destruct E; simpl in H; [by split|discriminate]. Qed.

(** A step of [let x = K l vs in e₂] contracts the constructor under
    [let x = □ in e₂]: the [let] itself is no redex. *)
Lemma excfg_fill_let_data DD' FD Θ S M E r Θ' S' M' r' x t K l vs e2 :
  fill E r = ELet x t (EData K l vs) e2 → BasicStep DD' FD Θ S M E r Θ' S' M' r' →
  E = CLet x t CHole e2 ∧ r = EData K l vs.
Proof.
  intros H Hst. destruct E as [|x' t' E' e2']; simpl in H.
  - subst r. inversion Hst.
  - injection H as -> -> H ->. destruct E'; simpl in H; [by subst|discriminate].
Qed.

Lemma excfg_fill_inj E r1 r2 : fill E r1 = fill E r2 → r1 = r2.
Proof. induction E; simpl; [done|]. intros H. injection H as H. by apply IHE. Qed.

(** ** 1. D-DataConstructor under a nonempty context (items 1, 3) *)

Lemma excfg_data_step :
  Step DD [] (MkCfg Θh St4 M4 (fill exdr_E expd_eL)) (MkCfg Θh S4'' M4 (fill exdr_E (EVal (VLoc lc3)))).
Proof. exact (D_Ctx DD [] Θh St4 M4 exdr_E expd_eL Θh S4'' M4 (EVal (VLoc lc3)) exdr_step). Qed.

(** [thm_preservation]: the store grows by the [Leaf] tag at [ρB[2]]; [Θ]
    is unchanged; the result is well formed at the same [Box]. *)
Theorem excfg_data_ctx :
  exdr_E ≠ CHole ∧ S4'' = snoc St4 (MkAddr ρB 2) Leaf ∧ length S4'' = S (length St4) ∧
  ThetaExt Θh Θh ∧ CfgWF DD [] exdr_bO Θh S4'' M4 (fill exdr_E (EVal (VLoc lc3))) Box.
Proof.
  destruct (thm_preservation _ _ _ _ _ _ _ _ _ expd_cfgwf excfg_data_step) as [Hext Hcfg].
  split_and!; [discriminate|reflexivity|reflexivity|exact Hext|exact Hcfg].
Qed.

(** [thm_preservation_witnesses] at the witness [exdr_cfg]: the step's
    decomposition and data are pinned, and the new witness keeps the
    result location [L_o^{R_o}] and the target pending set. *)
Theorem excfg_data_ctx_witness :
  ∃ E r r'' sd D'' Σ'' C'' A'' N'' U'' A''' V,
    E = exdr_E ∧ r = expd_eL ∧ r'' = EVal (VLoc lc3) ∧ sd = dc_sd lc3 ∧
    BasicStep DD [] Θh St4 M4 E r Θh S4'' M4 r'' ∧
    ThetaExt Θh Θh ∧
    CfgWFAt DD [] exdr_bO Θh S4'' M4 (fill exdr_E (EVal (VLoc lc3))) Box D'' (MkTyCtx ∅ Σ'' C'')
      (MkAlCtx A'' N'' U'') lo0 (MkAlCtx A''' (ac_N ΩBe) (ac_U ΩBe ∪ V)) ∧
    rn_lty (sd_ren sd) (MkLTy Box lo0) = MkLTy Box lo0 ∧
    tc_S GB0 ⊆ Σ''.
Proof.
  destruct (thm_preservation_witnesses _ _ _ _ _ _ _ _ _ _ _ _ _ _ DD_wf
    (λ fd Hfd, False_ind _ (proj1 (elem_of_nil fd) Hfd)) exdr_cfg excfg_data_step)
    as (E & r & r'' & sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & l'' &
        He & He' & Hst & Hm & Hu & Hext & _ & _ & Hw & Hl & HΣ & _).
  destruct (excfg_fill_let_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym He) Hst) as [-> ->].
  apply excfg_fill_inj in He'. subst r''.
  destruct (DataStepOf_step DD [] Θh St4 M4 exdr_E Leaf lc3 [] Θh S4'' M4 (EVal (VLoc lc3)) Hst) as (_ & _ & Hsd).
  destruct (Hu (dc_sd lc3) (step_meta_of_dc _ _ _ _ _ _ _ _ _ _ _ _ Hst Hsd)) as [<-|(L1 & L2 & H1 & _)];
    [|discriminate H1].
  cbn in Hl. injection Hl as <-.
  exists exdr_E, expd_eL, (EVal (VLoc lc3)), (dc_sd lc3), D'', Σ'', C'', A'', N'', U'', A''', V.
  split_and!; try reflexivity; try assumption.
Qed.

(** ** 2. D-LetRegion: [Θ] gains a key (item 2) *)

(** The configuration witness at [letregion R_U : P in let y = L_b^{R_b} in y]
    over [Examples.PreservationLV]'s state, with [exlr_tU]'s derivation. *)
Lemma excfg_lr_at : CfgWFAt DD [] bN exlv_Θ exlv_S exlv_M exlr_eU Tree exlr_tU exlv_G1 exlv_Ω1 (lr Lb) exlv_Ω1.
Proof.
  split_and!.
  - done.
  - exact exlr_valid_tU.
  - reflexivity.
  - split; [set_solver|]. intros l Hl. unfold exlv_Ω1, exlv_U in Hl. simpl in Hl. by apply elem_of_singleton in Hl as ->.
  - sb_ok.
  - apply exlv_grounded; [exact exlv_ΓOk_empty|exact exlv_AOk_empty|intros [? H]; by rewrite lookup_empty in H].
  - apply exlv_wfinv; [exact exlv_ΓOk_empty|exact exlv_AOk_empty|exact exlr_adq_eU].
  - exists (cTree 0 0). exact exlv_res.
  - split_and!; [exact exlv_ty|apply exlv_mwf|apply exlv_aofsort, exlv_AOk_empty|apply exlv_aofsort, exlv_AOk_empty].
Qed.

Lemma excfg_lr_cfgwf : CfgWF DD [] bN exlv_Θ exlv_S exlv_M exlr_eU Tree.
Proof. split_and!; [exact DD_wf|intros fd Hfd; by apply elem_of_nil in Hfd|]. eexists _, _, _, _, _. exact excfg_lr_at. Qed.

Definition excfg_Θr : Theta := <[RfU := P]> exlv_Θ.

Lemma excfg_lr_step : Step DD [] (MkCfg exlv_Θ exlv_S exlv_M exlr_eU) (MkCfg excfg_Θr exlv_S exlv_M exlr_bU).
Proof. exact (D_Ctx DD [] exlv_Θ exlv_S exlv_M CHole exlr_eU excfg_Θr exlv_S exlv_M exlr_bU exlr_stepU). Qed.

(** [thm_preservation]: [R_f] is new in [Θ'], typed [P]; every old key is
    kept; the result is well formed at the same [Tree]. *)
Theorem excfg_letregion :
  exlv_Θ !! RfU = None ∧ excfg_Θr !! RfU = Some P ∧ excfg_Θr ≠ exlv_Θ ∧
  ThetaExt exlv_Θ excfg_Θr ∧ CfgWF DD [] bN excfg_Θr exlv_S exlv_M exlr_bU Tree.
Proof.
  destruct (thm_preservation _ _ _ _ _ _ _ _ _ excfg_lr_cfgwf excfg_lr_step) as [Hext Hcfg].
  split_and!; [reflexivity|reflexivity| |exact Hext|exact Hcfg].
  intros H. apply (f_equal (lookup RfU)) in H. discriminate H.
Qed.

(** [thm_preservation_witnesses] at [excfg_lr_at]: the step data is
    [lr_sd R_U R_f]; it moves [R_U] only, so the result location
    [L_b^{R_b}] is its own image. *)
Theorem excfg_letregion_witness :
  ∃ E r r'' sd D'' Σ'' C'' A'' N'' U'' A''' V,
    E = CHole ∧ r = exlr_eU ∧ r'' = exlr_bU ∧ sd = lr_sd RU RfU ∧
    BasicStep DD [] exlv_Θ exlv_S exlv_M E r excfg_Θr exlv_S exlv_M r'' ∧
    ThetaExt exlv_Θ excfg_Θr ∧
    CfgWFAt DD [] bN excfg_Θr exlv_S exlv_M exlr_bU Tree D'' (MkTyCtx ∅ Σ'' C'') (MkAlCtx A'' N'' U'') (lr Lb)
      (MkAlCtx A''' (rn_locset (sd_ren sd) ∅) (rn_locset (sd_ren sd) exlv_U ∪ V)) ∧
    rn_lty (sd_ren sd) (MkLTy Tree (lr Lb)) = MkLTy Tree (lr Lb).
Proof.
  destruct (thm_preservation_witnesses _ _ _ _ _ _ _ _ _ _ _ _ _ _ DD_wf
    (λ fd Hfd, False_ind _ (proj1 (elem_of_nil fd) Hfd)) excfg_lr_at excfg_lr_step)
    as (E & r & r'' & sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & l'' &
        He & He' & Hst & Hm & Hu & Hext & _ & _ & Hw & Hl & _).
  destruct (excfg_fill_letregion _ _ _ _ _ (eq_sym He)) as [-> ->].
  simpl in He'. subst r''.
  assert (Hsd : LetRegionStepOf exlv_Θ excfg_Θr exlr_eU exlr_bU (lr_sd RU RfU)).
  { exists RU, P, exlr_bU, RfU. split_and!; reflexivity. }
  destruct (Hu (lr_sd RU RfU) (step_meta_of_lr _ _ _ _ _ _ _ _ _ _ _ _ Hst Hsd)) as [<-|(L1 & L2 & H1 & _)];
    [|discriminate H1].
  assert (Hl0 : rn_lty (sd_ren (lr_sd RU RfU)) (MkLTy Tree (lr Lb)) = MkLTy Tree (lr Lb)) by reflexivity.
  change (rn_lty (sd_ren (lr_sd RU RfU)) (MkLTy Tree (lr Lb)) = MkLTy Tree l'') in Hl.
  rewrite Hl0 in Hl. injection Hl as <-.
  exists CHole, exlr_eU, exlr_bU, (lr_sd RU RfU), D'', Σ'', C'', A'', N'', U'', A''', V.
  split_and!; try reflexivity; try assumption.
Qed.

(** ** 3. D-App (item 4) *)

Lemma excfg_cfgwf_f : CfgWF DD FDf bN Θf [] Mf main_f Tree.
Proof. exact ex_cfgwf_f. Qed.

Lemma excfg_fun_f : ∀ fd, fd ∈ FDf → Typing DD FDf (JFun (MkFJ Θf fd)).
Proof. exact (proj1 (proj2 excfg_cfgwf_f)). Qed.

Lemma excfg_dapp_step : Step DD FDf (MkCfg Θf [] Mf main_f) (MkCfg Θf [] Mf (EData Leaf (lr Lb) [])).
Proof. exact (D_Ctx DD FDf Θf [] Mf CHole main_f Θf [] Mf reduct_f step_f). Qed.

(** [thm_preservation] at [prog_f]'s initial configuration: the call's
    reduct [Leaf L_b^{R_b}] is well formed at [Tree], and [f] is still typed
    at [Θ_f]. *)
Theorem excfg_dapp :
  reduct_f = EData Leaf (lr Lb) [] ∧ ThetaExt Θf Θf ∧ CfgWF DD FDf bN Θf [] Mf (EData Leaf (lr Lb) []) Tree ∧
  ∀ fd, fd ∈ FDf → Typing DD FDf (JFun (MkFJ Θf fd)).
Proof.
  destruct (thm_preservation _ _ _ _ _ _ _ _ _ excfg_cfgwf_f excfg_dapp_step) as [Hext Hcfg].
  split_and!; [exact reduct_f_eq|exact Hext|exact Hcfg|exact (proj1 (proj2 Hcfg))].
Qed.

(** [thm_preservation_witnesses] at [exap_cfg_at]: the step data is
    [dapp_sd L_b^{R_b} Tree []] (identity renaming, empty supply); the
    result location and the target pending set are unchanged. *)
Theorem excfg_dapp_witness :
  ∃ E r r'' sd D'' Σ'' C'' A'' N'' U'' A''' V,
    E = CHole ∧ r = main_f ∧ r'' = EData Leaf (lr Lb) [] ∧ sd = dapp_sd (lr Lb) Tree [] ∧
    BasicStep DD FDf Θf [] Mf E r Θf [] Mf r'' ∧
    CfgWFAt DD FDf bN Θf [] Mf (EData Leaf (lr Lb) []) Tree D'' (MkTyCtx ∅ Σ'' C'') (MkAlCtx A'' N'' U'') (lr Lb)
      (MkAlCtx A''' (ac_N Ωm) (ac_U Ωm ∪ V)) ∧
    rn_lty (sd_ren sd) tT = tT ∧ (∀ fd, fd ∈ FDf → Typing DD FDf (JFun (MkFJ Θf fd))).
Proof.
  destruct (thm_preservation_witnesses _ _ _ _ _ _ _ _ _ _ _ _ _ _ DD_wf excfg_fun_f exap_cfg_at excfg_dapp_step)
    as (E & r & r'' & sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & l'' &
        He & He' & Hst & Hm & Hu & Hext & _ & Hfun & Hw & Hl & _).
  destruct (excfg_fill_app _ _ _ _ _ (eq_sym He)) as [-> ->].
  simpl in He'. subst r''.
  assert (Hsd : DAppStepOf FDf main_f (EData Leaf (lr Lb) []) (dapp_sd (lr Lb) Tree [])) by exact exap_sd.
  destruct (Hu (dapp_sd (lr Lb) Tree []) (step_meta_of_ap _ _ _ _ _ _ _ _ _ _ _ _ Hst Hsd)) as [<-|(L1 & L2 & H1 & _)];
    [|discriminate H1].
  cbn in Hl. injection Hl as <-.
  exists CHole, main_f, (EData Leaf (lr Lb) []), (dapp_sd (lr Lb) Tree []), D'', Σ'', C'', A'', N'', U'', A''', V.
  split_and!; try reflexivity; try assumption.
Qed.

(** ** 4. The zero-step sequence (item 5) *)

Theorem excfg_refl : ThetaExt Θf Θf ∧ CfgWF DD FDf bN Θf [] Mf main_f Tree.
Proof. exact (lem_preservation_compose _ _ _ _ _ _ _ _ _ excfg_cfgwf_f (rtc_refl _ _)). Qed.

(** ** 5. Multistep sequences (item 6) *)

(** [prog_f]: D-App, then D-DataConstructor writing [Leaf] at [R_b.ε[0]]. *)
Definition excfg_Sf : Store := [(MkAddr pR 0, Leaf)].

Lemma excfg_data_f : Step DD FDf (MkCfg Θf [] Mf (EData Leaf (lr Lb) [])) (MkCfg Θf excfg_Sf Mf (EVal (VLoc (lr Lb)))).
Proof. exact (D_Ctx DD FDf Θf [] Mf CHole (EData Leaf (lr Lb) []) Θf excfg_Sf Mf _ (D_Data DD FDf Θf [] Mf CHole Leaf (lr Lb) [] 0 _ Mf_res_Lb)). Qed.

Lemma excfg_steps_f : Steps DD FDf (MkCfg Θf [] Mf main_f) (MkCfg Θf excfg_Sf Mf (EVal (VLoc (lr Lb)))).
Proof. eapply rtc_l; [exact excfg_dapp_step|]. eapply rtc_l; [exact excfg_data_f|]. apply rtc_refl. Qed.

Theorem excfg_run_f :
  ThetaExt Θf Θf ∧ CfgWF DD FDf bN Θf excfg_Sf Mf (EVal (VLoc (lr Lb))) Tree ∧
  CfgWF DD FDf bN Θf [] Mf (EData Leaf (lr Lb) []) Tree.
Proof.
  destruct (lem_preservation_compose _ _ _ _ _ _ _ _ _ excfg_cfgwf_f excfg_steps_f) as [Hext Hcfg].
  split_and!; [exact Hext|exact Hcfg|].
  exact (proj1 (steps_all_wf _ _ _ _ _ (MkCfg Θf [] Mf (EData Leaf (lr Lb) [])) _ excfg_cfgwf_f
    (rtc_once _ _ excfg_dapp_step) (rtc_once _ _ excfg_data_f))).
Qed.

(** D-LetRegion, then D-Let-Val: the reduct [L_b^{R_b}] under [Θ[R_f ↦ P]]. *)
Lemma excfg_lv_after_lr : Step DD [] (MkCfg excfg_Θr exlv_S exlv_M exlr_bU) (MkCfg excfg_Θr exlv_S exlv_M (EVal (VLoc (lr Lb)))).
Proof. refine (D_Ctx DD [] excfg_Θr exlv_S exlv_M CHole exlr_bU excfg_Θr exlv_S exlv_M _ (D_LetVal DD [] _ _ _ CHole _ _ _ _ _)); by_decide. Qed.

Lemma excfg_steps_lr : Steps DD [] (MkCfg exlv_Θ exlv_S exlv_M exlr_eU) (MkCfg excfg_Θr exlv_S exlv_M (EVal (VLoc (lr Lb)))).
Proof. eapply rtc_l; [exact excfg_lr_step|]. eapply rtc_l; [exact excfg_lv_after_lr|]. apply rtc_refl. Qed.

Theorem excfg_run_lr :
  ThetaExt exlv_Θ excfg_Θr ∧ exlv_Θ !! RfU = None ∧ excfg_Θr !! RfU = Some P ∧
  CfgWF DD [] bN excfg_Θr exlv_S exlv_M (EVal (VLoc (lr Lb))) Tree.
Proof.
  destruct (lem_preservation_compose _ _ _ _ _ _ _ _ _ excfg_lr_cfgwf excfg_steps_lr) as [Hext Hcfg].
  split_and!; [exact Hext|reflexivity|reflexivity|exact Hcfg].
Qed.

(** D-DataConstructor under [let z = □ in eBw], then D-Let-Val at the root:
    [osub]'s exact reduct, as the step computes it. *)
Definition excfg_dc_e1 : Expr := ELet vzB (MkLTy Tree lc3) (EVal (VLoc lc3)) eBw.

Definition excfg_dc_r2 : Expr :=
  osub (footprint [] Θh S4'' M4 CHole excfg_dc_e1) {[vzB := VLoc lc3]} eBw.

Lemma excfg_lv_after_dc : Step DD [] (MkCfg Θh S4'' M4 excfg_dc_e1) (MkCfg Θh S4'' M4 excfg_dc_r2).
Proof. refine (D_Ctx DD [] Θh S4'' M4 CHole excfg_dc_e1 Θh S4'' M4 excfg_dc_r2 (D_LetVal DD [] _ _ _ CHole _ _ _ _ _)); by_decide. Qed.

Lemma excfg_steps_dc : Steps DD [] (MkCfg Θh St4 M4 (fill exdr_E expd_eL)) (MkCfg Θh S4'' M4 excfg_dc_r2).
Proof. eapply rtc_l; [exact excfg_data_step|]. eapply rtc_l; [exact excfg_lv_after_dc|]. apply rtc_refl. Qed.

Theorem excfg_run_data :
  fill exdr_E (EVal (VLoc lc3)) = excfg_dc_e1 ∧ ThetaExt Θh Θh ∧
  CfgWF DD [] exdr_bO Θh S4'' M4 excfg_dc_r2 Box.
Proof.
  destruct (lem_preservation_compose _ _ _ _ _ _ _ _ _ expd_cfgwf excfg_steps_dc) as [Hext Hcfg].
  split_and!; [reflexivity|exact Hext|exact Hcfg].
Qed.
