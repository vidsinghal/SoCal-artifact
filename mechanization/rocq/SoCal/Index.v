(** * Index of the document's units

    Each implemented grammar unit, definition and result of [main-fragments/]
    under its document label, with the Rocq declarations that encode or prove
    it. Each [Check] resolves its name, so the build fails if one is
    missing. That a declaration says what the document says is established
    by reading the two side by side ([CORRESPONDENCE.md]), not by this file.
    Every unit with formal content is listed (the coverage table of
    [CORRESPONDENCE.md]: 265 units); the six remaining units are prose. *)

(** ** Names

    A result's declaration is named by its document label, with [:] and [-]
    read as [_]: lem:progress-core is [lem_progress_core]. A result stated by
    several declarations names each [<label>_<part>], the part named by what it
    covers: an item ([lem_call_order_prov] for item call-order:prov,
    [lem_pair_conditions_census] for the census item), a rule
    ([_tags], [_after]), a judgment form ([_exp], [_pat]; Lean writes
    [_expr]), a placement ([_at], [_root]), the inductive form of a traversal
    statement ([_VWF]), the package form ([_package]), the items together
    ([_all]), a variant ([_src], [_strong], [_gen], [_of_path]), the proof's
    core statement before its hypotheses are discharged ([_core]), or the
    statement for a comparison reading the document does not adopt ([_tx],
    [_fm], [_txfm]). The prefixes [lem_], [thm_], [cor_] mark these and
    nothing else; every other declaration a section lists is a definition, a
    helper, or a core without a prefix. A helper and the result proved from it
    can share a stem: [call_order_prov] at any boundaries and
    [lem_call_order_prov] at a T-App's input; [allocpos_step_tags] at a step
    and [lem_allocpos_step_tags] as the map extension; likewise
    [disjoint_descends], [call_disjoint_core] (and [lem_call_disjoint_core]),
    [function_result_root_pending], [subst_fresh].

    Label-named declarations that state part of their result (the rest is
    listed with them): [lem_inversion_rule] (the rule; the premises [tinv_*],
    the outputs [tinv_outputs_*]); [lem_sigma_split] (items ss:wf and ss:inj;
    ss:carry [lem_sigma_split_carry], the three [lem_sigma_split_all]);
    [lem_allocpos_cone] (the displayed equation; the consequences
    [allocpos_mono_map], [allocpos_mono_keys], [allocpos_cursor_indep],
    [keycone_nested], [allocpos_nested]).

    Results stated by declarations not named by their label:
    - lem:clause-complete-stable: [cc_stable_X], one per transformation [X]
      (the twelve [rename_var], ..., [world_weaken]);
    - lem:nursery: [nursery_intro] at a node and [nursery_intro_at] at a
      node of a derivation (item nursery:intro, and item nursery:pinned as
      the last conjunct: no input consumable location is on the bound atom);
      T-Pattern adds none: [nursery_pattern];
    - lem:unkeyed-pending: item up:stuck is [unkeyed_stuck] (the location stays
      pending) with [lem_aenv_domain_grows] and [unkeyed_dom] (the region stays
      out of the domain); item up:keyed is [unkeyed_keyed];
    - lem:uenv-flow-facts: one declaration per fact: [Gen_acyclic],
      [sibling_incomparable], [sandwich], [branch_one_clause],
      [comparable_iff_branch].

    Definitions stated more than once, by role:
    - relation and computable function (with their agreement lemma
      [*_spec]/[*_iff_*]): def:pathsof [PathOf], [paths_of]; def:typeat
      [TypeAt], [type_at]; def:zerocursor [IsZeroCursor], [zero_cursor];
      def:function-lookup [FunctionLookup], [function_lookup]; def:allocpos
      [AllocPos], [alloc_positions]; def:aenv-core [Observe], [observe];
      def:program-region-typing-environment [IsProgTheta], [program_theta];
      def:factored [InFac], [fac_keys]; def:ctors-typeoffield [TypeOfField],
      [type_of_field] and [tof]; def:typeat also [tyat]; def:lexical-scope
      [ClND], [clnd]; gr:concrete-locations [IsCursor], [is_cursor]; the type
      at a position [TyAt], [ty_at] (the last four in the traversal decision);
    - relation and decision procedure: def:front [Front] with [front_of] and
      [VWF_decide];
    - comparison relations for readings the document does not adopt
      ([StepTx], [StepFM] and their type-safety statements
      [thm_type_safety_tx], [thm_type_safety_fm], ...), listed with the
      readings below. *)

From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout
  Store Results.Store Traversal Results.Traversal Syntax Results.Syntax Envs Results.Envs
  Resolve Results.Resolve StoreView Names Results.Names Deriv Results.Deriv Decide FinEnvs Results.FinEnvs
  Chains Results.Chains Typing Results.Typing Results.AllocDomain Flow Results.Flow Traces Results.Traces
  Effects Results.Effects Rename Results.Rename Subst Results.Subst CASubst Results.CASubst Prepare Results.Prepare
  Dynamic Results.Dynamic Admission Results.Admission
  Coherent Results.Coherent Results.Adequacy Results.InitPrereq
  Alloc Results.Alloc Results.AllocInit StoreWF Results.StoreWF Results.InitCfg
  Results.VWFMeta Rank Results.CrealWF Results.CfgClause
  Results.Inversion Results.Descent StepReady Results.StepReady Results.Progress
  AtomMap Results.OutputAtoms Results.AtomMap Results.AtomEquiv Results.RenameAtom Results.TraceRename
  KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv Results.SubstReg Results.TraceRegion
  Results.SourceOcc Results.MustAgreeRename ValSubst Results.ValSubst Results.SubstVal OpSubst Results.OpSubst
  Results.SubstBridge Results.Nursery Results.CaseAtoms Results.RegionSupport Results.FreshenInv Results.FreshenVar
  Results.SubstFresh Results.RegionSupportJ LocAction Results.LocAction Results.SubstLoc
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar
  Results.PendingOut Results.FunBodyFresh Results.SigmaCarry Results.ResultRoot Results.StartBound Results.CallStage
  Traces Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Flow Results.Flow Results.Weaken Results.Reconstruct
  Results.Census Results.DAppCensus Results.ClaimFlow Results.CEnv Results.CallDisjoint Results.DAppDisjoint
  Results.TraceMap Results.TraceDom Results.TraceFreshen Results.TraceSubstLoc Results.TraceRelocate Results.TraceChain
  Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus Results.WritesIn
  Results.CallTransport Results.DAppTransport CallOutput Results.CallSafety Results.FrontWitness
  Results.ChainDense Results.BinderScope Results.RootAtom Results.ClaimDescends Results.ClaimAscent
  Results.NurseryClear Results.EntryFollows Results.ChainForward Results.LivePrefix Results.ClaimDescendsFull
  Results.ClaimBelow Results.ClaimBelowCfg
  Results.ReadAddress Results.DeepExtent Results.MaxStamp Results.PartAShapes
  Results.PartA Results.ApSetup Results.ApInvariant Results.DAppInvariant
  Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.ReductAdequacy Results.DAppReduct
  Package Results.UnkeyedPending Results.DAppPackage Results.Restriction Results.InertRestore Results.Rooted
  Results.InertWeaken Results.ApRooted Results.PreservationAP
  Results.TsFacts Results.PendingPaths Results.PreservationLV Results.WorldWeaken
  Results.AllocPosCone Results.EnvInConfig Results.ClaimRemoval Results.StrengthenRegion Results.StrengthenMasks
  Results.LRCensus Results.LRBridge Results.PreservationLR Results.MapFresh Results.StoreStart Results.LSBridge
  Results.PreservationLS Results.PackageFocus Results.PackageFocusCases
  Results.ChainWalk Results.ConstructorClaimBelow
  Results.FamilyFrontier Results.AdvanceClaimBelow Results.LTBridge Results.StoreTags Results.PreservationLT
  Results.LFBridge Results.StoreField Results.PreservationLF
  Results.NurseryExit Results.StraddleBack Results.AfterConfined Results.NurseryExitBranch Results.Stranded Results.StrandedChain Results.FutureClaimBranch
  Results.LABridge Results.StoreAfter Results.PreservationLA
  Results.CABridge Results.StoreCase Results.NameCensus Results.CaseReduct Results.PreservationCA
  Results.DCStep Results.WriteOnceDatacon Results.CoverDatacon
  Results.CtorAdvanceRead Results.ReadySurvivor Results.ReadyNursery
  Results.ParentNodeClear Results.RootClear Results.ConstructorFrontierClear
  Results.CtorOutPending Results.ReadySurvivorFamily Results.CtorOutEntry Results.CtorOutConsumable
  Results.ConstructorRestores Results.AncestryBound Results.AncestorClear Results.DCRoot
  Results.DCWhere Results.DCAlloc Results.DCStoreWF1 Results.DCNodeOrder Results.DCMemberFront
  Results.DCCursorCut Results.DCStoreWF Results.PreservationDC Results.LERemoval Results.LEScope
  Results.WorldWeakenTraces Results.LECarry Results.LEKeyRestrict Results.LEWeaken Results.StepMeta
  Results.LELinked Results.CallOutputStable Results.LEValueAscent
  Results.LEValueSite Results.LEValueRoot Results.LEValue Results.ReductNames Results.LERestore Results.LEReconcile
  Results.ConeBlock Results.CallCone Results.LEInterface Results.LERestoreWF Results.LERebuild
  Results.LEOuterStatic Results.LEOuterSingly Results.LEOuterAenv Results.LEOuter
  Results.PairConditions Results.CoreHole Results.PreservationCore Results.CfgPreservation Results.TypeSafety Results.SemanticsReadings Results.FirstMatchOps Results.FirstMatchSteps Results.AllocPosStep Results.NurseryWriteGeometry Results.EntryProvenance Results.CallOrder Results.LetlocRename Results.SubstValTree Results.ClauseCompleteStable Results.LogView Results.UnstartedEmpty Results.WriteOnceStep Results.BodyLocalRegions Results.BodyAfter
  Results.ReadWantsNursery Results.Straddle Results.WorldAdequacy Perm Results.PermLaws Results.PermTyping
  Results.PermStore Results.PermStoreWF Results.PermCfg Results.PermOps Results.PermStep Results.PermSafety.

(** def:base-sorts *)
Check Con. Check Ty. Check Var.
Check Con_eq_dec. Check Ty_eq_dec. Check Var_eq_dec.

(** def:region-location-sorts *)
Check Atom. Check Region. Check Atom_eq_dec. Check Region_eq_dec.
Check @exists_fresh_name.

(** gr:datadecl *)
Check DataDecl. Check (@nil DataDecl : Decls).

(** def:ctors-typeoffield *)
Check InCtors. Check TypeOfField.
Check @InCtors_unique. Check @TypeOfField_functional. Check @TypeOfField_exists.
Check @TypeOfField_inv. Check @TypeOfField_index_invalid. Check @TypeOfField_undeclared.

(** def:packs *)
Check Packs.

(** def:wfdecl *)
Check WfDecl. Check NamesUnique. Check Declared.
Check @TypeOfField_declared. Check @Ctors_nonempty. Check @Packs_acyclic_of_rank.

(** def:factored *)
Check InFac. Check InSelf.
Check @field_factored_or_self. Check @InFac_InSelf_disjoint. Check @InFac_TypeOfField.
Check @InFac_Packs. Check @InFac_index_valid.

(** gr:paths-positions *)
Check Key. Check (@nil Key : Path). Check Pos. Check Loc. Check loc_root. Check pos_extend.

(** def:cell-address *)
Check Addr.

(** gr:concrete-locations *)
Check cursor. Check IsCursor. Check cursor_eq_iff. Check @IsCursor_ext.

(** def:pathsof (with D1: the bound and the exact enumeration) *)
Check PathOf. Check @PathOf_app. Check @PathOf_app_inv. Check @PathOf_cons_inv.
Check paths_of. Check @paths_fuel_spec. Check @PathOf_length_bound. Check @paths_of_spec.
Check @paths_finite. Check @PathOf_unfold. Check @PathOf_unique_solution.

(** def:typeat *)
Check TypeAt. Check @TypeAt_functional. Check @TypeAt_PathOf. Check @PathOf_TypeAt.
Check @PathOf_iff_TypeAt. Check @TypeAt_app. Check @TypeAt_app_inv.
Check type_at. Check @type_at_complete. Check @type_at_spec. Check @PathOf_iff_type_at.
Check @TypeAt_unfold. Check @TypeAt_unique_solution.

(** def:cursor-ops *)
Check tag_next. Check replace. Check proj. Check root_at. Check cell.
Check proj_app. Check root_at_app. Check cell_root_at.
Check @IsCursor_sub. Check @IsCursor_proj. Check @proj_defined_iff.
Check @replace_IsCursor. Check @tag_next_IsCursor.

(** def:zerocursor (with D2: existence, the computed cursor, its equation) *)
Check IsZeroCursor. Check @IsZeroCursor_iff. Check @IsZeroCursor_unique.
Check @IsZeroCursor_IsCursor. Check @IsZeroCursor_root_at.
Check zero_cursor. Check @zero_fuel_spec. Check @zero_cursor_spec. Check @zero_cursor_exists.
Check @IsZeroCursor_eq_zero_cursor. Check @zero_cursor_eqn. Check @zero_cursor_unique_solution.
Check @IsZeroCursor_unfold. Check @IsZeroCursor_unique_solution.

(** D3: well-founded recursion through factoring, and the inductive layout
    predicates as the unique solutions of their equations *)
Check PacksChild. Check @Packs_wf. Check @WfDecl_Packs_wf.
Check @IsCursor_unfold. Check @IsCursor_unique_solution.
Check @LayoutCursorRec. Check @LayoutCursorRec_iff.
Check fac_keys. Check @fac_keys_spec. Check @InFac_iff_fac_keys.
Check type_of_field. Check @type_of_field_complete. Check @type_of_field_spec.

(** lem:cursor-proj *)
Check @lem_cursor_proj.
Check @lem_cursor_proj_compose. Check @lem_cursor_proj_replace. Check @lem_cursor_proj_tag_next.

(** gr:writelog *)
Check snoc. Check addrs. Check addrs_set. Check WriteOnce. Check WLog.
Check @elem_of_addrs_snoc. Check @addrs_set_spec. Check @WriteOnce_snoc.
Check @WLog_nil. Check @WLog_snoc. Check @WLog_app_l. Check @WriteOnce_app_l.

(** def:storeview *)
Check Lookup. Check TagAt. Check written_at. Check Stamp. Check store_map.
Check cells. Check max_idx. Check store_dom. Check @cells_snoc. Check @Stamp_lt_cells.
Check @max_idx_nil. Check @max_idx_ge. Check @max_idx_app. Check @max_idx_snoc_same.
Check @max_idx_snoc_other. Check @max_idx_upper. Check @max_idx_attained. Check @max_idx_empty_iff.
Check @store_dom_indep. Check @allocated_unwritten. Check @RuntimeStoreWF_Stamp_unique.
Check @Lookup_functional. Check @TagAt_functional. Check @Lookup_addrs. Check @addrs_Lookup.
Check @written_at_spec. Check @Stamp_unique. Check @Stamp_iff_addrs. Check @Stamp_lt.
Check @Stamp_snoc_last. Check @store_map_spec. Check @store_map_Lookup.

(** Store extension (lem:vwf-fun (2)'s hypothesis) *)
Check Extends. Check @Extends_refl. Check @Extends_snoc. Check @Extends_trans.
Check @Extends_WriteOnce. Check @Extends_Lookup. Check @Extends_Stamp. Check @Extends_TagAt.
Check @Extends_Lookup_old. Check @Extends_addrs.

(** rule:vwfdata, the judgment's conventions, and def:derivation for traversals *)
Check pos_child. Check num_factored. Check vjudg. Check vinst. Check vtree.
Check premises. Check fac_premise. Check self_premise. Check InstOK. Check Valid. Check VWF.
Check vconcl. Check subtrees. Check @Valid_inv. Check @Valid_sorts. Check @Valid_subtrees.
Check @VWF_of_tree. Check @tree_of_VWF. Check @VWF_iff_tree.

(** lem:vwf-fun *)
Check @inst_unique. Check @vtree_unique. Check @lem_vwf_fun_functional.
Check @Valid_extend. Check @lem_vwf_fun_extend.
Check @lem_vwf_fun_functional_VWF. Check @lem_vwf_fun_extend_VWF.

(** def:readset *)
Check reads. Check @reads_node. Check @elem_of_reads. Check @reads_sound.
Check @reads_in_addrs. Check @reads_extend. Check @reads_of_judgment.

(** gr:locatedtypes *)
Check LTy. Check Scheme. Check sch_quant_locs.

(** gr:locexpr *)
Check LocExpr.

(** gr:termgrammar *)
Check Val. Check Expr. Check Pat. Check Expr_ind'.

(** gr:functiondecl *)
Check FunDecl.

(** gr:program-top *)
Check Top.

(** def:function-lookup *)
Check FunctionLookup. Check FunNamesUnique. Check function_lookup.
Check @FunctionLookup_functional. Check @function_lookup_spec. Check @FunctionLookup_exists.

(** gr:evalctx *)
Check Ctx. Check fill. Check ctx_comp. Check ctx_depth.
Check @fill_comp. Check @ctx_comp_assoc. Check @ctx_comp_hole_r. Check @ctx_depth_comp. Check @fill_inj.

(** def:evalfocus *)
Check focus. Check max_ctx. Check @fill_max_ctx_focus. Check @focus_not_let.
Check @decomposition_unique. Check @decomposition_prefix.

(** def:region-typing-environment *)
Check (fun Θ : Theta => Θ).

(** def:region-typing-environment-order *)
Check ThetaExt. Check @ThetaExt_refl. Check @ThetaExt_trans. Check @ThetaExt_iff_subseteq.
Check @ThetaExt_dom. Check @ThetaExt_insert_fresh.

(** gr:environments-core *)
Check (fun Γ : TEnv => Γ). Check (fun X : LocSet => X). Check (fun C : CEnv => C). Check (fun M : MEnv => M).

(** gr:environments-regiontyped, gr:environments-ap *)
Check AState. Check (fun A : AEnv => A). Check (fun f : Family => f). Check AShape. Check AOfSort.
Check FamEq. Check AStateEq. Check opt_rel. Check AEnvEq.
Check FamEq_equiv. Check AStateEq_equiv. Check @opt_rel_equiv. Check AEnvEq_equiv. Check @AEnvEq_of_eq.
Check @AStateEq_started_unstarted. Check @opt_rel_none_some. Check @AEnvEq_dom. Check @AEnvEq_dom_eq.
Check @AEnvEq_unstarted. Check @AEnvEq_started. Check @AEnvEq_insert. Check @AEnvEq_delete.

(** def:aenv-core *)
Check Obs. Check Observe. Check ObsAgree. Check APositions. Check observe.
Check a_insert. Check a_remove. Check fam_const. Check a_start. Check fam_point. Check a_point.
Check Desc. Check fam_desc. Check a_desc.
Check @Observe_functional. Check @Observe_dom. Check @Observe_phi_iff. Check @Observe_loc_iff.
Check @Observe_no_entry. Check @Observe_not_path. Check @Observe_total.
Check @ObsAgree_iff. Check @ObsAgree_undefined_l. Check @ObsAgree_undefined_r. Check @ObsAgree_phi.
Check @Observe_same_entry. Check @observe_spec. Check @observe_complete. Check @observe_None.
Check @Observe_proper. Check @observe_proper. Check @ObsAgree_proper. Check @APositions_proper.
Check @AShape_proper. Check @AOfSort_proper. Check @AOfSort_AShape. Check @AEnvEq_of_observe.
Check @fam_const_Some. Check @fam_const_is_Some. Check @fam_point_at. Check @fam_point_ne.
Check @fam_desc_in. Check @fam_desc_out. Check @fam_point_proper. Check @fam_desc_proper.
Check @a_insert_Some. Check @a_insert_None. Check @a_insert_proper. Check @a_insert_observe. Check @a_insert_other.
Check @a_remove_proper. Check @a_remove_observe. Check @a_remove_other.
Check @a_start_Some. Check @a_start_proper. Check @a_start_observe. Check @a_start_other.
Check @a_point_Some. Check @a_point_unstarted. Check @a_point_no_entry. Check @a_point_proper.
Check @a_point_observe_at. Check @a_point_observe_ne. Check @a_point_other.
Check @Desc_self. Check @Desc_PathOf.
Check @a_desc_Some. Check @a_desc_unstarted. Check @a_desc_no_entry. Check @a_desc_proper.
Check @a_desc_observe_in. Check @a_desc_observe_out. Check @a_desc_other.
Check @AShape_insert. Check @AOfSort_insert. Check @AShape_remove. Check @AOfSort_remove.
Check @AShape_start. Check @AOfSort_start. Check @AShape_point. Check @AOfSort_point.
Check @AShape_desc. Check @AOfSort_desc.

(** gr:environments-menv *)
Check MKeysTyped. Check MAtomsUnique. Check MWF. Check @MAtomsUnique_violation.
Check @MWF_extend.

(** def:mresolve *)
Check MRes. Check @MRes_exact. Check @MRes_functional. Check @MRes_typed. Check @MRes_proj.
Check @MRes_extend.

(** def:allocpos *)
Check AllocPos. Check alloc_positions. Check @AllocPos_witness. Check @AllocPos_iff_binding.
Check @alloc_positions_spec. Check @AllocPos_finite.

(** The unit gr-environments-stor (no label): runtime store formation *)
Check RuntimeStoreWF. Check @RuntimeStoreWF_WriteOnce. Check @RuntimeStoreWF_event_dom.
Check @RuntimeStoreWF_nil. Check @RuntimeStoreWF_snoc. Check @RuntimeStoreWF_extend.

(** def:fresh-core (with the author-approved reading for allocation
    environments) *)
Check Name. Check Fresh. Check expr_names. Check pat_names. Check expr_binders. Check expr_fv.
Check expr_calls. Check fundecl_names. Check top_names. Check theta_names. Check tenv_names.
Check locset_names. Check cenv_names. Check astate_names. Check aenv_names. Check menv_names. Check store_names.
Check @fresh_atom_exists. Check @fresh_region_exists. Check @fresh_var_exists. Check @Fresh_app.
Check @expr_binders_names. Check @expr_fv_names. Check @expr_calls_names. Check @Fresh_expr_binders.
Check FamOcc. Check AStateOcc. Check AEnvOcc. Check AFresh. Check AtomsFinite.
Check @FamOcc_proper. Check @AStateOcc_proper. Check @AEnvOcc_proper. Check @AFresh_proper.
Check @FamOcc_fin. Check @AStateOcc_fin. Check @AEnvOcc_fin. Check @AFresh_fin.
Check @FamOcc_atom. Check @FamOcc_const. Check @FamOcc_point. Check @FamOcc_desc.
Check @FamOcc_point_elim. Check @FamOcc_desc_elim.
Check @AEnvOcc_insert. Check @AEnvOcc_delete. Check @AEnvOcc_delete_sub. Check @AEnvOcc_region. Check @AEnvOcc_var.
Check @a_insert_occ. Check @a_remove_occ. Check @a_remove_region_fresh. Check @a_start_occ.
Check @a_point_occ_intro. Check @a_point_occ_elim. Check @a_desc_occ_intro. Check @a_desc_occ_elim.
Check @AFresh_insert. Check @AFresh_remove. Check @AFresh_start. Check @AFresh_point. Check @AFresh_desc.
Check @fresh_region_exists_aenv. Check @fresh_var_aenv. Check @fresh_atom_exists_aenv.
Check @AtomsFinite_families. Check @FamOcc_support_finite. Check @AtomsFinite_fin. Check @fam_const_atoms_finite.

(** def:derivation (node occurrences) *)
Check rtree. Check subtree_at. Check IsNode. Check label_at. Check tmap.
Check @subtree_at_root. Check @subtree_at_child. Check @subtree_at_app. Check @subtree_at_sub.
Check @IsNode_prefix. Check @IsNode_child. Check @subtree_at_tmap. Check @IsNode_tmap.
Check @label_at_tmap. Check @label_at_tmap_preserves.
Check rtree_rel. Check @rtree_rel_node. Check @rtree_rel_label. Check @rtree_rel_kids. Check @rtree_rel_length.
Check @rtree_rel_child. Check @rtree_rel_child_r. Check @rtree_rel_subtree. Check @rtree_rel_subtree_r.
Check @rtree_rel_IsNode. Check @rtree_rel_label_at. Check @rtree_rel_label_at_None. Check @rtree_rel_mono.
Check @rtree_rel_eq. Check @rtree_rel_refl. Check @rtree_rel_flip. Check @rtree_rel_compose. Check @rtree_rel_equiv.
Check @rtree_rel_tmap. Check @rtree_rel_tmap_tmap.
Check vt_at. Check vtree_rtree. Check @vt_at_rtree. Check @vt_at_app. Check @elem_of_subtrees_addr.
Check @Valid_at. Check @elem_of_reads_addr.

(** gr:environments-ap: the finite refinement of allocation environments,
    and the exact decision procedures the production operations use *)
Check entries_of. Check tof_cond. Check tof_exact. Check type_at_exact. Check desc_cond.
Check @TypeOfField_iff_cond. Check @TypeOfField_dec. Check @tof_exact_spec. Check @type_at_exact_spec.
Check @TypeAt_dec. Check @PathOf_iff_exact. Check @PathOf_dec. Check @Desc_iff_cond. Check @Desc_dec.
Check FinAState. Check (fun A : FinAEnv => A). Check (fun F : FinFamily => F).
Check fam_of_fin. Check fin_of_fam. Check state_of_fin. Check aenv_of_fin. Check ConstFam. Check DescOverride.
Check fin_const. Check fin_desc_fam. Check fin_observe. Check fin_insert. Check fin_remove.
Check fin_start. Check fin_point. Check fin_desc.
Check @fam_of_fin_lookup. Check @fam_of_fin_inj. Check @fam_of_fin_empty. Check @fin_of_fam_spec. Check @fin_of_fam_of.
Check @representable_iff. Check @representable_in_paths. Check @representable_WfDecl.
Check @ConstFam_iff_ref. Check @ConstFam_unique. Check @const_representable_iff. Check @fin_const_spec.
Check @fin_const_ref. Check @point_ref.
Check @DescOverride_iff_ref. Check @DescOverride_unique. Check @desc_representable_iff.
Check @fin_desc_fam_spec. Check @fin_desc_fam_ref.
Check @unbounded_not_representable. Check @unbounded_desc_not_representable.
Check @state_of_fin_inj. Check @aenv_of_fin_lookup. Check @aenv_of_fin_none. Check @aenv_of_fin_unstarted.
Check @aenv_of_fin_started. Check @aenv_of_fin_inj. Check @aenv_representable_iff.
Check @fin_observe_ref. Check @fin_observe_spec. Check @fin_observe_None.
Check @fin_insert_ref. Check @fin_remove_ref. Check @fin_point_ref. Check @fin_start_ref. Check @fin_desc_ref.
Check @opt_rel_None_iff. Check @fin_point_None. Check @fin_start_None. Check @fin_desc_None.

(** def:sources, def:fieldlinks, def:fieldchain, def:chainroot *)
Check le_source. Check InSources. Check InFieldLinks. Check FieldChain. Check ChainRoot. Check ChainRootSeq.
Check @Loc_eta. Check @ChainRoot_functional. Check @ChainRoot_pos. Check @ChainRoot_root. Check @ChainRoot_self.
Check @ChainRoot_iff_seq. Check @FieldChain_one. Check @FieldChain_zero.

(** def:derivation (typing derivations), and the static rules: T-Var,
    T-Concrete-Loc, T-Let, T-Pattern, T-Case, T-LetLoc-Start,
    T-LetLoc-Advance-Tags, T-LetLoc-Advance-Field, T-LetLoc-After,
    T-DataConstructor, T-FunctionDef, T-App, T-LetRegion, T-Program *)
Check TyCtx. Check AlCtx. Check EJ. Check PJ. Check FJ. Check PrJ. Check Judg. Check judg_theta.
Check AlCtxEq. Check EJEq. Check PJEq. Check PrJEq. Check JudgEq.
Check val_locvals. Check expr_locvals. Check SchemeForm.
Check TRule. Check RuleEq. Check TLabel. Check LabelEq. Check tconcl.
Check ExpPrem. Check PatPrem. Check FunPrem.
Check TyAt. Check ObsAt. Check PathsAt. Check DescAt. Check PathsReg. Check StartedOnly. Check SeedSet. Check FreshCtx.
Check Rule_Var. Check Rule_ConcLoc. Check Rule_App. Check Prems_App. Check Rule_Data. Check Prems_Data.
Check Rule_Let. Check Prems_Let. Check Rule_Pattern. Check bind_vars. Check bind_locs. Check Prems_Pattern.
Check Rule_Case. Check Prems_Case. Check Rule_Start. Check Prems_Start. Check Rule_Tags. Check Prems_Tags.
Check Rule_Field. Check Prems_Field. Check Rule_After. Check Prems_After. Check Rule_LetRegion. Check Prems_LetRegion.
Check Rule_FunDef. Check fun_ctx. Check Prems_FunDef. Check Rule_Program. Check ProgCtx. Check Prems_Program.
Check RuleConcl. Check RulePrems. Check NodeOK. Check TValid. Check Derives. Check Typing.
Check AlCtxEq_equiv. Check EJEq_equiv. Check PJEq_equiv. Check PrJEq_equiv. Check JudgEq_equiv.
Check RuleEq_equiv. Check LabelEq_equiv. Check @JudgEq_theta. Check @JudgEq_of_eq.
Check @ExpPrem_ext. Check @PatPrem_ext. Check @ExpPrem_closed. Check @PatPrem_closed. Check @FunPrem_closed.
Check @Rule_exp_proper. Check @Rule_pat_proper. Check @RuleConcl_proper. Check @Prems_exp_iff. Check @RulePrems_iff.
Check @RulePrems_closed. Check @NodeOK_proper. Check @TValid_node. Check @TValid_proper.
Check @TValid_adequacy. Check @adequacy_0. Check @adequacy_1. Check @adequacy_2.
Check @adequacy_Var. Check @adequacy_ConcLoc. Check @adequacy_App. Check @adequacy_Data. Check @adequacy_Let.
Check @adequacy_Pattern. Check @adequacy_Case. Check @adequacy_Start. Check @adequacy_Tags. Check @adequacy_Field.
Check @adequacy_After. Check @adequacy_LetRegion. Check @adequacy_FunDef. Check @adequacy_Program.
Check @TValid_child_count. Check @Rule_tr. Check @Typing_proper.
Check @ExpPrem_inv. Check @PatPrem_inv. Check @ExpPrem_intro. Check @PatPrem_intro. Check @list_witnesses.
Check @StartedOnly_unique. Check @Typing_tree. Check @ExpPrem_to_Typing. Check @ExpPrem_to_Typing_gen.
Check @PatPrem_to_Typing. Check @tree_Typing. Check @Typing_iff_tree. Check @Derives_proper. Check @Derivable_proper.
Check RuleName. Check rule_name. Check @RuleEq_name. Check @rtree_rel_rule_name.
Check @TValid_child_theta. Check @TValid_value_premise.
Check Role. Check child_role. Check role_at. Check case_clauses.
Check @child_role_proper. Check @role_at_proper. Check @case_clauses_proper. Check @rtree_rel_addresses.

(** def:clause-complete *)
Check ClauseComplete. Check @ClauseComplete_proper. Check @ClauseComplete_node.

(** def:fresh-core: freshness for finite maps and sets, member by member *)
Check @Fresh_locset_iff. Check @Fresh_tenv_iff. Check @Fresh_cenv_iff.

(** lem:aenv-domain-grows *)
Check jin. Check jout. Check @IOInv. Check @alloc_io. Check @lem_aenv_domain_grows. Check @aenv_domain_incl.

(** lem:phi-monotone (outward, and inward by node addresses) *)
Check StartedIncl. Check @phi_monotone_out. Check @InInv. Check @inward_step. Check @phi_monotone_in.
Check @phi_monotone_in_nodes. Check @lem_phi_monotone.

(** def:uenv-flow *)
Check Side. Check Bnd. Check rname_at. Check ExpClause. Check HasBnd. Check BndIn. Check one_step. Check body_rule.
Check Gen. Check Flow. Check Comparable. Check JComparable. Check Chain. Check Branch. Check @tsize. Check @enter_at.
Check rank.

(** lem:uenv-flow-facts (items 1 to 5, and invariance under tree equivalence) *)
Check @Gen_rank. Check @rtc_rank. Check @Gen_acyclic. Check @Flow_refl. Check @Flow_antisym. Check @Flow_trans.
Check @sibling_no_flow. Check @sibling_incomparable. Check @sandwich. Check @branch_one_clause.
Check @HasBnd_dec. Check @BndIn_dec. Check @Gen_dec. Check @Flow_dec. Check @Comparable_dec.
Check @ext_chain. Check @comparable_iff_branch.
Check @HasBnd_rel. Check @Gen_rel. Check @BndIn_rel. Check @Flow_rel. Check @Comparable_rel. Check @Branch_rel.

(** def:aenv-traces (symbolic blocks; author-approved reading) *)
Check Block. Check BlockEq. Check TraceEq. Check Event. Check ev_key. Check block_kproj. Check kproj.
Check writes. Check first_read. Check erase_block. Check erase. Check desc_set. Check region_set. Check own_block.
Check OwnRead. Check OwnWrite. Check letregion_of. Check IsTrace. Check W. Check W_all. Check FirstRead.
Check BlockFinite. Check FlattensBlock. Check Flattens. Check eproj. Check ev_writes. Check ev_first_read.
Check BlockEq_equiv. Check @kproj_eq. Check @writes_eq. Check @first_read_eq. Check @kproj_app.
Check @traces_nonempty. Check @W_all_sub_W.
Check CaseFree. Check @CaseFree_root. Check @CaseFree_child. Check @trace_unique_casefree. Check @W_all_casefree.
Check @own_block_rel. Check @IsTrace_rel. Check @W_rel. Check @W_all_rel. Check @FirstRead_rel.
Check @flatten_kproj. Check @flatten_eproj_unique. Check @flatten_writes. Check @flatten_first_read.
Check @flatten_exists. Check @flatten_finite.
Check @region_set_finite. Check @desc_set_finite. Check @own_block_finite. Check @erase_finite.
Check @traces_finite_WfDecl. Check @traces_flatten_WfDecl.
Check TracesFlatten. Check W_flat. Check W_flat_all. Check @TracesFlatten_WfDecl. Check @W_flat_iff.
Check @W_flat_all_iff. Check @W_all_flat_1. Check @W_all_flat_iff. Check @FirstRead_flat_iff.

(** def:mustagree *)
Check Asym. Check MustAgree. Check @MustAgree_rel.
Check AsymWith. Check MustAgreeWith. Check @MustAgree_With_W. Check @MustAgreeWith_ext. Check @MustAgree_flat.
Check @MustAgree_flat_WfDecl. Check @MustAgree_enum.

(** lem:write-fixed *)
Check obs_at. Check local_update. Check installed. Check writer_atom. Check writer_rule.
Check @start_defined. Check @start_own. Check @start_off. Check @point_defined. Check @point_own. Check @point_off.
Check @desc_defined. Check @desc_own. Check @desc_off. Check @insert_defined. Check @insert_fixed.
Check @installed_own. Check @local_update_off. Check SameButA. Check SameWriter. Check @SameButA_writer.
Check @write_fixed_writer. Check @lem_write_fixed.

(** lem:silent-clause (with the trace preservation lemma and the witnessed traces it rests on) *)
Check WBlock. Check wforget. Check wown. Check wshift. Check werase. Check IsWTrace. Check last_writer.
Check @IsWTrace_forget. Check @IsTrace_witness. Check @last_writer_None. Check @last_writer_Some.
Check @last_writer_spec. Check @last_writer_kproj. Check @last_writer_origin. Check @OwnWrite_writer.
Check @io_leaf. Check @io_data. Check @io_prefix. Check @io_pattern. Check @io_letregion. Check @io_let. Check @io_case.
Check @trace_silent. Check @silent_clause_one. Check @lem_silent_clause.

(** lem:trace-last-write *)
Check @lem_trace_last_write_core. Check @lem_trace_last_write.

(** def:freshen (with lexical renaming and α-equivalence) *)
Check sort_of. Check ren_lookup. Check shadow. Check binder_names. Check rn. Check take. Check fr_binders. Check fr.
Check freshen. Check alpha_name. Check alpha. Check FreeIn. Check SameSorts. Check SortOK.
Check @fr_spec. Check @fr_defined. Check @freshen_defined. Check @freshen_binders. Check @freshen_binders_NoDup.
Check @freshen_binders_avoid. Check @fr_alpha. Check @freshen_alpha. Check @alpha_sym. Check @alpha_FreeIn.
Check @freshen_free. Check @rn_binders_calls. Check @rn_FreeIn_d. Check @rn_FreeIn_a.

(** def:locsubst (the actions on locations, positions, located types and terms) *)
Check LocSubst. Check LSWF. Check ls_pairs. Check ls_pos. Check ls_atom. Check ls_loc. Check ls_lty. Check ls_le.
Check ls_val. Check ls_expr. Check ls_names. Check LSApplicable.

(** def:locsubst at one root, on environments *)
Check sl_sigma. Check sl_loc. Check sl_tenv. Check sl_locset. Check sl_cenv. Check sl_tgt. Check sl_aenv.

(** def:avoids (at a substitution's target location) *)
Check TargetAvoids.
Check @ls_pos_spec. Check @ls_pos_None. Check @ls_atom_spec. Check @ls_atom_other. Check @ls_loc_domain.
Check @ls_loc_root. Check @ls_loc_fixed_atom. Check @ls_loc_other. Check @ls_posact. Check @ls_posact_loc.
Check @ls_posact_extend. Check @ls_posact_other. Check @ls_loc_atom_kept. Check @ls_expr_fv_calls. Check @ls_expr_binders.

(** def:binder-opening (atom and region opening: the free occurrences, an inner binder shadowing) *)
Check atom_rename. Check region_rename. Check @atom_rename_spec. Check @region_rename_spec.

(** def:atom-renaming (textually: syntax, environments, judgments, rule data, trees; the replacement and the
    swap, and their agreement off the target; lexical and textual agreement under the binder restriction) *)
Check repl. Check swp. Check am_loc. Check am_lty. Check am_le. Check am_val. Check am_binder. Check am_expr. Check am_pat.
Check am_tenv. Check am_locset. Check collides. Check am_cenv. Check am_tyctx. Check am_alctx. Check am_ej. Check am_pj.
Check am_judg. Check am_rule. Check am_lab. Check am_tree. Check am_name. Check am_obs.
Check @repl_not_injective. Check @repl_inj_off. Check @repl_swp. Check @swp_invol. Check @repl_id. Check @repl_other.
Check @lookup_am_tenv. Check @elem_of_am_locset. Check @collides_spec. Check @lookup_am_cenv. Check @am_cenv_inj.
Check @am_expr_agree. Check @am_cenv_agree. Check @am_lab_agree. Check @am_tree_agree. Check @atom_rename_textual.
Check @swp_cancel. Check @swp_inj. Check @am_fg. Check @am_gf. Check @am_loc_inj. Check @am_locset_iff. Check @am_locset_bij. Check @am_locset_union.
Check @am_locset_filter. Check @am_bind_vars. Check @am_bind_locs. Check @am_cenv_bij. Check @am_cenv_insert.
Check @expr_names_am. Check @pat_names_am. Check @tenv_names_am. Check @locset_names_am. Check @cenv_names_am.
Check @Fresh_am. Check @FreshCtx_am. Check @InFieldLinks_am. Check @InFieldLinks_am_iff. Check @InSources_am.
Check @InSources_am_inv. Check @FieldChain_am. Check @ChainRoot_am.

(** def:fresh-dynamic *)
Check transition_names. Check FreshForTransition. Check FreshPicks. Check @theta_names_dom.
Check @fresh_transition_iff. Check @fresh_of_sort. Check @names_exist. Check @fresh_picks_exist.
Check @expr_names_fill. Check @fresh_redex. Check @fresh_fds. Check @fresh_not_binder.

(** The substitution steps of D-App, D-Case and D-Let-Val (the rules themselves are indexed below) *)
Check vsub. Check sv. Check vec_subst. Check NoCapture. Check @vsub_binders_calls. Check @vsub_FreeIn_d.
Check @vsub_FreeIn_a. Check @vsub_FreeIn_b. Check @vec_subst_lookup. Check @vec_subst_Some.
Check ar. Check ScopeDisc. Check @ScopeDisc_fill.
Check dapp_sigma. Check dapp_stage1. Check dapp_stage2. Check dapp_stage3. Check dapp_prepare.
Check @function_lookup_names. Check @dapp_prepare_spec. Check @dapp_defined. Check @dapp_sigma_wf.
Check @vec_subst_range. Check @dapp_avoidance. Check @dapp_calls.
Check binder_atoms. Check case_vals. Check case_ren. Check case_inst. Check @case_inst_defined.
Check @case_ren_SortOK. Check @case_atoms. Check @case_nocapture.
Check letval_inst. Check letval_fast. Check case_inst_fast. Check @letval_spec. Check @letval_FreeIn.
Check @letval_nocapture. Check @letval_fast_agree. Check @case_fast_agree. Check @dapp_stage3_casubst. Check @case_inst_spec. Check @case_fast_agree_results.
Check @atom_rename_fresh. Check @region_rename_fresh. Check @case_atoms_fresh. Check @case_nocapture_fresh.

(** Capture-avoiding substitution (the substitution D-Let-Val's prose specifies; no unit label) *)
Check csv. Check casub. Check CaSubst. Check pick. Check gen_supply. Check csub_avoid. Check csub. Check csub_supply.
Check @gen_supply_spec. Check @csub_freshen. Check @alpha_name_bound. Check @alpha_name_free. Check IdStack.
Check Avoids. Check @alpha_vsub_casub. Check @csub_with_spec. Check @csub_spec. Check zipr.
Check @alpha_name_compose. Check @casub_compose. Check @casub_unique. Check @csv_empty. Check @casub_empty_alpha. Check @casub_unique_empty. Check @alpha_name_id_eq. Check @alpha_binders_length. Check @binders_id_eq. Check @alpha_id_eq. Check @alpha_eq_binders. Check @csub_with_alpha.
Check @vsub_casub_id. Check @vsub_casub. Check @vsub_csub_alpha. Check @vsub_FreeIn_ds. Check @csub_NoCapture.
Check @csub_FreeIn. Check @casub_FreeIn. Check @alpha_calls. Check @csub_calls. Check @casub_calls.
Check csub_avoiding. Check csub_avoiding_supply. Check @csub_avoiding_freshen. Check @csub_avoiding_spec.
Check @csub_avoiding_alpha. Check @csub_avoiding_binders. Check @csub_avoiding_FreeIn. Check @csub_avoiding_calls.

(** The operational representative [osub] (D-Let-Val's and D-Case's substitution; no unit label) *)
Check is_var_name. Check sub_names. Check SafeAR. Check sub_conf. Check vb. Check vval. Check vs. Check vs_pat.
Check var_supply. Check vrep_avoid. Check vrep_r. Check vrep. Check osub. Check @var_supply_spec.
Check @elem_of_sub_names. Check @elem_of_sub_conf. Check @vrep_r_fresh. Check @vrep_r_inj. Check @vrep_r_out.
Check @vrep_r_expr. Check @vrep_r_extra. Check @vrep_r_dom. Check NotR. Check VStack. Check VInv. Check @vs_csv.
Check @vs_casub. Check @vs_CaSubst. Check @vrep_CaSubst. Check @osub_CaSubst. Check @osub_csub_alpha.
Check @osub_csub_avoiding_alpha. Check vbn. Check @vs_binders. Check @osub_safe_binders. Check @osub_safe_ar_binders.
Check @osub_binders_fresh. Check @osub_binders_pointwise. Check @osub_changed_binders. Check @NoCapture_iff. Check @VResult. Check @osub_result. Check @RenamedApart. Check @RenamedApart_NoDup. Check @RenamedApart_fmap. Check @osub_renamed_apart. Check @vresult_alpha. Check @vsub_result. Check @VResult_mono. Check @vresult_nocapture_exact. Check @vs_nil. Check @sub_conf_nil. Check @vrep_nil. Check @vs_ts. Check @vrep_singleton.
Check @SafeAR_singleton. Check @osub_singleton. Check LocVals. Check @sv_compose. Check @vsub_union_loc.

(** rule:dctx (configurations, basic contraction in its context, D-Ctx, the closure) *)
Check Cfg. Check footprint. Check BasicStep. Check Step. Check Steps. Check @step_inv.

(** The dynamic rules D-Let-Val, D-LetRegion, D-LetLoc-Start, D-LetLoc-Advance-Tags,
    D-LetLoc-Advance-Field, D-LetLoc-After, D-DataConstructor (no unit labels) *)
Check @inv_letval. Check @inv_letregion. Check @inv_start. Check @inv_tags. Check @inv_field.
Check @inv_after. Check @inv_data. Check @no_step_val. Check @letval_result. Check @footprint_fresh. Check @letval_vresult. Check @letval_alpha_old.
Check @dletval_bridge.
Check @start_zero_cursor_step. Check @start_cursor_zero. Check @MRes_at.

(** rule:dcase *)
Check case_pos. Check case_poss. Check case_start. Check case_starts. Check case_binds.
Check @inv_case. Check @case_result. Check @case_vresult. Check @case_binds_keys. Check @length_case_poss.
Check @length_case_starts. Check @NoDup_zip_with_MkLoc. Check CaseData. Check @case_data. Check @case_alpha_old.
Check @case_helper.
Check fwd. Check bwd. Check @fwd_off. Check @fwd_on. Check @fwd_ren. Check @ren_atom_zip_on. Check @ren_atom_zip_off.
Check @shadow_id. Check @rn_atoms_textual. Check @am_tyctx_id. Check @am_alctx_id. Check @vsub_empty. Check @tsubst_loc.
Check @subst_binders. Check @CaseAtomsFixed. Check @dcase_bridge. Check @case_atoms_fixed. Check @dcase_bridge_closed.
Check @dcase_bridge_ctx. Check @dcase_bridge_cfg.

(** rule:dapp *)
Check @inv_app. Check @function_lookup_agree. Check @app_prepare. Check @app_casubst.

(** The immediate state effects of the dynamic rules (no unit label) *)
Check @fresh_menv_none. Check @fresh_theta_none. Check @step_theta. Check @step_store. Check @step_menv.

(** def:program-region-typing-environment *)
Check Boot. Check lty_pair. Check BRel. Check scheme_pairs. Check b_pairs. Check Consistent. Check PairsConsistent.
Check IsProgTheta. Check program_theta. Check @elem_of_scheme_pairs. Check @BRel_pairs. Check @Consistent_iff.
Check @Consistent_dec. Check @list_to_map_consistent. Check @program_theta_spec. Check @program_theta_defined.
Check @program_theta_lookup. Check @IsProgTheta_consistent. Check @IsProgTheta_unique. Check @IsProgTheta_exists.
Check @program_theta_unique. Check @program_theta_dom. Check @program_theta_boot. Check @scheme_pairs_quant.

(** def:declared-annotations *)
Check le_ann_tys. Check ann_tys. Check LeAnnDeclared. Check AnnDeclared. Check SchemeDeclared. Check DeclaredAnn.
Check @AnnDeclared_iff. Check @AnnDeclared_dec. Check @SchemeDeclared_dec. Check @DeclaredAnn_dec.

(** def:singlybound *)
Check bs_names. Check bs_names_but. Check others. Check site_out. Check site_go. Check sites. Check pat_sites.
Check MainScope. Check quant_names. Check Isolated. Check DeclScope. Check sb_atoms. Check sb_regions.
Check SinglyBoundAgainst. Check SinglyBound.
Check @elem_of_ar. Check @elem_of_site_out. Check @elem_of_site_go. Check @elem_of_sites_case. Check @elem_of_pat_sites.
Check @Permutation_mjoin. Check @others_perm. Check @bs_names_cons. Check @bs_names_but_perm. Check @pat_names_clause.
Check @sites_partition. Check @binders_sites. Check @MainScope_iff. Check @MainScope_dec.
Check IsolatedL. Check DeclScopeL. Check @elem_of_imap_pair. Check @Isolated_iff. Check @DeclScope_iff.
Check @IsolatedL_dec. Check @DeclScope_dec. Check @SinglyBoundAgainst_dec. Check @SinglyBound_dec.
Check @regions_of_app. Check @NoDup_mjoin_fmap. Check @NoDup_regions_pats. Check @others_contains.
Check @bs_names_contains. Check @bs_names_but_contains. Check LocalSB. Check LocalSBPat. Check @site_lift.
Check @LocalSB_ScopeDisc. Check @SinglyBound_ScopeDisc_main. Check @SinglyBound_ScopeDisc_body.

(** def:admitted *)
Check ProgDeriv. Check AdmittedWith. Check IsAdmitted. Check @admitted_inv. Check @admitted_typing.
Check @admitted_fun_domain. Check @admitted_ScopeDisc_main.

(** Initialization foundations (toward lem:initial-cfgwf, below; no unit label) *)
Check init_menv. Check init_cfg. Check @init_wfdecl. Check @init_theta_boot. Check @init_binding.
Check @init_atoms_unique. Check @init_keys_typed. Check @init_mwf. Check @init_allocpos. Check @init_store.
Check @init_resolve. Check @init_root_zero. Check @init_of_admitted.

(** Valid nodes by rule, and properties of every node (supporting the results below; no unit label) *)
Check @TValid_RuleConcl. Check @TValid_shape. Check AllNodes. Check @AllNodes_node. Check @value_premise.
Check @elem_of_tenv_names. Check @tenv_names_insert. Check @tenv_names_bind_vars. Check @lookup_bind_vars.
Check @elem_of_pat_names_binder. Check @elem_of_case_names. Check @elem_of_case_lr. Check @elem_of_mjoin_args.
Check @TypeAt_declared.

(** lem:clause-complete-declared *)
Check DeclaredAt. Check CCHyp. Check lr_binders. Check pat_lr_binders. Check @DeclaredAt_mono. Check @Forall_snd_sub.
Check @cc_finish. Check @cc_val_child. Check @lem_clause_complete_declared. Check @lem_clause_complete_declared_exp.
Check @lem_clause_complete_declared_pat.

(** def:coherent-context *)
Check LtyCoherent. Check le_ltys. Check CoherentCtx. Check CoherentUnder. Check NodeCoherent.
Check @LtyCoherent_TyAt. Check @LtyCoherent_ext. Check @LtyCoherent_insert_fresh. Check @CoherentCtx_insert_fresh.
Check @CoherentUnder_of. Check @CoherentUnder_mono. Check @CoherentUnder_letregion.

(** lem:located-coherent *)
Check ResultAgrees. Check @lem_located_coherent.

(** lem:annotations-coherent *)
Check expr_ltys. Check pat_ltys. Check le_starts. Check expr_starts. Check pat_starts. Check SubjCoherent. Check AnnCoherent.
Check @filter_len_prefix. Check @num_factored_spec. Check @binder_coherent. Check @subj_nil. Check @subj_app.
Check @subj_mjoin. Check @ctx_insert_lty. Check @ctx_insert_le. Check @lem_annotations_coherent.

(** def:region-environment-adequacy *)
Check LocAdq. Check ValAdq. Check LtyAdq. Check LeAdq. Check ExprAdq. Check PatAdq. Check AdqFrame. Check Adequate.
Check StaticOcc. Check cenv_starts. Check judg_frame.
Check AllDecl. Check AdqHyp. Check AdqConcl. Check @LocAdq_of_TyAt. Check @LocAdq_of_Obs. Check @LtyAdq_of_coh.
Check @ValAdq_of_kid. Check @field_annotation_coherent. Check @AllDecl_insert. Check @typed_adequate.
Check @typed_adequate_root. Check @Adequate_drop_result.

(** def:settled *)
Check Discharged. Check DischargedOutright.

(** def:grounded *)
Check Grounded. Check @Grounded_proper. Check @grounded_FreshCtx. Check @grounded_transition_fresh.
Check @grounded_atoms_finite.

(** Initialization prerequisites, derived from admission (toward lem:initial-cfgwf, below; no unit label) *)
Check @AnnDeclared_lr. Check @scheme_names_regions. Check @fun_body_premise. Check @init_wf. Check @init_isθ.
Check @init_declared_ann. Check @init_theta_declared. Check @init_scheme_roots. Check @init_boot_root.
Check @init_premises. Check @init_main_ctx_coherent. Check @init_body_ctx_coherent. Check @init_main.
Check @init_body. Check @init_grounded. Check @init_adequate. Check @init_prerequisites. Check @init_adequate_noresult.

(** def:creal *)
Check MDef. Check AllZero. Check Realizes. Check CReal. Check @Realizes_Start_iff. Check @Realizes_Tags_iff.
Check @Realizes_After_iff. Check @Realizes_Field_iff. Check @Realizes_Field_annotation. Check @AllZero_iff_IsZeroCursor.
Check @Valid_WO. Check @VWF_WO. Check @Realizes_forall. Check @Realizes_Field_signature. Check @Realizes_Tags_signature.

(** def:poschain *)
Check Pred. Check FieldPred. Check PosChain. Check FieldPosChain. Check FieldJoined. Check @FieldPred_Pred.
Check @PosChain_singleton. Check @FieldPosChain_singleton. Check @FieldJoined_refl. Check @PosChain_cons.

(** def:allocwf *)
Check EntryWritten. Check EntryPending. Check AllocWF. Check @elem_of_written_at. Check @VWF_root_written.
Check @EntryWritten_iff_prose. Check @AEnvEq_unstarted. Check @AllocWF_proper. Check @AllocWF_entry_unique.
Check @AllocWF_unstarted.

(** The member definitions nested in the store well-formedness unit (value end cursor, member read set,
    member-boundary cursor), with its nursery and consumable-walk clauses; no unit label of their own *)
Check Nursery. Check ClaimsWalk. Check EndOf. Check MemberReads. Check MemBoundary. Check @TyAt_functional.
Check @Nursery_ClaimsWalk_disjoint. Check @EndOf_defined. Check @EndOf_functional. Check @MemberReads_defined.
Check @MemberReads_tree_unique. Check @MemberReads_functional. Check @MemBoundary_defined. Check @MemBoundary_functional.

(** def:front (totality: the traversal-decision block at the end of this file) *)
Check Front. Check @Front_functional. Check @Front_pending. Check @Front_traversal. Check @Front_failed. Check @Front_nonWO.
Check @Front_total_of_decision.

(** Initialization instances of realization, allocation and frontiers (toward lem:initial-cfgwf, below; no
    unit label) *)
Check @zero_IsZero. Check @zero_IsCursor. Check @init_resolve_path. Check @init_creal. Check @written_at_nil.
Check @max_idx_nil. Check @init_allocwf. Check @init_nursery. Check @init_pending_allzero. Check @init_claimswalk. Check @init_wo.
Check @init_atoms. Check @init_memboundary. Check @init_front. Check @init_front_entry. Check @C0_no_fieldlinks.
Check @init_chainroot. Check @init_no_source. Check @init_singleton_chain. Check @init_chains_first.
Check @init_alloc_prerequisites.

(** def:storewf (all fourteen clauses; the reading conditions apart) *)
Check Below. Check Complete. Check ClaimsCover. Check ClaimsDisjoint. Check ChainsRoots. Check ChainsUses.
Check ChainsEntry. Check Chains. Check EntryMax. Check NodeOrder. Check CursorCut. Check Spans. Check Straddler.
Check MemberFront. Check MemberFrontSome. Check NurseryCross. Check StoreWF. Check StoreWFDomain.
Check @Observe_loc. Check @front_at_entry. Check @Front_IsCursor. Check @MemBoundary_IsCursor. Check @root_at_defined.
Check @MemberFrontSome_iff. Check @MemberFront_some. Check @MemberFront_iff. Check @ClaimsDisjoint_iff. Check @NodeOrder_intro. Check @StoreWF_proper.
Check @AOfSort_eq. Check @AOfSort_opt. Check @AOfSort_theta_insert. Check @AOfSort_theta_remove. Check OutSort. Check @output_aofsort.
Check @StaticOcc_proper. Check @Adequate_frame_proper.

(** def:wfinv *)
Check WfInv. Check @WfInv_proper.

(** def:cfgwf *)
Check CfgFormation. Check CfgWFAt. Check CfgWF. Check @CfgWF_wfdecl. Check @CfgWF_funs. Check @CfgWFAt_wlog. Check @CfgWFAt_domain.
Check @CfgWFAt_storewf. Check @CfgWFAt_boot. Check @CfgWFAt_formation.
Check @ExprAdq_declared_lr. Check @ExprAdq_declared. Check @ExprAdq_lr_declared. Check @CfgWFAt_subject_adq.
Check @clause_complete_of_subject. Check @output_sort_of_subject. Check @CfgWFAt_clause_complete. Check @CfgWFAt_output_sort. Check @CfgWFAt_chainroot. Check @CfgWFAt_chainroot_entry.

(** lem:initial-cfgwf *)
Check @icfg_boot. Check @icfg_obs. Check @icfg_seed. Check @icfg_seed_same_pos. Check @icfg_M0_unique. Check @init_storewf.
Check @init_aofsort. Check @lem_initial_cfgwf_at. Check @lem_initial_cfgwf. Check @initial_wlog. Check @lem_initial_cfgwf_admitted.

(** lem:vwf-inv *)
Check @VWF_sorts. Check @thread. Check @vwf_inv_data. Check @lem_vwf_inv. Check @node_view.

(** lem:vwf-forward *)
Check CurLe. Check @root_at_is_Some. Check @root_at_proj. Check @CurLe_refl. Check @CurLe_trans. Check @CurLe_root.
Check @CurLe_at. Check @proj_tag_next_cons. Check @CurLe_tag_next. Check @proj_replace_eq. Check @proj_replace_ne.
Check @CurLe_replace. Check @IsCursor_paths_iff. Check @CurLe_paths_iff.
Check @vwf_curle. Check @lem_vwf_forward. Check @Valid_curle.

(** lem:vwf-interval *)
Check @vwf_written. Check @lem_vwf_interval.

(** lem:vwf-decomp *)
Check @occ. Check @occ_node. Check @occ_subtrees. Check @occ_valid. Check @DecUse. Check @vwf_decomp_tree.
Check @DecUse_not_eq. Check @lem_vwf_decomp. Check @lem_vwf_decomp_valid. Check @vwf_root_eq_proj.

(** lem:creal-wellfounded *)
Check path_rank. Check @sumw_le. Check @sumw_lt. Check @sumw_perm. Check @rank_paths. Check @rank_enum.
Check @rank_lt. Check @rank_le. Check @MRes_TyAt. Check @Realizes_key. Check @Pred_resolved. Check @creal_rank_lt.
Check @tc_Pred_pos. Check @creal_tc_rank_lt. Check @creal_acyclic. Check @PosChain_tc. Check @creal_no_poschain_cycle.
Check @creal_chainroot_total. Check @creal_chainroot_unique. Check @lem_creal_wellfounded. Check @chainroot_at_entry.
Check @fin_union. Check @IsCursor_paths_finite. Check rank_on. Check @path_rank_on. Check @rank_on_enum.
Check @rank_on_lt. Check @creal_rank_defined. Check @creal_rank_lt_on. Check @lem_creal_wellfounded_WfDecl.

(** lem:inversion *)
Check expr_rule. Check @tinv_node. Check @lem_inversion_rule. Check @tinv_var. Check @tinv_concloc. Check @tinv_app.
Check @tinv_data. Check @tinv_let. Check @tinv_case. Check @tinv_pattern. Check @tinv_start. Check @tinv_tags.
Check @tinv_field. Check @tinv_after. Check @tinv_letregion. Check @tinv_outputs_value. Check @tinv_outputs_let.
Check @tinv_outputs_letloc. Check @tinv_outputs_case. Check @tinv_outputs_letregion.

(** def:let-descent *)
Check LetPath. Check LetDescent. Check @descent_let_descent.

(** lem:descent *)
Check ctx_addr. Check @ctx_addr_comp. Check @ctx_last. Check @descent_node. Check @lem_descent. Check @descent_focus.
Check @descent_transport.

(** def:step-ready *)
Check StepReadyAt. Check StepReady. Check @StepReadyAt_proper. Check @ExprAdq_fill. Check @Adequate_subject.
Check @Adequate_subject_adq. Check @Adequate_subject_fill. Check @StepReadyAt_fill. Check @adequate_result_let.
Check @step_ready_descent. Check @step_ready_cfgwf.

(** lem:progress-core *)
Check @fresh_atom_for. Check @fresh_region_for. Check @SameSorts_atoms. Check @fresh_atoms_for.
Check @step_letval. Check @step_letregion. Check @step_start. Check @step_tags. Check @step_after. Check @step_field.
Check @step_data. Check @step_case. Check @fun_typing_rule. Check @step_app_core. Check @step_app.
Check @field_chain_entry. Check @data_step_log. Check @StepsEverywhere. Check @progress_gen. Check @lem_progress_core.
Check @lem_progress_core_ready.

(** thm:progress *)
Check @thm_progress. Check @thm_progress_loc.

(** lem:output-atoms *)
Check OutOcc. Check JIn. Check JOut. Check JRes. Check RuleOcc. Check LabelOcc. Check IsExpOrPat. Check @AtomsAt.
Check @tree_atoms. Check @lem_output_atoms. Check @lem_output_atoms_pat. Check @result_atoms. Check @rule_atoms.
Check @support_atoms.

(** def:aenv-renaming (the atom part) *)
Check am_fam. Check am_state. Check am_aenv. Check @lookup_am_aenv. Check @am_aenv_agree. Check @am_aenv_proper.
Check @am_aenv_insert. Check @am_aenv_delete. Check @Observe_am. Check @ObsAt_am. Check @am_fam_const.
Check @am_fam_point. Check @am_fam_desc. Check @a_start_am. Check @a_point_am. Check @a_desc_am. Check @a_insert_am.
Check @a_remove_am. Check @AEnvOcc_am.

(** lem:rename-atom *)
Check @ExpPrem_am. Check @PatPrem_am. Check @Rule_Var_am. Check @Rule_ConcLoc_am. Check @Rule_App_am. Check @Rule_Data_am.
Check @Rule_Let_am. Check @Rule_Pattern_am. Check @Rule_Case_am. Check @Rule_Start_am. Check @Rule_Tags_am.
Check @Rule_Field_am. Check @Rule_After_am. Check @Rule_LetRegion_am. Check @TValid_am.
Check @label_at_am. Check @subtree_at_am. Check @IsNode_am. Check @rule_name_am. Check @judg_theta_am. Check @child_role_am.
Check @role_at_am. Check @case_clauses_am. Check @ClauseComplete_am. Check @node_am. Check @tconcl_am.
Check @tree_fresh. Check @repl_inj_support. Check @repl_swp_tree. Check @cenv_nocollide. Check @cenv_exact. Check node_cenv.
Check @node_cenv_exact. Check @rename_tree.
Check @lem_rename_atom_textual. Check @lem_rename_atom. Check @rename_atom_pat. Check @repl_identity_case.
Check SrcAEnvOcc. Check SrcStaticOcc. Check @SrcAEnvOcc_AEnvOcc. Check @AEnvOcc_src. Check @StaticOcc_src. Check @lem_rename_atom_src.

(** lem:mustagree-rename (item 1: atom renaming) *)
Check Keeps. Check @OwnRead_relabel. Check @OwnWrite_relabel. Check @IsTrace_relabel. Check @W_relabel.
Check @W_all_relabel. Check @FirstRead_relabel. Check @Asym_relabel. Check @MustAgree_relabel.
Check @own_block_am. Check @letregion_of_am. Check @Keeps_am. Check @OwnRead_am. Check @OwnWrite_am.
Check @IsTrace_am. Check @W_am. Check @W_all_am. Check @FirstRead_am. Check @MustAgree_am.
Check @lem_mustagree_rename_atom. Check @lem_mustagree_rename_atom_pat.

(** def:region-renaming (textually: positions, syntax with [start R] and binders, environments, judgments, rule
    data, trees read top-down; [Θ] kept at [R] and copied to [R_f]; lexical and textual agreement) *)
Check rrepl. Check rswp. Check theta_ext. Check rg_pos. Check rg_loc. Check rg_lty. Check rg_le. Check rg_val.
Check rg_binder. Check rg_expr. Check rg_pat. Check rg_tenv. Check rg_locset. Check rg_cenv. Check rg_tyctx. Check rg_alctx.
Check rg_ej. Check rg_pj. Check rg_judg. Check rg_rule. Check rg_lab. Check child_theta. Check rg_tree. Check subst_reg_tree.
Check kcollides. Check kimg. Check @kcollides_spec. Check @lookup_kimg. Check @lookup_kimg_None. Check @kimg_inj.
Check @kimg_bij. Check @kimg_bij'. Check @kimg_insert. Check @kimg_delete. Check @kimg_agree.
Check @rrepl_not_injective. Check @rrepl_inj_off. Check @rrepl_rswp. Check @rswp_invol. Check @rrepl_id. Check @rswp_cancel.
Check @rswp_inj. Check @theta_ext_lookup. Check @theta_ext_keeps. Check @theta_ext_target. Check @theta_ext_absent.
Check @rg_expr_agree. Check @rg_cenv_agree. Check @rg_aenv_agree. Check @rg_lab_agree. Check @child_theta_agree.
Check @rg_tree_agree. Check @region_rename_textual. Check rg_name. Check rg_obs.
Check @rg_locset_iff. Check @rg_locset_bij. Check @rg_locset_filter. Check @rg_bind_vars. Check @rg_bind_locs.
Check @rg_cenv_bij. Check @rg_cenv_insert. Check @expr_names_rg. Check @tenv_names_rg. Check @locset_names_rg.
Check @cenv_names_rg. Check @FreshCtx_rg. Check @InFieldLinks_rg. Check @InFieldLinks_rg_inv. Check @InSources_rg_inv.
Check @FieldChain_rg. Check @ChainRoot_rg.

(** def:aenv-renaming (the region part: region keys relabelled, families untouched) *)
Check rg_aenv. Check @rg_aenv_bij. Check @rg_aenv_bij'. Check @rg_aenv_insert. Check @rg_aenv_delete. Check @rg_aenv_proper.
Check @TyAt_rg. Check @Observe_rg. Check @ObsAt_rg. Check @PathsAt_rg. Check @DescAt_rg. Check @PathsReg_rg.
Check @a_start_rg. Check @a_point_rg. Check @a_desc_rg. Check @a_insert_rg. Check @a_remove_rg. Check @AEnvOcc_rg.

(** lem:subst-reg *)
Check JNOcc. Check RuleNOcc. Check LabNOcc. Check DerivFresh. Check @DerivFresh_node.
Check @ExpPrem_rg. Check @PatPrem_rg. Check @Rule_Var_rg. Check @Rule_ConcLoc_rg. Check @Rule_App_rg. Check @Rule_Data_rg.
Check @Rule_Let_rg. Check @Rule_Pattern_rg. Check @Rule_Case_rg. Check @Rule_Start_rg. Check @Rule_Tags_rg.
Check @Rule_Field_rg. Check @Rule_After_rg. Check @Rule_LetRegion_rg. Check NodesGood. Check ThetaRel. Check @theta_rel_child.
Check @TValid_rg. Check @fresh_nodes_good. Check @theta_ext_rel. Check @theta_fresh_nodes. Check @rename_reg_tree.
Check @lem_subst_reg. Check @subst_reg_pat. Check @subst_reg_shape. Check @label_at_rg. Check @label_at_rg_inv.
Check @IsNode_rg. Check @role_at_rg. Check @ClauseComplete_rg. Check @tconcl_rg.

(** lem:mustagree-rename *)
Check rg_block. Check rg_trace. Check TraceGood. Check @kproj_rg. Check @writes_rg. Check @first_read_rg. Check @erase_rg.
Check @own_block_rg. Check @letregion_of_rg. Check @OwnRead_rg. Check @OwnWrite_rg. Check Inv. Check @Inv_child.
Check @IsTrace_rg_1. Check @IsTrace_rg_2. Check @W_rg. Check @W_all_rg. Check @FirstRead_rg. Check @Asym_rg.
Check @MustAgree_rg. Check @trace_good. Check @W_good. Check @FirstRead_good. Check @MustAgree_good. Check @image_char.
Check @image_not_R. Check @no_event_at_R. Check @IsTrace_subst_reg. Check @W_subst_reg. Check @W_all_subst_reg_pointwise. Check @W_all_subst_reg.
Check @FirstRead_subst_reg. Check @MustAgree_subst_reg. Check @lem_mustagree_rename_region.
Check @lem_mustagree_rename_region_pat. Check @lem_mustagree_rename. Check @lem_mustagree_rename_pat.

(** lem:subst-val, the simultaneous form: a finite map applied by [vsub] to a typing tree *)
Check SValAt. Check SubRel. Check LocsIn. Check NoCap. Check VCap. Check @VCap_case. Check sjudg. Check srule. Check slab.
Check schild. Check stree. Check @stree_node. Check @tconcl_stree. Check @rlabel_stree. Check @srule_cases.
Check @SubRel_mono. Check @lookup_bind_vars_same. Check @LocsIn_insert. Check @LocsIn_bind. Check @SubRel_let.
Check @SubRel_pat. Check @FreeIn_var_val. Check @FreeIn_args. Check @pat_con_vsub. Check SI. Check @ExpPrem_s.
Check @PatPrem_s. Check @SI_ExpPrem. Check @SI_PatPrem. Check @lookup_stree_children. Check @TValid_stree.
Check @subtree_at_stree. Check @label_at_stree. Check @label_at_stree_inv. Check @IsNode_stree. Check @sjudg_exp.
Check @child_role_slab. Check @role_at_stree. Check @case_clauses_slab. Check @ClauseComplete_stree.
Check @rule_name_slab. Check @own_block_slab. Check @letregion_of_slab. Check @OwnRead_slab. Check @OwnWrite_slab.
Check @imap_single. Check @imap_pair. Check @leaf_rule_slab. Check @IsTrace_stree_fwd. Check @IsTrace_stree_bwd.
Check @IsTrace_stree. Check @W_stree. Check @FirstRead_stree. Check @map_fmap_list. Check @MustAgree_stree.
Check FVT. Check @FVT_ExpPrem. Check @FVT_PatPrem. Check @fv_typed. Check @sim_subst. Check BindersAvoid.
Check @lookup_delete_Some_inv. Check @lookup_foldr_delete_Some_inv. Check @VCap_of_avoid.

(** lem:rename-var *)
Check var_rename. Check @lem_rename_var. Check @ts_var_rename. Check @ren_loc_vars. Check @ren_lty_vars. Check @ren_le_vars.

(** lem:subst-val *)
Check is_y. Check tb. Check tval. Check ts. Check ts_pat. Check tsub_fresh. Check tsubst. Check ValAt. Check idx.
Check TsInv. Check @TsInv_sub. Check @typed_ts. Check @lem_subst_val. Check @lem_subst_val_any. Check @lookup_bind_vars_notin.
Check @lookup_bind_vars_map. Check @lookup_bind_vars_map_notin. Check @bind_vars_entries. Check @FreshCtx_tenv.
Check @Rule_App_env. Check @Rule_Data_env. Check @Rule_Start_env. Check @Rule_Tags_env. Check @Rule_Field_env.
Check @Rule_After_env. Check @Rule_LetRegion_env. Check @tsub_fresh_spec. Check @Typing_val_inv'.
Check @tb_inj. Check @tb_not_y. Check ArFree. Check StackOK. Check @stack_nonvar. Check @stack_bound. Check @stack_free.
Check @stack_not_y. Check SpecInv. Check @ts_casub. Check @ts_CaSubst. Check @tsubst_CaSubst. Check @tsubst_csub_alpha.
Check @tsubst_csub_avoiding_alpha. Check @ArFree_var. Check @typed_binders_fresh. Check @typed_ArFree.
Check @typed_tsubst_CaSubst. Check @Typing_let_inv. Check @dletval_typed.

(** lem:subst-fresh *)
Check RIn. Check RegsAt. Check @tree_regions. Check Scoped. Check @region_scope. Check @FreeIn_case_inv.
Check @TyAt_dom. Check @ObsAt_dom. Check @FreeIn_names. Check conv. Check psin. Check StackMaps. Check ReadOK.
Check @lookup_conv. Check @lookup_conv_var. Check Aligned. Check FR. Check @FR_push. Check @FR_drop.
Check @fr_binders_maps. Check @fr_binders_conv. Check @fr_inv. Check @freshen_inv.
Check IdAR. Check @ren_lookup_id. Check VSt. Check vsubj. Check vsubj_pat. Check vjudg. Check vlab. Check vchild.
Check csup. Check gomap. Check vt. Check @vt_node. Check fr_pats. Check @fr_case. Check @fr_let_inv.
Check @fr_letloc_inv. Check @fr_letregion_inv. Check @fr_case_inv. Check @fr_pat_inv. Check @fr_pats_lookup.
Check AlId. Check @fr_binders_snd. Check VInvE. Check VInv. Check @letloc_subj. Check @letregion_subj.
Check @TValid_vt. Check @vt_child_inv. Check @vt_nodes. Check @label_at_vt. Check @IsNode_vt. Check @role_at_vt.
Check @ClauseComplete_vt. Check rfwd. Check rbwd. Check @rfwd_on. Check @rfwd_off. Check @omap_align.
Check @names_map. Check @binders_names. Check BoundOut. Check @bound_regions_theta. Check sf_atoms. Check sf_regions.
Check subst_fresh_tree. Check @pick_fresh. Check @nodes_no_pick. Check @nodes_no_atom_pick. Check @nodes_theta_no_pick.
Check @aligned. Check @free_fixed. Check @freshen_renamed. Check @stage1_valid. Check @stage1_root.
Check @stage2_valid. Check @stage2_root. Check @stage3_inv. Check @subst_fresh. Check @subst_fresh_nodes.
Check SubjCorr. Check @subst_fresh_keyed. Check @g_fixed. Check SFScope. Check SFOutputs. Check SFRegs. Check SFLocs.
Check @lem_subst_fresh. Check @lem_subst_fresh_nodes. Check @lem_subst_fresh_keyed. Check @dapp_stage1_typed. Check @lem_subst_fresh_same_theta.

(** lem:sigma-split (items ss:wf and ss:inj; ss:carry below, conditional as stated) *)
Check @IsRelocation. Check @par_pos. Check @par_loc. Check @par_MA. Check @par_TA. Check @par_MR. Check @lm_lty.
Check @lm_le. Check @lm_val. Check @lm_expr. Check @lm_tenv. Check @lm_locset. Check @lty_locs. Check @le_locs.
Check @val_locs. Check @expr_locs. Check @tenv_locs. Check @CallNamed. Check @lm_val_ls. Check @lm_le_ls.
Check @lm_expr_ls. Check @lm_val_comp. Check @lm_le_comp. Check @lm_expr_comp. Check @lm_val_congr.
Check @lm_vals_congr. Check @lm_lty_congr. Check @lm_le_congr. Check @lm_expr_congr. Check @ls_atom_cases.
Check @ls_atom_not_root. Check @ls_atom_root. Check @par_relocation. Check @split_RR'. Check @comp_loc_off.
Check @comp_loc. Check @comp_pos_off. Check @comp_pos. Check @comp_expr. Check @comp_lty. Check @comp_tenv.
Check @comp_locset. Check @comp_expr_dom. Check @local_fixed. Check @comp_fails_at_out. Check @sout_inj.
Check @sout_pos_inj. Check @call_split_hyps. Check @elem_of_ar. Check @names_split. Check @RenSorts.
Check @RenSorts_cons. Check @RenSorts_app. Check @ren_lookup_cases. Check @ren_lookup_sort. Check @ren_lookup_cons.
Check @ren_lookup_app. Check @binder_pairs_sorts. Check @binder_pairs_keys. Check @binder_pairs_has.
Check @ren_atom_name. Check @ren_region_name. Check @RenOf. Check @ren_loc_names. Check @ren_lty_names.
Check @ren_val_names. Check @ren_le_names. Check @ren_list_names. Check @fr_names. Check @freshen_binders. Check @tenv_names_insert.
Check @locset_names_union_singleton. Check @locset_names_mono. Check @obs_region. Check @obs_loc_names.
Check @optrel_start_occ_g. Check @optrel_insert_occ_g. Check @scope_case_pat. Check @locset_names_sub. Check @FS.
Check @val_static. Check @static_back. Check @free_static. Check @QName. Check @loc_root_qname. Check @arg_qname.
Check @res_qname. Check @fun_inputs_names. Check @expr_locs_names. Check @call_census. Check @call_census_locs.
Check @call_separation. Check @lem_sigma_split_core. Check @lem_sigma_split. Check @pat_locs. Check @lm_pat.

(** lem:sigma-split, item ss:carry, the σ_par step: typing transport under a relocation *)
Check @rl_tyctx. Check @rl_ej. Check @rl_pj. Check @rl_judg. Check @rl_rule. Check @rl_lab. Check @rl_tree.
Check @ll_atoms. Check @ll_atoms_pat. Check @pb_atoms. Check @pb_atoms_pat. Check @region_binders.
Check @region_binders_pat. Check @RelTy. Check @Fixed. Check @AUnmoved. Check @RelIn. Check @RelOut.
Check @RelBound. Check @RelSubj. Check @RelSubjPat. Check @JRelInv. Check @JRelOut.
Check @fixed_eq. Check @lm_tenv_insert. Check @lm_tenv_lookup. Check @lm_locset_elem. Check @lm_locset_union_singleton.
Check @lm_locset_fixed_elem. Check @rl_atom_cases. Check @rl_atom_back. Check @rl_region_back. Check @FreshCtx_atom_rl.
Check @FreshCtx_region_rl. Check @res_ne_rl. Check @TyAt_rl. Check @RelTy_extend. Check @AUnmoved_proper.
Check @AUnmoved_insert. Check @AUnmoved_delete. Check @rl_tree_node. Check @tconcl_rl. Check @ExpPrem_rl.
Check @PatPrem_rl. Check @lm_lty_fixed. Check @RelIn_A. Check @RelIn_eq. Check @RelOut_eq. Check @AUnmoved_start.
Check @AUnmoved_desc. Check @AUnmoved_point. Check @AUnmoved_insert_opt. Check @obs_unmoved. Check @obs_fixed.
Check @lm_bind_vars. Check @lm_bind_locs. Check @fixed_id. Check @SO_val. Check @prem_inv. Check @prem_inv_pat.
Check @prem_out. Check @prem_out_pat. Check @Rule_App_rl. Check @Rule_Data_rl. Check @fresh_locset_atom.
Check @bind_locs_cases. Check @binder_atom_eq. Check @rl_binder. Check @RI_bind. Check @pat_con_rl. Check @SO_pats.
Check @prem_inv_gen. Check @RI_letloc. Check @SO_letloc. Check @relocate. Check @rule_name_rl. Check @child_role_rl.
Check @judg_theta_rl. Check @role_at_rl. Check @case_clauses_rl. Check @ClauseComplete_rl. Check @relocate_nodes.
Check @relocate_exp. Check @region_binders_lm. Check @binders_lm. Check @ll_pb_binders. Check @region_binders_names.
Check @ll_pb_NoDup. Check @ll_pb_binder. Check @par_MA_dec. Check @par_MR_dec. Check @par_RelTy. Check @val_TyAt.
Check @app_args_TyAt. Check @call_root_agree. Check @res_quant. Check @out_none. Check @res_ne_out. Check @par_reloc.
Check @out_fixed. Check @lso_cases. Check @image_RelIn. Check @sigma_par_carry. Check @sigma_par_result.
Check @pick_fresh_fd. Check @pick_fresh_locs. Check @quant_scheme_names. Check @sigma_par_carry_call.
Check @ArgPrems. Check @ArgPrems_TyAt. Check @SchemeAgree. Check @lem_sigma_split_carry. Check @lem_sigma_split_all.

(** lem:pair-conditions (census), lem:family-retired; the output pending set of a declaration body (lem:preservation-ap, N_b' = ∅) *)
Check @atoms_of_app. Check @ab_let. Check @ab_letloc. Check @ab_letregion. Check @ab_case. Check @abp_clause.
Check @abp_case_sub. Check @abp_case_NoDup. Check @Census. Check @prem_census. Check @prem_census_pat.
Check @pending_census. Check @FamMem. Check @FamClosed. Check @fc_same. Check @fc_diff. Check @fam_below. Check @pos_eq.
Check @sub_closed. Check @FC. Check @prem_fc. Check @prem_fc_pat. Check @fc_eqN. Check @fam_closed. Check @FC_exp.
Check @lem_family_retired. Check @tags_sub_closed. Check @BNP. Check @fresh_notin. Check @prem_bnp. Check @prem_bnp_pat.
Check @letloc_cont. Check @census_at. Check @bound_not_pending. Check @BNP_exp. Check @fun_body_pending_empty.

(** lem:preservation-ap, Freshening: lem:subst-fresh discharged at a call *)
Check @sb_body_atoms. Check @sb_body_regions. Check @body_binder_not_scheme. Check @qname_scheme. Check @scheme_fundecls.
Check @fun_ctx_locs. Check @body_out_names. Check @call_fresh_hyps_at. Check @call_fresh_hyps. Check @call_fresh_body_at.
Check @call_fresh_body.
Check @JudgEq_exp_inv. Check @call_fresh_body_exact.

(** lem:function-result-root-pending *)
Check @RootWit. Check @loc_eta. Check @ext_ne. Check @RW. Check @not_pending_out. Check @prem_rw. Check @prem_rw_pat.
Check @rw_mono. Check @root_wit. Check @AfterViol. Check @OUT. Check @val_leaf. Check @label_at_cons. Check @prem_out_rw.
Check @prem_out_rw_pat. Check @wit_of_violation. Check @exists_at_root. Check @after_root_of_out.
Check @function_result_root_pending. Check @atoms_of_elem. Check @res_quant_name. Check @lem_function_result_root_pending.

(** lem:preservation-ap, D-App's preparation stages: no start at the formal result region; lem:subst-loc's seven
    conditions at a call; D₂ (lem:subst-loc) and D₃ (lem:sigma-split, ss:carry) at the step *)
Check @unst_eq. Check @unst_insert_started. Check @unst_start. Check @unst_desc. Check @unst_point. Check @unst_insert.
Check @US. Check @prem_us. Check @prem_us_pat. Check @unstarted_out. Check @SB. Check @prem_sb. Check @prem_sb_pat.
Check @us_exp. Check @start_bound. Check @start_sub_bound. Check @started_only_no_unstarted.
Check @FunctionLookup_unique. Check @freshen_names. Check @started_only_started. Check @qname_not_sup.
Check @subst_loc_conditions. Check @call_stage_dapp. Check @call_stage_at. Check @call_stage.

(** lem:preservation-ap, D-App's argument stage on the location-substituted body *)
Check arg_env. Check @arg_env_lookup. Check @val_SValAt. Check @app_arg_SValAt. Check @app_arity.
Check @list_to_map_zip_inv. Check @list_to_map_zip_lookup. Check @vec_subst_inv. Check @dapp_sigma_root.
Check @binders_ls_var. Check @call_arity. Check @Γσ_lookup. Check @Γσ_lookup_inv. Check @call_SubRel.
Check @arg_env_LocsIn. Check @arg_env_args. Check @call_BindersAvoid. Check @arg_stage_dapp. Check @arg_stage_at.
Check @arg_stage_caller.

(** def:consumed-locations *)
Check @node_consumed. Check @consumed. Check @consumed_val. Check @union_list_empty. Check @consumed_App.
Check @node_consumed_Data. Check @consumed_occurrences. Check @consumed_subtree. Check @consumed_wk.

(** def:avoids, at map entries and set members *)
Check @Avd. Check @AvdE.

(** lem:weaken-gs, lem:weaken-u, lem:weaken-c (one node-local transform; the three source statements) *)
Check @Wk. Check @wk_ty. Check @wk_al. Check @wk_judg. Check @wk_rule. Check @wk_lab. Check @wk_tree.
Check @wk_tree_node. Check @tconcl_wk. Check @NoAdv. Check @NoPred. Check @NodeCOK. Check @CRootOK.
Check @AvdAll. Check @WIJ. Check @WI. Check @AvdAll_mono. Check @bind_vars_union. Check @bind_vars_None.
Check @wk_ty_let. Check @wk_ty_pat. Check @wk_ty_loc. Check @AlCtxEq_wk. Check @ExpPrem_wk.
Check @PatPrem_wk. Check @WIJ_ExpPrem. Check @WIJ_PatPrem. Check @consumed_child. Check @CRootOK_child.
Check @CRootOK_root. Check @WI_child. Check @FreshCtx_wk. Check @FreshCtx_wk_bind. Check @InFieldLinks_wk.
Check @InSources_wk. Check @ChainRoot_wk. Check @FieldChain_wk. Check @notK_of_consumed.
Check @loc_names_region. Check @TValid_wk. Check @label_at_wk. Check @IsNode_wk. Check @child_role_wk.
Check @role_at_wk. Check @case_clauses_wk. Check @ClauseComplete_wk. Check @node_consumed_wk.
Check @rule_name_wk. Check @own_block_wk. Check @letregion_of_wk. Check @IsTrace_wk. Check @W_wk.
Check @map_fmap_l. Check @MustAgree_wk. Check @JC. Check @JC_ExpPrem. Check @JC_PatPrem. Check @child_cenv.
Check @cenv_grows. Check @weaken_all. Check @wk_al_empty. Check @CRootOK_empty.
Check @lem_weaken_gs_strong. Check @lem_weaken_gs. Check @lem_weaken_u. Check @lem_weaken_c.
Check @NodeCOK_root. Check @NoAdv_mono. Check @NoPred_mono. Check @CRootOK_of_root. Check @lem_weaken_c_src.
Check @CRootOK_inert.

(** lem:preservation-ap, the reconstruction pipeline toward the caller's contexts *)
Check @val_loc_in. Check @app_arg_in. Check @reconstruct_dapp.

(** lem:preservation-ap, the consumption census (Lean [HasType.gcensus]) *)
Check @GInvC. Check @GInvAN. Check @GKeys. Check @CensusPre. Check @CensusPost. Check @GExt. Check @GExtP.
Check @GExtP_of. Check @GNoLink. Check @GNoSrc. Check @Observe_ext. Check @obs_insert_started.
Check @obs_of_entry. Check @opt_rel_some_inv. Check @obs_start. Check @obs_point. Check @obs_desc_full.
Check @obs_desc. Check @obs_insert. Check @NoAdv_of. Check @NoPred_of. Check @GInvC_insert. Check @GInvAN_proper.
Check @GInvAN_letloc. Check @ChainRoot_in. Check @census_node. Check @CensusPre_ExpPrem. Check @CensusPre_PatPrem.
Check @GKeys_insert. Check @CensusPost_ExpPrem. Check @CensusPost_PatPrem. Check @GInvAN_AlCtxEq. Check @CGoal.
Check @census. Check @census_G. Check @census_B.

(** lem:preservation-ap, the census at D-App: the normalized synthesized state, the census on D₃, the U
    obligation reduced to the output-family exclusion, configuration-side freshness *)
Check @OutFam. Check @StartedOnly_lookup. Check @boot_aenv. Check @boot_obs. Check @boot_obs_undef.
Check @boot_pending. Check @le_source_names. Check @CallG. Check @CallGK. Check @CallGP. Check @outfam_extend.
Check @callG_ext. Check @callG_extP. Check @callG_nolink. Check @callG_nosrc. Check @call_census_core.
Check @ls_loc_atom_not_root. Check @dapp_state. Check @dapp_census. Check @U_not_bound.
Check @call_U_reduce. Check @reconstruct_dapp_census. Check @binders_ls. Check @NVar_not_loc_names.
Check @NVar_not_locset_names. Check @NVar_not_cenv_names. Check @dapp_binders_fresh. Check @cfg_call_disjoint_hyp.
Check @reconstruct_dapp_cfg. Check @locset_names_singleton. Check @locset_names_empty.
Check @cenv_names_singleton.

(** lem:claim-removal-branch (boundary sets, one edge of the flow graph, branches; both alternatives and the domain form) *)
Check @nodeJ. Check @side_ctx. Check @BU. Check @BN. Check @BOcc. Check @nodeJ_at. Check @nodeJ_child.
Check @BU_at. Check @BN_at. Check @BOcc_at. Check @JStat_exp. Check @BU_occ. Check @Consumes. Check @Masks.
Check @IsExpOrPat_of_HasBnd. Check @AlCtxEq_U. Check @AlCtxEq_N. Check @leaf_U. Check @JStat_of_ExpOrPat.
Check @BU_child. Check @BN_child. Check @HasBnd_JStat. Check @Gen_U_step. Check @ExpPrem_judg_theta.
Check @PatPrem_judg_theta. Check @child_theta_sub. Check @theta_grows. Check @nodeJ_theta. Check @Flow_rank.
Check @Flow_rank_lt. Check @Flow_of_Gen. Check @Flow_Gen_r. Check @list_argmax. Check @list_argmin.
Check @branch_mem. Check @branch_pred. Check @HasBnd_unlift. Check @sandwich_at. Check @branch_root_out.
Check @branch_in_mem. Check @branch_out_mem. Check @rname_Consumes. Check @Gen_from_in_data. Check @ConsumesOn.
Check @MasksOn. Check @first_loss. Check @lem_claim_removal_branch. Check @Masks_region.
Check @ExpClause_ExpOrPat. Check @lem_claim_removal_branch_dom.

(** lem:nonreintro (with the pending-set edge step, lem:nursery (1) with lem:pinned) *)
Check @LetlocAt. Check @LetlocAt_of. Check @Gen_N_step. Check @nonreintro_core. Check @lem_nonreintro.
Check @pending_back.

(** cor:claim-removal-reader-first *)
Check @cor_claim_removal_reader_first.

(** cor:claim-removal-nominated *)
Check @IntroAt. Check @IntroAt_out. Check @cor_claim_removal_nominated.

(** cor:claim-removal-first *)
Check @cor_claim_removal_first.

(** lem:cenv (rule by rule; along a derivation, with the enclosing binders' addresses) *)
Check @letloc_entry. Check @pass_C. Check @nodeC. Check @LetlocAt_entry. Check @fresh_cenv_key.
Check @letloc_entry_fresh. Check @cenv_child. Check @cenv_fundef. Check @cenv_program. Check @nodeC_nil.
Check @nodeC_cons. Check @entry_LetlocAt. Check @JC_JStat. Check @letloc_one_child. Check @pass_C_keeps.
Check @cenv_mono. Check @cenv_decomp. Check @lem_cenv. Check @letloc_not_rootC. Check @root_entry.

(** lem:claim-site *)
Check @bounded_ex_dec. Check @list_ex_dec. Check @lem_claim_site. Check @lem_claim_site_src.

(** lem:call-disjoint *)
Check @rtc_first_entry. Check @HasBnd_nonval. Check @rtc_stays. Check @chain_down. Check @JC_of_ExpClause.
Check @nodeC_of_nodeJ. Check @data_label. Check @call_disjoint_core. Check @CallDisjoint. Check @BU_root_out.
Check @lem_call_disjoint_core. Check @lem_call_disjoint.

(** lem:preservation-ap, the reconstruction with the output-family exclusion discharged *)
Check @exclusion_of_enclosing. Check @reconstruct_dapp_enclosed. Check @reconstruct_dapp_cfg_disjoint.

(** lem:preservation-ap, D-App's trace transport: symbolic traces under a position map, keyed correspondence (Lean TraceKeys.lean) *)
Check @BlockMap. Check @TraceMap. Check @InjOn. Check @BKey. Check @TrKey. Check @ev_map. Check @TrKey_nil.
Check @TrKey_cons. Check @TrKey_app. Check @erase_unfold. Check @TrKey_erase. Check @kproj_elem. Check @writes_iff.
Check @writes_key. Check @first_read_key. Check @BKey_map. Check @TrKey_map. Check @BRead_map. Check @writes_map.
Check @block_kproj_map. Check @block_kproj_off. Check @kproj_map. Check @kproj_off. Check @first_read_map.
Check @first_read_off. Check @erase_map. Check @TraceMap_compose. Check @TraceMap_ext. Check @TraceMap_id_iff.
Check @TE_refl. Check @TE_sym. Check @TE_trans. Check @writes_TE. Check @TraceMap_eq_l. Check @TraceMap_eq_r.
Check @rtree_rel_addr. Check @OwnKey. Check @TKey. Check @TKey_root. Check @TKey_child. Check @TKey_inv.
Check @TKey_subtree. Check @IsTrace_keys. Check @IsTrace_leaf_inv. Check @IsTrace_prefix_inv. Check @IsTrace_let_inv.
Check @W_TKey. Check @FirstRead_TKey. Check @mas_lookup. Check @MustAgree_TKey. Check @LabMap. Check @ErasureCompat.
Check @KCorr. Check @OwnKey_map. Check @OwnRead_map. Check @OwnWrite_map. Check @TKey_kc. Check @KCorr_tmap.
Check @KCorr_subtree. Check @InjOn_subtree. Check @InjOn_child. Check @IsTrace_kc_1. Check @IsTrace_kc_2. Check @W_kc.
Check @trace_inj. Check @FirstRead_kc. Check @W_all_kc_back. Check @W_all_kc. Check @MustAgree_kc. Check @kc_at.
Check @kc_off. Check @NodeKeeps. Check @KCorr_keeps. Check @keeps_traces.

(** lem:preservation-ap, where trace keys stand: the allocation domain (the Agreement paragraph) *)
Check @TrKey_one. Check @TrKey_two. Check @desc_set_region. Check @region_set_region. Check @obs_dom. Check @eq_dom.
Check @own_key_dom. Check @letregion_valid. Check @inward_dom. Check @jin_avoid. Check @TKey_avoid.
Check @trace_keys_dom. Check @W_dom. Check @FirstRead_dom. Check @MustAgree_dom.

(** lem:preservation-ap, trace transport stage 1: the body to its exact Freshen output *)
Check @ehead. Check @fr_head. Check @vsubj_head. Check @vlab_keeps. Check @vt_keeps. Check @subtree_rg_inv.
Check @fr_defined. Check @fr_inv. Check @fr_keeps. Check @freshen_moves. Check @fr_dom_fixed. Check @fr_pos_fixed.
Check @fr_pos_back. Check @fr_root_in. Check @fr_trace_fixed. Check @freshen_root.

(** lem:preservation-ap, trace transport stage 2: σ_out (Lean lem_subst_loc_keys, ap_stage_out) *)
Check @SlNode. Check @desc_set_sl. Check @region_set_sl. Check @rule_name_sl_lab. Check @letregion_of_sl.
Check @start_region_ne. Check @own_block_sl. Check @erasure_sl. Check @sl_nodes. Check @kc_sl. Check @TKey_off.
Check @inj_sl. Check @traces_exist. Check @trace_subst_loc. Check @trace_subst_loc_at.

(** lem:preservation-ap, trace transport stage 3: σ_par (Lean ap_stage_par) *)
Check @letregion_of_rl. Check @own_block_rl. Check @rl_keeps. Check @trace_relocate. Check @trace_relocate_at.
Check @par_loc_pos. Check @ls_pos_quant. Check @quant_arg_region.

(** lem:preservation-ap, trace transport stages 4 and 5 and the chain (Lean ap_chain_sigma) *)
Check @wk_stree_traces. Check @SubstLeaf. Check @stree_rel. Check @wk_rel. Check @started_only_none.
Check @started_only_dom. Check @res_in_quant. Check @dapp_trace_chain.

(** lem:preservation-ap, the reconstruction at a full well-formed configuration *)
Check @params_scheme_names. Check @fundef_cc. Check @scheme_agree_of_frame. Check @cfg_frame. Check @cfg_fun_trees.
Check @cfg_fun_world. Check @cfg_scheme_agree. Check @dapp_step_inv. Check @reconstruct_dapp_cfgwf.

(** lem:transport, the contract: restrictions, agreement, avoidance, the output relation, the label relation *)
Check @nn_lem. Check @dec_by_cases. Check @NodeSub. Check @NodeReq. Check @NodeOcc. Check @NodeAbs. Check @AtNode.
Check @Subtracted. Check @Required. Check @Occupied. Check @Absent. Check @AtNode_root. Check @AtNode_child.
Check @labels. Check @label_at_labels. Check @AtNode_labels. Check @cc_of_labels. Check @jbinders. Check @obs_names.
Check @Agree. Check @TAvoid. Check @DAvoid. Check @TOut. Check @Agree_mono. Check @TAvoid_mono. Check @DAvoid_mono.
Check @TAvoid_proper. Check @Agree_proper. Check @TrCtx. Check @TrRule. Check @TrJ. Check @TrLab. Check @TrRule_name.
Check @TrJ_theta. Check @TrLab_own. Check @TrLab_letregion. Check @TrLab_keeps. Check @TrLab_case_clauses.
Check @TrLab_child_role. Check @TrLab_label_at. Check @TrLab_label_at_back. Check @TrLab_cc. Check @TrLab_role.
Check @TrLab_traces. Check @Obs_eq_dec. Check @obs_at_spec. Check @obs_at_started. Check @obs_at_unstarted.
Check @W_leaf. Check @W_prefix. Check @W_pattern. Check @W_letregion_iff. Check @W_let. Check @W_case.
Check @nn_forall_list. Check @own_read_defined. Check @W_out_defined. Check @not_W_silent. Check @jout_of_jin.
Check @prefix_defined. Check @MustAgree_defined. Check @AEnvEq_of_obs. Check @AFresh_transport.
Check @Fresh_locset_transport. Check @FreshCtx_transport. Check @DAvoid_atom. Check @DAvoid_region.
Check @avoid_by_cases. Check @TOut_proper. Check @step_agree. Check @step_avoid. Check @step_out. Check @let_agree.
Check @let_avoid. Check @let_out. Check @case_obs.

(** lem:transport *)
Check @TDelta. Check @TDelta_child. Check @TDelta_root. Check @TGoal. Check @tr_concl_exp. Check @tr_concl_pat.
Check @tr_root. Check @val_transport. Check @vals_transport. Check @obsat_tr. Check @tr_value. Check @tr_app.
Check @tr_data. Check @prefix_mustagree. Check @prefix_ownread. Check @prefix_hyps. Check @prefix_out.
Check @key_insert. Check @start_key. Check @desc_key. Check @point_key. Check @point_own'. Check @point_off'.
Check @TrCtx_out. Check @tr_start. Check @tr_tags. Check @tr_field. Check @tr_after. Check @tr_pattern.
Check @tr_let. Check @binders_clause. Check @tr_case. Check @tr_letregion. Check @transport_tree.
Check @transport_core. Check @transport_core_pat. Check @lem_transport. Check @transport_out_unique.
Check @lem_transport_shape. Check @restr_own_key. Check @restrictions_off_domain. Check @Agree_extend.
Check @TAvoid_extend.

(** def:call-output-bounds *)
Check @OutIdx. Check @OutDefined. Check @WrittenIndexBound. Check @PendingSeparation. Check @AllocEntry.
Check @OutIdx_functional. Check @OutIdx_nil. Check @wib_iff. Check @wib_iff_defined. Check @call_out_cursor.
Check @OutDefined_of_cursor.

(** lem:call-safety *)
Check @lookup_last. Check @FieldPosChain_ends. Check @call_safety_core. Check @lem_call_safety. Check @call_safety_cfg.

(** lem:call-safety-b *)
Check @call_safety_b_core. Check @lem_call_safety_b.

(** lem:front-witness *)
Check @AllocWF_entry. Check @front_at_entry_core. Check @Observe_prefix. Check @front_witness_exact.
Check @lem_front_witness. Check @front_witness_cfg. Check @front_witness_some. Check @front_witness_some_nursery.

(** lem:chain-dense *)
Check @ChainShape. Check @chain_dense_defined. Check @chain_dense_core. Check @lem_chain_dense.

(** lem:root-atom-unbound, binder scope over the source subject (address-based occurrences) *)
Check @Subj. Check @jsubj. Check @s_names. Check @s_binders. Check @s_scope. Check @s_own. Check @SubChild.
Check @scope_elem_of_ar. Check @ar_nil_false. Check @ar_app. Check @mjoin_map_elem. Check @mjoin_map_inv.
Check @mjoin_fmap_elem. Check @val_binders_nil. Check @subj_sub_names. Check @sub_binders. Check @scope_pats.
Check @sub_scope. Check @sub_sibling. Check @own_names_sub. Check @own_child. Check @letloc_binder_names.
Check @letloc_binder_binders. Check @letloc_not_own. Check @letloc_not_rebound. Check @child_subject.
Check @desc_subject. Check @own_names. Check @letloc_entry_subj. Check @desc_binder. Check @scope_own.
Check @letloc_unique.

(** lem:root-atom-unbound *)
Check @le_source_loc_names. Check @ChainRoot_source. Check @letloc_bind_entry. Check @cenv_names_mono.
Check @NLossAt. Check @nodeC_label. Check @Gen_N_loss. Check @Gen_U_gain. Check @Binds. Check @FreeAtom.
Check @FreeAtom_intro. Check @binder_input. Check @inside_absurd. Check @root_expclause. Check @root_subj.
Check @root_C. Check @own_absurd. Check @rootC_absurd. Check @keyed_absurd. Check @named_absurd. Check @to_binder.
Check @flow_of_path. Check @rootN_free. Check @rootU_free. Check @rootC_free. Check @free_pending_root.
Check @free_not_reenter. Check @lem_root_atom_unbound.

(** lem:claim-descends *)
Check @DataNode. Check @ChainConsumes. Check @FieldConsumes. Check @consumes_data. Check @free_key_root.
Check @source_free. Check @chain_step. Check @DestAt. Check @FirstAfter. Check @DescendsWith. Check @DestAt_IntroAt.
Check @DestAt_TyAt. Check @branch_BndIn. Check @observe_path. Check @descends_core. Check @claim_descends_sequence.

(** lem:claim-ascent *)
Check @DescendsWith_idx_le. Check @sites_exclusive. Check @ascent_core. Check @lem_claim_ascent.

(** lem:constructor-nursery-clear *)
Check @constructor_removes_family. Check @lem_constructor_nursery_clear.

(** def:aenv-replacement, lem:entry-follows *)
Check @BA. Check @BA_at. Check @BA_child. Check @DeepRep. Check @RepBy. Check @AReplaces. Check @AReplStar.
Check @StepFacts. Check @Observe_theta. Check @Observe_theta_sub. Check @Observe_loc_started. Check @Observe_loc_pos.
Check @opt_rel_Some_r. Check @AEnvEq_sym. Check @desc_obs. Check @point_obs. Check @DescAt_extend. Check @pass_obs.
Check @data_step. Check @tags_step. Check @after_step. Check @field_step. Check @AlCtxEq_A. Check @Gen_A_step.
Check @EntryStep. Check @EntryStep_AReplaces. Check @ObsAt_loc_pos. Check @lem_entry_follows_core.
Check @lem_entry_follows.

(** lem:chain-forward *)
Check @PathOf_transfer. Check @root_at_of_proj. Check @proj_one. Check @succ_index_le. Check @Pred_defined.
Check @chain_links_defined. Check @lem_chain_forward.

(** lem:field-projection *)
Check @proj_preserved. Check @MRes_child. Check @lem_field_projection.

(** lem:live-prefix *)
Check @ChainRoot_not_field. Check @letloc_field_obs. Check @LetlocAt_of_label. Check @nodeJ_label.
Check @lp_ExpClause. Check @lp_IsExpOrPat. Check @lp_theta. Check @lp_JC. Check @lp_BA. Check @live_prefix_core.
Check @ChainRoot_seq. Check @lem_live_prefix.

(** lem:claim-descends, with its closing consequences *)
Check @descends_closing. Check @lem_claim_descends.

(** lem:claim-below, the proof's local relation C_D and its reachability *)
Check @UC. Check @USucc. Check @UReach. Check @RootReach. Check @Pred_of_source. Check @Pred_entry.
Check @RootReach_pos. Check @key_in_names. Check @UC_functional. Check @UC_root_of_free. Check @UC_of_letloc.
Check @cb_JC. Check @UReach_step. Check @data_chain_reach. Check @UReach_root. Check @RootReach_index_le.
Check @rb_JC. Check @rb_E. Check @rb_s. Check @back_at. Check @back_deep. Check @app_out_free. Check @reach_back.
Check @Gen_into_app_out. Check @value_TyAt. Check @pos_eta. Check @TyAt_theta.

(** lem:claim-below *)
Check @cb_E. Check @cb_EP. Check @cb_theta. Check @cb_BA. Check @cb_BN. Check @claim_below_core.
Check @lem_claim_below.

(** lem:claim-below at a configuration's call node *)
Check @observe_region_root. Check @claim_below_cfg.

(** def:readdepth, lem:read-address (on traversal trees) *)
Check @root_cell. Check @UseAt. Check @ReadAt. Check @UseAt_occ. Check @ReadAt_reads. Check @root_read.
Check @UseAt_pos. Check @lem_read_address.

(** lem:deep-extent *)
Check @ReadAt_fac. Check @ReadAt_self. Check @ReadAt_node_inv. Check @abut_mem. Check @abut_mono. Check @DeepS.
Check @valid_sorts. Check @root_at_of_IsCursor. Check @deep_core. Check @lem_deep_extent. Check @read_address_not_root.

(** lem:max-stamp *)
Check @Violating. Check @viol_stamp. Check @viol_stamp_dec. Check @greatest_below. Check @max_violating.
Check @root_cell_concl. Check @Stamp_written. Check @written_Stamp. Check @MemBoundary_cursor. Check @max_stamp_core.
Check @lem_max_stamp.

(** lem:parta-shapes *)
Check @OutIdx_of_res. Check @res_of_OutIdx. Check @lem_parta_shapes.

(** lem:parta, and its configuration corollary at the call node *)
Check @app_facts. Check @lem_parta. Check @parta_cfg.

(** lem:preservation-ap's call facts (Lean's [ApSetup]), constructed at a configuration call *)
Check @ApSetup. Check @as_wf. Check @as_log. Check @as_M. Check @as_sort. Check @as_swf. Check @as_N.
Check @as_obs. Check @as_T. Check @as_link. Check @as_links. Check @as_others. Check @as_parta. Check @as_Uout.
Check @as_cb. Check @ap_setup_cfg.

(** lem:preservation-ap's store half: def:allocwf and def:storewf at the replacement state *)
Check @MemBoundary_cong. Check @Front_cong. Check @rep_lout_eta. Check @rep_fam_iff. Check @rep_memF.
Check @rep_resF. Check @rep_below. Check @rep_below_written. Check @rep_nf. Check @rep_sole. Check @rep_mem_off.
Check @rep_mem_at_out. Check @rep_obs. Check @rep_typeAt_below. Check @rep_TyAt_below. Check @rep_unstarted.
Check @rep_allocwf. Check @rep_pair. Check @rep_obs_cases. Check @rep_root_below. Check @rep_storewf.

(** D-App: the transported reduct's replacement input state is allocation/store well-formed *)
Check @dapp_replacement_storewf.

(** def:singlybound's main-expression scope through D-App's three stages *)
Check @fr_free. Check @fr_names_bound. Check @NoDup_mjoin_disj. Check @FreeIn_case_pat. Check @elem_of_mjoin_lookup.
Check @fr_scope. Check @sites_binders. Check @others_inv. Check @bs_names_but_inv. Check @ScopeDisc_MainScope.
Check @ScopeDisc_MainScope_main. Check @mjoin_map_names. Check @lm_lty_names. Check @lm_val_names. Check @lm_le_names.
Check @lm_names. Check @lm_binders. Check @lm_scope. Check @SubNamed. Check @SubNamed_delete. Check @SubNamed_foldr.
Check @sv_names. Check @vsub_names. Check @vsub_scope.

(** D-App: the exact reduct's scope, binders and names *)
Check @pick_trans. Check @pick_not_expr. Check @pick_not_redex. Check @pick_not_fd. Check @pick_not_menv.
Check @pick_region. Check @fundecl_names_sub. Check @body_names_fd. Check @ls_loc_names. Check @ls_loc_root_target.
Check @vsub_SubNamed_args. Check @reduct_scope_core.

(** lem:preservation-ap, item rp:singly: def:singlybound for the reduct, isolated and in context *)
Check @atoms_of_NoDup. Check @regions_of_NoDup. Check @atoms_of_perm. Check @regions_of_perm. Check @fill_names_inv.
Check @fill_binders_perm. Check @elem_of_fill_binders. Check @ScopeDisc_fill_replace. Check @quant_names_fd.
Check @DeclScope_replace. Check @SinglyBound_replace. Check @SinglyBound_fill_inner. Check @MDef_names. Check @dapp_singly.

(** lem:preservation-ap, item rp:invariant's adequacy: the exact reduct and the replacement frame *)
Check @DeclN. Check @AdqHypN. Check @DeclN_sub. Check @loc_region_name. Check @LocAdq_of_TyAtN. Check @LocAdq_of_ObsN.
Check @LtyAdq_of_cohN. Check @ValAdq_of_kidN. Check @typed_adequate_names. Check @lr_vsub. Check @lr_lm. Check @lr_fr.
Check @lr_reduct. Check @call_aenv_occ. Check @cfg_coherent_ctx. Check @adequate_replace. Check @ExprAdq_fill_replace.

(** lem:preservation-ap: the reduct-side invariant facts at a configuration (not the reduct package) *)
Check @replacement_storewf_at. Check @grounded_replace. Check @discharge_replacement. Check @root_output_atom.
Check @call_names_menv. Check @static_replacement. Check @dapp_reduct_facts.

(** def:reduct-package and the definitions it reads (def:pending-update, def:writes-forward,
    def:local-provenance, def:construction-ancestry, rp:aenv's relations) *)
Check @ObsEq. Check @AgreeAt. Check @InCone. Check @InConeProper. Check @ConeInv. Check @ConstrAncestor.
Check @WritesForward. Check @PendRow. Check @PendUp. Check @AtomLocal. Check @RegionLocal. Check @LocLocal.
Check @LocallyProvided. Check @Renaming. Check @ren_id. Check @StepData. Check @ReductPackageAt. Check @ReductPackage.

(** lem:unkeyed-pending, items up:stuck and up:keyed; cor:unkeyed-not-settled; cor:rooted-nursery-keyed's
    first inclusion at a configuration's root *)
Check @jinN. Check @joutN. Check @unkeyed_eq. Check @unkeyed_dom. Check @Observe_keyed. Check @loc_in_names_region.
Check @unkeyed_stuck. Check @cor_unkeyed_not_settled. Check @cfg_pending_keyed.
Check @keyed_eq. Check @keyed_dom. Check @unkeyed_keyed.

(** lem:preservation-ap: D-App's reduct package at a configuration call *)
Check @dapp_sd. Check @obs_eq_of. Check @obs_at_proper. Check @InCone_desc. Check @obs_defined. Check @dapp_B_in.
Check @dapp_B_out. Check @dapp_Ac_obs. Check @dapp_A0_at_out. Check @dapp_lout_in_cone. Check @dapp_lout_eta'. Check @dapp_cone_proper_inv.
Check @dapp_No_off_cone. Check @dapp_lout_in_F. Check @dapp_agree_pending. Check @dapp_agree_roots. Check @dapp_entry_names.
Check @dapp_cone_clause. Check @dapp_cone_inv. Check @dapp_keys_A1. Check @dapp_keys_B. Check @dapp_keys_Ac. Check @dapp_diff_in_cone.
Check @dapp_local_aenv. Check @call_out_names. Check @dapp_package_cfg.

(** lem:strengthen-a: removing unused unstarted keys from every allocation environment of a derivation *)
Check @a_drop. Check @a_drop_lookup. Check @a_drop_in. Check @a_drop_out. Check @a_drop_empty. Check @a_drop_singleton.
Check @a_drop_drop. Check @AEnvEq_drop. Check @a_drop_insert. Check @a_drop_delete. Check @opt_rel_drop. Check @AFresh_drop.
Check @Observe_drop. Check @a_start_drop. Check @a_point_drop. Check @a_desc_drop. Check @a_insert_drop.
Check @rs_al. Check @rs_judg. Check @rs_rule. Check @rs_lab. Check @rs_tree. Check @rs_tree_node. Check @tconcl_rs.
Check @AlCtxEq_rs. Check @JudgEq_rs. Check @LabelEq_rs. Check @rs_tree_proper. Check @rs_tree_comp. Check @AlCtxEq_drop_empty.
Check @rs_tree_empty. Check @label_at_rs. Check @subtree_at_rs. Check @child_role_rs. Check @case_clauses_rs.
Check @rule_name_rs. Check @ClauseComplete_rs. Check @QAvoids. Check @QAvoids_sub. Check @QAvoids_loc. Check @SubjAvoid.
Check @SubjAvoid_ExpPrem. Check @SubjAvoid_PatPrem. Check @ExpPrem_rs. Check @PatPrem_rs. Check @FreshCtx_rs.
Check @rs_eqA. Check @rs_eqO. Check @elem_of_mjoin_fmap_r. Check @TValid_rs. Check @lem_strengthen_a. Check @strengthen_subject.

(** def:inert-restriction: inertness at a judgment (items inert:unstarted, inert:absent, inert:unresolved),
    its propagation, the restriction relation; lem:restriction-premise; lem:restriction-compose *)
Check @CEntryAvoids. Check @LocsAvoid. Check @CtxInert. Check @AlInert. Check @InertJ. Check @OutInert.
Check @InertJ_subj. Check @AlInert_eq. Check @reg_ne_of_names. Check @loc_region_names. Check @rs_unst_insert.
Check @rs_unst_start. Check @rs_unst_desc. Check @rs_unst_point. Check @bind_vars_lookup. Check @val_premise_loc.
Check @inert_exp_child. Check @inert_pat_child. Check @CtxInert_loc. Check @theta_at. Check @inert_step. Check @inert_nodes.
Check @Unresolved. Check @Unresolved_theta. Check @InertRestriction. Check @judg_subject. Check @JudgEq_subject.
Check @judg_subject_rs. Check @restriction_valid. Check @restriction_cc. Check @restriction_root. Check @restriction_node.
Check @restriction_node_exp. Check @lem_restriction_premise. Check @lem_restriction_compose.

(** lem:inert-restore *)
Check @a_restore. Check @a_restore_old. Check @a_restore_new. Check @a_restore_out. Check @a_restore_cases.
Check @restore_new_key. Check @a_restore_drop. Check @a_restore_eq. Check @observe_missing. Check @observe_unstarted.
Check @observe_off_paths. Check @observe_unstarted_loc. Check @observe_restore_loc. Check @inert_restore_storewf.
Check @lem_inert_restore. Check @unresolved_paths.

(** def:rooted; cor:rooted-nursery-keyed; the rooted node; the configuration's focused node as the Q = ∅ instance;
    D-App's step data linked to the step *)
Check @RootedAt. Check @Rooted. Check @Rooted_iff. Check @letpath_inputs. Check @observe_drop_loc. Check @storewf_drop.
Check @rooted_node. Check @cor_rooted_nursery_keyed. Check @restriction_empty. Check @cfg_rooted. Check @DAppStepOf.
Check @DAppStepOf_unique. Check @dapp_sd_linked. Check @dapp_package_rooted.

(** Adding unused unstarted keys to a derivation (the derivation-level reading of lem:inert-restore) *)
Check @a_restore_insert. Check @a_restore_delete. Check @a_drop_restore. Check @AEnvEq_restore. Check @opt_rel_restore.
Check @AFresh_restore. Check @Observe_restore. Check @a_start_restore. Check @a_point_restore. Check @a_desc_restore.
Check @a_insert_restore. Check @rq_al. Check @rq_judg. Check @rq_rule. Check @rq_lab. Check @rq_tree. Check @rq_tree_node.
Check @tconcl_rq. Check @ExpPrem_rq. Check @PatPrem_rq. Check @FreshCtx_rq. Check @rq_eqA. Check @rq_eqO. Check @TValid_rq.
Check @rs_rq_tree. Check @label_at_rq. Check @subtree_at_rq. Check @case_clauses_rq. Check @ClauseComplete_rq.

(** lem:preservation-ap at a general rooted D_step: the source contract, the call's facts at D_root, the transport
    and the package at D_step's own components *)
Check @APHyps. Check @AOfSort_drop. Check @ap_obs_transfer. Check @ap_binders_fresh. Check @ap_node. Check @ap_wf.
Check @ap_log. Check @ap_swf. Check @ap_frame. Check @ap_sort. Check @ap_keyed. Check @ap_setup_rooted. Check @ap_agree.
Check @ap_transport. Check @ap_subject_adq. Check @ap_coherent. Check @ap_package.

(** lem:preservation-ap; the configuration's focused call as the Q = ∅ instance *)
Check @lem_preservation_ap. Check @lem_preservation_ap_package. Check @cfg_ap_hyps. Check @dapp_package_cfg_of_ap.

(** The exact D-Let-Val representative [ts]: names, binders, scope discipline, adequacy, binder discipline *)
Check @tbn. Check @tbn_sort. Check @tbn_nonvar. Check @ar_tbn. Check @atoms_of_cons. Check @regions_of_cons.
Check @atoms_of_tbn. Check @regions_of_tbn. Check @tval_names. Check @tval_names_sup. Check @mjoin_fmap_cases.
Check @mjoin_fmap_sup. Check @mjoin_cons_eq. Check @tb_names. Check @ts_names. Check @ts_names_sup. Check @ts_binders.
Check @ts_avoid. Check @ts_pat_avoid. Check @tval_avoid. Check @ar_ts_binders. Check @ar_ts_pat_binders.
Check @map_ts_pat_lookup. Check @ts_scope. Check @LocAdq_insert. Check @ValAdq_insert. Check @tval_adq. Check @ts_adq.
Check @quant_names_sort. Check @singly_letval.

(** lem:pending-paths: output pending locations stand at paths of their regions' types (Lean
    [HasType.pending_paths]) *)
Check @AtPath. Check @AtPath_insert. Check @AtPath_obs. Check @AtPath_desc. Check @lem_pending_paths.

(** lem:preservation-lv at a general rooted D_step; the common rooted contract; D-Let-Val's step data;
    the configuration's focused D-Let-Val redex as the Q = ∅ instance *)
Check @PresHyps. Check @aphyps_pres. Check @ph_wf. Check @ph_swf. Check @ph_frame. Check @ph_rooted_facts.
Check @ph_out_paths. Check @lv_sd. Check @LetValStepOf. Check @LetValStepOf_step. Check @LetValStepOf_unique.
Check @value_out. Check @lv_inversion. Check @lv_reduct. Check @lem_preservation_lv. Check @lem_preservation_lv_package.
Check @SinglyBound_let_first. Check @SinglyBound_fill_sub. Check @cfg_lv_hyps. Check @lv_package_cfg.

(** lem:world-weaken: region-environment weakening. The derivation read at Θ' with each node's
    enclosing letregion extensions, binder avoidance, clause-completeness; adequacy; runtime readings
    monotone, and equivalent under coverage; the fourteen store clauses; the invariant *)
Check @ext_agree. Check @ThetaExt_insert. Check @TyAt_agree. Check @Observe_agree. Check @PathsAt_agree.
Check @DescAt_agree. Check @PathsReg_agree. Check @StartedOnly_agree. Check @SeedSet_agree. Check @ProgCtx_agree.
Check @a_start_agree. Check @a_point_agree. Check @a_desc_agree. Check @TyAt_def. Check @Observe_def.
Check @Observe_key. Check @a_desc_def. Check @a_point_def. Check @opt_rel_some_l. Check @TyAt_mono.
Check @Observe_mono. Check @ObsAt_mono. Check @PathsReg_mono. Check @PathsAt_mono. Check @DescAt_mono.
Check @ww_judg. Check @ww_lab. Check @lr_here. Check @ins_all. Check @lr_exts. Check @ww_tree. Check @ww_tree_node.
Check @tconcl_ww. Check @judg_theta_ww. Check @ww_judg_theta. Check @ww_judg_ww. Check @ins_all_app.
Check @subtree_at_ww. Check @label_at_ww. Check @IsNode_ww. Check @ww_corr. Check @label_at_ww_inv.
Check @theta_at_ww. Check @TValid_child_lr. Check @theta_at_valid. Check @judg_binders. Check @NewAvoid. Check @WWAvoid.
Check @WWAvoid_child. Check @WWAvoid_child_lr. Check @ExpPrem_shape. Check @PatPrem_shape. Check @ExpPrem_ww.
Check @PatPrem_ww. Check @TValid_ww. Check @case_clauses_ww. Check @ClauseComplete_ww. Check @child_role_ww.
Check @role_at_ww. Check @Typing_ww. Check @fun_ww. Check @prog_ww. Check @NewAvoid_sub. Check @NewAvoid_insert.
Check @LocAdq_mono. Check @ValAdq_mono. Check @LtyCoherent_mono. Check @LtyAdq_mono. Check @LeAdq_mono.
Check @ExprAdq_ww. Check @Adequate_ww. Check @MCov. Check @ACov. Check @menv_key_region. Check @Adequate_MCov.
Check @Adequate_ACov. Check @MCov_mono. Check @ACov_mono. Check @MRes_agree. Check @MDef_agree. Check @EndOf_agree.
Check @MemberReads_agree. Check @MemBoundary_agree. Check @Front_agree. Check @AllocPos_agree. Check @Spans_agree.
Check @APositions_agree. Check @MRes_region. Check @MRes_mono. Check @MDef_mono. Check @AllocPos_mono.
Check @APositions_mono. Check @AShape_mono. Check @AOfSort_mono. Check @MKeysTyped_mono. Check @MWF_mono.
Check @TyAt_cov. Check @PathsReg_cov. Check @Spans_cov. Check @MRes_reg. Check @MRes_cov. Check @MDef_cov.
Check @AllocPos_cov. Check @EndOf_reg. Check @EndOf_cov. Check @MemberReads_cov. Check @MemBoundary_reg.
Check @MemBoundary_cov. Check @Front_cov. Check @MKeysTyped_cov. Check @MWF_cov. Check @WLog_cov.
Check @StoreWFDomain_cov. Check @Complete_cov. Check @Realizes_tr. Check @CReal_cov. Check @Nursery_cov.
Check @ClaimsWalk_cov. Check @ClaimsCover_cov. Check @ClaimsDisjoint_cov. Check @ChainsRoots_cov.
Check @NodeOrder_cov. Check @CursorCut_cov. Check @NurseryCross_cov. Check @Observe_reg. Check @Observe_cov.
Check @ObsAt_cov. Check @APositions_cov. Check @AOfSort_cov. Check @AShape_cov. Check @AllocWF_cov.
Check @ChainsEntry_cov. Check @Chains_cov. Check @EntryMax_cov. Check @Straddler_cov. Check @MemberFront_cov.
Check @StoreWF_cov. Check @WfInv_ww. Check @lem_world_weaken. Check @lem_world_weaken_runtime.

(** lem:allocpos-cone: allocated positions as the union of the keys' descendant-position sets; monotone;
    independent of cursor values for well-formed maps; nested cones *)
Check @KeyCone. Check @ConeUnion. Check @allocpos_cone_sub. Check @allocpos_cone_sup. Check @lem_allocpos_cone.
Check @allocpos_mono_map. Check @allocpos_mono_keys. Check @allocpos_cursor_indep. Check @keycone_nested.
Check @allocpos_nested.

(** lem:env-in-config: freshness from environment-name containment, all six environments; avoidance for
    objects built from fresh names *)
Check @FreshTr. Check @FreshTr_parts. Check @FreshSix. Check @FreshSix_iff. Check @lem_env_in_config.
Check @env_fresh_six. Check @ObjAvoids. Check @AllFresh. Check @lem_env_in_config_avoids. Check @ObjAvoids_app.
Check @not_ObjAvoids. Check @cenv_entry_names. Check @env_in_config_entry. Check @env_in_config_member.

(** lem:claim-removal: rule-level subtraction and introduction, consumption versus masking, and the two
    consequences at actual addresses *)
Check @DataSub. Check @claim_removal_data. Check @claim_removal_app. Check @claim_removal_letregion.
Check @Consumes_exact. Check @Masks_not_Consumes. Check @Gen_U_intro. Check @BU_cons. Check @Consumes_cons.
Check @IntroAt_cons. Check @BU_node. Check @BU_root. Check @ClaimRem. Check @ClaimRem_pass. Check @JStat_ExpPrem.
Check @JStat_PatPrem. Check @IsExpOrPat_JStat. Check @claim_rem. Check @lem_claim_removal. Check @child_in_U.
Check @lem_claim_removal_at.

(** lem:strengthen-region: masks, the masked derivation, transport given masks, shape, roles and
    clause-completeness *)
Check @MaskA. Check @MaskU. Check @MaskO. Check @opt_rel_stable. Check @opt_rel_refl. Check @opt_rel_trans.
Check @opt_rel_sym. Check @MaskA_AEnvEq. Check @MaskU_unique. Check @MaskU_sub. Check @MaskU_keep.
Check @MaskA_keep. Check @MaskO_AlCtxEq. Check @MaskA_insert_eq. Check @MaskA_delete. Check @AFresh_mask.
Check @Fresh_locset_mask. Check @FreshCtx_mask. Check @Observe_mask. Check @a_start_mask. Check @a_point_mask.
Check @a_desc_mask. Check @a_insert_mask. Check @MaskJ. Check @MaskR. Check @SQ. Check @SQ_node. Check @SQ_root.
Check @subj_names. Check @subj_Sigma. Check @StrHyp. Check @ExpPrem_sq. Check @PatPrem_sq. Check @pa_eq.
Check @pu_eq. Check @po_eq. Check @ExpPrem_sq_theta. Check @PatPrem_sq_theta. Check @ExpPrem_Sigma.
Check @PatPrem_Sigma. Check @StrHyp_child. Check @ins_all_one. Check @agree_insert. Check @NRegion_loc_names.
Check @NRegion_lty_names. Check @mjoin_fmap_mem. Check @bind_locs_inv. Check @pat_names_binder. Check @TValid_sq.
Check @SQ_subtree. Check @SQ_subtree_r. Check @IsNode_sq. Check @label_at_sq. Check @rule_name_sq.
Check @child_role_sq. Check @role_at_sq. Check @case_clauses_sq. Check @ClauseComplete_sq.
Check @lem_strengthen_region_rel. Check @lem_strengthen_region_rel_pat.

(** lem:strengthen-region: existence of masks (and its obstruction), the executable restriction for
    decidable and finite Q *)
Check @WLEMAt. Check @MaskA_exists_inv. Check @MaskA_exists. Check @MaskA_exists_iff. Check @MaskU_exists_inv.
Check @MaskU_exists. Check @MaskU_exists_iff. Check @mask_needs_wlem. Check @MaskO_exists. Check @MaskR_exists.
Check @MaskJ_exists. Check @SQ_exists. Check @lem_strengthen_region_wlem. Check @a_mask. Check @u_mask.
Check @o_mask. Check @a_mask_spec. Check @u_mask_spec. Check @o_mask_spec. Check @sq_judg. Check @sq_rule.
Check @sq_lab. Check @sq_tree. Check @sq_rule_spec. Check @sq_judg_spec. Check @sq_tree_spec.
Check @lem_strengthen_region_dec. Check @lem_strengthen_region_dec_pat. Check @lem_strengthen_region_fin.

(** lem:preservation-lr: where the body's output families and consumable members come from (Lean
    [HasType.famCensus], [HasType.uCensus]) *)
Check @jnames. Check @FamIn. Check @FamStep. Check @FamIn_eq. Check @FamStep_eq. Check @FamStep_trans.
Check @FamStep_names. Check @FamStep_desc. Check @FamStep_point. Check @FamStep_start. Check @FamStep_insert.
Check @FamStep_remove. Check @ExpPrem_ion. Check @PatPrem_ion. Check @fam_census. Check @fam_census_exp.
Check @intro_names. Check @u_census.

(** lem:preservation-lr: D-LetRegion's step data and their link to the step; the lexical and textual
    renamings; the region action, its fixed points, scope discipline and term adequacy along it *)
Check @lr_ren. Check @lr_sd. Check @LetRegionStepOf. Check @LetRegionStepOf_step. Check @LetRegionStepOf_unique.
Check @lrA. Check @lr_binder_free. Check @lr_textual. Check @rg_val_id. Check @rg_expr_id. Check @rrepl_off.
Check @rg_name_fix. Check @rg_expr_fix. Check @rg_lty_fix. Check @rg_loc_fix. Check @rg_locset_fix.
Check @rg_cenv_fix. Check @rg_aenv_fix. Check @rg_tyctx_fix. Check @rg_aenv_swp. Check @rg_aenv_swp_Rf.
Check @rg_aenv_swp_R. Check @rg_aenv_swp_other. Check @rg_name_in. Check @rg_name_mem. Check @lty_names_map.
Check @loc_names_map. Check @le_names_map. Check @val_names_map. Check @names_map. Check @binders_map.
Check @sort_rg_name. Check @NInj. Check @NInj_sub. Check @ar_map. Check @rg_name_out. Check @atom_rg_name.
Check @ScopeDisc_rg. Check @ThetaRelOn. Check @ThetaRelOn_sub. Check @LocAdq_rg. Check @LtyAdq_rg. Check @ValAdq_rg.
Check @LeAdq_rg. Check @ExprAdq_rg. Check @NInj_rrepl.

(** lem:preservation-lr at a general rooted D_step: T-LetRegion inversion; the reduct's typing where R
    occurs and where it does not; the package; the configuration's focused redex as the Q = ∅ instance *)
Check @lr_inversion. Check @lr_V. Check @elem_of_lr_V. Check @rg_U2_split. Check @fresh_ctx_loc.
Check @fresh_ctx_static. Check @fresh_ctx_static0. Check @fresh_set_loc. Check @lr_body_fresh. Check @lr_RRf.
Check @lr_ef. Check @lr_A_Rf. Check @lr_typing_used. Check @lr_typing_unused. Check @rg_names_fix.
Check @Observe_rel. Check @ObsEq_of_rel. Check @Observe_none. Check @AOfSort_insert_phi. Check @AOfSort_swp.
Check @grounded_lr. Check @adequate_lr. Check @lem_preservation_lr. Check @lem_preservation_lr_package.
Check @cfg_lr_hyps. Check @lr_package_cfg.

(** lem:preservation-ls: a location map agreeing with another off fresh atoms; one fresh key, its
    resolutions and allocated positions (reused by the later letloc cases) *)
Check @MAgreeOff. Check @MAgreeOff_sym. Check @MAgreeOff_mono. Check @MAgreeOff_insert. Check @elem_of_menv_names.
Check @atom_in_loc_names. Check @menv_fresh_keys. Check @menv_fresh_lookup. Check @locset_fresh_atom.
Check @cenv_names_intro. Check @le_source_names. Check @cenv_fresh_key. Check @cenv_fresh_source.
Check @cenv_fresh_lookup. Check @aenv_fresh_observe. Check @MRes_off. Check @MDef_off. Check @EndOf_off.
Check @MemberReads_off. Check @MemBoundary_off. Check @Front_off. Check @Realizes_off. Check @AtomFresh.
Check @AtomFresh_names. Check @MAgreeOff_insert_atom. Check @MRes_insert_old. Check @MDef_insert_old.
Check @MRes_insert_new. Check @AllocPos_insert_sub. Check @AllocPos_insert_mono. Check @AllocPos_insert_iff.
Check @WLog_mono. Check @WLog_insert.

(** lem:allocpos-step (item start) and lem:preservation-ls's runtime half: the new resolutions, the write
    log, formation, and every store clause at the D-LetLoc-Start state *)
Check @zero_proj_allzero. Check @zero_proj_idx. Check @zero_proj_zero. Check @start_mres_new.
Check @start_mres_root. Check @start_mres_desc. Check @start_mres_old. Check @start_mres_keep.
Check @lem_allocpos_step_start. Check @lem_allocpos_step_start_disjoint. Check @start_wlog. Check @start_no_event.
Check @start_unwritten. Check @start_written_empty. Check @start_max_idx. Check @start_mwf. Check @cstart_lookup.
Check @Pred_cstart. Check @FieldPred_cstart. Check @PosChain_cstart. Check @FieldPosChain_cstart.
Check @FieldJoined_cstart. Check @InSources_cstart. Check @InFieldLinks_cstart. Check @ChainRoot_cstart.
Check @ss_agree. Check @ss_old. Check @ss_new_loc. Check @ss_paths. Check @ss_mres_ex. Check @ss_zero.
Check @ss_none_loc. Check @ss_family_atom. Check @ss_unwritten. Check @ss_Σ. Check @ss_N. Check @ss_U.
Check @ss_ckey. Check @ss_csrc. Check @ss_obs. Check @ss_N'_old. Check @ss_N'_loc. Check @ss_N'_sub.
Check @ss_obs_cases. Check @ss_obs_new. Check @ss_C_none. Check @ss_C_old. Check @ss_C_new. Check @ss_same_loc.
Check @ss_pair_atoms. Check @start_complete. Check @start_creal. Check @start_allocwf. Check @start_nursery.
Check @start_walk. Check @start_cover. Check @start_disjoint. Check @start_roots. Check @start_uses.
Check @start_entry. Check @start_chains. Check @start_entrymax. Check @start_nodeorder. Check @start_cut.
Check @start_straddler. Check @start_memberfront. Check @start_cross. Check @storewf_start.

(** lem:preservation-ls: D-LetLoc-Start's step data and their link to the step; the lexical and textual
    renamings; the atom action's fixed points, scope discipline and term adequacy along it *)
Check @ls_ren. Check @ls_sd. Check @StartStepOf. Check @menv_key_atom. Check @StartStepOf_step.
Check @StartStepOf_unique. Check @ls_binder_free. Check @ls_textual. Check @am_val_id. Check @am_expr_id.
Check @repl_off. Check @am_name_fix. Check @am_names_fix. Check @am_loc_fix. Check @am_lty_fix. Check @am_tenv_fix.
Check @am_locset_fix. Check @am_cenv_fix. Check @am_expr_fix. Check @lty_names_amf. Check @loc_names_amf.
Check @le_names_amf. Check @val_names_amf. Check @names_amf. Check @binders_amf. Check @sort_am_name. Check @AInj.
Check @AInj_sub. Check @ar_amf. Check @am_name_out. Check @ScopeDisc_am. Check @LocAdq_am. Check @LtyAdq_am.
Check @ValAdq_am. Check @LeAdq_am. Check @ExprAdq_am. Check @AInj_repl. Check @am_aenv_proper_g.
Check @am_aenv_insert_g. Check @Observe_amg. Check @Observe_amg_inv. Check @am_fam_const_g. Check @am_aenv_fix.

(** lem:preservation-ls at a general rooted D_step: T-LetLoc-Start inversion; the reduct's typing; the
    package; the configuration's focused redex as the Q = ∅ instance, its target conditions derived *)
Check @ls_inversion. Check @ls_static_fresh. Check @ls_family_ren. Check @ls_typing. Check @menv_names_insert_old.
Check @menv_names_insert_key. Check @cenv_starts_insert. Check @binders_fill. Check @adequate_ext.
Check @fresh_ctx_static_n. Check @grounded_ls. Check @lem_preservation_ls. Check @lem_preservation_ls_package.
Check @cfg_ls_hyps. Check @ls_package_cfg.

(** def:reduct-package's contextual clauses (rp:pending, the cone clause) at the actual nodes: the
    linkage a contextual reduction supplies, focused-node existence (lem:descent), the explicit-witness
    eliminators, the empty context, and vacuity at an unlinked standalone instance *)
Check @Linked. Check @LinkedStep. Check @step_linked. Check @step_linked_step. Check @hole_linked_step. Check @focus_nodes. Check @focus_nodes_same. Check @package_ctx_clauses.
Check @package_focus. Check @package_pending_iff. Check @package_focus_hole. Check @package_vacuous_ctx.
Check @linked_excludes.

(** def:reduct-package at the empty context, for the four proved contractions (D-App, D-Let-Val,
    D-LetRegion, D-LetLoc-Start): the focused nodes are the roots *)
Check @package_hole_root. Check @ap_focus. Check @lv_focus. Check @lr_focus. Check @ls_focus.

(** lem:chain-walk, with its setup, and lem:entry-front-identity, at an actual T-DataConstructor node
    of a derivation whose local Θ agrees with the root's at the destination's region; the
    constructed VWF-Data tree over the appended store, its rule-instance data, sequences and
    ordered children; the frontier witness, the nonroot identity and the root separately *)
Check @assemble_valid. Check @ChainNode. Check @ChainTree. Check @chain_tree_kids. Check @rule_data_inv.
Check @cw_loc_eta. Check @ObsAt_theta. Check @TyAt_theta_eq. Check @cw_rule. Check @cw_dest. Check @cw_theta.
Check @cw_facts. Check @chain_walk_dest. Check @chain_walk_append. Check @chain_walk_tree. Check @lem_chain_walk.
Check @entry_front_entry. Check @entry_front_cases. Check @lem_entry_front_identity. Check @entry_front_root.

(** lem:constructor-claim-below: the Preliminary (one constructor on the branch at J's destination),
    Part A (no consumable more than one key below; the chain-mediated alternative refuted), the
    consumer's links among the root entries, the bound by swf:member-front and
    lem:entry-front-identity; the three conclusions with their witnesses and at every witness *)
Check @rule_data_more. Check @BN_data_in. Check @BN_data_out. Check @BU_data_in. Check @flow_after_data.
Check @JC_exp. Check @FieldConsumes_DestAt. Check @ccb_disj. Check @ccb_theta. Check @ccb_jroot. Check @ccb_lfree.
Check @ccb_prelim. Check @ccb_partA. Check @ccb_down. Check @ccb_branch. Check @ccb_tail.
Check @lem_constructor_claim_below. Check @constructor_claim_below_all.

(** lem:family-frontier's core (parts A–E, the advance bound as a hypothesis) and the frontier as the member
    boundary of a pending or consumable nonpending entry *)
Check @front_boundary_pending. Check @front_exists_pending. Check @front_boundary_consumable.
Check @front_exists_consumable. Check @family_frontier_core.

(** lem:advance-claim-below and lem:family-frontier at T-LetLoc-Advance-Tags and T-LetLoc-After: the readings,
    the frame (Part A's descent, the direct consumer), case B3 at a general root entry, the Tags reading
    (both m = 0 and m ≥ 1), B1 by J's field chain, the three conclusions at every witness *)
Check @fac_PathOf. Check @rule_tags_inv. Check @rule_after_inv. Check @Gen_from_in_body. Check @letloc_field_argN.
Check @tags_child_obs. Check @fr_disj. Check @fr_theta. Check @PartA. Check @fr_down. Check @fr_direct. Check @fr_b3.
Check @fr_last. Check @AdvBound. Check @fr_assemble. Check @tg_rule. Check @tg_theta. Check @tg_facts. Check @tg_front.
Check @tags_core. Check @tg_partA. Check @tg_b1. Check @lem_advance_claim_below_tags. Check @lem_family_frontier_tags.
Check @af_rule. Check @af_facts. Check @af_front. Check @af_partA. Check @lem_advance_claim_below_after.
Check @lem_family_frontier_after.

(** D-LetLoc-Advance-Tags' step data and their link to the step: the fresh atom, the cursor [c = M(L'^ρ)], the
    lexical reduct *)
Check @lt_sd. Check @TagsStepOf. Check @TagsStepOf_step. Check @TagsStepOf_unique.

(** Store well-formedness across D-LetLoc-Advance-Tags (lem:allocpos-step, item allocstep:tags): the incremented root index kept apart from the
    unchanged nonempty projections, the new and old resolutions, item allocstep:tags, the write log, MWF, and the
    fourteen store clauses *)
Check @tags_root_idx. Check @tags_proj_ne. Check @root_at_tag_next_ne. Check @root_at_tag_next_le.
Check @root_at_tag_next_ge. Check @MRes_extend_path. Check @tags_mres_new. Check @tags_mres_at. Check @tags_mres_root.
Check @tags_mres_desc. Check @tags_mres_old. Check @lem_allocpos_step_tags. Check @tags_wlog. Check @tags_mwf.
Check @tags_complete. Check @tags_creal. Check @tags_allocwf. Check @tags_nursery. Check @tags_walk. Check @tags_cover.
Check @tags_disjoint. Check @tags_roots. Check @tags_uses. Check @tags_entry. Check @tags_chains. Check @tags_entrymax.
Check @tags_nodeorder. Check @tags_cut. Check @tags_straddler. Check @tags_memberfront. Check @tags_cross.
Check @storewf_tags.

(** lem:preservation-lt, general rooted: the inversion, the renamed family, the reduct's typing, the root-level bounds
    through the rooted node (lem:advance-claim-below and lem:family-frontier at the restored root), the theorem, its
    existential package, the package's focused nodes and the configuration's Q = ∅ instance *)
Check @TagsN. Check @lt_inversion. Check @lt_static_fresh. Check @lt_family_ren. Check @lt_typing.
Check @ChainRoot_names. Check @lt_AOfSort_desc. Check @desc_obs_old. Check @grounded_lt. Check @observe_root_of.
Check @lt_root_bounds. Check @lem_preservation_lt. Check @lem_preservation_lt_package. Check @lt_focus.
Check @lt_package_cfg.

(** D-LetLoc-Advance-Field's step data and their link to the step: the fresh atom, the argument's cursor, the
    field's projection, the traversal and its end, the replacement binding and the lexical reduct *)
Check @lf_sd. Check @FieldStepOf. Check @FieldStepOf_step. Check @FieldStepOf_unique.

(** Store well-formedness across D-LetLoc-Advance-Field (lem:allocpos-step, item allocstep:field): the replacement cursor (root index and projections outside
    the field unchanged, inside the end cursor's), the new and old resolutions, the field value's resolution and end,
    item allocstep:field, the write log, MWF, and the fourteen store clauses *)
Check @field_root_idx. Check @field_proj_out. Check @field_proj_in. Check @field_root_out. Check @field_root_in.
Check @field_path_split. Check @field_curle. Check @field_mres_new. Check @field_mres_at. Check @field_mres_root.
Check @field_mres_old. Check @field_IsCursor. Check @field_value_mres. Check @field_endof.
Check @lem_allocpos_step_field. Check @field_wlog. Check @field_mwf. Check @fld_joined_new. Check @fld_chainroot.
Check @field_complete. Check @field_creal. Check @field_allocwf. Check @field_nursery. Check @field_walk.
Check @field_cover. Check @field_disjoint. Check @field_chains. Check @field_entrymax. Check @field_nodeorder.
Check @field_cut. Check @field_straddler. Check @field_memberfront. Check @field_cross. Check @storewf_field.

(** lem:preservation-lf, general rooted: the inversion, the renamed pending set, the reduct's typing, adequacy with
    the annotation's coherent located type, the point update's sort and locality, containment, the theorem, its
    existential package, the package's focused nodes and the configuration's Q = ∅ instance *)
Check @lf_inversion. Check @lf_static_fresh. Check @lf_pending_ren. Check @lf_typing. Check @adequate_ext_coh.
Check @lf_AOfSort_point. Check @point_obs_old. Check @grounded_lf. Check @lem_preservation_lf.
Check @lem_preservation_lf_package. Check @lf_focus. Check @lf_package_cfg.

(** lem:nursery-exit: the four removal forms; along a generator edge a pending location leaves only at one of
    them, at the edge's own node; existence at an actual address and the census *)
Check @ProperBelow. Check @RemovesAs. Check @Gen_N_exit. Check @Flow_pending_leaves. Check @lem_nursery_exit.

(** lem:straddle-back: two-position pending membership reaches the derivation input (expression and clause
    judgments) *)
Check @PosExt. Check @rtc_pending_enters. Check @back_occ. Check @enter_binder. Check @straddle_back_core.
Check @lem_straddle_back. Check @lem_straddle_back_pat.

(** lem:after-confined: the seeded family (at R_f's own Θ), the one after entry keyed by L_f, no record above
    R.π inside the continuation *)
Check @Seeded. Check @Seeded_DescAt. Check @Records. Check @Records_inN. Check @after_cont.
Check @after_confined_flow. Check @after_confined_sub. Check @after_entry_only. Check @lem_after_confined.

(** lem:nursery-exit-branch: the first removal on a branch, its PostN boundary, Advance-Tags' generator not
    relating In(B) to Out(B) *)
Check @PostN. Check @Gen_from_removal. Check @Gen_tags_not_out. Check @first_N_loss.
Check @nursery_exit_branch_upto. Check @lem_nursery_exit_branch.

(** lem:stranded: no nonroot consumable value persists without a consumption site (the TeX's form and the
    general core) *)
Check @valprem_out. Check @stranded_at. Check @lem_stranded_core. Check @lem_stranded.

(** def:consumption-succession and lem:stranded-chain: the succession, the constraint-link relation and its
    well-foundedness, the chain argument *)
Check @ConsSucc. Check @ConsSucc_pos. Check @CLink. Check @link_free. Check @link_bound. Check @link_wf.
Check @data_chain. Check @chain_core. Check @lem_stranded_chain_core. Check @lem_stranded_chain.

(** lem:future-claim-branch and lem:future-claim: the factored-field consumer on the selected branch, with the
    allocation observation and chain-root witnesses; the rooted API for After preservation *)
Check @FactoredFieldConsumer. Check @after_in_branch. Check @stepB. Check @stepCD. Check @future_claim_core.
Check @lem_future_claim_branch. Check @lem_future_claim. Check @lem_future_claim_rooted.

(** D-LetLoc-After's step data and their link to the step: the fresh atom, the argument's cursor, the traversal and
    its end, the binding and the lexical reduct *)
Check @la_sd. Check @AfterStepOf. Check @AfterStepOf_step. Check @AfterStepOf_unique.

(** The runtime map and store across D-LetLoc-After (lem:allocpos-step, item allocstep:after): the new and old resolutions, the end cursor as the argument's end
    and frontier, item allocstep:after, the write log, MWF, the written-index bound (root and deep), and the fourteen
    store clauses *)
Check @after_mres_new. Check @after_mres_at. Check @after_mres_root. Check @after_mres_old. Check @after_end_front.
Check @lem_allocpos_step_after. Check @after_wlog. Check @after_mwf. Check @la_dagger_root. Check @la_dagger_deep.
Check @after_complete. Check @after_creal. Check @after_allocwf. Check @after_nursery. Check @after_walk.
Check @after_cover. Check @after_disjoint. Check @after_roots. Check @after_uses. Check @after_entry.
Check @after_chains. Check @after_entrymax. Check @after_nodeorder. Check @after_cut. Check @after_straddler.
Check @after_memberfront. Check @after_cross. Check @storewf_after.

(** lem:preservation-la, general rooted: the inversion, the renamed family, the reduct's typing, containment, the
    written-index bounds through the future consumer and lem:advance-claim-below and lem:family-frontier, the theorem,
    its existential package, the package's focused nodes and the configuration's Q = ∅ instance *)
Check @AfterN. Check @la_inversion. Check @la_static_fresh. Check @la_family_ren. Check @la_typing. Check @grounded_la.
Check @la_root_bounds. Check @lem_preservation_la. Check @lem_preservation_la_package. Check @la_focus.
Check @la_package_cfg.

(** lem:preservation-ca and lem:allocpos-step (item allocstep:case), general rooted: the step's data, the runtime map and store (allocated positions, formation,
    the fourteen clauses), lem:name-census, the exact reduct's binders, adequacy and groundedness, the clause's agreement
    with the typing, the theorem, its existential package, the focused nodes and the configuration's Q = ∅ instance *)
Check @ca_sd. Check @CaseStepOf. Check @CasePicks. Check @CasePicks_unique. Check @CaseStepOf_step. Check @case_new_atoms. Check @dcase_reduct_typed. Check @dcase_reduct_typed_safe.
Check @CaseCursors. Check @case_facts. Check @case_mres_old. Check @case_mres_new. Check @lem_allocpos_step_case.
Check @case_wlog. Check @case_mwf. Check @case_start_vwf. Check @storewf_case. Check @lem_name_census.
Check @case_reduct_binders. Check @case_singly. Check @case_reduct_adq. Check @case_adequate. Check @case_grounded.
Check @ca_scrutinee. Check @ca_clause_agrees. Check @lem_preservation_ca. Check @lem_preservation_ca_package.
Check @ca_focus. Check @cfg_ca_hyps. Check @ca_package_cfg.

(** The exact D-DataConstructor transition: the rule's outputs and consumed set, the destination's resolution and unwritten
    cell, the append, and the actual step *)
Check @dc_consumed. Check @dc_Nr. Check @dc_N'. Check @dc_N'_sub. Check @dc_U'. Check @dc_consumed_U. Check @dc_consumed_not_U'.
Check @dc_dest_res. Check @dc_dest_not_U. Check @dc_dest_moves. Check @dc_dest_status. Check @dc_append_addrs.
Check @dc_append_written_at. Check @dc_append_written_other. Check @dc_append. Check @dc_step. Check @dc_step_allocpos.
Check @dc_step_rule.

(** lem:writeonce-datacon: the core at swf:nursery and swf:chains, and the source form *)
Check @wo_follows. Check @lem_writeonce_datacon_core. Check @lem_writeonce_datacon.

(** lem:cover-datacon: transport across the append, the destination's traversal, children and read set, the three
    consumable clauses, the core and the source form, the degenerate shapes *)
Check @cov_VWF_extend. Check @cov_EndOf_extend. Check @cov_MemberReads_extend. Check @cov_member_extend.
Check @cov_walk_extend. Check @cov_Bracketed. Check @cov_ClaimsCover_iff. Check @cov_dest_vwf. Check @cov_dest_children.
Check @cov_dest_reads. Check @cov_consumed_NoDup. Check @lem_cover_datacon_walk. Check @lem_cover_datacon_cover_all.
Check @lem_cover_datacon_cover. Check @lem_cover_datacon_disjoint. Check @lem_cover_datacon_core. Check @cov_end_p0.
Check @cov_end_ppos. Check @cov_reads_m0. Check @cov_reads_p0. Check @cov_dest_nullary. Check @lem_cover_datacon.

(** lem:ctor-advance-read at a T-DataConstructor node of an enclosing derivation: the witnessed consumed member and its
    read over the original store, the empty path, definedness, the degenerate shapes, and the root form *)
Check @car_rule_U. Check @car_static. Check @car_children. Check @car_cw. Check @car_counts. Check @car_witness. Check @lem_ctor_advance_read. Check @car_empty_path.
Check @car_defined. Check @car_nullary. Check @lem_ctor_advance_read_m0. Check @lem_ctor_advance_read_p0.
Check @lem_ctor_advance_read_root.

(** lem:ready-survivor and lem:ready-nursery: the entry, the member-front bound, the two cases, the cores, the source
    forms at the source's selected clauses, and the root forms *)
Check @rs_entry. Check @rs_front_bound. Check @rs_bound_p0. Check @rs_bound. Check @lem_ready_survivor_core.
Check @lem_ready_survivor_p0. Check @rs_entry_m0_p0. Check @lem_ready_survivor. Check @lem_ready_survivor_root.
Check @rn_rule_N. Check @rn_static. Check @rn_bound. Check @lem_ready_nursery_core. Check @lem_ready_nursery.
Check @lem_ready_nursery_root.

(** lem:parent-node-clear, lem:root-clear, lem:constructor-frontier-clear and cor:constructor-frontier-clear-post: the
    constructor result cursor's bounds against the original store at every path, the MaxIdx form, and the exact append *)
Check @pnc_occ_UseAt. Check @pnc_root_stamp. Check @pnc_bound. Check @lem_parent_node_clear.
Check @rcl_occ_app. Check @rcl_entry. Check @rcl_bound. Check @lem_root_clear.
Check @cfc_maxidx_unwritten. Check @cfc_maxidx_of_bound. Check @cfc_entry. Check @cfc_root. Check @cfc_root_le.
Check @cfc_bound. Check @cfc_maxidx. Check @lem_constructor_frontier_clear. Check @cfc_post.
Check @cor_constructor_frontier_clear_post. Check @cfc_post_step.

(** lem:ctor-out-pending, lem:ready-survivor-family, lem:ctor-out-entry, lem:ctor-out-consumable and
    lem:constructor-restores: the constructor's output family after the append, with the conditional cursor [FPlus] *)
Check @ctor_out_pending_rule. Check @lem_ctor_out_pending. Check @ctor_out_pending_all.
Check @lem_ready_survivor_family. Check @ready_survivor_family_all.
Check @FPlus. Check @FPlus_exclusive. Check @FPlus_functional. Check @FPlus_exists. Check @FPlus_source.
Check @ctor_out_entry_core. Check @lem_ctor_out_entry. Check @ctor_out_entry_exists. Check @ctor_out_entry_step.
Check @coc_no_read. Check @coc_parent_pending. Check @coc_retained.
Check @ctor_out_consumable_core. Check @lem_ctor_out_consumable_of_path. Check @ctor_out_consumable_exists.
Check @coc_path. Check @lem_ctor_out_consumable.
Check @constructor_restores_core. Check @lem_constructor_restores. Check @constructor_restores_exists.
Check @constructor_restores_step.
(** lem:ancestry-bound and lem:ancestor-clear, and the D-DataConstructor case's root readings at a rooted [D_step]
    and the actual step ([dc_root_facts]) *)
Check @pred_walk_pos. Check @ConstrAncestor_refl. Check @ConstrAncestor_chain. Check @ConstrAncestor_prefix.
Check @ConstrAncestor_cases. Check @pred_walk_resolved. Check @ancestry_chain_le. Check @ancestry_prefix_eq.
Check @ancestry_bound_core. Check @ancestry_bound_proj. Check @lem_ancestry_bound.
Check @ac_node_theta. Check @ac_dest_theta. Check @ac_front_pending. Check @ancestor_entry. Check @ancestor_clear_core.
Check @ancestor_clear_pending. Check @ancestor_clear_consumable. Check @lem_ancestor_clear.
Check @observe_root_loc. Check @Observe_drop_out. Check @drop_in_none. Check @dcr_no_key_obs. Check @Observe_unstarted.
Check @DCRestores. Check @DCPostBound. Check @DCAncestorBound. Check @DCRestores_transfer.
Check @dcr_occurrence. Check @dc_root_facts. Check @cfg_dc_hyps.

(** The D-DataConstructor case's post-state at the actual step: the where-clause read as agreement outside the
    destination's family (the def:aenv-core descendant override), output allocation well-formedness (def:allocwf), and
    seven clauses of def:storewf (complete, constraints, nursery, nursery-cross, chains, straddler, entry-max) *)
Check @DCFam. Check @DCFam_dec. Check @DCFam_extend. Check @DCFam_self. Check @DCFam_inv. Check @DCFam_loc.
Check @dcw_N_sub. Check @dcw_N_out. Check @dcw_U_out. Check @dcw_U_cases. Check @dcw_tyat. Check @dcw_A.
Check @dcw_dest_started. Check @dcw_unstarted. Check @dcw_dom. Check @dcw_sort. Check @dcw_obs_out_desc.
Check @DescAt_DCFam. Check @dcw_obs_out. Check @dcw_observe_out. Check @dcw_fam_typed. Check @dcw_fam_obs.
Check @dcw_fam_untyped. Check @dcw_obs_in.
Check @DCFamFacts. Check @DCRestores_famfacts. Check @DCFamObs. Check @DCFamFacts_obs. Check @dca_entry.
Check @dca_entry_obs. Check @dc_allocwf_core. Check @dc_allocwf.
Check @dc_complete_core. Check @Realizes_extend. Check @CReal_extend. Check @NurseryCross_sub. Check @ChainsRoots_sub.
Check @ChainsUses_sub. Check @DCReady. Check @dc_nursery_core. Check @dc_chains_core. Check @dc_straddler_core.
Check @dc_entrymax_core. Check @SWFEleven. Check @StoreWF_iff_eleven. Check @dc_post_eleven.

(** The D-DataConstructor case's post-state, completed: swf:node-order, swf:member-front and swf:cursor-cut, and all
    fourteen clauses of def:storewf at the actual step *)
Check @member_nodeorder_extend. Check @dco_kids. Check @dc_nodeorder_core.
Check @front_le_extend. Check @DCEntryFront. Check @dcm_dest_endof. Check @dcm_boundary_back. Check @dcm_member_back.
Check @dcm_boundary_dest. Check @dcm_front_dest. Check @dcm_front_dest_exists. Check @dcm_boundary_exists.
Check @dcm_input_entry. Check @dc_memberfront_core. Check @dc_entry_front.
Check @DCReadyU. Check @dcc_old_stamp. Check @dc_cursorcut_core.
Check @dcs_ready. Check @dcs_readyU. Check @dc_storewf. Check @dc_post_storewf.

(** lem:preservation-dc: the D-DataConstructor reduct package at a general rooted [D_step] and the actual step, its
    existential, focused and configuration forms *)
Check @dc_sd. Check @DataStepOf. Check @DataStepOf_step. Check @DataStepOf_unique. Check @dc_tree. Check @dc_tree_valid.
Check @adequate_store_ext. Check @store_names_snoc. Check @grounded_dc. Check @loc_names_menv. Check @dc_redex_names.
Check @dc_args_complete. Check @singly_dc. Check @lem_preservation_dc. Check @lem_preservation_dc_package.
Check @dc_focus. Check @dc_package_cfg.

(** lem:preservation-le, its removal stage: the removal set, the absences, the restricted first premise (an inert
    restriction, def:inert-restriction, lem:strengthen-a), the rooted composition (lem:restriction-compose) and the inner
    contract, with the transition footprint *)
Check @unst_b. Check @unst_b_spec. Check @le_Q. Check @elem_of_le_Q. Check @le_Q_proper. Check @dest_names.
Check @unstarted_unresolved. Check @le_first_premise. Check @le_removal_absent. Check @le_inert. Check @le_restriction.
Check @LetPath_snoc. Check @le_ctx_footprint. Check @le_fill. Check @le_linked_step. Check @AEnvOcc_drop.
Check @adequate_sub_frame. Check @StaticOcc_drop_le. Check @le_inner_hyps. Check @lem_preservation_le_removal.

(** lem:preservation-le, carrying the continuation: the step's renaming (def:step-renaming), the scope readings, the renaming
    of the actual continuation (lem:rename-atom, lem:subst-reg, lem:mustagree-rename, lem:world-weaken with its traces) and its
    weakening (lem:weaken-gs, lem:weaken-c, lem:cenv, lem:env-in-config), the T-App value restriction kept as a hypothesis *)
Check @StepRenOf. Check @step_ren_exists. Check @step_ren_unique. Check @step_ren_theta. Check @le_scope.
Check @le_from_binder_atom. Check @le_from_binder_region. Check @le_redex_fresh_atom. Check @le_redex_fresh_region.
Check @le_target_fresh. Check @ww_kcorr. Check @lem_world_weaken_traces. Check @sr_tree. Check @le_cont_static.
Check @derivfresh_of_root. Check @le_let_parts. Check @le_carry_rename. Check @TAppNoPred. Check @nodeC_names.
Check @CRootOK_of_fresh. Check @TAppNoPred_sr. Check @le_carry_weaken. Check @le_scope_rev. Check @step_ren_from_e2.
Check @le_local_not_bound. Check @le_carry.

(** lem:preservation-le, the inner package linked to the actual step: the step's metadata (def:step-renaming,
    def:reduct-package's step data, def:pending-update's row) read off the basic contraction, the package's projections,
    the pending row through the restriction (def:inert-restriction), and the carried continuation from the linked package *)
Check @sr_ren. Check @StepMeta. Check @dapp_reduct_binders. Check @step_meta_exists. Check @insert_fresh_eq.
Check @insert_fresh_eq_theta. Check @step_new_atom. Check @step_new_region. Check @step_meta_unique. Check @step_meta_case.
Check @step_meta_ren. Check @step_meta_bound. Check @step_meta_bound_none. Check @step_meta_fresh. Check @ll_row.
Check @step_meta_row. Check @sd_ren_fix. Check @step_meta_ctx. Check @rpa_senv. Check @rpa_cenv_keep. Check @rpa_cenv_new.
Check @rpa_local_sets. Check @rpa_local_cenv. Check @rpa_pending. Check @step_meta_of_lv. Check @step_meta_of_lr.
Check @step_meta_of_ls. Check @step_meta_of_lt. Check @step_meta_of_lf. Check @step_meta_of_la. Check @step_meta_of_dc.
Check @step_meta_of_ca. Check @step_meta_of_ap. Check @rs_rule_tags. Check @PendUp_rs. Check @rs_focus. Check @le_focus_addr.
Check @le_pending_transfer. Check @le_carry_linked.

(** lem:call-output-stable: at a T-App whose output atom no letloc binds, at every boundary before the call's input, the output
    is pending and observed at its position, read at the root Θ (every node's Θ agreeing there) *)
Check @AppAt. Check @cos_label_at_node. Check @ins_all_lookup_ne. Check @lr_exts_mem. Check @lr_here_mem.
Check @fresh_region_pending. Check @theta_agree_pending. Check @cos_app_in. Check @call_theta_agree.
Check @call_theta_nodes. Check @desc_obs_back. Check @point_obs_back. Check @start_obs_back. Check @insert_obs_back.
Check @remove_obs_back. Check @Installs. Check @StepFacts_Installs. Check @data_back. Check @Gen_A_back.
Check @Gen_loc_appear. Check @Installs_absurd. Check @call_entry_eq. Check @lem_call_output_stable.
Check @call_output_root.

(** lem:preservation-le's value site, its prerequisites: the two rules' pending facts, the refutation in both orders, the ascent
    (lem:claim-descends per key) and the closing step *)
Check @data_node_io. Check @app_node_io. Check @Gen_from_in_one. Check @flow_out_of_one. Check @rname_DestAt.
Check @le_refute. Check @le_ascent. Check @le_close.

(** lem:preservation-le, the continuation's T-App value restriction: the three value sites, the call and the redex in the root
    derivation, the binder exclusion of the call's output atom, the step-level and package-linked restriction (TAppNoPred), and
    continuation carry without that premise *)
Check @ChainRoot_adv_source. Check @flow_inside. Check @label_sub. Check @label_rule. Check @BN_label. Check @BU_label.
Check @nodeC_exp. Check @HasBnd_exp. Check @letloc_HasBnd. Check @body_HasBnd. Check @bound_not_free.
Check @bound_pending_ext. Check @bound_prefix_absurd. Check @chainroot_bound_absurd. Check @cont_removal.
Check @cont_entry. Check @bound_key_entry. Check @removes_cases. Check @fieldchain_dest_free. Check @chain_dest_free.
Check @dest_root. Check @le_site_field. Check @le_site_tags. Check @le_site_after. Check @pos_extend_eq_snoc.
Check @addr_split. Check @letpath_rlet. Check @letloc_source_pos. Check @le_root_data. Check @le_call_root.
Check @le_redex_root. Check @le_first_before_second. Check @le_out_free. Check @DestAt_HasBnd. Check @le_value_root.
Check @le_linked_new_key. Check @le_tapp_nopred. Check @le_carry_rooted.

(** lem:preservation-le, restoring Q′ and transporting the carried continuation: the reduct's region names, restoration at the actual
    reduct, the inner linkage, the reconciliation contract, the transported continuation; lem:cone-block and cor:call-cone-agreement *)
Check @step_meta_reduct_regions. Check @fill_reduct_regions. Check @fill_reduct_avoids. Check @body_free_isolated.
Check @AOfSort_restore. Check @ObsEq_obs_at. Check @ObsEq_decide. Check @obs_at_region. Check @sr_aenv_proper.
Check @sr_aenv_drop_off. Check @sr_aenv_drop_in. Check @sr_aenv_unstarted. Check @rq_rule_keeps. Check @rq_lab_keeps.
Check @IsNode_rq. Check @rpa_cc. Check @le_link_inner. Check @le_dapp_node. Check @le_restore_q.
Check CallConeAgreement. Check @le_reconcile_r. Check @le_transport_cont. Check @sr_aenv_drop_eq. Check @ConeInv_transfer.
Check @step_meta_QB. Check @lem_cone_block. Check @cone_block_rule. Check @cone_W. Check @cone_out. Check @cone_main.
Check @nwg_trace. Check @cor_call_cone_agreement. Check @le_transport_cont_nc.

(** lem:preservation-le (and lem:preservation-ap with its sorts), the let layer's interfaces and the rebuilt T-Let: the sort interface, the fixed annotation, the consumed
    census and 𝒱, restored-input well-formedness, 𝒱 added, the rebuilt T-Let *)
Check @rpa_out_sort. Check @rpa_restored_sorts. Check @lem_preservation_ap_sorts. Check @le_transport_cont_s.
Check @le_annot_fixed_sb. Check @le_annot_fixed. Check @step_meta_QB_nil. Check @step_meta_QB_lr. Check @node_consumed_region.
Check @consumed_regions. Check @le_V_facts. Check @step_menv_region. Check @step_theta_keep. Check @unresolved_step.
Check @unresolved_step_fresh. Check @le_Q_not_fresh. Check @le_restore_absent. Check @le_restored_unresolved. Check @le_restored_wf.
Check @le_carried. Check @le_mid. Check @le_cont_wk. Check @le_let_root. Check @le_let_tree. Check @le_cont_weakened. Check @le_rebuild.

(** lem:preservation-le: the outer let package and the source lemma's conditional statement *)
Check @AEnvOcc_restore. Check @StaticOcc_restore. Check @Grounded_restore. Check @adequate_restore. Check @le_outputs_b.
Check @le_grounded. Check @le_new_regions. Check @le_adequacy. Check @le_wfinv. Check @le_verbatim.
Check @step_meta_reduct_names. Check @step_meta_reduct_binders. Check @step_meta_new_out. Check @SinglyBound_let_reduct.
Check @le_singly. Check @le_cross_boundary. Check @AgreeAt_obs_eq. Check @sr_aenv_entry. Check @le_on_W. Check @le_off_W.
Check @le_agree_N. Check @le_agree_K. Check @le_entry_names. Check @le_cone_a. Check @le_cone_b. Check @le_cone_c.
Check @le_focus_ids. Check @le_pending. Check @le_local. Check @le_package. Check @le_package_ex. Check @le_package_focus.
Check @lem_preservation_le.

(** lem:pair-conditions item 1 (census) and items 2–3; lem:preservation-core: the dispatcher and the context induction *)
Check app_outs. Check @app_outs_names. Check CoreBound. Check CoreCallout. Check @sb_ab_NoDup. Check @sb_let_disjoint.
Check @sb_let_scope. Check @lem_pair_conditions_census. Check @lem_pair_conditions_let. Check @lem_pair_conditions_let_callout. Check @core_conditions_let.
Check FunWorld. Check StepFreshens. Check @step_freshens_all. Check @step_added_key_freshens. Check @core_bound_excl.
Check @core_callout_excl. Check @core_ap_hyps. Check @core_hole.
Check CoreOut. Check @core_out_meta. Check @core_ctx. Check @lem_preservation_core. Check @lem_preservation_core_package.
Check @lem_preservation_core_focus.

(** thm:preservation and lem:preservation-compose: configuration preservation; def:multistep's two constructors *)
Check @MRes_subseteq. Check @MDef_subseteq. Check @step_menv_sub. Check @step_theta_ext. Check @step_new_avoid_fd.
Check @step_boot_keep. Check @step_meta_lty_ty. Check @fun_typing_ww. Check @step_fun_typing. Check @cfg_core_hyps.
Check @cfg_core_bound. Check @cfg_core_callout. Check @cfg_target_fresh. Check @thm_preservation_witnesses.
Check @thm_preservation. Check @ms_refl. Check @ms_step. Check @steps_preservation.
Check @lem_preservation_compose. Check @steps_all_wf.

(** lem:type-safety-general and thm:type-safety *)
Check @lem_type_safety_general. Check @lem_type_safety_general_loc. Check @thm_type_safety_at.
Check @thm_type_safety. Check @type_safety_of_admitted.

(** Alternative dynamic readings compared at well-formed configurations: the textual renaming reading (a comparison relation the document does not adopt) agrees with the document's lexical one on every run from a well-formed configuration; the substitution representative is plain substitution at a typed D-Let-Val redex *)
Check @BasicStepTx. Check @StepTx. Check @StepsTx. Check @bstep_tx_of. Check @bstep_of_tx. Check @step_tx_iff.
Check @cfgwf_singly. Check @step_cfgwf. Check @steps_tx_iff. Check @lem_type_safety_general_tx.
Check @thm_type_safety_tx. Check @letval_osub_exact. Check @cfg_letval_exact. Check @cfg_dcase_exact.

(** The first-match readings of repeated names (B2, CORRESPONDENCE-HISTORY.md#reading-62) and Lean's substitution: operations, agreement under distinctness derived from typing, comparison relations, step and sequence correspondence at well-formed configurations, type safety for the readings *)
Check @vec_subst_fm. Check @vec_subst_fm_of. Check @vec_subst_of_fm. Check @lfind. Check @lvec_subst. Check @lfind_list_to_map.
Check @lvec_subst_lookup. Check @ClND. Check @ClPat. Check @ClND_case. Check @ClND_fill. Check @JudgClND. Check @typing_clnd.
Check @expr_clnd. Check @fundef_nodup. Check @RenEq. Check @RenEq_refl. Check @RenEq_cons. Check @ren_lookup_app_in.
Check @ren_lookup_app_notin. Check @RenEq_perm. Check @fr_binders_fm. Check @fr_fm. Check @fr_pat_fm. Check @freshen_fm.
Check @fr_binders_fm_rel. Check @binder_pairs_keys. Check @bnames_perm. Check @bnames_NoDup. Check @fr_fm_agree.
Check @freshen_fm_agree. Check @lall_vars. Check @lfree_vars. Check @var_fresh_for. Check @lsub_val. Check @range_vars.
Check @drop_vars. Check @overlay. Check @rename_binders. Check @lsubst. Check @LocValued. Check @range_vars_nil.
Check @rename_binders_nil. Check @lookup_foldr_delete. Check @lsubst_vsub. Check @lsubst_vec_vsub.
Check @BasicStepFM. Check @StepFM. Check @StepsFM. Check @BasicStepTxFM. Check @StepTxFM. Check @StepsTxFM. Check @DeclsND.
Check @lswf_of. Check @clnd_clause. Check @bstep_fm_of. Check @bstep_of_fm. Check @bstep_txfm_of_tx. Check @bstep_tx_of_txfm.
Check @step_fm_iff_at. Check @step_txfm_iff_tx_at. Check @cfgwf_fm_hyps. Check @step_fm_iff. Check @step_txfm_iff.
Check @steps_fm_iff. Check @steps_txfm_iff. Check @lem_type_safety_general_fm. Check @lem_type_safety_general_txfm.
Check @thm_type_safety_fm. Check @thm_type_safety_txfm. Check @app_args_loc. Check @cfg_app_args_loc. Check @vec_subst_eq.
Check @cfg_letval_lean. Check @cfg_dcase_lean. Check @cfg_dapp_lean.

(** lem:entry-unwritten, lem:step-appends and lem:allocpos-step at actual steps (every instance of the five map-extending rules, the after item at any annotation type) *)
Check @entry_unwritten_core. Check @lem_entry_unwritten. Check @step_store_basic. Check @step_store_cases.
Check @lem_step_appends. Check @step_store_prefix. Check @AwfUnstarted. Check @AllocWF_awf_unstarted. Check @MRes_tyat.
Check @vwf_proj_domain. Check @lem_allocpos_step_after_gen. Check @fft_menv_names. Check @allocpos_step_start.
Check @allocpos_step_tags. Check @allocpos_step_field. Check @allocpos_step_after. Check @allocpos_step_case.
Check @AllocPosMoves. Check @lem_allocpos_step. Check @lem_allocpos_step_ctx. Check @allocpos_step_other.

(** lem:nursery-write-geometry: the rule-local additions, and the derivation-level consequence in its W and W_all forms *)
Check @nin_JStat. Check @nout_JStat. Check @nin_ExpClause. Check @ThreadN_0. Check @RuleAddsN.
Check @lem_nursery_write_geometry_own. Check @lem_nursery_write_geometry_all. Check @lem_nursery_write_geometry.
Check @nwg_out_sub_in. Check @nwg_hyp_fails.
Check @nodup_sub. Check @nodup_desc. Check @cfg_out_sub_in.

(** lem:entry-provenance: witnessing sequences as the source states them, and the classification of each by its last replacement *)
Check @WitStep. Check @WitSeq. Check @WitSeq_app. Check @WitSeq_snoc. Check @witseq_of_steps. Check @data_dest.
Check @ProvSame. Check @RepLetlocAt. Check @ProvLetloc. Check @CtorDeep. Check @ProvCtor. Check @ProvClass. Check @prov_exclusive.
Check @own_block_data. Check @data_traces. Check @data_block_deep. Check @classify_step. Check @prov_seq.
Check @lem_entry_provenance.

(** lem:call-order: the four items, at any boundary and at a call's input *)
Check @LetlocBetween. Check @call_order_prov. Check @call_order_removal. Check @call_order_entry. Check @repby_data_obs.
Check @repby_data_out. Check @rtc_entry_edge. Check @call_order_pending_entry. Check @lem_call_order_prov.
Check @lem_call_order_removal. Check @lem_call_order_entry. Check @lem_call_order_pending_entry.

(** lem:letloc-rename: the four letloc rules' continuation, renamed to the contraction's fresh atom *)
Check @letloc_cont. Check @grounded_not_static. Check @judg_theta_am. Check @LetlocRenamed. Check @lem_letloc_rename.
Check @lem_letloc_rename_lexical. Check @grounded_cont. Check @lem_letloc_rename_fill. Check @letloc_shape.
Check @RenamedAt. Check @lem_letloc_rename_at.

(** lem:subst-val and lem:rename-var on typing trees: the tree built from the given one *)
Check @tsrule. Check @tsjudg. Check @tslab. Check @rnb. Check @tschild. Check @tst. Check @tst_node. Check @tconcl_tst.
Check @tsrule_var. Check @tsrule_other. Check @subtree_at_tst. Check @label_at_tst. Check @label_at_tst_inv.
Check @IsNode_tst. Check @case_clauses_tslab. Check @ClauseComplete_tst. Check @judg_theta_tsjudg. Check @TI.
Check @ExpPrem_ts. Check @PatPrem_ts. Check @TI_ExpPrem. Check @TI_PatPrem. Check @TsInv_let. Check @rnb_binders.
Check @bind_locs_rnb. Check @rnb_not_yf. Check @TsInv_pat. Check @Rule_Pattern_ts. Check @val_names_sub.
Check @TValid_tst. Check @lem_subst_val_tree. Check @lem_rename_var_tree. Check @subst_val_tree_nodes.

(** lem:clause-complete-stable: the twelve transformations *)
Check @cc_stable_rename_var. Check @cc_stable_rename_atom. Check @cc_stable_subst_reg. Check @cc_stable_subst_loc.
Check @cc_stable_subst_val. Check @cc_stable_subst_fresh. Check @cc_stable_weaken_gs. Check @cc_stable_weaken_c.
Check @cc_stable_weaken_u. Check @cc_stable_strengthen_a. Check @cc_stable_transport. Check @cc_stable_world_weaken.

(** lem:logview: the five items at a write log *)
Check @logview_allocated. Check @wo_occ_inj. Check @logview_once. Check @logview_stamps. Check @snoc_Stamp.
Check @snoc_Lookup. Check @logview_append. Check @logview_widen. Check @logview_widen_needs. Check @lem_logview.

(** lem:unstarted-empty: no member at a region where nothing resolves *)
Check NoResolutionAt. Check InFamily. Check @unstarted_empty_core. Check @lem_unstarted_empty.
Check @lem_unstarted_empty_unstarted. Check @no_key_no_resolution. Check @outside_theta. Check @missing_alloc_key.
Check @unstarted_observe.

(** lem:write-once: the single-step store effect, at the step's own redex and its typing node *)
Check @WriteOnceB. Check @write_once_excl. Check @write_once_core. Check @lem_write_once. Check @write_once_store_iff.

(** lem:body-local-regions: input allocation-region keys at every node; the function-body form *)
Check @jin_IsExpOrPat. Check @jin_det. Check @lr_child_keyed. Check @child_keys. Check @bl_theta_child.
Check @bl_theta_path. Check @node_keys. Check @enclosing_letregions. Check @node_keys_enclosing. Check @node_keys_out.
Check @letregion_exit. Check @fun_body. Check @StartedOnly_keys. Check @lem_body_local_regions.
Check @lem_body_local_regions_enclosing.

(** lem:body-after: consumable provenance, After arguments by address, the function-body form *)
Check expr_letlocs. Check pat_letlocs. Check s_letlocs. Check @mjoin_map_elem_atom. Check @sub_letlocs.
Check @binder_in_letlocs. Check WriterIn. Check @WriterIn_child. Check @WriterIn_root. Check @ConsProv. Check @cp_root.
Check @letregion_U. Check @consumable_prov. Check @after_arg_U. Check @after_provenance. Check @body_after_core.
Check @lem_body_after.

(** lem:read-wants-nursery: the six allocation lookups and pending occupancy at a nonroot lookup *)
Check a_lookup. Check lookup_rule. Check jinputs. Check @a_lookup_rule. Check @a_lookup_holds. Check @a_lookup_defined.
Check @lem_read_wants_nursery. Check @read_wants_nursery_at. Check @rwn_entry_pending. Check @rwn_data. Check @rwn_after.
Check @rwn_start.

(** lem:straddle: the source's argument (swf:straddler at the entry), the source's statement at a T-App instance and
    node, and the T-App descendant premise alone *)
Check @straddle_pos_eta. Check @straddle_core. Check @lem_straddle. Check @lem_straddle_node. Check @straddle_by_rule.

(** lem:world-adequacy: the runtime frame, Freshen, the location substitution, the nine contractions, the context *)
Check RtOcc. Check rt_frame. Check RtAdq. Check @Adequate_rt. Check @RtAdq_of_judg. Check @wa_expr_names_fill.
Check @pat_names_in_case. Check @fd_names_in. Check @fresh_transition_expr. Check @fresh_transition_fd.
Check @store_names_snoc'. Check @menv_names_insert_sub. Check @menv_names_union_sub. Check @ExprAdq_no_region_binder.
Check @FrA. Check @FrA_sub. Check @FrA_suffix. Check @ren_region_cons_ne. Check @ren_region_cons_other.
Check @ren_region_app_other. Check @FrA_push_other. Check @FrA_app_other. Check @binder_pairs_other. Check @LocAdq_ren.
Check @LtyAdq_ren. Check @FrA_loc. Check @ValAdq_ren. Check @LtyAdq_ren'. Check @LeAdq_ren. Check @ExprAdq_fr.
Check @ExprAdq_freshen. Check @LSAdq. Check @LSAdq_ext. Check @LocAdq_ls.
Check @LtyCoherent_ls. Check @LtyAdq_ls. Check @ValAdq_ls. Check @LeAdq_ls. Check @ExprAdq_ls. Check @ls_pos_some.
Check @dapp_LSAdq. Check @NewAvoid_sub'. Check @ExprAdq_refill. Check @NewAvoid_refl. Check @RedexTyped.
Check @RtAdq_same. Check @letloc_menv. Check @vec_subst_vals. Check @world_basic. Check @world_adequacy_core.
Check @world_adequacy_frame. Check @lem_world_adequacy.

(** def:name-permutation: three bijections, each with its two-sided inverse; the inverse, identity and composition;
    a bijection from an injective, surjective function; the source's condition on declared function names; the
    action on names, syntax, schemes, declarations, programs, bootstrap data, supplies, the store, families,
    states, name-keyed maps (key and value together), location sets, judgments, rule data, labels and trees *)
Check NamePerm. Check perm_inv. Check perm_id. Check perm_comp. Check @bij_inv. Check @perm_of_bij. Check FixesFuns.
Check pm_name. Check pm_pos. Check pm_loc. Check pm_addr. Check pm_lty. Check pm_le. Check pm_val. Check pm_binder.
Check pm_expr. Check pm_pat. Check pm_scheme. Check pm_fd. Check pm_funs. Check pm_top. Check pm_boot. Check pm_supply.
Check pm_event. Check pm_store. Check pm_obs. Check pm_fam. Check pm_state. Check pm_theta. Check pm_tenv.
Check pm_locset. Check pm_cenv. Check pm_aenv. Check pm_menv. Check pm_tyctx. Check pm_alctx. Check pm_ej.
Check pm_pj. Check pm_fj. Check pm_prj. Check pm_judg. Check pm_rule. Check pm_lab. Check pm_tree.

(** def:name-permutation, laws: injectivity and surjectivity; lookup at image and arbitrary keys; round trips,
    identity and composition (Leibniz, or pointwise where a family is inside); undefinedness of families and
    observations; the allocation operations, region-typing reads, freshness, field links, sources and chains *)
Check @pv_inj. Check @pa_inj. Check @pr_inj. Check @perm_inv_inv. Check @pv_surj. Check @pa_surj. Check @pr_surj.
Check @perm_of_bij_spec. Check @lookup_kmap_inv. Check @kmap_compose. Check @kmap_id. Check @kmap_ext.
Check @kmap_list_to_map. Check @pm_pos_inv. Check @pm_pos_inv_r. Check @pm_loc_inv. Check @pm_loc_inv_r.
Check @pm_loc_eq_iff. Check @forall_pm_loc. Check @pm_lty_inv. Check @pm_le_inv. Check @pm_val_inv.
Check @pm_binder_inv. Check @pm_name_inv. Check @pm_name_inv_r. Check @pm_obs_inv. Check @pm_expr_inv.
Check @pm_pat_inv. Check @pm_scheme_inv. Check @pm_fd_inv. Check @pm_funs_inv. Check @pm_top_inv.
Check @pm_boot_inv. Check @pm_supply_inv. Check @pm_store_inv. Check @pm_fam_inv. Check @pm_fam_None.
Check @pm_fam_Some. Check @pm_fam_proper. Check @pm_state_inv. Check @pm_state_proper. Check @lookup_pm_theta.
Check @lookup_pm_theta'. Check @lookup_pm_tenv. Check @lookup_pm_tenv'. Check @lookup_pm_cenv. Check @lookup_pm_cenv'.
Check @lookup_pm_aenv. Check @lookup_pm_aenv'. Check @lookup_pm_menv. Check @lookup_pm_menv'.
Check @elem_of_pm_locset. Check @pm_locset_bij. Check @MkLoc_pm_locset. Check @pm_theta_insert.
Check @pm_tenv_insert. Check @pm_cenv_insert. Check @pm_aenv_insert. Check @pm_aenv_delete. Check @pm_locset_union.
Check @pm_locset_singleton. Check @pm_locset_filter. Check @pm_locset_list_to_set. Check @pm_bind_vars.
Check @pm_bind_locs. Check @pm_tenv_list_to_map. Check @pm_fun_ctx. Check @pm_aenv_proper. Check @pm_alctx_proper.
Check @TyAt_pm. Check @PathsAt_pm. Check @DescAt_pm. Check @PathsReg_pm. Check @pm_fam_const. Check @pm_fam_point.
Check @pm_fam_desc. Check @observe_pm. Check @Observe_pm. Check @ObsAt_pm. Check @a_start_pm. Check @a_point_pm.
Check @a_desc_pm. Check @StartedOnly_pm. Check @SeedSet_pm. Check @a_insert_pm. Check @a_remove_pm.
Check @elem_of_pm_names. Check @tenv_names_pm. Check @locset_names_pm. Check @cenv_names_pm. Check @AEnvOcc_pm.
Check @FreshCtx_pm. Check @InFieldLinks_pm. Check @le_source_pm. Check @InSources_pm. Check @FieldChain_pm.
Check @ChainRoot_pm. Check @pm_theta_inv. Check @pm_tenv_inv. Check @pm_cenv_inv. Check @pm_menv_inv.
Check @pm_locset_inv. Check @pm_aenv_inv. Check @pm_tyctx_inv. Check @pm_alctx_inv. Check @pm_judg_inv.
Check @pm_rule_inv. Check @pm_lab_inv. Check @pm_tree_inv. Check @pm_expr_id. Check @pm_fd_id. Check @pm_theta_id.
Check @pm_tenv_id. Check @pm_cenv_id. Check @pm_locset_id. Check @pm_aenv_id. Check @pm_expr_comp. Check @pm_fd_comp.
Check @pm_theta_comp. Check @pm_tenv_comp. Check @pm_cenv_comp. Check @pm_locset_comp. Check @pm_aenv_comp.
Check @pm_menv_id. Check @pm_store_id. Check @pm_supply_id. Check @pm_boot_id. Check @pm_fam_id. Check @pm_menv_comp.
Check @pm_store_comp. Check @pm_supply_comp. Check @pm_boot_comp. Check @pm_fam_comp.

(** thm:equivariance, typing item: every rule carried; the permuted tree valid in the permuted function world, node
    for node; validity reflected; derivability both ways for every judgment form at any Γ; clause-completeness;
    function names *)
Check @tconcl_pm. Check @ExpPrem_pm. Check @PatPrem_pm. Check @FunctionLookup_pm. Check @SchemeForm_pm.
Check @expr_locvals_pm. Check @Rule_Var_pm. Check @Rule_ConcLoc_pm. Check @Rule_App_pm. Check @Rule_Data_pm.
Check @Rule_Let_pm. Check @Rule_Pattern_pm. Check @Rule_Case_pm. Check @Rule_Start_pm. Check @Rule_Tags_pm.
Check @Rule_Field_pm. Check @Rule_After_pm. Check @Rule_LetRegion_pm. Check @Rule_FunDef_pm. Check @Rule_Program_pm.
Check @ProgCtx_pm. Check @TValid_pm. Check @label_at_pm. Check @IsNode_pm. Check @rule_name_pm. Check @judg_theta_pm.
Check @role_at_pm. Check @ClauseComplete_pm. Check @pm_tree_shape. Check @pm_tree_children. Check @TValid_pm_reflect.
Check @TValid_pm_iff. Check @Derives_pm. Check @ClauseComplete_rel. Check @Derives_pm_converse.
Check @derivable_pm_iff. Check @Typing_pm_iff. Check @derivable_cc_pm_iff. Check @thm_equivariance_typing.
Check @expr_names_pm. Check @expr_names_call_pm.

(** def:name-permutation, the runtime state: the store's events in order, addresses, stamps, write-once, written and
    maximum indices, the write log; traversal derivations node for node and their read sets; resolution, allocated
    positions, the location map's formation; realization, allocation well-formedness, members and frontiers, chains *)
Check @pm_vinst. Check @pm_vtree. Check @pm_vj. Check @pm_addrset. Check @forall_pr. Check @forall_pa.
Check @forall_pm_pos. Check @pm_addr_inv. Check @pm_addr_inv_r. Check @forall_pm_addr. Check @lookup_pm_store.
Check @length_pm_store. Check @addrs_pm. Check @elem_of_addrs_pm. Check @WriteOnce_pm. Check @Lookup_pm.
Check @TagAt_pm. Check @written_at_pm. Check @Stamp_pm. Check @max_idx_pm. Check @cells_pm. Check @WLog_pm.
Check @Extends_pm. Check @vconcl_pm. Check @premises_pm. Check @InstOK_pm. Check @Valid_pm_fwd. Check @pm_vtree_inv.
Check @pm_vtree_inv_r. Check @elem_of_subtrees_pm. Check @elem_of_reads_pm. Check @reads_pm.
Check @pm_addrset_disjoint. Check @pm_addrset_inv. Check @Valid_pm. Check @VWF_pm_fwd. Check @VWF_pm.
Check @MRes_pm_fwd. Check @MRes_pm. Check @MRes_pm'. Check @AllocPos_pm. Check @MDef_pm. Check @MDef_pm'.
Check @MKeysTyped_pm_fwd. Check @MAtomsUnique_pm_fwd. Check @AOfSort_pm_fwd. Check @AShape_pm_fwd.
Check @WLog_AllocPos_pm. Check @Observe_loc_pm. Check @Observe_phi_pm. Check @Realizes_pm_fwd. Check @CReal_pm_fwd.
Check @EntryWritten_pm. Check @EntryPending_pm. Check @AllocWF_pm_fwd. Check @Nursery_pm_fwd. Check @ClaimsWalk_pm_fwd.
Check @EndOf_pm. Check @MemberReads_pm. Check @MemBoundary_pm. Check @Front_pm. Check @Pred_pm_fwd.
Check @PosChain_pm_fwd. Check @FieldJoined_pm. Check @ChainRoot_pm_iff.

(** def:storewf under a permutation: all fourteen clauses, and the converse with families returned pointwise *)
Check @Spans_pm. Check @Complete_pm_fwd. Check @ClaimsCover_pm_fwd. Check @ClaimsDisjoint_pm_fwd.
Check @ChainsRoots_pm_fwd. Check @ChainsUses_pm_fwd. Check @ChainsEntry_pm_fwd. Check @Chains_pm_fwd.
Check @EntryMax_pm_fwd. Check @NodeOrder_pm_fwd. Check @CursorCut_pm_fwd. Check @Straddler_pm_fwd.
Check @MemberFront_pm_fwd. Check @NurseryCross_pm_fwd. Check @StoreWF_pm_fwd. Check @StoreWFDomain_pm. Check @StoreWF_pm.

(** thm:equivariance, well-formedness item: occurrence lists at atoms and regions, binder uniqueness and scope
    discipline, containment, adequacy of the complete frame, discharge, formation, the invariant, the witness both
    ways, and the equivalence; no condition on function names *)
Check @nv. Check @NVRel. Check @NVRel_elem. Check @expr_names_nv. Check @fundecl_names_nv. Check @fundecls_names_nv.
Check @elem_of_menv_names_pm. Check @store_names_pm. Check @StaticOcc_pm. Check @Grounded_pm_fwd.
Check @expr_binders_pm. Check @sb_atoms_pm. Check @sb_regions_pm. Check @SiteRel. Check @sites_pm.
Check @sites_pm_elem. Check @MainScope_pm_fwd. Check @Isolated_pm. Check @DeclScope_pm_fwd.
Check @SinglyBoundAgainst_pm_fwd. Check @LocAdq_pm. Check @LtyCoherent_pm. Check @ExprAdq_pm.
Check @Adequate_frame_pm_fwd. Check @Discharged_pm_fwd. Check @DischargedOutright_pm_fwd. Check @CfgFormation_pm_fwd.
Check @WfInv_pm_fwd. Check @CfgWFAt_pm_fwd. Check @CfgWFAt_pm_bwd. Check @funs_typed_pm. Check @CfgWF_pm.
Check @thm_equivariance_cfgwf.

(** thm:equivariance item 3: the step's operations (Results/PermOps.v) *)
Check @pm_ctx. Check @pm_cfg. Check @pm_ren. Check @pm_vmap. Check @pm_ls. Check @CallsFixed. Check @FunsFixed.
Check @lookup_map_list. Check @map_list_fmap. Check @fill_pm. Check @pm_ctx_inv. Check @pm_cfg_inv.
Check @ren_lookup_pm. Check @as_atom_pm. Check @as_region_pm. Check @as_var_pm. Check @ren_atom_pm.
Check @ren_region_pm. Check @ren_var_pm. Check @ren_pos_pm. Check @ren_loc_pm. Check @ren_lty_pm. Check @ren_le_pm.
Check @ren_val_pm. Check @shadow_pm. Check @binder_names_pm. Check @rn_binder_pm. Check @rn_pm.
Check @atom_rename_pm. Check @region_rename_pm. Check @pm_ren_zip. Check @case_ren_pm. Check @pm_es. Check @take_pm.
Check @fr_binders_pm. Check @fr_pm. Check @freshen_pm. Check @lookup_pm_vmap. Check @lookup_pm_vmap'.
Check @pm_vmap_delete. Check @pm_vmap_foldr_delete. Check @pm_vmap_singleton. Check @sv_pm. Check @vsub_pm.
Check @zip_fmap_both. Check @vec_subst_pm. Check @val_names_pm'. Check @elem_of_sub_names_pm. Check @is_var_name_pm.
Check @SafeAR_pm. Check @vmap_locs_pm. Check @osub_pm. Check @dapp_sigma_pm. Check @pm_lspair. Check @ls_pairs_pm.
Check @ls_pos_pm. Check @ls_atom_pm. Check @ls_loc_pm. Check @ls_lty_pm. Check @ls_le_pm. Check @ls_val_pm.
Check @ls_expr_pm. Check @LSWF_pm. Check @pos_child_pm. Check @case_pos_pm. Check @case_poss_pm. Check @case_vals_pm.
Check @case_binds_pm. Check @pm_menv_case_binds. Check @pm_menv_insert. Check @snoc_pm. Check @fundecls_names_pm.
Check @elem_of_transition_names_pm. Check @FreshForTransition_pm. Check @FreshPicks_pm. Check @NAtom_fmap_pm.
Check @CallsDecl. Check @JCallsDecl. Check @Typing_calls. Check @calls_fixed_of_decl. Check @calls_fixed_of_typed.
Check @funs_fixed_of_typed. Check @FixesFuns_inv.

(** thm:equivariance item 3: steps and runs (Results/PermStep.v) *)
Check @letval_safe. Check @cfg_letval_safe. Check @cfg_dcase_safe. Check @case_vals_locs. Check @cfg_calls_fixed.
Check @SubstSafe. Check @cfg_subst_safe. Check @bs_eq. Check @BasicStep_pm_gen. Check @BasicStep_pm.
Check @pm_cfg_inv_r. Check @pm_cfg_inj. Check @step_pm_fwd. Check @step_pm_bwd. Check @step_pm_iff. Check @WFAt.
Check @steps_pm_fwd. Check @steps_pm_bwd. Check @steps_pm_iff.

(** thm:equivariance: the type-safety corollary and the bundle (Results/PermSafety.v) *)
Check @lty_pair_pm. Check @BRel_pm. Check @BRel_pm'. Check @Consistent_pm. Check @pm_pair. Check @scheme_pairs_pm'.
Check @b_pairs_pm. Check @PairsConsistent_pm. Check @program_theta_pm. Check @AnnDeclared_pm.
Check @SchemeDeclared_pm. Check @DeclaredAnn_pm. Check @SinglyBound_pm. Check @rlabel_pm. Check @ProgDeriv_pm.
Check @AdmittedWith_pm. Check @init_cfg_pm. Check @ThetaExt_pm. Check @pm_expr_val. Check @SafeCfg.
Check @TypeSafeAt. Check @SafeCfg_pm. Check @reach_pm_iff. Check @TypeSafeAt_pm_fwd. Check @TypeSafeAt_pm.
Check @TypeSafetyHyps. Check @type_safety_hyps_pm_fwd. Check @type_safety_hyps_pm. Check @type_safety_pm.
Check @thm_equivariance.

(** lem:transport, the pending-extension census (Lean's [CensusInv], [HasType.census]) *)
Check @StrictBelow. Check @StrictBelow_ext. Check @StrictBelow_extend. Check @pos_extend_nil'. Check @jNin.
Check @jNout. Check @ExtInv. Check @ei_n. Check @ei_a. Check @ei_nb. Check @ei_ab. Check @ei_phi. Check @XAvoid.
Check @XAvoid_mono. Check @XAvoid_atom. Check @XAvoid_region. Check @ExtInv_obs. Check @ExtInv_proper.
Check @ExtInv_update. Check @ExtInv_bound. Check @ExtInv_start. Check @loc_mk_eta. Check @RNone. Check @AtNode_cases.
Check @RNone_node. Check @val_rnone. Check @XGoal. Check @c_value. Check @c_app. Check @c_data.
Check @RNone_root_none. Check @DescAt_split. Check @desc_set_split. Check @c_start. Check @c_tags. Check @c_field.
Check @c_after. Check @c_pattern. Check @c_let. Check @c_case. Check @c_letregion. Check @ext_census.
Check @census_restrictions.

(** lem:transport, write containment at each node's own Θ (Lean's [writes_inR]) *)
Check @DescClosed. Check @Pin. Check @ObsIn. Check @ObsIn_obs. Check @ObsIn_proper. Check @desc_in.
Check @OwnWrite_dec. Check @own_write_in. Check @local_in. Check @WGoal. Check @writes_in_aux. Check @writes_in.

(** lem:preservation-ap, the call-specific transport (Lean's [ap_transportR]) *)
Check @Desc_trans. Check @obs_loc_pos. Check @obs_region_typed. Check @call_aenv. Check @call_aenv_defined.
Check @call_aenv_in. Check @call_aenv_out. Check @call_aenv_sort. Check @call_aenv_keys. Check @call_aenv_dom.
Check @desc_closed. Check @below_out. Check @call_transport. Check @desc_set_out. Check @dapp_binders_fresh_AN.
Check @call_transport_state. Check @dapp_transport_cfgwf.

(** lem:subst-loc *)
Check @strip_prefix. Check @start_regions. Check @sl_sigma. Check @sl_atom. Check @sl_pos. Check @sl_loc.
Check @sl_tenv. Check @sl_locset. Check @sl_cenv. Check @sl_tgt. Check @sl_aenv. Check @sl_tyctx. Check @sl_alctx.
Check @sl_ej. Check @sl_pj. Check @sl_judg. Check @data_region. Check @sl_atom_o. Check @sl_rule. Check @sl_lab.
Check @sl_tree. Check @sigma_out. Check @RegsAtJ. Check @regsj_node. Check @regsj_root. Check @outj_root.
Check @outj_root_pat. Check @tree_regions_j. Check @strip_prefix_app. Check @strip_prefix_Some. Check @sl_sigma_wf.
Check @lsl_sl. Check @sp_R. Check @sp_other. Check @sp_extend. Check @sp_region. Check @sa_other. Check @sa_R.
Check @sloc_MkLoc. Check @lsl_MkLoc. Check @lsl_pos. Check @lsl_atom. Check @lsl_other. Check @lsl_extend. Check @Sp.
Check @sp_inj. Check @sa_inj_R. Check @lsl_inj. Check @sl_locset_elem. Check @sl_locset_inv. Check @sl_locset_iff.
Check @sl_locset_union. Check @sl_locset_singleton. Check @sl_locset_empty. Check @lsl_region_ne.
Check @sl_locset_filter. Check @slA_R'. Check @slA_R. Check @slA_other. Check @stg_prefix. Check @stg_off.
Check @stg_proper. Check @sl_aenv_proper. Check @stg_insert_other. Check @sl_aenv_insert_other.
Check @sl_aenv_delete_other. Check @TypeAt_pre. Check @PathOf_pre. Check @Desc_pre. Check @Desc_pre_off.
Check @TyAt_sl. Check @PathsAt_sl. Check @DescAt_sl. Check @sl_obs. Check @ObsAt_sl. Check @ObsAt_sl_refl.
Check @Observe_sl_off. Check @a_desc_sl_R. Check @a_point_sl_R. Check @a_desc_sl_other. Check @a_point_sl_other.
Check @a_start_sl_other. Check @a_insert_sl_other. Check @a_remove_sl_other. Check @sl_alctx_proper.
Check @sl_tenv_insert. Check @Sp_from. Check @le_source_sl. Check @CSp. Check @CSp_key. Check @sl_cenv_lookup.
Check @sl_cenv_inv. Check @sl_cenv_insert. Check @InFieldLinks_sl. Check @InSources_sl. Check @FieldChain_sl.
Check @ChainRoot_sl. Check @sa_ne. Check @loc_names_lsl_atom. Check @loc_names_lsl_region. Check @atom_fresh_loc.
Check @region_fresh_loc. Check @lty_names_lsl. Check @locexpr_names_sl. Check @locexpr_locs. Check @lookup_sl_tenv.
Check @FreshCtx_sl_atom. Check @FreshCtx_sl_region. Check @FreeJ. Check @FreeJ_loc. Check @FJ_e. Check @FJ_static.
Check @FJ_Σ. Check @FJ_N. Check @FJ_U. Check @FJ_Γ. Check @FJ_C. Check @FJ_t. Check @FJ_N'. Check @FJ_U'.
Check @FJ_R'. Check @FJ_L'. Check @FJ_AR'. Check @FJp_p. Check @FJp_t. Check @FJp_R'. Check @FJp_L'.
Check @ExpPrem_sl. Check @PatPrem_sl. Check @lty_loc_sl. Check @Rule_Var_sl. Check @Rule_ConcLoc_sl.
Check @Rule_App_sl. Check @Sp_pos. Check @a_desc_sl_at. Check @a_point_sl_at. Check @ObsAt_loc. Check @Rule_Data_sl.
Check @ChainRoot_Sp. Check @Rule_Pattern_sl. Check @Rule_Case_sl. Check @FreshCtx_letloc. Check @nin_sl. Check @ne_sl.
Check @Rule_Start_sl. Check @image_at. Check @Rule_Tags_sl. Check @Rule_Field_sl. Check @Rule_After_sl.
Check @Rule_LetRegion_sl. Check @desc_img. Check @desc_img_inv. Check @after_N_sl. Check @tags_N_sl.
Check @sl_bind_vars. Check @sl_bind_locs. Check @sl_tree_node. Check @tconcl_sl. Check @AfterOK. Check @SubjOK.
Check @TAgree. Check @StartedIn. Check @NodeInv. Check @started_eq. Check @started_insert_ne. Check @started_desc.
Check @started_point. Check @TValid_sl. Check @JNOcc_LabelOcc. Check @free_nodes. Check @rule_name_sl.
Check @child_role_sl. Check @judg_theta_sl. Check @role_at_sl. Check @case_clauses_sl. Check @ClauseComplete_sl.
Check @TargetAvoids. Check @lem_subst_loc. Check @lem_subst_loc_nodes. Check @sigma_out_single.
Check @sigma_out_typed. Check @start_regions_pat.

(** lem:pinned *)
Check @lem_pinned. Check letloc_bind. Check is_letloc_rule. Check @letloc_fresh_node. Check @FreshCtx_not_static.

(** lem:nursery *)
Check JStat. Check ValidDesc. Check @ValidDesc_prefix. Check DestReq. Check View. Check @node_view. Check InN. Check ThreadN.
Check LocalAdd. Check @nursery_intro. Check @nursery_intro_at. Check @nursery_pattern. Check @nursery_out. Check IntroIn. Check PendProv.
Check @pending_prov. Check BindsIn. Check @BindsIn_child. Check @IntroIn_child. Check SigmaHas. Check @sigma_grows.
Check @no_bind_sigma. Check NoAt. Check NodeNoAt. Check @atom_prov. Check @noat_root.

(** lem:disjoint *)
Check @lem_disjoint. Check @lem_disjoint_src.

(** lem:disjoint-descends *)
Check InDisj. Check NodeDisj. Check @disjoint_descends. Check @lem_disjoint_descends. Check @lem_disjoint_descends_pat.
Check @nd_root. Check @bind_locs_elem. Check @fresh_loc_notin. Check @cc_clause. Check @child_ok.

(** lem:result-loc *)
Check @result_dest. Check @lem_result_loc. Check @DestReq_in.

(** The source's program examples, each at its own declarations. Imported
    here, after every other entry, so that no name above resolves to them;
    the derivations' nodes (modules [TN], [CP]) are not listed. *)
From SoCal Require Import Examples.ProgRun Examples.TreeNode Examples.AfterUnwritten Examples.Copy.

(** prose/ex-tree-node (Examples/TreeNode.v) *)
Check @DDt. Check @DDt_wf. Check @tn_prog.
Check @tn_boot. Check @tn_main_eq.
Check @tn_three_forms. Check @tn_theta.
Check @tn_admitted. Check @tn_is_admitted.
Check @tn_root_inputs. Check @tn_node_chain. Check @tn_tags_chain. Check @tn_after_ready.
Check @tn_init. Check @tn_step1. Check @tn_step2.
Check @tn_step3. Check @tn_step4. Check @tn_step5.
Check @tn_step6. Check @tn_step7. Check @tn_step8.
Check @tn_step9. Check @tn_step10.
Check @tn_trace. Check @tn_trace_steps.
Check @tn_run_nsteps. Check @tn_run.
Check @tn_trace_theta. Check @tn_final_store.
Check @tn_event_order. Check @tn_readback.
Check @tn_type_safe. Check @tn_safe_initial.
Check @tn_safe_final. Check @tn_trace_safe.

(** prose/ex-after-unwritten (Examples/AfterUnwritten.v) *)
Check @au_prog. Check @au_main_swap.
Check @au_tags_pending. Check @au_untypable.
Check @au_untypable_sigma. Check @au_untypable_unconsumable.
Check @au_no_prog_typing. Check @au_rejected.
Check @au_not_admitted.

(** prose/ex-copy (Examples/Copy.v) *)
Check @DDn. Check @DDn_wf. Check @cp_theta. Check @cp_admitted. Check @cp_is_admitted.
Check @cp_fun_typed. Check @cp_binder_pos. Check @cp_pattern_node. Check @cp_call_ready.
Check @cp_letregion_body_theta. Check @cp_init.
Check @cp_step1. Check @cp_step1_reduct. Check @cp_step2.
Check @cp_step3. Check @cp_step4. Check @cp_step5.
Check @cp_step6. Check @cp_step7. Check @cp_step8.
Check @cp_step9. Check @cp_step10. Check @cp_step11.
Check @cp_step12. Check @cp_step13. Check @cp_step14.
Check @cp_step15. Check @cp_trace. Check @cp_trace_steps.
Check @cp_run_nsteps. Check @cp_run. Check @cp_trace_theta.
Check @cp_dapp_data. Check @cp_dcase_data. Check @cp_final_store.
Check @cp_final_expr. Check @cp_readback.
Check @cp_input_readback. Check @cp_type_safe.
Check @cp_safe_initial. Check @cp_safe_final.
Check @cp_trace_safe.

From SoCal Require Import Avoids Relocation Results.Avoids Results.Relocation Examples.Avoids Examples.Relocation.

(** def:avoids (every object the definition names, the three binder classes, paths holding no name, the bridges
    to [TargetAvoids], [Avd], [AvdE], [TAvoid], [LSApplicable] and [ObjAvoids]) *)
Check IsLR. Check BoundLR. Check OccAvoid. Check NamesAvoid. Check loc_avoids. Check pos_avoids.
Check tenv_entry_avoids. Check cenv_entry_avoids. Check theta_entry_avoids. Check menv_entry_avoids.
Check aenv_entry_avoids. Check obs_value_names. Check obs_entry_avoids. Check member_avoids.
Check ls_source_avoids_at. Check ls_target_avoids_at. Check ls_source_avoids. Check ls_target_avoids.
Check region_avoids. Check rs_source_avoids. Check rs_target_avoids.
Check @bound_atom_iff. Check @bound_region_iff. Check @BoundLR_atom. Check @BoundLR_region. Check @not_BoundLR_var.
Check @pos_names_extend. Check @loc_names_extend. Check @loc_names_spec. Check @NamesAvoid_iff. Check @NamesAvoid_app.
Check @NamesAvoid_novar. Check @loc_avoids_iff. Check @loc_avoids_extend. Check @pos_avoids_iff.
Check @tenv_entry_avoids_iff. Check @cenv_entry_avoids_iff. Check @theta_entry_avoids_iff. Check @menv_entry_avoids_iff.
Check @aenv_entry_avoids_iff. Check @member_avoids_iff. Check @ls_source_avoids_at_iff. Check @rs_source_avoids_iff.
Check @rs_target_avoids_iff. Check @TargetAvoids_iff. Check @Avd_iff. Check @AvdE_iff. Check @obs_at_loc_pos.
Check @region_avoids_iff. Check @obs_entry_avoids_iff. Check @TAvoid_iff. Check @LSApplicable_iff. Check @ObjAvoids_iff.
Check @exav_source_not_target. Check @exav_target_not_source. Check @exav_key_not_value. Check @exav_value_not_key.
Check @exav_start_region. Check @exav_aenv_family. Check @exav_region_not_path. Check @exav_var_binder_ignored.
Check @exav_clause_var_ignored. Check @exav_clause_atom. Check @exav_not_freshness. Check @exav_region_subst.

(** def:locsubst (relocations: the conditions and the induced actions and their laws; the action of a location
    substitution as a relocation with the designated sets; its actions on variable environments and location sets
    at any number of roots) *)
Check IsRelocation. Check lm_lty. Check lm_le. Check lm_val. Check lm_expr. Check lm_pat. Check lm_tenv. Check lm_locset.
Check ls_MA. Check ls_MR. Check ls_TA. Check ls_tenv. Check ls_locset.
Check @lm_lty_eq. Check @lm_tenv_lookup_eq. Check @elem_of_lm_locset. Check @lm_expr_locs. Check @lm_expr_fv_calls.
Check @lm_lty_id. Check @lm_le_id. Check @lm_val_id. Check @lm_expr_id. Check @lm_tenv_id. Check @lm_locset_id.
Check @lm_expr_congr. Check @lm_tenv_congr. Check @lm_locset_congr.
Check @Unmoved. Check @reloc_fixes. Check @reloc_atom_cases. Check @reloc_expr_fixed. Check @reloc_lty_fixed.
Check @reloc_tenv_fixed. Check @reloc_locset_fixed.
Check @ls_MR_iff. Check @ls_MR_pos. Check @ls_relocation. Check @ls_relocation_wf.
Check @ls_lty_lm. Check @ls_tenv_lm. Check @ls_locset_lm. Check @ls_expr_lm. Check @sl_tenv_ls. Check @sl_locset_ls.
Check @ls_MA_par. Check @ls_TA_par.
Check @exrl_s_wf. Check @exrl_r_wf. Check @exrl_n_wf. Check @exrl_p_wf. Check @exrl_shared_prefix. Check @exrl_region_relative.
Check @exrl_TA_needs_roots. Check @exrl_relocation_r. Check @exrl_n_images. Check @exrl_not_injective.
Check @exrl_lands_on_fixed. Check @exrl_set_collision. Check @exrl_relocation_not_bijection. Check @exrl_prefix_overlap.
Check @exrl_term.

From SoCal Require Import LocSubstEnv Results.LocSubstEnv Examples.LocSubstEnv.

(** def:locsubst (constraint and allocation environments at any number of roots: [Cσ] defined at injectivity on
    [dom C], [Aσ] at prefix separation, domain regions removed first, families read raw; the one-root agreement and
    its limit at a self-target; typed observation through the raw action) *)
Check ls_cenv. Check LSCInj. Check ls_cenv_def. Check ls_dregions. Check ls_tregions. Check PosApart. Check PrefixSep.
Check ls_under. Check ls_hit. Check ls_tgt. Check ls_aenv. Check ls_aenv_def. Check ls_obs.
Check @LSCInj_dec. Check @PosApart_dec. Check @PrefixSep_dec.
Check @ls_cenv_inv. Check @ls_cenv_collision. Check @ls_cenv_def_None. Check @ls_cenv_def_iff. Check @ls_cenv_def_Some.
Check @ls_cenv_lookup_dom. Check @ls_cenv_binding. Check @ls_cenv_dom. Check @ls_cenv_lookup_Some.
Check @ls_cenv_lookup_None. Check @ls_cenv_preimage_unique. Check @ls_cenv_sl. Check @sl_cenv_def.
Check @lookup_foldr_delete_gen. Check @lookup_foldr_insert_gen. Check @ls_tregions_spec. Check @ls_dregions_pos.
Check @ls_aenv_lookup. Check @ls_aenv_domain. Check @ls_aenv_target. Check @ls_aenv_other. Check @ls_aenv_def_Some.
Check @ls_aenv_def_None. Check @ls_under_spec. Check @PrefixSep_apart. Check @ls_under_unique. Check @ls_hit_sound.
Check @ls_hit_None. Check @ls_hit_spec. Check @ls_tgt_under. Check @ls_tgt_absent. Check @ls_tgt_unstarted.
Check @ls_tgt_partial. Check @ls_tgt_started. Check @ls_loc_under. Check @ls_tgt_off. Check @ls_tgt_proper.
Check @ls_aenv_proper. Check @sl_dregions. Check @sl_pos_R. Check @sl_tregions. Check @sl_prefixsep. Check @sl_atom_ls.
Check @sl_hit. Check @ls_aenv_sl. Check @ls_aenv_def_sl. Check @sl_self_mismatch. Check @ls_aenv_observe_moved.
Check @ls_aenv_observe_off.
Check @exle_cs_inj. Check @exle_cenv_shared. Check @exle_cenv_moved_moved. Check @exle_cenv_moved_unmoved.
Check @exle_aenv_shared. Check @exle_aenv_disjoint. Check @exle_aenv_overlap. Check @exle_aenv_sources.
Check @exle_aenv_chain. Check @exle_aenv_self.

(** Traversal decision and def:front's totality *)
From SoCal Require Import TraversalDecide Results.TraversalDecide Examples.TraversalDecide.
Check tof. Check tyat. Check is_cursor. Check ctor_cands. Check tag_at. Check fac_phase. Check self_phase. Check mk_inst.
Check trav. Check traversals. Check ty_at. Check front_of. Check cur_size. Check in_cone. Check cone_size.
Check @hd_filter_Some. Check @hd_filter_is_Some. Check @filter_length_mono. Check @filter_length_lt.
Check @last_cons_lookup. Check @fmap_seq_cons. Check @map_fold_andb. Check @cur_size_sub.
Check @tof_spec. Check @tyat_spec. Check @ty_at_spec. Check @is_cursor_spec. Check @ctor_cands_spec.
Check @fac_phase_sound. Check @self_phase_sound. Check @fac_phase_complete. Check @self_phase_complete.
Check @in_cone_dec. Check @cone_size_le. Check @cone_size_pos. Check @cone_size_child. Check @cone_size_next.
Check @tag_at_Lookup. Check @Lookup_tag_at. Check @trav_sound. Check @trav_complete.
Check @traversals_sound. Check @traversals_VWF. Check @traversals_complete. Check @traversals_nil_iff.
Check @traversals_tree. Check @VWF_decide. Check @VWF_ex_dec. Check @TyAt_VWF_dec.
Check @Front_total. Check @Front_unresolved. Check @Front_defined_iff. Check @Front_exists_unique.
Check @Front_front_of. Check @front_of_pending. Check @front_of_resolved. Check @front_of_traversal.
Check @front_of_traversal_eq. Check @front_of_failed.
Check @extd_node. Check @extd_box. Check @extd_deep. Check @no_traversal. Check @extd_unwritten.
Check @extd_missing_self_child. Check @extd_missing_factored_child. Check @extd_bad_tag. Check @extd_bad_sort.
Check @extd_missing_projection. Check @extd_fuel. Check @extd_fuel_cone. Check @St_node_WO.
Check @extd_front_pending. Check @extd_front_traversal. Check @extd_front_unwritten. Check @extd_front_missing_cell.
Check @extd_front_deep. Check @extd_unresolved. Check @extd_dup. Check @extd_two.

(** def:lexical-scope, def:binder-opening, def:value-subst and the definedness guards of the dynamic rules *)
From SoCal Require Import Results.ClauseDistinct Examples.RawContract.
Check ClND. Check ClPat. Check clnd. Check clnd_pat. Check @clnd_spec. Check @ClND_dec. Check @ClND_let.
Check @ClND_clause. Check @clnd_rn. Check @ClND_rn. Check @ClND_case_subject. Check @ClND_pm. Check @letval_step_iff. Check @case_step_guards. Check @app_step_guards.
Check @vs_nobind. Check @osub_nocapture.
Check @exrc_shadow_atom. Check exrc_rin. Check exrc_rout. Check @exrc_region_open. Check @exrc_shadow_region.
Check exrc_bs. Check exrc_branch. Check @exrc_case_open. Check exrc_ts_q. Check exrc_FDq. Check @exrc_dup_quant.
Check exrc_pats_v. Check exrc_pats_a. Check @exrc_dup_clause_var. Check @exrc_dup_clause_atom. Check exrc_body_n.
Check exrc_FDn. Check @exrc_dup_nested_app. Check @exrc_dup_nested_letval. Check exrc_ev. Check exrc_ea. Check exrc_er.
Check @exrc_plain_captures. Check @exrc_capture_var. Check @exrc_capture_atom. Check @exrc_capture_region.
Check @exrc_case_region. Check @app_vresult.
From SoCal Require Import Examples.RawCase Examples.FirstMatch Results.CaseReduct.
Check exrcs_pats. Check exrcs_r. Check exrcs_θ. Check @exrcs_step. Check exrcs_e_rb. Check exrcs_open_rb.
Check @exrcs_rebind. Check exrcs_e_rg. Check @exrcs_region. Check exrcs_e_dup. Check exrcs_r_dup. Check @exrcs_dup_branch.
Check @case_reduct_textual. Check @case_binder_free. Check @exfm_dup_param.
