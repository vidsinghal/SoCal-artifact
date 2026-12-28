/-
The index of the counted results: every counted result
of the formalism document, under its document label, with the Lean
theorem(s) stating it, its parts and its forms (CORRESPONDENCE.md's
second column, which gives each one's role). `index_entry`
resolves each name, so a missing or renamed theorem breaks the build. Extend
it with each result added to the document.

Printing. With the environment variable `SOCAL_INDEX_PRINT` set,
`lake env lean SoCal/Index.lean` prints every entry: its label, and for each
theorem its source range, docstring and full statement (binders explicit,
nothing elided), followed by the development's own definitions the statement
reads, transitively, each with its source range, for reviewing a statement
against its document counterpart.

Names. A result's theorem is named by its document label, with `:` and `-`
read as `_`: lem:progress-core is `lem_progress_core`. A result stated by
several theorems names each `<label>_<part>`, the part named by what it
covers: a judgment form (`_pat`, the clause judgment; `_expr`), a variant
(`_package`, the document's package form; `_at`, explicit witnesses; `_shape`,
`_corr`, `_keys`, the derivation built with its shape; `_witnessed`, a default
pinned down; `_of`, from fewer hypotheses; `_keeps`, with clause-completeness
and the trace keys carried), or an item (`lem_pair_conditions_census`). The prefixes `lem_`,
`thm_`, `cor_` mark these and nothing else; the other names an entry lists are
namespaced forms (`HasType.`/`PatType.` for the two judgment forms, `NamePerm.`,
`DNode.`, `VWF.`) or the theorems a result is assembled from.

Results stated by theorems not named by their label:
- lem:call-order: `call_order_prov`, `call_order_removal`, `call_order_entry`,
  `call_order_pending_entry`, one per item (call-order:prov, ...), at any
  boundaries `b ⪯ b′` (Rocq's `call_order_*` state the same; Rocq's
  `lem_call_order_*` restrict them to a T-App's input);
- lem:clause-complete-stable: `lem_X_keeps` for X = rename-var, subst-val,
  weaken-gs, weaken-c, weaken-u, strengthen-a, subst-fresh (each lemma X with
  clause-completeness and the trace keys carried), `cc_stable_X` for
  rename-atom, subst-reg, subst-loc, world-weaken, and `lem_transport`;
- lem:pending-paths: `HasType.pending_paths`, `PatType.pending_paths`;
- lem:strengthen-region: `RegionAlloc.strengthen_dec`,
  `RegionAlloc.strengthen_dec_pat`, in the `RegionAlloc.strengthen*` family.

Label-named theorems that state part of their result (the rest is listed with
them): `lem_inversion` (the rule and the value outputs; the other outputs
`lem_inversion_outputs`, `_region`), `lem_sigma_split` (items ss:wf and ss:inj;
item ss:carry `lem_sigma_split_carry`). The expression-judgment suffix is
`_expr` here and `_exp` in Rocq; a bare name may be the form at any node
(`lem_straddle_back`, with `lem_straddle_back_expr` at the expression judgment).

Definitions are not indexed here; CORRESPONDENCE.md maps each to its Lean
declarations. Besides the relations it lists there, the development has total
helpers read through a default (`MGet`, `Cursor.ix`, `front`, `endOf`,
`memberReads`), executable checkers with soundness theorems (`SoCal.Exec`),
and a comparison judgment with one region typing environment (`SoCal.Legacy`).
-/
import SoCal

namespace SoCal

open Lean Elab Command Meta

/-- Auxiliary declarations (matchers, equation lemmas, recursors, generated
helpers) are reported under the declaration that owns them, and a structure's
constructor and projections under the structure. -/
private def auditOwner (env : Environment) (n : Name) : Name := Id.run do
  let mut m := n
  for _ in [0:20] do
    match m with
    | .str p s =>
      if s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" || s.startsWith "_" ||
          s.startsWith "brecOn" || s.startsWith "below" ||
          ["rec", "recOn", "casesOn", "binductionOn", "ibelow", "noConfusion", "noConfusionType",
            "sizeOf_spec", "go", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType"].contains s then
        m := p
      else break
    | _ => break
  if let some (.ctorInfo c) := env.find? m then return c.induct
  if let some info := env.getProjectionFnInfo? m then
    if let some (.ctorInfo c) := env.find? info.ctorName then return c.induct
  return m

/-- Generated instances (deriving handlers) carry no content of the document. -/
private def auditSkip (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "inst"
  | _ => false

/-- The development's definitions (not theorems) a declaration's statement
reads, closed under reading, breadth first, each with its depth (1: named by
the statement itself). -/
private def auditDefsClosure (env : Environment) (root : Name) (withBody : Bool := false) (maxDepth : Nat := 1000) :
    Array (Name × Nat) := Id.run do
  let inSoCal (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i => match env.header.moduleNames[i.toNat]? with
      | some m => (`SoCal).isPrefixOf m
      | none => false
    | none => false
  let mut seen : NameSet := {}
  let mut seenRaw : NameSet := {}
  let mut out : Array (Name × Nat) := #[]
  let some ci := env.find? root | return #[]
  let mut frontier : Array Name := ci.type.getUsedConstants
  if withBody then
    seen := seen.insert root
    match ci with
    | .defnInfo v => frontier := frontier ++ v.value.getUsedConstants
    | .inductInfo v =>
      for k in v.ctors do
        if let some kc := env.find? k then frontier := frontier ++ kc.type.getUsedConstants
    | _ => pure ()
  for d in [1:maxDepth + 1] do
    if frontier.isEmpty then break
    let mut next : Array Name := #[]
    let mut level := frontier
    let mut idx := 0
    while h : idx < level.size do
      let raw := level[idx]
      idx := idx + 1
      -- an auxiliary constant (a structural recursion's body, a matcher) is
      -- expanded at the same depth for what it reads, and reported under its owner
      let c := auditOwner env raw
      if raw != c && !seenRaw.contains raw && inSoCal raw then
        seenRaw := seenRaw.insert raw
        if let some (.defnInfo v) := env.find? raw then
          level := level ++ v.value.getUsedConstants
      if seen.contains c || !inSoCal c || auditSkip c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      if ci matches .thmInfo _ then continue
      out := out.push (c, d)
      next := next ++ ci.type.getUsedConstants
      match ci with
      | .defnInfo v => next := next ++ v.value.getUsedConstants
      | .inductInfo v =>
        for k in v.ctors do
          if let some kc := env.find? k then next := next ++ kc.type.getUsedConstants
      | _ => pure ()
    frontier := next
  return out

private def auditRange (n : Name) : CommandElabM String := do
  let env ← getEnv
  let mod := match env.getModuleIdxFor? n with
    | some i => (env.header.moduleNames[i.toNat]?).getD .anonymous
    | none => env.mainModule
  let file := (mod.toString.replace "." "/") ++ ".lean"
  match ← liftCoreM (findDeclarationRanges? n) with
  | some r => return s!"{file}:{r.range.pos.line}-{r.range.endPos.line}"
  | none => return file

/-- `index_entry "label" n₁ n₂ …`: each `nᵢ` must name a declaration. -/
elab "index_entry " lbl:str ids:ident+ : command => do
  let print := (← IO.getEnv "SOCAL_INDEX_PRINT").isSome
  if print then IO.println s!"=== {lbl.getString} ==="
  for id in ids do
    let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
    if print then
      let env ← getEnv
      IO.println s!"--- {n} ({← auditRange n})"
      if let some d ← findDocString? env n then IO.println s!"/-- {d.trimAscii} -/"
      let fmt ← liftTermElabM <| withOptions (fun o => o |>.set `format.width (100 : Nat)
        |>.set `pp.deepTerms true |>.set `pp.proofs true |>.set `pp.maxSteps (10000000 : Nat)
        |>.set `pp.funBinderTypes true) <| PrettyPrinter.ppSignature n
      IO.println s!"{fmt.fmt}"
      IO.println "--- definitions read by the statement (transitively):"
      for (c, d) in auditDefsClosure env n do
        IO.println s!"{c} ({← auditRange c}) [depth {d}]"
  if print then IO.println ""

/-- `audit_decl n₁ n₂ …` (an inspection command, not used in the build):
prints each name's resolved declaration and source range, or `MISSING`, and
the development's declarations its statement and body read directly. -/
elab "audit_decl " ids:ident+ : command => do
  for id in ids do
    try
      let n ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo id
      IO.println s!"{id.getId} => {n} ({← auditRange n})"
      for (c, _) in auditDefsClosure (← getEnv) n (withBody := true) (maxDepth := 1) do
        IO.println s!"  reads {c} ({← auditRange c})"
    catch _ =>
      IO.println s!"{id.getId} => MISSING"

index_entry "lem:cursor-proj" lem_cursor_proj
index_entry "lem:inversion" lem_inversion lem_inversion_outputs lem_inversion_outputs_region
index_entry "lem:descent" lem_descent
index_entry "lem:vwf-inv" lem_vwf_inv
index_entry "lem:vwf-fun" lem_vwf_fun_functional lem_vwf_fun_extend VWF.extend
index_entry "lem:progress-core" lem_progress_core
index_entry "thm:progress" thm_progress
index_entry "lem:allocpos-cone" lem_allocpos_cone
index_entry "lem:logview" lem_logview
index_entry "lem:step-appends" lem_step_appends
index_entry "lem:unstarted-empty" lem_unstarted_empty lem_unstarted_empty_unstarted
index_entry "lem:entry-unwritten" lem_entry_unwritten
index_entry "lem:disjoint" lem_disjoint
index_entry "lem:front-witness" lem_front_witness
index_entry "lem:read-address" lem_read_address
index_entry "lem:pinned" lem_pinned
index_entry "lem:env-in-config" lem_env_in_config
index_entry "lem:cenv" lem_cenv
index_entry "lem:read-wants-nursery" lem_read_wants_nursery lem_read_wants_nursery_after
index_entry "lem:constructor-nursery-clear" lem_constructor_nursery_clear
index_entry "lem:straddle" lem_straddle
index_entry "lem:claim-removal" lem_claim_removal_rules lem_claim_removal lem_claim_removal_at lem_claim_removal_pat
  lem_claim_removal_local
index_entry "lem:call-safety" lem_call_safety
index_entry "lem:call-safety-b" lem_call_safety_b
index_entry "lem:field-projection" lem_field_projection
index_entry "lem:write-fixed" lem_write_fixed lem_write_fixed_advField_defined
index_entry "lem:trace-last-write" lem_trace_last_write lem_trace_last_write_pat
index_entry "lem:silent-clause" lem_silent_clause
index_entry "lem:uenv-flow-facts" lem_uenv_flow_facts
index_entry "lem:output-atoms" lem_output_atoms lem_output_atoms_pat
index_entry "lem:weaken-u" lem_weaken_u lem_weaken_u_keeps
index_entry "lem:strengthen-region" RegionAlloc.strengthen_dec RegionAlloc.strengthen_dec_pat RegionAlloc.strengthen_aux
  RegionAlloc.strengthen_aux_pat RegionAlloc.strengthen_both RegionAlloc.strengthen RegionAlloc.strengthen_pat
index_entry "lem:strengthen-a" lem_strengthen_a lem_strengthen_a_keeps
index_entry "lem:rename-var" lem_rename_var lem_rename_var_shape lem_rename_var_keeps
index_entry "lem:rename-atom" lem_rename_atom lem_rename_atom_corr
index_entry "lem:subst-loc" lem_subst_loc lem_subst_loc_shape lem_subst_loc_keys
index_entry "lem:located-coherent" lem_located_coherent lem_located_coherent_pat
index_entry "lem:clause-complete-declared" lem_clause_complete_declared lem_clause_complete_declared_pat
index_entry "lem:annotations-coherent" lem_annotations_coherent lem_annotations_coherent_pat
index_entry "lem:subst-val" lem_subst_val lem_subst_val_shape lem_subst_val_keeps
index_entry "lem:subst-reg" lem_subst_reg
index_entry "lem:letloc-rename" lem_letloc_rename lem_letloc_rename_applies
index_entry "lem:aenv-domain-grows" lem_aenv_domain_grows
index_entry "lem:nursery" lem_nursery lem_nursery_adds
index_entry "lem:ctor-out-pending" lem_ctor_out_pending
index_entry "lem:allocpos-step" lem_allocpos_step
index_entry "lem:vwf-forward" lem_vwf_forward
index_entry "lem:weaken-gs" lem_weaken_gs lem_weaken_gs_keeps
index_entry "lem:restriction-compose" lem_restriction_compose
index_entry "lem:inert-restore" lem_inert_restore
index_entry "lem:restriction-premise" lem_restriction_premise lem_restriction_premise_of_descends
index_entry "lem:claim-removal-branch" lem_claim_removal_branch lem_claim_removal_branch_dom
index_entry "lem:entry-follows" lem_entry_follows
index_entry "lem:writeonce-datacon" lem_writeonce_datacon
index_entry "lem:chain-walk" lem_chain_walk lem_chain_walk_U lem_chain_walk_setup
index_entry "lem:world-weaken" lem_world_weaken
index_entry "lem:transport" lem_transport
-- A function body may bind and start regions (`SoCal.Examples.Legal.L21.funOk`);
-- lem:body-local-regions gives the regions its judgments add.
index_entry "lem:body-local-regions" lem_body_local_regions DNode.local_regions
index_entry "lem:weaken-c" lem_weaken_c lem_weaken_c_keeps
index_entry "lem:mustagree-rename" lem_mustagree_rename_atom lem_mustagree_rename_atom_pat lem_mustagree_rename_region lem_mustagree_rename_region_pat
index_entry "lem:pair-conditions" lem_pair_conditions_census lem_pair_conditions_let lem_pair_conditions_node
index_entry "lem:family-retired" lem_family_retired
index_entry "lem:subst-fresh" lem_subst_fresh lem_subst_fresh_keeps lem_subst_fresh_aligned
index_entry "lem:clause-complete-stable" lem_rename_var_keeps lem_subst_val_keeps lem_weaken_gs_keeps lem_weaken_c_keeps lem_weaken_u_keeps lem_strengthen_a_keeps lem_subst_fresh_keeps cc_stable_rename_atom cc_stable_subst_reg cc_stable_subst_loc cc_stable_world_weaken lem_transport
index_entry "lem:phi-monotone" lem_phi_monotone
index_entry "lem:unkeyed-pending" lem_unkeyed_pending
index_entry "cor:unkeyed-not-settled" cor_unkeyed_not_settled
index_entry "cor:rooted-nursery-keyed" cor_rooted_nursery_keyed cor_rooted_nursery_keyed_cross
index_entry "lem:preservation-lv" lem_preservation_lv lem_preservation_lv_package lem_preservation_lv_sorts
index_entry "lem:preservation-lr" lem_preservation_lr lem_preservation_lr_package
index_entry "lem:preservation-ca" lem_preservation_ca lem_preservation_ca_package
index_entry "lem:preservation-ls" lem_preservation_ls lem_preservation_ls_package
index_entry "lem:preservation-ap" lem_preservation_ap lem_preservation_ap_package
index_entry "lem:preservation-lt" lem_preservation_lt lem_preservation_lt_package
index_entry "lem:preservation-lf" lem_preservation_lf lem_preservation_lf_package
index_entry "lem:preservation-la" lem_preservation_la lem_preservation_la_package
index_entry "lem:preservation-dc" lem_preservation_dc lem_preservation_dc_package
index_entry "lem:preservation-le" lem_preservation_le lem_preservation_le_package lem_preservation_le_removal
  lem_preservation_le_of lem_preservation_le_cv lem_preservation_le_package_of
index_entry "lem:preservation-core" lem_preservation_core
index_entry "thm:preservation" thm_preservation thm_preservation_witnesses
index_entry "lem:initial-cfgwf" lem_initial_cfgwf lem_initial_cfgwf_at lem_initial_cfgwf_pinned
index_entry "lem:preservation-compose" lem_preservation_compose
index_entry "lem:type-safety-general" lem_type_safety_general
index_entry "thm:type-safety" thm_type_safety type_safety_of_admitted
index_entry "thm:equivariance" NamePerm.thm_equivariance NamePerm.typeSafe_iff NamePerm.typeSafety_hyps_iff NamePerm.funOk_bodyNode NamePerm.progType_mainNode
  NamePerm.hasType_cc_iff NamePerm.patType_cc_iff
index_entry "lem:vwf-interval" lem_vwf_interval
index_entry "lem:body-after" lem_body_after
index_entry "lem:call-order" call_order_prov call_order_removal call_order_entry call_order_pending_entry
  entrySeq_iff_witnessSeq
index_entry "lem:creal-wellfounded" lem_creal_wellfounded
index_entry "lem:function-result-root-pending" lem_function_result_root_pending
index_entry "lem:claim-site" lem_claim_site
index_entry "lem:nonreintro" lem_nonreintro
index_entry "cor:claim-removal-nominated" cor_claim_removal_nominated
index_entry "cor:claim-removal-first" cor_claim_removal_first
index_entry "cor:claim-removal-reader-first" cor_claim_removal_reader_first
index_entry "lem:call-disjoint" lem_call_disjoint
index_entry "lem:disjoint-descends" lem_disjoint_descends
index_entry "lem:result-loc" lem_result_loc
index_entry "lem:name-census" lem_name_census
index_entry "lem:sigma-split" lem_sigma_split lem_sigma_split_carry
index_entry "lem:chain-forward" lem_chain_forward
index_entry "lem:deep-extent" lem_deep_extent
index_entry "lem:chain-dense" lem_chain_dense
index_entry "lem:straddle-back" lem_straddle_back lem_straddle_back_expr
index_entry "lem:nursery-exit" lem_nursery_exit
index_entry "lem:after-confined" lem_after_confined lem_after_confined_expr
index_entry "lem:nursery-exit-branch" lem_nursery_exit_branch
index_entry "lem:stranded" lem_stranded
index_entry "lem:stranded-chain" lem_stranded_chain lem_stranded_chain_node
index_entry "lem:future-claim-branch" lem_future_claim_branch
index_entry "lem:future-claim" lem_future_claim
index_entry "lem:live-prefix" lem_live_prefix
index_entry "lem:claim-descends" lem_claim_descends
index_entry "lem:claim-ascent" lem_claim_ascent
index_entry "lem:claim-below" lem_claim_below
index_entry "lem:root-atom-unbound" lem_root_atom_unbound
index_entry "lem:max-stamp" lem_max_stamp
index_entry "lem:parta-shapes" lem_parta_shapes
index_entry "lem:parta" lem_parta
index_entry "lem:entry-front-identity" lem_entry_front_identity
index_entry "lem:constructor-claim-below" lem_constructor_claim_below
index_entry "lem:advance-claim-below" lem_advance_claim_below
index_entry "lem:family-frontier" lem_family_frontier
index_entry "lem:entry-provenance" lem_entry_provenance lem_entry_provenance_seq ProvCase.exclusive entrySeq_iff_witnessSeq
index_entry "lem:call-output-stable" lem_call_output_stable
index_entry "lem:nursery-write-geometry" lem_nursery_write_geometry_own lem_nursery_write_geometry
  lem_nursery_write_geometry_pat
index_entry "lem:pending-paths" HasType.pending_paths PatType.pending_paths
index_entry "lem:cone-block" lem_cone_block lem_cone_block_pat lem_cone_block_agree
index_entry "cor:call-cone-agreement" cor_call_cone_agreement
index_entry "lem:world-adequacy" lem_world_adequacy
index_entry "lem:write-once" lem_write_once
index_entry "lem:cover-datacon" lem_cover_datacon
index_entry "lem:ctor-advance-read" lem_ctor_advance_read ctor_advance_read_of
index_entry "lem:vwf-decomp" lem_vwf_decomp
index_entry "lem:ancestry-bound" lem_ancestry_bound
index_entry "lem:ready-survivor" lem_ready_survivor lem_ready_survivor_cursors
index_entry "lem:ready-nursery" lem_ready_nursery
index_entry "lem:ancestor-clear" lem_ancestor_clear
index_entry "lem:parent-node-clear" lem_parent_node_clear
index_entry "lem:root-clear" lem_root_clear
index_entry "lem:constructor-frontier-clear" lem_constructor_frontier_clear
  lem_constructor_frontier_clear_witnessed
index_entry "lem:ready-survivor-family" lem_ready_survivor_family
index_entry "cor:constructor-frontier-clear-post" cor_constructor_frontier_clear_post
  cor_constructor_frontier_clear_post_witnessed
index_entry "lem:ctor-out-entry" lem_ctor_out_entry
index_entry "lem:ctor-out-consumable" lem_ctor_out_consumable
index_entry "lem:constructor-restores" lem_constructor_restores

/-! Definitions and rules with proved properties (not counted results):
def:value-subst read binding-sensitively, and the raw step contract of
D-Let-Val and D-Case (coverage by the plain and clash contractions, their
exclusivity, and their contracta as results of the value substitution). -/

index_entry "def:value-subst" Alpha.refl Alpha.symm Alpha.trans CaInst.compose caInst_unique caInst_plain
  caInst_plain_subst1 caInst_of_alpha freshenE_alpha freshenE_binders_supply caInst_freshen caInst_noRename_eq
  isResult_plain isResult_noClash_iff isResult_unique isResult_freshen
  freshenE_vars_supply freshenE_binders_nodup binderZip_snd_count binderZip_snd_nodup
  BStep.letVal_isResult FStep.letVal_isResult BStep.case_isResult FStep.case_isResult
  BStep.app_noClash BStep.app_isResult
  Examples.RawBinding.mergedYZ_instance Examples.RawBinding.mergedYZ_renamed_fresh
  Examples.RawBinding.mergedYZ_not_result Examples.RawBinding.apartYZ_isResult
  Examples.RawBinding.plainV_isResult Examples.RawBinding.renamedV_alpha
  Examples.RawBinding.renamedV_instance Examples.RawBinding.renamedV_not_result
index_entry "D-Let-Val" letVal_contraction_exists letVal_step_exists letVal_exclusive
index_entry "rule:dcase" case_contraction_exists case_step_exists case_clash_iff case_exclusive
  Expr.clauseDistinct_openAtoms Expr.clauseDistinct_openAtom Expr.clauseDistinct_openRegion
  BStep.case_subject_clauseDistinct FStep.case_subject_clauseDistinct
index_entry "def:storeview" Holds.unique BStep.case_writeOnce FStep.case_writeOnce BStep.letLocField_writeOnce
  BStep.letLocAfter_writeOnce Examples.RawBinding.no_step_doubleWrite Examples.RawBinding.doubleWrite_holds_both

end SoCal
