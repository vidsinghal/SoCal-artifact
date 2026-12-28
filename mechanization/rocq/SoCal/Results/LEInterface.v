(** * lem:preservation-le: the interfaces between the inner reduct and the continuation

    Three groups of facts the let case's rebuild (lem:preservation-le,
    paragraphs "Carrying the continuation", "Extending the input by 𝒱" and
    "Rebuilding") reads at the actual T-Let ([PresHyps]), the actual step
    with its linked metadata ([StepMeta] at [E_out ∘ (let x : t₁ = E' in
    e₂)]) and the inner package at the restriction [Q′ = le_Q (A_Ω)
    (E'[r]) e₂] of the first premise. Nothing here builds the T-Let, adds
    𝒱 to the continuation (lem:weaken-u is applied in the next stage), or
    claims any clause of the outer package.

    ** 1. The allocation-sort interface

    def:reduct-package has no sort clause: [ReductPackageAt] constrains
    [A''] only through rp:grounded (names), rp:invariant ([WfInv]: AllocWF's
    clauses are guarded by [Observe]/[PathOf], adequacy's coverage gives at
    most [dom A'' ⊆ dom Θ'']) and rp:local (names of new keys); no clause
    fixes a family's totality on [paths(τ_R)]. The source interface
    (socal-design, the shared reading after def:reduct-package) reads the
    sort beside the package: the input [A''] is argued in each case, and
    "a clause-complete derivation whose input allocation environment is of
    its sort ends at one that is". Lean: [CasePackage] ([Package.lean]) =
    [ReductPackageAt] ∧ [A''.WF] ∧ [A'''.WF] ∧ the [Sorts] transfer;
    [HasType.awf_out] ([Adequacy/Finite.lean]) is the output half.
    - General ([rpa_out_sort]): the package's derivation is valid
      ([rpa_valid]) and clause-complete ([rpa_cc], from rp:invariant), with
      root [rpa_concl] at [Θ''], input [A''], output [A''']; so
      [output_aofsort] gives [AOfSort Θ'' A'' → AOfSort Θ'' A''']. The
      output half is therefore derived, never an input.
    - General ([rpa_restored_sorts]): restoring any set of unstarted keys
      keeps both sorts ([AOfSort_restore]); this is what the rebuilt let's
      first premise ([a_restore Q′ A''], [a_restore Q′ A''']) carries.
    - Induction input: [AOfSort Θ'' A''] itself, supplied beside
      [ReductPackageAt] (no new predicate: the bare [AOfSort] is the whole
      interface; [ReductPackageAt] is unchanged). Its supply by the
      existing contraction theorems, each exporting it beside the package
      at the package's own [Θ''] and [A''] (and [A'''], [MWF Θ'' M'']):
      | rule          | theorem                 | exported input sort (= the package's [A''])               |
      |---------------|-------------------------|-----------------------------------------------------------|
      | D-LetVal      | [lem_preservation_lv]   | [AOfSort DD Θ (ac_A Ω)]                                   |
      | D-LetRegion   | [lem_preservation_lr]   | [AOfSort DD Θ' (lrA (ac_A Ω) R Rf e)]                     |
      | Advance-Field | [lem_preservation_lf]   | [AOfSort DD Θ A'']                                        |
      | Start         | [lem_preservation_ls]   | [AOfSort DD Θ (<[R := Started (fam_const DD τ Lf)]> (ac_A Ω))] |
      | Advance-Tags  | [lem_preservation_lt]   | [AOfSort DD Θ A'']                                        |
      | After         | [lem_preservation_la]   | [AOfSort DD Θ A'']                                        |
      | D-Case        | [lem_preservation_ca]   | [AOfSort DD Θ (ac_A Ω)]                                   |
      | D-DataCon     | [lem_preservation_dc]   | [AOfSort DD Θ (ac_A Ωo)] (the package's [A''] is [ac_A Ωo]) |
      | D-App         | [lem_preservation_ap_sorts] (here) | [AOfSort DD Θ A1]                              |
      each under the conjunct comment beginning "the sorts" in the
      theorem's statement, beside its [ReductPackageAt] (at D-LetRegion
      the package's [Θ''] is the step's [Θ' = Θ[R_f ↦ τ]]; elsewhere
      [Θ'' = Θ]). [lem_preservation_ap] exported none; the corollary
      [lem_preservation_ap_sorts] restates it with [AOfSort Θ A1] (from
      [ap_sort] and [call_aenv_sort] on the exported [call_aenv]),
      [AOfSort Θ B] ([AOfSort_eq] with the exported [AEnvEq B A1]) and
      [MWF Θ M] ([ap_msort]; [M'' = M] at D-App). At the let itself the
      inner case's export is this input, read for the inner package; the
      rebuilt let returns [AOfSort Θ'' (a_restore Q′ A'')]
      ([rpa_restored_sorts]) and its output's sort [AOfSort Θ'' A4]
      ([le_transport_cont_s]'s own conjunct), for the recursion.
    - [le_transport_cont_s]: [le_transport_cont_nc] with its exposed
      premise [AOfSort Θ'' A'''] replaced by the induction input
      [AOfSort Θ'' A''], discharged by [rpa_out_sort]. Its other two
      exposed premises are kept verbatim: the subject equation
      [e₁'' = E'[r'']] (the inner package's linkage, an induction input)
      and, at a call redex, the called declaration's T-FunctionDef typing
      at [Θ] (the configuration's function world, [cfg_fun_world]).
      Conclusion unchanged.

    ** 2. Annotation stability ([le_annot_fixed])

    [rn_lty (sd_ren sd) t₁ = t₁] from the actual step's metadata and
    def:singlybound's scope at the whole [let] ([ph_sb]). By
    [step_ren_exists] and [step_meta_ren], [sd_ren sd = sr_ren k] for the
    step's own [StepRenOf k]; then by cases on [k]:
    - [SR_id] (D-LetVal, D-Case, D-DataCon, D-App): definitional;
    - [SR_atom L L_f] (the four [letloc] contractions): [L] is a binder of
      the redex, so of [e₁ = E'[r]] ([le_from_binder_atom]); [le_scope]
      keeps it out of [lty_names t₁]; [am_lty_fix];
    - [SR_region R R_f] (D-LetRegion): likewise with
      [le_from_binder_region], [rg_lty_fix].
    The step renamings are replacements ([repl], [rrepl]), not swaps, so
    only the renamed-from name's absence matters: no freshness of the
    renamed-to name, no global injectivity, no freshness beyond the
    step's own footprint is used. Lean: [hlty] in [LEAssembly.lean].
    Why both T-Let premises use the original [t₁] while the result type is
    [sr_lty k τ̂]: D-Ctx leaves the let's annotation syntactically
    unchanged ([let x : t₁ = E'[r''] in e₂]); T-Let reads its first premise
    at exactly [t₁] and its second at [Γ[x ↦ t₁]], [Σ'' ∪ {loc t₁}]. The
    inner package gives the reduct at [rn_lty ρ t₁], equal to [t₁] by this
    lemma; the carried continuation ([le_carry_rooted]) is already at
    [t₁]'s context by the same scope fact. The let's result type is the
    second premise's [sr_lty k τ̂ = rn_lty ρ τ̂], which is what rp:typing
    asks of the outer package; no equation [sr_lty k τ̂ = τ̂] is needed.

    ** 3. The consumed census and 𝒱 (facts only; the weakening is the
    next stage's)

    - [step_meta_QB_nil]: off a [letregion] redex [sd_QB = []]
      ([step_meta_row]). [step_meta_QB_lr]: at [letregion R : τ in e] the
      data are [lr_sd R R_f], [sd_QB = sd_regions = [R_f]], no atom,
      [Θ'' = Θ[R_f ↦ τ]], and the step's renaming is exactly
      [SR_region R R_f] (existence and uniqueness).
    - [consumed_regions] (def:consumed-locations; Lean
      [HasType.consumed_regions]): a valid derivation's consumed location
      stands at a region its subject names — a T-DataConstructor's [K_J]
      sits at its destination's region ([node_consumed_region]: the
      factored fields [pos_extend] keep the region, the chain members share
      the position), and a node's subject names only names of the root's
      ([node_subject_names]).
    - [le_V_facts], for the actual inner package's [𝒱] (rp:outputs,
      loc:revealed, the step metadata): (a) every member stands at the root
      of a region of [sd_QB] (rp:outputs, re-exported); (b) every member
      avoids [e₂]'s binders ([Avd]; loc:revealed and
      [le_local_not_bound], as [le_transport_cont]'s last conjunct, here
      without the transport's premises); (c) no member's region is named by
      [e₂] ([sd_QB ⊆ sd_regions], [step_meta_fresh], [le_target_fresh] at
      the whole let); (d) for EVERY valid derivation with subject [e₂] — in
      particular the transported continuation [D₂t] of
      [le_transport_cont_s]/[le_transport_cont_nc], whose subject is [e₂] —
      no member of [𝒱] is consumed ((c) and [consumed_regions]); (e) the
      empty case derived, not assumed: off D-LetRegion [𝒱 = ∅]; (f)
      D-LetRegion explicitly: [sd_QB = [R_f]] and every member is at
      [R_f.ε] ([𝒱] may be nonempty there, e.g. [lr_V R R_f U₂]). No
      disjointness of [𝒱] from the existing [U] is assumed or derived.

    Constructive throughout; no new axiom. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces StoreWF Results.StoreWF Alloc Effects KeyImage
  Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv Resolve
  Results.CallTransport Results.DAppCensus Results.DAppPackage Results.ApRooted Results.PreservationAP Results.LSBridge
  Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge Results.PreservationDC
  Results.Rooted Results.Restriction Results.InertRestore Results.InertWeaken Results.BinderScope Results.Descent
  Results.Inversion Results.AllocDomain Results.Effects Results.Alloc Results.TraceDom Results.Transport
  Results.Weaken Results.CfgClause Results.TransportDefs Results.PreservationLV Results.LEScope Results.LECarry
  Results.StepMeta Results.PackageFocus Results.LERemoval Results.LELinked Results.ReductNames Results.LEWeaken
  Results.LEValue Results.LERestore Results.LEReconcile Results.LEKeyRestrict Results.CallCone.

Local Ltac unpack := repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end.

(** ** 1. The allocation-sort interface *)

(** The package's output is of its sort whenever its input is. *)
Corollary rpa_out_sort {DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D''} :
  ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' →
  AOfSort DD Θ'' A'' → AOfSort DD Θ'' A'''.
Proof.
  intros H Hs.
  pose proof (output_aofsort (DD := DD) (FD := FD) D''
    (rpa_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
    (rpa_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as Ho.
  rewrite (rpa_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) in Ho. exact (Ho Hs).
Qed.

(** Restoring unstarted keys keeps both of the package's sorts. *)
Corollary rpa_restored_sorts {DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D''}
    (Q : gset Region) :
  ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'' →
  AOfSort DD Θ'' A'' →
  AOfSort DD Θ'' A''' ∧ AOfSort DD Θ'' (a_restore Q A'') ∧ AOfSort DD Θ'' (a_restore Q A''').
Proof.
  intros H Hs. pose proof (rpa_out_sort H Hs) as Ho.
  split_and!; [done|by apply AOfSort_restore|by apply AOfSort_restore].
Qed.

(** D-App: [lem_preservation_ap] with the sorts beside the package. *)
Corollary lem_preservation_ap_sorts DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt Θ' S' M' r' :
  APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ F A1 t5 B sd,
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    call_aenv (DD := DD) Θ (ac_A Ω) (lty_loc t0) = Some A1 ∧
    (∀ q, desc_set DD Θ (loc_pos (lty_loc t0)) q = true →
       obs_at DD Θ A1 q = Some (OLoc (MkLoc (loc_atom (lty_loc t0)) q))) ∧
    (∀ q, desc_set DD Θ (loc_pos (lty_loc t0)) q = false → obs_at DD Θ A1 q = obs_at DD Θ (ac_A Ω) q) ∧
    AEnvEq B A1 ∧
    ac_N Ωo = ac_N Ω ∖ F ∧ ac_U Ωo = {[lty_loc t0]} ∪ ac_U Ω ∧ AEnvEq (ac_A Ωo) (ac_A Ω) ∧
    ClauseComplete t5 ∧
    sd = dapp_sd (lty_loc t0) (lty_ty t0) (expr_binders r') ∧ DAppStepOf FD (EApp fn locs vs) r' sd ∧
    (* the sorts: A'' = A1 and A''' = B of their sort, M'' = M of its sort *)
    AOfSort DD Θ A1 ∧ AOfSort DD Θ B ∧ MWF DD Θ M ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo) Ntgt Utgt S M Θ S M r' Eout CHole sd
      (tc_S G) (tc_C G) A1 (ac_N Ω ∪ F) (ac_U Ω) B ∅ t5.
Proof.
  intros H Hst. pose proof (ap_sort H) as Hs.
  pose proof (ap_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HM.
  destruct (lem_preservation_ap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & F & A1 & t5 & B & sd & HF & HA1 & Hin & Hout & HB & HNo & HUo & HAo & Hcc5 & Hsdeq & Hsd & Hpkg).
  pose proof (call_aenv_sort Θ (ac_A Ω) (lty_loc t0) A1 HA1 Hs) as Hs1.
  do 3 (split; [done|]). exists F, A1, t5, B, sd. split_and!; try done.
  apply (AOfSort_eq Θ A1 B); [by symmetry|done].
Qed.

(** [le_transport_cont_nc]'s transported continuation, its sort premise read at the inner
    package's INPUT. *)
Corollary le_transport_cont_s {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  (* the actual T-Let, general rooted *)
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  (* the actual step at the whole expression, with its linked metadata *)
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  (* the first premise and the inner package at its [le_Q] restriction *)
  subtree_at Dstep [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  (* exposed (le_restore_q's): the inner package's reduct is the step's *)
  e1'' = fill E' r'' →
  (* exposed (le_restore_q's), read only at a call: the called declaration is typed at Θ *)
  (∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* induction input, beside the inner package: its INPUT allocation's sort *)
  AOfSort DD Θ'' A'' →
  ∃ k D2 Ω1 Ωo2 D2t A4,
    StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
    subtree_at Dstep [1] = Some D2 ∧
    tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
    AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
    let D2w := wk_tree (MkWk ∅ (Σ'' ∪ {[lty_loc t1]}) C'' ∅) (sr_tree k Θ'' D2) in
    (* [le_carry_rooted]'s carried continuation *)
    TValid DD FD D2w ∧ ClauseComplete D2w ∧
    tconcl D2w = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'') (sr_alctx k Ω1) e2
                         (sr_lty k τ̂) (sr_alctx k Ωo2)) ∧
    (∀ q', W DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
    (∀ q', MustAgree DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
    (* the restored first premise; its output N is D2t's input N, its output U is D2t's ∪ V *)
    TValid DD FD (rq_tree Q' D'') ∧ ClauseComplete (rq_tree Q' D'') ∧
    tconcl (rq_tree Q' D'') = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') e1''
      (rn_lty (sd_ren sd) t1)
      (MkAlCtx (a_restore Q' A''') (sr_locset k (ac_N Ω1)) (sr_locset k (ac_U Ω1) ∪ V))) ∧
    (* reconciliation *)
    (∀ R, R ∈ Q' → sr_aenv k (ac_A Ω1) !! R = Some Unstarted ∧ a_restore Q' A''' !! R = Some Unstarted) ∧
    (∀ q, MustAgree DD D2w q →
       ∃ o, obs_at DD Θ'' (sr_aenv k (ac_A Ω1)) q = Some o ∧ obs_at DD Θ'' (a_restore Q' A''') q = Some o) ∧
    TAvoid DD Θ'' (sr_aenv k (ac_A Ω1)) (a_restore Q' A''') (expr_binders e2) ∧
    AOfSort DD Θ'' (a_restore Q' A''') ∧
    (* the transported continuation *)
    TValid DD FD D2t ∧ ClauseComplete D2t ∧ rtree_rel (TrLab ∅) D2w D2t ∧
    tconcl D2t = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'')
        (MkAlCtx (a_restore Q' A''') (sr_locset k (ac_N Ω1)) (sr_locset k (ac_U Ω1))) e2 (sr_lty k τ̂)
        (MkAlCtx A4 (sr_locset k (ac_N Ωo2)) (sr_locset k (ac_U Ωo2)))) ∧
    (∀ q, W DD D2w q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q) ∧
    (∀ q, ¬ W DD D2w q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q) ∧
    dom A4 = dom (a_restore Q' A''') ∧ AOfSort DD Θ'' A4 ∧
    (* 𝒱 kept visible, not added: its binder avoidance (loc:revealed) *)
    (∀ l, l ∈ V → Avd l (expr_binders e2)).
Proof.
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun Hs''.
  exact (le_transport_cont_nc H Hm HD1 Hc1 Hpkg He1 Hfun (rpa_out_sort Hpkg Hs'')).
Qed.

(** ** 2. Annotation stability *)

(** From def:singlybound's scope at the whole [let]. *)
Lemma le_annot_fixed_sb DD FD Θ S M Eout x t1 E' e2 r Θ'' S'' M'' r'' sd Lb Rb :
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  SinglyBoundAgainst (ELet x t1 (fill E' r) e2) FD Lb Rb →
  rn_lty (sd_ren sd) t1 = t1.
Proof.
  intros Hm Hsb.
  destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ (proj1 Hm)) as [k Hk].
  rewrite (step_meta_ren DD FD _ _ _ _ _ _ _ _ _ _ _ Hm Hk). cbn [rn_lty sr_ren].
  destruct k as [|L Lf|R Rf]; cbn [sr_lty]; [done| |].
  - (* atom: the renamed-from atom is the redex's binder, inside e₁ *)
    cbn in Hk. destruct Hk as (_ & ρ & le & e & c & -> & _).
    destruct (le_scope FD Lb Rb x t1 _ e2 (NAtom L) Hsb (le_from_binder_atom E' L ρ le e) ltac:(done)) as (Hn & _).
    by apply am_lty_fix.
  - (* region: likewise *)
    cbn in Hk. destruct Hk as (τ & e & -> & _).
    destruct (le_scope FD Lb Rb x t1 _ e2 (NRegion R) Hsb (le_from_binder_region E' R τ e) ltac:(done)) as (Hn & _).
    by apply rg_lty_fix.
Qed.

(** At the actual T-Let. *)
Theorem le_annot_fixed {DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt Θ'' S'' M'' r'' sd} :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  rn_lty (sd_ren sd) t1 = t1.
Proof.
  intros H Hm. exact (le_annot_fixed_sb DD FD Θ S M Eout x t1 E' e2 r Θ'' S'' M'' r'' sd _ _ Hm
    (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
Qed.

(** ** 3. The allocated regions, the consumed census, and 𝒱 *)

(** Off a [letregion] redex the step allocates no region. *)
Lemma step_meta_QB_nil DD FD Θ S M E r Θ' S' M' r' sd :
  StepMeta DD FD Θ S M E r Θ' S' M' r' sd → (∀ R τ e, r ≠ ELetRegion R τ e) → sd_QB sd = [].
Proof.
  intros Hm Hn. destruct (step_meta_row DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [Hb Hnb].
  destruct (sd_bound sd) as [[l le]|] eqn:Eb.
  { by destruct (Hb l le eq_refl) as (_ & _ & _ & HQ). }
  destruct (Hnb eq_refl) as [(_ & _ & _ & [HQ|(R & τ & e & Rf & Hr & _)])|
    [(K & l & vs & _ & _ & _ & _ & HQ)|(fn & locs & vs & ts & xs & ef & lout & _ & _ & _ & _ & _ & _ & HQ)]]; try done.
  by destruct (Hn R τ e Hr).
Qed.

(** At a [letregion] redex: the one fresh region, its data and renaming. *)
Lemma step_meta_QB_lr DD FD Θ S M E r Θ' S' M' r' sd R τ e :
  StepMeta DD FD Θ S M E r Θ' S' M' r' sd → r = ELetRegion R τ e →
  ∃ Rf, sd = lr_sd R Rf ∧ sd_QB sd = [Rf] ∧ sd_regions sd = [Rf] ∧ sd_atoms sd = [] ∧
    Θ !! Rf = None ∧ Θ' = <[Rf := τ]> Θ ∧ r' = region_rename R Rf e ∧
    StepRenOf FD Θ S M E r Θ' M' r' (SR_region R Rf) ∧ sd_ren sd = sr_ren (SR_region R Rf) ∧
    (∀ k, StepRenOf FD Θ S M E r Θ' M' r' k → k = SR_region R Rf).
Proof.
  intros [Hst Hd] ->.
  assert (HLR : LetRegionStepOf Θ Θ' (ELetRegion R τ e) r' sd).
  { destruct Hd as [H|[H|[H|[H|[H|[H|[H|[[H _]|H]]]]]]]]; [|done| | | | | | |];
      unfold LetValStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
        DAppStepOf in H; unpack; discriminate. }
  destruct HLR as (R0 & τ0 & e0 & Rf & Hr & HΘ & HΘ' & Hr' & ->). injection Hr as <- <- <-.
  pose proof (step_new_region DD FD Θ S M E R τ e Θ' S' M' r' Rf Hst HΘ HΘ') as Hf.
  assert (Hk : StepRenOf FD Θ S M E (ELetRegion R τ e) Θ' M' r' (SR_region R Rf)).
  { cbn. by exists τ, e. }
  exists Rf. split_and!; try done.
  intros k Hk'. exact (step_ren_unique FD Θ S M E _ Θ' M' r' k (SR_region R Rf) Hk' Hk).
Qed.

(** A constructor node's consumed locations stand at its destination's
    region. *)
Lemma node_consumed_region lab x : x ∈ node_consumed lab →
  ∃ Θn Gn Ωn K l args tn Ωn', lconcl lab = JExp (MkEJ Θn Gn Ωn (EData K l args) tn Ωn') ∧
    pos_region (loc_pos x) = pos_region (loc_pos l).
Proof.
  destruct lab as [r J]. unfold node_consumed. cbn [lrule lconcl].
  destruct r; try (intros Hx; cbn in Hx; by apply elem_of_empty in Hx).
  destruct J as [[Θn Gn Ωn e tn Ωn']| | |]; try (intros Hx; cbn in Hx; by apply elem_of_empty in Hx).
  destruct e as [| |K l args| | | |]; try (intros Hx; cbn in Hx; by apply elem_of_empty in Hx).
  rewrite elem_of_union, !elem_of_list_to_set, !elem_of_list_fmap.
  intros Hx. exists Θn, Gn, Ωn, K, l, args, tn, Ωn'. split; [done|].
  by destruct Hx as [(jj & -> & _)|(a & -> & _)].
Qed.

(** def:consumed-locations' census: a consumed location stands at a region
    the derivation's subject names. *)
Theorem consumed_regions DD FD t Θ G Ω e τ Ω' x :
  TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → x ∈ consumed t →
  NRegion (pos_region (loc_pos x)) ∈ expr_names e.
Proof.
  intros Hv Hc Hx. apply consumed_occurrences in Hx as (p & lab & Hl & Hx).
  destruct (node_consumed_region lab x Hx) as (Θn & Gn & Ωn & K & l & args & tn & Ωn' & Hlab & Hreg).
  rewrite Hreg. apply (node_subject_names DD FD t Θ G Ω e τ Ω' p lab Θn Gn Ωn (EData K l args) tn Ωn' _ Hv Hc Hl Hlab).
  cbn [expr_names]. apply elem_of_app. left. unfold loc_names, pos_names. apply elem_of_cons. right.
  by apply elem_of_list_singleton.
Qed.

(** The inner package's 𝒱 at the actual T-Let and step. *)
Theorem le_V_facts {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  (* (a) rp:outputs: at the root of a region the step allocates *)
  (∀ l, l ∈ V → pos_region (loc_pos l) ∈ sd_QB sd ∧ pos_path (loc_pos l) = []) ∧
  (* (b) loc:revealed: e₂'s binders avoided *)
  (∀ l, l ∈ V → Avd l (expr_binders e2)) ∧
  (* (c) the region is not named by the continuation's subject *)
  (∀ l, l ∈ V → NRegion (pos_region (loc_pos l)) ∉ expr_names e2) ∧
  (* (d) unconsumed by every valid derivation of e₂ (in particular the transported D₂t) *)
  (∀ t Θ2 G2 Ω2 τ2 Ω2', TValid DD FD t → tconcl t = JExp (MkEJ Θ2 G2 Ω2 e2 τ2 Ω2') → ∀ l, l ∈ V → l ∉ consumed t) ∧
  (* (e) empty off D-LetRegion *)
  ((∀ R τ e, r ≠ ELetRegion R τ e) → V = ∅) ∧
  (* (f) D-LetRegion: at the root of the one fresh region *)
  (∀ R τ e, r = ELetRegion R τ e → ∃ Rf, sd_QB sd = [Rf] ∧ ∀ l, l ∈ V → loc_pos l = MkPos Rf []).
Proof.
  intros Q' H Hm Hpkg.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
  destruct (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [Hfa Hfr].
  pose proof Hpkg as Hpk. unfold ReductPackageAt, LocallyProvided in Hpk. cbv zeta in Hpk.
  destruct Hpk as (_ & _ & _ & _ & Hout & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hrev & _).
  cbn [ej_e] in Hrev.
  assert (Hreg : ∀ l, l ∈ V → NRegion (pos_region (loc_pos l)) ∉ expr_names e2).
  { intros l Hl Hn. destruct (Hout l Hl) as [HB _].
    pose proof (Hfr _ (step_meta_QB DD FD _ _ _ _ _ _ _ _ _ _ Hm _ HB)) as Hf.
    destruct (le_target_fresh FD Θ S M Eout x t1 E' e2 r _ (MkTyCtx Γ Σ C) Ω Hf ltac:(done) Hgr) as (_ & Hne & _).
    apply Hne. cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. right. apply elem_of_app. by right. }
  assert (Hloc : ∀ n, (∀ a, n = NAtom a → AtomLocal (fill E' r) (sd_atoms sd) a) →
            (∀ R, n = NRegion R → RegionLocal (fill E' r) (sd_regions sd) R) → sort_of n ≠ 2 → n ∉ expr_binders e2).
  { intros n Ha HR Hs. exact (le_local_not_bound FD Θ S M Eout x t1 E' r e2 (b_atom b) (b_reg b) (sd_atoms sd)
      (sd_regions sd) n Hsb Hfa Hfr Ha HR Hs). }
  split_and!.
  - exact Hout.
  - intros l Hl n Hn. destruct (Hrev l Hl) as [Ha HR]. unfold loc_names, pos_names in Hn.
    apply elem_of_cons in Hn as [->|Hn].
    + apply Hloc; [by intros ? [= <-]|done|done].
    + apply elem_of_list_singleton in Hn as ->. apply Hloc; [done|by intros ? [= <-]|done].
  - exact Hreg.
  - intros t Θ2 G2 Ω2 τ2 Ω2' Hv Hc l Hl Hcon. apply (Hreg l Hl).
    exact (consumed_regions DD FD t Θ2 G2 Ω2 e2 τ2 Ω2' l Hv Hc Hcon).
  - intros Hn. pose proof (step_meta_QB_nil DD FD _ _ _ _ _ _ _ _ _ _ Hm Hn) as HQB.
    apply set_eq. intros l. split; [intros Hl|set_solver].
    destruct (Hout l Hl) as [HB _]. rewrite HQB in HB. by apply elem_of_nil in HB.
  - intros R τ e Hr. destruct (step_meta_QB_lr DD FD _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hr) as (Rf & _ & HQB & _).
    exists Rf. split; [done|]. intros l Hl. destruct (Hout l Hl) as [HB Hp]. rewrite HQB in HB.
    apply elem_of_list_singleton in HB. destruct l as [a [R0 π]]. cbn in HB, Hp |- *. by subst.
Qed.
