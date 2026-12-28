(** * lem:preservation-le: the outer package's static clauses

    The clauses of def:reduct-package for the rebuilt T-Let [Dlet] of
    [le_rebuild] that read no allocation transport: rp:outputs (b),
    rp:grounded, rp:invariant (adequacy and the complete [WfInv]), and the
    clauses the outer package carries verbatim from the inner one. Every
    export is stated under exactly [le_rebuild]'s premises — the actual
    T-Let ([PresHyps]), the actual step with its linked metadata
    ([StepMeta] at [E_out ∘ (let x : t₁ = E' in e₂)]), the first premise
    [D₁] and its conclusion, and the induction inputs: the inner package at
    the restriction [Q′ = le_Q (A_Ω) (E'[r]) e₂] of [D₁], its linkage
    [e₁'' = E'[r'']], the called declaration's typing at [Θ], and the inner
    input's sort [AOfSort Θ'' A''] — and concludes about the outer
    package's components: [Σ''], [C''], the restored input
    [a_restore Q′ A''], [N''], [U''], the same [𝒱], the same step data
    [sd] and the same target pair [(N_tgt, U_tgt)].

    ** What is proved

    - General helpers: [AEnvOcc_restore] / [StaticOcc_restore] (a name
      occurring in the restored environment occurs in the original one or
      is a restored region), [Grounded_restore] (Lean
      [Grounded.restoreSet]: containment survives restoration when the
      restored regions occur in the subject), [adequate_restore] (Lean
      [Adequate.le_merge]: adequacy of a frame survives restoration and a
      change of subject when the restored regions are typed and declared
      and the new subject is adequate).
    - [le_outputs_b] (rp:outputs (b)): no member of the renamed original
      output consumables [ρ(U_o)] stands at a region of [sd_QB]. Off a
      [letregion] redex [sd_QB = []]. At [letregion R] the one allocated
      region is the actual fresh [R_f]; a member is [rg_loc l₀] with
      [l₀ ∈ U_o]; by the continuation's consumable census ([u_census] on
      the actual [D₂]) either [l₀ ∈ U₁] (then the inner package's (b) at
      [ρ(U₁)]) or [l₀]'s region occurs in [e₂] — not [R] (scope
      discipline: [R] is a binder of [E'[r]]) and not [R_f] (the step's
      freshness against the whole expression, [le_target_fresh]). [𝒱] is
      not involved: the clause reads only the renamed original [U_o].
    - [le_grounded] (rp:grounded): the inner containment at
      [E_out ∘ (let x = □ in e₂)][e₁''] is containment at
      [E_out][let x : t₁ = e₁'' in e₂] ([le_fill]); the restored keys of
      [Q′] occur in [e₂], hence in the whole reduct ([Grounded_restore]).
      An allocation family is read as a predicate (no finite support).
    - [le_adequacy] (rp:invariant, adequacy): at [Θ''], the frame
      [(Γ, Σ'', C''; a_restore Q′ A'', N'', U'')] with subject
      [let x : t₁ = e₁'' in e₂]: the inner frame's coverage, bodies, root
      and path agreement and declaredness; the restored regions typed and
      declared at [Θ] (each a key of [A_Ω], so in the outer frame's
      [regions(J)]) and carried along [Θ ⊑ Θ''] (inner rp:theta); the
      subject: [t₁] by [LtyAdq_mono], [e₁''] the inner subject, [e₂] by
      [ExprAdq_ww] — its [letregion] bodies read at their extended [Θ] —
      with [NewAvoid Θ Θ'' (binders e₂)] from the actual step (the only
      new region is D-LetRegion's fresh [R_f], off the whole [let]).
    - [le_wfinv] (rp:invariant): the complete [WfInv] at the outer
      replacement input — write log, ⊢wfdecl, [StoreWF] at the restored
      input ([le_restored_wf]) and [le_adequacy]. The inner invariant
      is not substituted: the frame is the restored one and the subject
      the enlarged let.
    - [le_verbatim] (rp:theta, rp:outputs (a), rp:settled, rp:senv,
      rp:cenv, rp:forward): with the component equalities (the outer and
      inner judgments share [Θ] and [(Γ, Σ, C)]), each clause stated at the
      outer judgment's components as [ReductPackageAt] reads them;
      rp:settled against the supplied target pair renamed, with [𝒱].

    ** Induction inputs vs proved facts

    Actual objects: [PresHyps], [StepMeta], [D₁] and its conclusion.
    Induction inputs, as [le_rebuild]'s: the inner [ReductPackageAt], the
    linkage, the inner input's sort (an explicit hypothesis of
    lem:preservation-le's statement, which each case supplies beside its
    package). Source hypothesis: the call-site typing (a consequence of
    ⊢ FD_i at clause-complete bodies). Nothing of the outer package is
    assumed.

    ** What remains (other files)

    rp:singly of [let x : t₁ = e₁'' in e₂]; rp:aenv (agreement, entry
    names, the cone clause); rp:pending (address identification);
    rp:local; and the assembly of the outer [ReductPackageAt] — proved in
    [Results.LEOuterSingly], [Results.LEOuterAenv] and [Results.LEOuter]
    (lem:preservation-le's conditional statement, [lem_preservation_le]).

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
  Results.Weaken Results.CfgClause Results.TransportDefs Results.PreservationLV Results.WorldWeaken Results.LRCensus
  Results.LEScope Results.LECarry Results.StepMeta Results.PackageFocus Results.LERemoval Results.LELinked
  Results.ReductNames Results.LEWeaken Results.LEValue Results.LERestore Results.LEReconcile Results.LEKeyRestrict
  Results.CallCone Results.TraceMap Results.TraceChain Results.LEInterface Results.LERestoreWF Results.LERebuild.

(** ** 1. Restoration: names, containment, adequacy *)

Lemma AEnvOcc_restore Q A n : AEnvOcc (a_restore Q A) n → AEnvOcc A n ∨ ∃ R, R ∈ Q ∧ n = NRegion R.
Proof.
  intros (R & s & HR & Ho). destruct (a_restore_cases Q A R s HR) as [HA|(_ & HQ & ->)].
  - left. by exists R, s.
  - right. exists R. split; [done|]. destruct Ho as [->|Ho]; [done|cbn in Ho; contradiction].
Qed.

Lemma StaticOcc_restore G Q A N U n :
  StaticOcc G (MkAlCtx (a_restore Q A) N U) n → StaticOcc G (MkAlCtx A N U) n ∨ ∃ R, R ∈ Q ∧ n = NRegion R.
Proof.
  unfold StaticOcc. cbn [ac_A ac_N ac_U]. intros [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; try tauto.
  destruct (AEnvOcc_restore Q A n Ho) as [Ho'|Ho']; tauto.
Qed.

(** Lean [Grounded.restoreSet]. *)
Lemma Grounded_restore G Q A N U M e FD :
  Grounded G (MkAlCtx A N U) M e FD → (∀ R, R ∈ Q → NRegion R ∈ expr_names e) →
  Grounded G (MkAlCtx (a_restore Q A) N U) M e FD.
Proof.
  intros Hg HQ a Hs Ho. destruct (StaticOcc_restore G Q A N U a Ho) as [Ho'|(R & HR & ->)].
  - by apply Hg.
  - apply elem_of_app. right. apply elem_of_app. left. by apply HQ.
Qed.

(** Lean [Adequate.le_merge]: the frame gains the restored regions (typed
    and declared) and a new, adequate subject. *)
Lemma adequate_restore DD Θ G Q A N U e e' S M FD b :
  Adequate DD Θ (judg_frame G (MkAlCtx A N U) None (Some e) S M FD b) →
  (∀ R, R ∈ Q → ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) → ExprAdq DD Θ e' →
  Adequate DD Θ (judg_frame G (MkAlCtx (a_restore Q A) N U) None (Some e') S M FD b).
Proof.
  intros Hold HQ He. destruct Hold as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  assert (Hsub : ∀ R, af_occ (judg_frame G (MkAlCtx (a_restore Q A) N U) None (Some e') S M FD b) R →
    af_occ (judg_frame G (MkAlCtx A N U) None (Some e) S M FD b) R ∨ R ∈ Q).
  { cbn [judg_frame af_occ]. intros R [HR|HR]; [|left; by right].
    destruct (StaticOcc_restore G Q A N U _ HR) as [HR'|(R' & HR' & HE)]; [left; by left|].
    injection HE as HE. subst. by right. }
  refine (conj _ (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj _ H10))))))))).
  - intros R HR. destruct (Hsub R HR) as [HR'|HR']; [exact (H1 R HR')|].
    destruct (HQ R HR') as (τ & Hτ & _). by exists τ.
  - cbn [judg_frame af_subjects from_option]. by constructor.
  - intros R HR. destruct (Hsub R HR) as [HR'|HR']; [exact (H9 R HR')|exact (HQ R HR')].
Qed.

(** A redex is a [letregion] or not (by its head constructor). *)
Lemma expr_letregion_or e : (∃ R τ e0, e = ELetRegion R τ e0) ∨ (∀ R τ e0, e ≠ ELetRegion R τ e0).
Proof. destruct e; try (right; intros ???; discriminate). left. by eexists _, _, _. Qed.

(** ** 2. At the actual T-Let, step and inner package *)

Section outer.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {Γ : TEnv} {Σ : LocSet} {C : CEnv} {Ω : AlCtx} {x : Var} {t1 : LTy} {E' : Ctx} {r e2 : Expr}
    {τ̂ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context {Θ'' : Theta} {S'' : Store} {M'' : MEnv} {r'' : Expr} {sd : StepData} {D1 : rtree TLabel}
    {Ωin O1 : AlCtx} {e1'' : Expr} {Σ'' : LocSet} {C'' : CEnv} {A'' : AEnv} {N'' U'' : LocSet} {A''' : AEnv}
    {V : LocSet} {D'' : rtree TLabel}.

  Local Notation Q' := (le_Q (ac_A Ω) (fill E' r) e2).

  (* the actual T-Let, general rooted *)
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo
    Ntgt Utgt).
  (* the actual step at the whole expression, with its linked metadata *)
  Context (Hm : StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd).
  (* the first premise *)
  Context (HD1 : subtree_at Dstep [0] = Some D1).
  Context (Hc1 : tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1)).
  (* induction input: the inner package at the [le_Q] restriction of the first premise *)
  Context (Hpkg : ReductPackageAt DD FD b (rs_tree Q' D1)
    (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'').
  (* induction input: the inner package's reduct is the step's *)
  Context (He1 : e1'' = fill E' r'').
  (* source hypothesis (⊢ FD_i at clause-complete bodies), read only at a call: the called declaration is typed at Θ *)
  Context (Hfun : ∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)).
  (* induction input, beside the inner package: its input allocation's sort *)
  Context (Hs : AOfSort DD Θ'' A'').

  (** *** rp:outputs (b) *)

  Theorem le_outputs_b :
    ∀ l, l ∈ rn_locset (sd_ren sd) (ac_U Ωo) → pos_region (loc_pos l) ∉ sd_QB sd.
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    destruct (le_rebuild H Hm HD1 Hc1 Hpkg He1 Hfun Hs) as
      (k & D2 & Ω1 & Ωo2 & D2t & A4 & mid & J & Dlet & _ & _ & HD2 & Hc2 & HΩ1 & HΩo2 & _).
    destruct (ph_rooted_facts H) as (Hcc & _).
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (TValid_subtree Dstep [1] D2 Hv HD2) as Hv2.
    pose proof (ClauseComplete_subtree Dstep [1] D2 Hcc HD2) as Hcc2.
    pose proof (u_census D2 _ _ _ _ _ _ Hv2 Hcc2 Hc2) as Hcen.
    destruct HΩ1 as (_ & _ & HU1). destruct HΩo2 as (_ & _ & HUo).
    pose proof Hpkg as (_ & _ & _ & _ & _ & HUb & _).
    cbn [ej_out rs_al ac_U] in HUb.
    destruct (expr_letregion_or r) as [(R & τ & e & Hr)|Hn].
    2: { rewrite (step_meta_QB_nil _ _ _ _ _ _ _ _ _ _ _ _ Hm Hn). intros l _ Hin. by apply not_elem_of_nil in Hin. }
    destruct (step_meta_QB_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hr) as
      (Rf & _ & HQB & _ & _ & _ & _ & _ & Hk & Hρ & _).
    rewrite HQB, Hρ in HUb. rewrite HQB, Hρ.
    cbn [rn_locset sr_ren sr_locset] in HUb |- *. unfold rg_locset in HUb |- *.
    intros l (l0 & -> & Hl0)%elem_of_map Hin.
    rewrite <-HUo in Hl0.
    destruct (Hcen l0 Hl0) as [Hin1|(_ & Hreg)].
    - rewrite HU1 in Hin1. apply (HUb (rg_loc (rrepl R Rf) l0)); [by apply elem_of_map_2|done].
    - apply elem_of_list_singleton in Hin. cbn [rg_loc rg_pos loc_pos pos_region] in Hin.
      unfold rrepl in Hin. case_decide as HR0.
      + (* the region is the redex's own binder [R]: it does not occur in [e₂] *)
        rewrite HR0 in Hreg.
        pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
        assert (Hbd : NRegion R ∈ expr_binders (fill E' r)) by (rewrite Hr; apply le_from_binder_region).
        destruct (le_scope FD (b_atom b) (b_reg b) x t1 (fill E' r) e2 (NRegion R) Hsb Hbd ltac:(cbn; lia))
          as (_ & Hn2 & _).
        done.
      + (* the region is the fresh [R_f]: it occurs nowhere in the whole [let] *)
        rewrite Hin in Hreg.
        cbn [StepRenOf] in Hk. destruct Hk as (τ0 & e0 & _ & _ & _ & Hf).
        pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
        destruct (le_target_fresh FD Θ S M Eout x t1 E' e2 r (NRegion Rf) _ _ Hf ltac:(cbn; lia) Hgr)
          as (_ & Hnl & _).
        apply Hnl. cbn [expr_names]. set_solver.
  Qed.

  (** *** rp:grounded *)

  Theorem le_grounded :
    Grounded (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') M'' (fill Eout (ELet x t1 e1'' e2)) FD.
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & Hgr & _).
    cbn [ej_ty tc_G] in Hgr. rewrite le_fill in Hgr.
    apply Grounded_restore; [exact Hgr|].
    intros R HR. apply elem_of_le_Q in HR as (H2 & _ & _). apply expr_names_fill. cbn [expr_names]. set_solver.
  Qed.

  (** *** rp:invariant: adequacy *)

  (** The only region [Θ''] adds is D-LetRegion's fresh one, off the whole
      [let]. *)
  Lemma le_new_regions R0 :
    Θ !! R0 = None → is_Some (Θ'' !! R0) → NRegion R0 ∉ expr_names (ELet x t1 (fill E' r) e2).
  Proof using H Hm.
    intros HR0 HR0'. pose proof (proj1 Hm) as Hst.
    destruct (step_theta _ _ _ _ _ _ _ _ _ Hst) as [HΘe|(R1 & τ1 & e1 & Rf & Hr & _)].
    { rewrite HΘe, HR0 in HR0'. destruct HR0' as [? ?]; discriminate. }
    rewrite Hr in Hst. apply inv_letregion in Hst as (Rf' & Hf & HΘ' & _). rewrite <-Hr in Hf.
    destruct (decide (R0 = Rf')) as [->|Hne].
    - pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
      destruct (le_target_fresh FD Θ S M Eout x t1 E' e2 r (NRegion Rf') _ _ Hf ltac:(cbn; lia) Hgr)
        as (_ & Hnl & _).
      exact Hnl.
    - rewrite HΘ', lookup_insert_ne in HR0' by congruence. rewrite HR0 in HR0'.
      destruct HR0' as [? ?]; discriminate.
  Qed.

  Theorem le_adequacy :
    Adequate DD Θ'' (judg_frame (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') None
      (Some (ELet x t1 e1'' e2)) S'' M'' FD (Some b)).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    pose proof Hpkg as (_ & HΘ & _ & _ & _ & _ & _ & _ & _ & Hinv & _).
    cbn [ej_theta ej_ty tc_G] in HΘ, Hinv.
    destruct Hinv as (_ & _ & _ & Hadq).
    pose proof (ph_frame H) as Hfr.
    apply (adequate_restore DD Θ'' _ Q' A'' N'' U'' e1''); [exact Hadq| |].
    - (* the restored regions: keys of [A_Ω], typed and declared at [Θ], carried to [Θ''] *)
      intros R HR. apply elem_of_le_Q in HR as (_ & HA & _).
      pose proof Hfr as (_ & _ & _ & _ & _ & _ & _ & _ & Hdecl & _).
      destruct (Hdecl R) as (τ & Hτ & Hd).
      { cbn [judg_frame af_occ]. left. unfold StaticOcc. right; right; right; left.
        exists R, Unstarted. split; [done|by left]. }
      exists τ. split; [by apply HΘ|done].
    - (* the subject [let x : t₁ = e₁'' in e₂] at [Θ''] *)
      pose proof Hadq as (_ & _ & Hsub1 & _). cbn [judg_frame af_subjects from_option] in Hsub1.
      apply Forall_inv in Hsub1.
      pose proof Hfr as (_ & _ & Hsub & _). cbn [judg_frame af_subjects from_option] in Hsub.
      apply Forall_inv in Hsub. cbn [ExprAdq] in Hsub. destruct Hsub as (Ht1 & _ & He2).
      cbn [ExprAdq]. split_and!.
      + by apply (LtyAdq_mono DD Θ).
      + exact Hsub1.
      + apply (proj1 (ExprAdq_ww DD) e2 Θ Θ''); [exact HΘ| |exact He2].
        intros R0 HR0 HR0' Hb. apply (le_new_regions R0 HR0 HR0').
        apply expr_binders_names in Hb. cbn [expr_names]. set_solver.
  Qed.

  (** *** rp:invariant: the complete invariant *)

  Theorem le_wfinv :
    WfInv DD FD b Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') M'' S'' (ELet x t1 e1'' e2).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    destruct (le_restored_wf H Hm Hpkg Hs) as (_ & _ & _ & Hswf & Hlog & Hwf).
    unfold WfInv. cbn [tc_S tc_C ac_A ac_N ac_U].
    split_and!; [exact Hlog|exact Hwf|exact Hswf|exact le_adequacy].
  Qed.

  (** *** The verbatim clauses *)

  Theorem le_verbatim :
    let Jo := MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo in
    let Ji := MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1) in
    (* the component equalities: the clauses read [Θ] and [(Γ, Σ, C)], which the two judgments share *)
    ej_theta Jo = ej_theta Ji ∧ ej_ty Jo = ej_ty Ji ∧
    (* rp:theta *)
    ThetaExt (ej_theta Jo) Θ'' ∧
    (* rp:outputs (a) *)
    (∀ l, l ∈ V → pos_region (loc_pos l) ∈ sd_QB sd ∧ pos_path (loc_pos l) = []) ∧
    (* rp:settled, against the supplied target pair *)
    Discharged N'' (rn_locset (sd_ren sd) Ntgt) (rn_locset (sd_ren sd) Utgt ∪ V) ∧
    (* rp:senv *)
    rn_locset (sd_ren sd) (tc_S (ej_ty Jo)) ⊆ Σ'' ∧
    (* rp:cenv *)
    (∀ l le, rn_cenv (sd_ren sd) (tc_C (ej_ty Jo)) !! l = Some le → C'' !! l = Some le) ∧
    (∀ l le, C'' !! l = Some le → rn_cenv (sd_ren sd) (tc_C (ej_ty Jo)) !! l = None → sd_bound sd = Some (l, le)) ∧
    (* rp:forward *)
    WritesForward DD (ej_theta Jo) (tc_C (ej_ty Jo)) S S'' M (sd_wdest sd).
  Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
    intros Jo Ji. subst Jo Ji.
    pose proof Hpkg as (_ & HΘ & _ & _ & HVa & _ & Hdis & _ & _ & _ & Hsenv & Hcen1 & Hcen2 &
      _ & _ & _ & _ & _ & _ & _ & Hfwd & _).
    cbn [ej_theta ej_ty tc_S tc_C] in HΘ, Hsenv, Hcen1, Hcen2, Hfwd |- *.
    split_and!; done.
  Qed.
End outer.
