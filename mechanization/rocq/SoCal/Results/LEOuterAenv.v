(** * lem:preservation-le: the outer package's item rp:aenv

    The rp:aenv conjuncts of def:reduct-package for the rebuilt T-Let
    [Dlet] of [le_rebuild], at the outer instance: the reduct
    [e'' = let x : t₁ = e₁'' in e₂], the context [let x = E' in e₂] under
    [E_out], the original output [A_o = ac_A Ω_o] renamed by the step's
    [ρ = sd_ren sd = sr_ren k], [N_o = ac_N Ω_o], and the outer output
    allocation environment [A₄] (the transport output of
    [le_transport_cont_s], the rebuilt let's output).

    ** Statement form

    Every export is stated under exactly [le_rebuild]'s premises (the
    section [outer], as in [Results.LEOuterStatic]) and, in the nested
    section [wit], under [le_rebuild]'s own conjuncts identifying its
    witnesses [k], [D₂], [Ω₁], [Ω_o2], [A₄]: [StepRenOf … k], [D₂] the
    second premise of [D_step] with its conclusion, [A₄]'s observations on
    and off [W(D₂w)] ([D₂w = le_carried k Θ'' Σ'' C'' t₁ D₂], the carried
    continuation) and [AOfSort Θ'' A₄]. The assembly feeds one destruct of
    [le_rebuild]. Internally [le_aenv_setup] identifies these witnesses
    with [le_carry_rooted]'s ([step_ren_unique], the T-Let's children).

    ** Clause ↔ conjunct map (Package.v, [ReductPackageAt])

    - [le_agree_N]: agreement at every position [ρ(N_o)] holds a location
      (defined agreement, [AgreeAt = ObsAgree]: both observations defined
      and equal; [AgreeAt_obs_eq]);
    - [le_agree_K]: agreement at [R.ε] for every key [R] of [A_Ω];
    - [le_entry_names]: the entry-name census of [A₄];
    - [le_cone_a]: no region of [sd_QB] is a key of [ρ(A_o)];
    - [le_cone_b]: [ObsEq], or a region of [sd_QB], or (D-App) the proper
      cone with [A₄] observing [L_out^q];
    - [le_cone_c]: the cone conditions at the actual original focused node
      [subtree_at D_step (ctx_addr (let x = E' in e₂))].

    ** The constructive route (contract E(3))

    [W] is never decided. Each goal at a position [q] is decided on [obs_at]
    values (option equality, [is_Some], [ObsEq_decide]); in the failure
    branch, [W(D₂w) q] is refuted ([le_on_W]: on [W], [A₄] observes as
    [ρ(A_o)] and that observation is defined, [W_out_defined]), and off [W]
    ([le_off_W]): [A₄] observes as the restored inner output
    [a_restore Q′ A'''] and [ρ(A_o)] as the carried input [ρ(A₁)]
    ([not_W_silent] on [D₂w]). Then [le_off_W_cases] splits on the
    decidable [pos_region q ∈ Q′]:
    - a restored [Q′] position: both sides read [φ] (the restored entry and
      [ρ(A₁)] are [Unstarted] there, [obs_at_region]), so [A₄] and
      [ρ(A_o)] observe alike;
    - otherwise [A₄] observes as [A'''] and [ρ(A_o)] as the inner package's
      renamed original output [ρ(A_{O₁} ∖ Q′)], and the inner package's
      clause applies.
    The goal holding there contradicts the failure branch (or, for the
    disjunctive clauses, the inner disjunction is carried over).
    Agreement is DEFINED agreement throughout. At [ρ(N_o)]: a member of
    [ρ(N₁)] at the same position (decided on the finite [gset]) gives the
    inner clause, which is undefined on [Q′] ([sr_aenv_drop_in]), so the
    position is off [Q′]; with none, lem:nursery-write-geometry
    ([nwg_trace], on one trace of [D₂w]) puts the position in [W(D₂w)],
    refuted. At [R.ε], [R ∈ Q′]: both [φ], [Θ''(R)] defined (the outer
    frame's coverage at the key [R] of [A_Ω], carried along [Θ ⊑ Θ'']).

    Entry names: an entry of [A₄] is observed ([AOfSort Θ'' A₄]). If [A₄]
    observes as [ρ(A_o)] there, the atom is the renamed image of an entry
    atom of [A_o] or the step's fresh [L_f] ([sr_aenv_entry];
    [L_f ∈ sd_atoms], [step_meta_atom]); lem:output-atoms on [D₂] and then
    on [D₁] places it in [e₂], the annotation, the first premise's subject
    or the outer statics ([le_cont_occ]). Otherwise the position is
    unwritten and off [Q′] (a restored [φ] is not a location) and the
    inner census applies, lifted from [rs_al Q′ Ω_in] to [Ω]
    ([StaticOcc_rs]).

    Cone (a): [sd_QB ⊆ sd_regions] is fresh, so off [Q′]; the inner
    clause, removal commuting with [ρ] off [Q′] ([sr_aenv_drop_eq]), and
    [dom ρ(A_o) = dom ρ(A₁)] (lem:aenv-domain-grows on [D₂w]).
    Cone (c): D-App only ([le_dapp_node]: [k = SR_id], [Θ'' = Θ], the
    T-App at [ctx_addr E']). The disagreement position is unwritten and the
    inner outputs disagree there, so the inner clause gives the cone
    conditions at the restricted node; they move to the original node's
    input and [D₂]'s own input ([ConeInv_transfer]; the cone's region
    occurs in [E'[r]], so is off [Q′]); lem:cone-block item cb:none on
    [D₂] carries them to [D₂]'s output, its premise "no position of [𝒞]
    is in [W(D₂)]" PROVED from cb:whole and [q ∉ W(D₂)]; no [letloc] of
    [D₂] binds [L_out] (scope discipline); [A_•(ρ_out) = L_out] and the
    output type from the T-App's rule instance.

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
  Results.CallCone Results.TraceMap Results.TraceChain Results.LEInterface Results.LERestoreWF Results.LERebuild
  Results.Cursor Results.Traces Flow Results.Flow Results.OutputAtoms Results.Nursery Results.ClaimFlow
  Results.ConeBlock.

(** ** 1. General helpers *)

(** Agreement is: equal optional observations, the first defined. *)
Lemma AgreeAt_obs_eq DD Θ A1 A2 q :
  AgreeAt DD Θ A1 A2 q ↔ obs_at DD Θ A1 q = obs_at DD Θ A2 q ∧ is_Some (obs_at DD Θ A1 q).
Proof.
  unfold AgreeAt, ObsAgree. split.
  - intros (o & H1 & H2).
    assert (E1 : obs_at DD Θ A1 q = Some o) by (apply obs_at_spec; exact H1).
    assert (E2 : obs_at DD Θ A2 q = Some o) by (apply obs_at_spec; exact H2).
    rewrite E1, E2. split; [done|by eexists].
  - intros (E & o & E1). exists o. split.
    + exact (proj1 (obs_at_spec DD Θ A1 q o) E1).
    + rewrite E in E1. exact (proj1 (obs_at_spec DD Θ A2 q o) E1).
Qed.

(** An entry of a renamed environment: an entry of the original at the
    same path, its atom kept or (atom renaming) replaced by the target. *)
Lemma sr_aenv_entry k A R f π a : sr_aenv k A !! R = Some (Started f) → f π = Some a →
  ∃ R0 f0 a0, A !! R0 = Some (Started f0) ∧ f0 π = Some a0 ∧ (a = a0 ∨ ∃ L Lf, k = SR_atom L Lf ∧ a = Lf).
Proof.
  destruct k as [|L Lf|R1 Rf]; cbn [sr_aenv]; intros HA Hf.
  - exists R, f, a. split_and!; [done|done|by left].
  - unfold am_aenv in HA. rewrite lookup_fmap in HA.
    destruct (A !! R) as [[|f0]|] eqn:E; cbn in HA; [discriminate| |discriminate].
    injection HA as <-. unfold am_fam in Hf. destruct (f0 π) as [a0|] eqn:Ef; cbn in Hf; [|discriminate].
    injection Hf as <-. exists R, f0, a0. split_and!; [done|done|].
    unfold repl. case_decide; [right; by exists L, Lf|by left].
  - unfold rg_aenv in HA. apply lookup_kimg in HA as (R0 & s0 & HR0 & _ & _ & Hs0).
    cbv [id] in Hs0. subst s0. exists R0, f, a. split_and!; [done|done|by left].
Qed.

(** An atom renaming's target is among the atoms the step freshens. *)
Lemma step_meta_atom DD FD Θ S M E r Θ' S' M' r' sd L Lf :
  StepMeta DD FD Θ S M E r Θ' S' M' r' sd → StepRenOf FD Θ S M E r Θ' M' r' (SR_atom L Lf) → Lf ∈ sd_atoms sd.
Proof.
  intros [_ Hsd] Hk. cbn in Hk. destruct Hk as (_ & ρ & le & e & c & -> & _ & -> & Hf).
  pose proof (fresh_menv_none (FD := FD) Θ S M E _ Lf Hf) as HfM.
  destruct Hsd as [Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[[Hs _]|Hs]]]]]]]];
    unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
      DAppStepOf in Hs;
    repeat match goal with
    | Hx : ∃ _, _ |- _ => destruct Hx
    | Hx : _ ∧ _ |- _ => destruct Hx
    end; simplify_eq;
    match goal with
    | Heq : <[?k1 := _]> M = <[?k2 := _]> M, Ha : M !! ?k2 = None |- _ =>
        pose proof (insert_fresh_eq M k1 k2 _ _ (HfM _) Ha Heq) as Hkk; simplify_eq; cbn; set_solver
    end.
Qed.

(** A name occurring in the continuation's static components, read at the
    outer [let]: the [let]'s variable, the outer statics, or the [let]. *)
Lemma le_cont_occ Γ Σ C Ω Ωin x t1 e1 e2 O1 Ω2 a :
  AlCtxEq Ωin Ω → AlCtxEq Ω2 O1 → (OutOcc O1 a → a ∈ expr_names e1 ∨ StaticOcc (MkTyCtx Γ Σ C) Ωin a) →
  StaticOcc (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω2 a →
  a = NVar x ∨ StaticOcc (MkTyCtx Γ Σ C) Ω a ∨ a ∈ expr_names (ELet x t1 e1 e2).
Proof.
  intros HΩ HΩ2 Hout Hocc.
  unfold StaticOcc in Hocc. cbn [tc_G tc_S tc_C] in Hocc. destruct Hocc as [Ho|[Ho|[Ho|Ho]]].
  - apply Results.Coherent.tenv_names_insert in Ho as [->|[Ho|Ho]]; [by left| |].
    + right; right. cbn [expr_names]. set_solver.
    + right; left. by left.
  - apply le_locset_names_union_singleton in Ho as [Ho|Ho].
    + right; left. by right; left.
    + right; right. change (a ∈ lty_names t1) in Ho. cbn [expr_names]. set_solver.
  - right; left. by right; right; left.
  - assert (Ho' : OutOcc O1 a) by (apply (OutOcc_proper Ω2 O1); [done|exact Ho]).
    destruct (Hout Ho') as [He|Hs].
    + right; right. cbn [expr_names]. set_solver.
    + right; left. by apply (StaticOcc_same _ _ Ωin).
Qed.

(** An occurrence in a restricted context is one in any equal one. *)
Lemma StaticOcc_rs G Q Ω Ω' a : AlCtxEq Ω Ω' → StaticOcc G (rs_al Q Ω) a → StaticOcc G Ω' a.
Proof.
  intros HΩ Ho. apply (StaticOcc_same _ _ Ω); [done|].
  unfold StaticOcc in Ho |- *. cbn [rs_al ac_A ac_N ac_U] in Ho.
  destruct Ho as [Ho|[Ho|[Ho|[Ho|Ho]]]]; [tauto|tauto|tauto| |tauto].
  right; right; right; left. by apply (AEnvOcc_drop Q).
Qed.

(** ** 2. At the actual T-Let, step, inner package and rebuilt let *)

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

  Section wit.
    (* [le_rebuild]'s witnesses, with its conjuncts identifying them *)
    Context {k : StepRen} {D2 : rtree TLabel} {Ω1 Ωo2 : AlCtx} {A4 : AEnv}.
    Context (Hk : StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k).
    Context (HD2 : subtree_at Dstep [1] = Some D2).
    Context (Hc2 : tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2)).
    Context (HWon : ∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q).
    Context (HWoff : ∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q).
    Context (Hs4 : AOfSort DD Θ'' A4).

    (** *** The objects, and the restored [Q′] *)

    Lemma le_aenv_setup :
      sd_ren sd = sr_ren k ∧ AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧ AlCtxEq Ωin Ω ∧
      (∃ mid, Dstep = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo)))
                [D1; D2]) ∧
      TValid DD FD (le_carried k Θ'' Σ'' C'' t1 D2) ∧ ClauseComplete (le_carried k Θ'' Σ'' C'' t1 D2) ∧
      tconcl (le_carried k Θ'' Σ'' C'' t1 D2) = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'')
        (sr_alctx k Ω1) e2 (sr_lty k τ̂) (sr_alctx k Ωo2)) ∧
      (∀ q', W DD (le_carried k Θ'' Σ'' C'' t1 D2) q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
      (∀ R0 Rf, k = SR_region R0 Rf → R0 ∉ Q' ∧ Rf ∉ Q') ∧
      (∀ R, R ∈ Q' → sr_aenv k (ac_A Ω1) !! R = Some Unstarted ∧ a_restore Q' A''' !! R = Some Unstarted) ∧
      (∀ q, pos_region q ∉ Q' →
         obs_at DD Θ'' (sr_aenv k (a_drop Q' (ac_A O1))) q = obs_at DD Θ'' (sr_aenv k (ac_A Ω1)) q ∧
         obs_at DD Θ'' (a_restore Q' A''') q = obs_at DD Θ'' A''' q) ∧
      (∀ R, R ∈ Q' → sr_aenv k (a_drop Q' (ac_A O1)) !! R = None).
    Proof using H Hm HD1 Hc1 Hpkg Hk HD2 Hc2.
      destruct (le_carry_rooted (DD := DD) (FD := FD) b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo
        Ntgt Utgt Θ'' S'' M'' r'' sd Q' D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D'' H Hm HD1 Hc1 Hpkg)
        as (k' & mid & D1' & D2' & Ωin' & O1' & Ω1' & Ωo2' & Hk' & Hρ & _ & HD & Hc1' & Hc2' & HΩin & HΩ1 & HΩo2 &
          Hcarry).
      assert (k' = k) as -> by (eapply step_ren_unique; eassumption).
      assert (D1' = D1) as -> by (rewrite HD in HD1; by injection HD1).
      assert (D2' = D2) as -> by (rewrite HD in HD2; by injection HD2).
      rewrite Hc1 in Hc1'. injection Hc1' as <- <-.
      rewrite Hc2 in Hc2'. injection Hc2' as <- <-.
      destruct Hcarry as (Hv2 & Hcc2 & Hc2w & HW & _).
      assert (Hmid : ∃ mid, Dstep = RNode (MkTLabel (RLet mid)
        (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo))) [D1; D2]) by (by exists mid).
      (* the renaming's regions are off Q′ *)
      assert (HQe1 : ∀ R, R ∈ Q' → NRegion R ∉ expr_names (fill E' r)).
      { intros R HR. by apply elem_of_le_Q in HR as (_ & _ & ?). }
      assert (Hkoff : ∀ R0 Rf, k = SR_region R0 Rf → R0 ∉ Q' ∧ Rf ∉ Q').
      { intros R0 Rf Hkr. pose proof Hk as Hk0. rewrite Hkr in Hk0. cbn in Hk0.
        destruct Hk0 as (τ & e & Hr & _ & _ & Hf). split.
        - intros HR. apply (HQe1 R0 HR). apply expr_binders_names. rewrite Hr. apply le_from_binder_region.
        - intros HR. exact (le_Q_not_fresh FD Θ S M Eout x t1 E' r e2 (ac_A Ω) Rf HR Hf). }
      (* Q′: unstarted in the carried input, restored in the replacement *)
      pose proof (le_restore_absent Hm Hpkg) as Habs.
      assert (HQf : ∀ R, R ∈ Q' → sr_aenv k (ac_A Ω1) !! R = Some Unstarted ∧ a_restore Q' A''' !! R = Some Unstarted).
      { intros R HR. split; [|apply a_restore_new; [exact (proj2 (Habs R HR))|done]].
        destruct (le_restriction H) as (mid0 & k0 & k1 & A0 & O0 & HD' & Hck0 & _ & _ & _ & _ & _ & _ & HQun).
        rewrite HD in HD'. injection HD' as _ <- <-. rewrite Hc1 in Hck0. injection Hck0 as _ <-.
        destruct (HQun R HR) as (Hun & _).
        pose proof (Results.Alloc.AEnvEq_unstarted (ac_A O1) (ac_A Ω1) R (symmetry (proj1 HΩ1)) Hun) as Hun1.
        apply sr_aenv_unst; [done|]. intros R0 Rf Hk1. destruct (Hkoff R0 Rf Hk1) as [H0 Hf0].
        split; intros ->; done. }
      (* off Q′, position by position *)
      assert (HAc : AEnvEq (sr_aenv k (ac_A Ω1)) (sr_aenv k (ac_A O1))) by (apply sr_aenv_proper, (proj1 HΩ1)).
      assert (Hoff : ∀ q, pos_region q ∉ Q' →
         obs_at DD Θ'' (sr_aenv k (a_drop Q' (ac_A O1))) q = obs_at DD Θ'' (sr_aenv k (ac_A Ω1)) q ∧
         obs_at DD Θ'' (a_restore Q' A''') q = obs_at DD Θ'' A''' q).
      { intros q Hq. split.
        - rewrite (obs_at_region DD Θ'' _ (sr_aenv k (ac_A O1)) q).
          + symmetry. by apply obs_proper.
          + apply sr_aenv_drop_eq; [done|]. intros R0 Rf Hk1. exact (proj1 (Hkoff R0 Rf Hk1)).
        - apply obs_at_region. by apply a_restore_out. }
      (* the renamed removed output keys no region of Q′ *)
      assert (Hdin : ∀ R, R ∈ Q' → sr_aenv k (a_drop Q' (ac_A O1)) !! R = None).
      { intros R HR. apply sr_aenv_drop_in; [done|]. intros R0 Rf Hk1. exact (proj2 (Hkoff R0 Rf Hk1)). }
      unfold le_carried. split_and!; done.
    Qed.

    (** *** On and off [W(D₂w)] *)

    (** On [W]: [A₄] observes as [ρ(A_o)], and that observation is defined. *)
    Lemma le_on_W q : W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q ∧ is_Some (obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q).
    Proof using H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWon.
      intros HW. destruct le_aenv_setup as (_ & _ & HΩo2 & _ & _ & Hv2 & _ & Hc2w & _).
      assert (Heq : obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q)
        by (apply obs_proper, sr_aenv_proper, (proj1 HΩo2)).
      rewrite (HWon q HW), Heq. split; [done|].
      pose proof (W_out_defined (le_carried k Θ'' Σ'' C'' t1 D2) (ac_A (sr_alctx k Ωo2)) q Hv2 HW
        ltac:(by rewrite Hc2w)) as Hd.
      rewrite Hc2w in Hd. cbn [judg_theta ej_theta sr_alctx ac_A] in Hd. by rewrite <-Heq.
    Qed.

    (** Off [W]: [A₄] observes as the restored inner output, [ρ(A_o)] as
        the carried input. *)
    Lemma le_off_W q : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q ∧
      obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q = obs_at DD Θ'' (sr_aenv k (ac_A Ω1)) q.
    Proof using H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWoff.
      intros HnW. destruct le_aenv_setup as (_ & _ & HΩo2 & _ & _ & Hv2 & Hcc2 & Hc2w & _).
      split; [exact (HWoff q HnW)|].
      pose proof (not_W_silent (le_carried k Θ'' Σ'' C'' t1 D2) (ac_A (sr_alctx k Ω1)) (ac_A (sr_alctx k Ωo2)) q
        Hv2 Hcc2 HnW ltac:(by rewrite Hc2w) ltac:(by rewrite Hc2w)) as Hsil.
      rewrite Hc2w in Hsil. cbn [judg_theta ej_theta sr_alctx ac_A] in Hsil.
      rewrite Hsil. apply obs_proper, sr_aenv_proper. symmetry. exact (proj1 HΩo2).
    Qed.

    (** Off [W], split on the decidable [pos_region q ∈ Q′]: a restored
        position observes alike on both sides; elsewhere the inner
        package's two environments. *)
    Lemma le_off_W_cases q : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q →
      (pos_region q ∈ Q' ∧ obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q) ∨
      (pos_region q ∉ Q' ∧ obs_at DD Θ'' A4 q = obs_at DD Θ'' A''' q ∧
       obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) q = obs_at DD Θ'' (sr_aenv k (a_drop Q' (ac_A O1))) q).
    Proof using H Hm HD1 Hc1 Hpkg Hk HD2 Hc2 HWoff.
      intros HnW. destruct (le_off_W q HnW) as [E1 E2].
      destruct le_aenv_setup as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HQf & Hoff & _).
      rewrite E1, E2. destruct (decide (pos_region q ∈ Q')) as [HQ|HQ].
      - left. split; [done|]. apply obs_at_region. destruct (HQf _ HQ) as [Q1 Q2]. by rewrite Q1, Q2.
      - right. destruct (Hoff q HQ) as [O2 O3]. split_and!; [done|done|by rewrite O2].
    Qed.

    (** *** rp:aenv: agreement *)

    (** Defined agreement at every position [ρ(N_o)] holds a location. *)
    Theorem le_agree_N :
      ∀ q, (∃ l, l ∈ rn_locset (sd_ren sd) (ac_N Ωo) ∧ loc_pos l = q) →
        AgreeAt DD Θ'' A4 (rn_aenv (sd_ren sd) (ac_A Ωo)) q.
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4.
      destruct le_aenv_setup as (Hρ & HΩ1 & HΩo2 & _ & _ & Hv2 & Hcc2 & Hc2w & _ & _ & _ & _ & Hdin).
      pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HagN & _).
      cbn [ej_out ej_in rs_al ac_N ac_A] in HagN. rewrite Hρ in HagN |- *. cbn [rn_locset rn_aenv sr_ren] in HagN |- *.
      intros q (l & Hl & <-). apply AgreeAt_obs_eq.
      destruct (decide (obs_at DD Θ'' A4 (loc_pos l) = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) (loc_pos l) ∧
                        is_Some (obs_at DD Θ'' A4 (loc_pos l)))) as [Hg|Hng]; [exact Hg|exfalso].
      assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) (loc_pos l)).
      { intros HW. apply Hng. destruct (le_on_W _ HW) as [E1 E2]. rewrite E1. by split. }
      destruct (decide (set_Exists (λ l', loc_pos l' = loc_pos l) (sr_locset k (ac_N Ω1)))) as
        [(l' & Hl' & Hpos)|Hnone].
      - (* a member of ρ(N₁) stands there: the inner package's agreement *)
        assert (Hl'1 : l' ∈ sr_locset k (ac_N O1)) by (by rewrite <-(proj1 (proj2 HΩ1))).
        pose proof (HagN (loc_pos l) (ex_intro _ l' (conj Hl'1 Hpos))) as Hag.
        apply AgreeAt_obs_eq in Hag as [Eag Hsome].
        destruct (le_off_W_cases _ HnW) as [(HQ & _)|(HQ & E1 & E2)].
        + rewrite Eag in Hsome. destruct Hsome as [o Ho].
          destruct (obs_at_some _ _ _ _ _ Ho) as (s & Hs' & _). rewrite Hdin in Hs' by done. discriminate.
        + apply Hng. rewrite E1, E2. by split.
      - (* none: lem:nursery-write-geometry puts the position in W *)
        apply HnW. destruct (traces_nonempty (FD := FD) _ Hv2 Hcc2 ltac:(by rewrite Hc2w)) as [tr Htr].
        exists tr. split; [done|].
        apply (nwg_trace _ tr Hv2 Htr (sr_locset k (ac_N Ω1)) (sr_locset k (ac_N Ωo2)) l);
          [by rewrite Hc2w|by rewrite Hc2w| |].
        + by rewrite (proj1 (proj2 HΩo2)).
        + intros l'' Hl'' Heq. apply Hnone. by exists l''.
    Qed.

    (** Defined agreement at [R.ε] for every key [R] of [A_Ω]. *)
    Theorem le_agree_K :
      ∀ R, is_Some (ac_A Ω !! R) → AgreeAt DD Θ'' A4 (rn_aenv (sd_ren sd) (ac_A Ωo)) (MkPos R []).
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4.
      destruct le_aenv_setup as (Hρ & _ & _ & HΩin & _ & _ & _ & _ & _ & _ & HQf & _ & _).
      pose proof Hpkg as (_ & HΘ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HagK & _).
      cbn [ej_out ej_in ej_theta rs_al ac_A] in HΘ, HagK. rewrite Hρ in HagK |- *.
      cbn [rn_aenv sr_ren] in HagK |- *.
      intros R HR. apply AgreeAt_obs_eq.
      destruct (decide (obs_at DD Θ'' A4 (MkPos R []) = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) (MkPos R []) ∧
                        is_Some (obs_at DD Θ'' A4 (MkPos R [])))) as [Hg|Hng]; [exact Hg|exfalso].
      assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) (MkPos R [])).
      { intros HW. apply Hng. destruct (le_on_W _ HW) as [E1 E2]. rewrite E1. by split. }
      destruct (le_off_W_cases _ HnW) as [(HQ & E)|(HQ & E1 & E2)]; cbn [pos_region] in HQ.
      - (* a restored key: [A₄] reads the restored [φ] *)
        apply Hng. split; [exact E|]. rewrite (proj1 (le_off_W _ HnW)).
        pose proof (ph_frame H) as Hfr. pose proof Hfr as (_ & _ & _ & _ & _ & _ & _ & _ & Hdecl & _).
        destruct HR as [s Hs'].
        destruct (Hdecl R) as (τ & Hτ & _).
        { cbn [judg_frame af_occ]. left. unfold StaticOcc. right; right; right; left.
          exists R, s. split; [done|by left]. }
        rewrite (obs_at_unstarted DD Θ'' _ R [] τ (HΘ R τ Hτ) ltac:(constructor) (proj2 (HQf R HQ))). by eexists.
      - (* off Q′: the inner package's agreement at a key of [A_Ω ∖ Q′] *)
        assert (HRd : is_Some (a_drop Q' (ac_A Ωin) !! R)).
        { rewrite a_drop_out by done. apply (AEnvEq_dom _ _ R (proj1 HΩin)). exact HR. }
        pose proof (HagK R HRd) as Hag. apply AgreeAt_obs_eq in Hag as [Eag Hsome].
        apply Hng. rewrite E1, E2. by split.
    Qed.

    (** *** rp:aenv: entry names *)

    Theorem le_entry_names :
      ∀ R f π a, A4 !! R = Some (Started f) → f π = Some a →
        StaticOcc (MkTyCtx Γ Σ C) Ω (NAtom a) ∨ NAtom a ∈ expr_names (ELet x t1 (fill E' r) e2) ∨ a ∈ sd_atoms sd.
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4.
      destruct le_aenv_setup as (_ & HΩ1 & HΩo2 & HΩin & _ & _ & _ & _ & _ & _ & HQf & _ & _).
      pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hent & _).
      cbn [ej_in ej_ty ej_e] in Hent.
      intros R f π a HR Hf.
      destruct (Hs4 R f HR) as (τR & HΘR & Hpaths).
      assert (Hp : PathOf DD τR π) by (apply Hpaths; by eexists).
      assert (Ho4 : obs_at DD Θ'' A4 (MkPos R π) = Some (OLoc (MkLoc a (MkPos R π)))).
      { rewrite (obs_at_started DD Θ'' A4 R π τR f HΘR Hp HR), Hf. done. }
      destruct (decide (obs_at DD Θ'' A4 (MkPos R π) = obs_at DD Θ'' (sr_aenv k (ac_A Ωo)) (MkPos R π)))
        as [Eq|Neq].
      - (* an entry of the renamed original output: lem:output-atoms on D₂, then D₁ *)
        rewrite Ho4 in Eq. symmetry in Eq.
        destruct (obs_at_some _ _ _ _ _ Eq) as (s & Hs' & [(_ & Hc)|(g & L & -> & Hg & Hc)]); [discriminate Hc|].
        injection Hc as <-. cbn [pos_region pos_path] in Hs', Hg.
        destruct (sr_aenv_entry k (ac_A Ωo) R g π a Hs' Hg) as (R0 & f0 & a0 & HR0 & Hf0 & [->|(L0 & Lf & Hkk & ->)]).
        + pose proof (ph_wf H) as Hwf.
          pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
          destruct (ph_rooted_facts H) as (Hcc & _).
          pose proof (TValid_subtree Dstep [1] D2 Hv HD2) as Hv2o.
          pose proof (ClauseComplete_subtree Dstep [1] D2 Hcc HD2) as Hcc2o.
          pose proof (TValid_subtree Dstep [0] D1 Hv HD1) as Hv1o.
          pose proof (ClauseComplete_subtree Dstep [0] D1 Hcc HD1) as Hcc1o.
          assert (Hocc : OutOcc Ωo2 (NAtom a0)).
          { left. apply (AEnvOcc_proper_1 (ac_A Ωo)); [symmetry; exact (proj1 HΩo2)|].
            exists R0, (Started f0). split; [done|]. right. by exists π, a0. }
          destruct (lem_output_atoms D2 _ _ _ _ _ _ Hwf Hv2o Hcc2o Hc2 a0 Hocc) as [He2|Hst].
          * right; left. cbn [expr_names]. set_solver.
          * assert (Hout1 : OutOcc O1 (NAtom a0) →
                      NAtom a0 ∈ expr_names (fill E' r) ∨ StaticOcc (MkTyCtx Γ Σ C) Ωin (NAtom a0))
              by (intros Ho; exact (lem_output_atoms D1 _ _ _ _ _ _ Hwf Hv1o Hcc1o Hc1 a0 Ho)).
            destruct (le_cont_occ Γ Σ C Ω Ωin x t1 (fill E' r) e2 O1 Ω1 (NAtom a0) HΩin HΩ1 Hout1 Hst)
              as [Hx|[Hso|Hn]]; [discriminate Hx|by left|by right; left].
        + (* the renamed-to atom of a letloc contraction *)
          right; right. pose proof Hk as Hk1. rewrite Hkk in Hk1. exact (step_meta_atom _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hk1).
      - (* unwritten: the restored inner output, off Q′ *)
        assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) (MkPos R π)).
        { intros HW. apply Neq. exact (proj1 (le_on_W _ HW)). }
        destruct (le_off_W_cases _ HnW) as [(HQ & _)|(HQ & E1 & _)]; cbn [pos_region] in HQ.
        + exfalso. rewrite (proj1 (le_off_W _ HnW)) in Ho4.
          rewrite (obs_at_unstarted DD Θ'' _ R π τR HΘR Hp (proj2 (HQf R HQ))) in Ho4. discriminate.
        + rewrite E1 in Ho4.
          destruct (obs_at_some _ _ _ _ _ Ho4) as (s & Hs' & [(_ & Hc)|(g & L & -> & Hg & Hc)]); [discriminate Hc|].
          injection Hc as <-. cbn [pos_region pos_path] in Hs', Hg.
          destruct (Hent R g π a Hs' Hg) as [Hso|[Hn|Ha]].
          * left. exact (StaticOcc_rs _ Q' Ωin Ω _ HΩin Hso).
          * right; left. cbn [expr_names]. set_solver.
          * by right; right.
    Qed.

    (** *** rp:aenv: the cone clause *)

    (** (a) No region D-LetRegion allocates is a key of [ρ(A_o)]. *)
    Theorem le_cone_a : ∀ R, R ∈ sd_QB sd → rn_aenv (sd_ren sd) (ac_A Ωo) !! R = None.
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4.
      destruct le_aenv_setup as (Hρ & HΩ1 & HΩo2 & _ & _ & Hv2 & Hcc2 & Hc2w & _ & Hkoff & _).
      pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HQB & _).
      cbn [ej_out rs_al ac_A] in HQB. rewrite Hρ in HQB |- *. cbn [rn_aenv sr_ren] in HQB |- *.
      intros R HB.
      assert (HRQ : R ∉ Q').
      { intros HR. apply (le_Q_not_fresh FD Θ S M Eout x t1 E' r e2 (ac_A Ω) R HR).
        apply (proj2 (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm)).
        exact (step_meta_QB DD FD _ _ _ _ _ _ _ _ _ _ Hm R HB). }
      pose proof (HQB R HB) as HN.
      rewrite (sr_aenv_drop_eq k Q' (ac_A O1) R HRQ (λ R0 Rf Hk1, proj1 (Hkoff R0 Rf Hk1))) in HN.
      pose proof (lem_aenv_domain_grows (le_carried k Θ'' Σ'' C'' t1 D2) (ac_A (sr_alctx k Ω1)) (ac_A (sr_alctx k Ωo2))
        Hv2 Hcc2 ltac:(by rewrite Hc2w) ltac:(by rewrite Hc2w)) as Hdom.
      cbn [sr_alctx ac_A] in Hdom.
      apply not_elem_of_dom.
      rewrite (AEnvEq_dom_eq _ _ (sr_aenv_proper k _ _ (symmetry (proj1 HΩo2)))), Hdom,
        (AEnvEq_dom_eq _ _ (sr_aenv_proper k _ _ (proj1 HΩ1))).
      by apply not_elem_of_dom.
    Qed.

    (** (b) At every position: [ObsEq], a fresh region, or the proper call
        cone with [A₄] observing [L_out^q]. *)
    Theorem le_cone_b :
      ∀ q, ObsEq DD Θ'' A4 (rn_aenv (sd_ren sd) (ac_A Ωo)) q ∨ pos_region q ∈ sd_QB sd ∨
        ∃ lout, sd_callOut sd = Some lout ∧ InConeProper DD Θ'' (loc_pos lout) q ∧
          ObsAt DD Θ'' A4 q (OLoc (MkLoc (loc_atom lout) q)).
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4.
      destruct le_aenv_setup as (Hρ & _).
      pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hcone & _).
      cbn [ej_out rs_al ac_A] in Hcone. rewrite Hρ in Hcone |- *. cbn [rn_aenv sr_ren] in Hcone |- *.
      intros q. destruct (ObsEq_decide DD Θ'' A4 (sr_aenv k (ac_A Ωo)) q) as [He|Hne]; [by left|].
      assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q).
      { intros HW. apply Hne, ObsEq_obs_at. exact (proj1 (le_on_W q HW)). }
      destruct (le_off_W_cases q HnW) as [(HQ & E)|(HQ & E1 & E2)].
      - exfalso. apply Hne, ObsEq_obs_at. exact E.
      - destruct (Hcone q) as [Hi|[HB|(lout & Hco & Hcp & Hob)]].
        + exfalso. apply Hne, ObsEq_obs_at. rewrite E1, E2. by apply ObsEq_obs_at.
        + by right; left.
        + right; right. exists lout. split_and!; [done|done|]. apply obs_at_spec. rewrite E1. by apply obs_at_spec.
    Qed.

    (** (c) Where [A₄] differs from [ρ(A_o)] in the proper cone, the cone
        conditions hold at the actual original call node. *)
    Theorem le_cone_c :
      ∀ lout DB, sd_callOut sd = Some lout → subtree_at Dstep (ctx_addr (CLet x t1 E' e2)) = Some DB →
        (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A4 (rn_aenv (sd_ren sd) (ac_A Ωo)) q) →
        ∃ jB, tconcl DB = JExp jB ∧
          ConeInv DD Θ'' lout (ac_A (ej_in jB)) (rn_aenv (sd_ren sd) (ac_A Ωo)) (rn_locset (sd_ren sd) (ac_N Ωo)).
    Proof using H Hm HD1 Hc1 Hpkg He1 Hfun Hs Hk HD2 Hc2 HWon HWoff Hs4.
      intros lout DB Hco HDB (q & Hcp & Hne).
      destruct le_aenv_setup as (Hρ & HΩ1 & HΩo2 & _ & (mid & HD) & _ & _ & _ & HW & _ & _ & _ & _).
      rewrite Hρ in Hne |- *. cbn [rn_aenv rn_locset sr_ren] in Hne |- *.
      (* the position is unwritten, and the inner package's outputs disagree there *)
      assert (HnW : ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q).
      { intros HW'. apply Hne, ObsEq_obs_at. exact (proj1 (le_on_W q HW')). }
      assert (Hinq : ¬ ObsEq DD Θ'' A''' (sr_aenv k (a_drop Q' (ac_A O1))) q).
      { intros Hi. apply Hne, ObsEq_obs_at. destruct (le_off_W_cases q HnW) as [(_ & E)|(_ & E1 & E2)]; [exact E|].
        rewrite E1, E2. by apply ObsEq_obs_at. }
      (* the call node: D-App renames nothing and keeps Θ *)
      pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
      destruct (ph_rooted_facts H) as (Hcc & _).
      pose proof (TValid_subtree Dstep [0] D1 Hv HD1) as Hv1.
      pose proof (TValid_subtree Dstep [1] D2 Hv HD2) as Hv2.
      pose proof (ClauseComplete_subtree Dstep [1] D2 Hcc HD2) as Hcc2.
      destruct (le_dapp_node DD FD Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' sd D1 (MkTyCtx Γ Σ C) Ωin O1 Q' lout
        Hm Hv1 Hc1 Hco) as (fn & locs & vs & ts & xs & ef & ks & Ω0 & t0 & Ω0' & Hr & Hl & HK & Hl0 & _ & HKr & HΘ &
        _ & _ & _ & Hkid).
      pose proof (Hkid k Hk) as Hk0.
      assert (HnW2 : ¬ W DD D2 q).
      { intros HW2. apply HnW, HW. exists q. split; [by rewrite Hk0|done]. }
      assert (DB = RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 r t0 Ω0'))) ks) as ->.
      { rewrite HD in HDB. change (subtree_at D1 (ctx_addr E') = Some DB) in HDB. rewrite HK in HDB.
        by injection HDB. }
      eexists. split; [reflexivity|]. cbn [ej_in].
      (* the inner cone conditions at the restricted node *)
      pose proof Hpkg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hinv & _).
      cbn [ej_out rs_al ac_A ac_N] in Hinv. rewrite Hρ in Hinv. cbn [rn_aenv rn_locset sr_ren] in Hinv.
      destruct (Hinv lout _ Hco HKr (ex_intro _ q (conj Hcp Hinq))) as (jB & HjB & Hci).
      rewrite tconcl_rs in HjB. cbn in HjB. injection HjB as <-. cbn [ej_in rs_al ac_A] in Hci.
      rewrite Hk0 in Hci |- *. rewrite HΘ in Hci, Hcp |- *. cbn [sr_aenv sr_locset] in Hci |- *.
      (* the cone's region occurs in E'[r], so is off Q′ *)
      assert (Hlr : pos_region (loc_pos lout) ∉ Q').
      { intros HQr. apply elem_of_le_Q in HQr as (_ & _ & Hn). apply Hn. apply expr_names_fill. rewrite Hr.
        apply (app_loc_names fn locs vs lout); [by eapply elem_of_list_lookup_2|]. unfold loc_names, pos_names.
        set_solver. }
      assert (Hcone_reg : ∀ q', InCone DD Θ (loc_pos lout) q' → pos_region q' ∉ Q').
      { intros q' [Hq' _]. by rewrite Hq'. }
      (* at the original node's input and D₂'s own input *)
      assert (Hci' : ConeInv DD Θ lout (ac_A Ω0) (ac_A Ω1) (ac_N Ω1)).
      { rewrite (proj1 (proj2 HΩ1)). refine (ConeInv_transfer DD Θ lout _ _ _ _ _ _ Hci). intros q' Hq'.
        pose proof (Hcone_reg q' Hq') as HqQ. split.
        - apply obs_at_region. by rewrite a_drop_out.
        - rewrite (obs_at_region DD Θ _ (ac_A O1) q'); [|by rewrite a_drop_out].
          apply obs_proper. symmetry. exact (proj1 HΩ1). }
      (* the T-App's rule instance: the output's type, and A_• observing L_out *)
      assert (Happ : ∃ τR τo, Θ !! pos_region (loc_pos lout) = Some τR ∧
                       TypeAt DD τR (pos_path (loc_pos lout)) τo ∧
                       obs_at DD Θ (ac_A Ω0) (loc_pos lout) = Some (OLoc lout)).
      { pose proof (TValid_subtree D1 (ctx_addr E') _ Hv1 HK) as HvK. apply TValid_RuleConcl in HvK.
        unfold RuleConcl in HvK. simpl in HvK. rewrite Hr in HvK.
        destruct Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. simpl in HvK |- *.
        destruct HvK as (_ & _ & _ & _ & _ & _ & _ & (τR & HΘR & HT) & _ & _ & HO & _).
        rewrite Hl0 in HΘR, HT, HO. exists τR, (lty_ty t0). split_and!; [done|done|]. by apply obs_at_spec. }
      destruct Happ as (τR & τo & HΘR & HT & HAb).
      (* no letloc of D₂ binds the output atom *)
      pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
      assert (Hb : ¬ BindsIn D2 (loc_atom lout)).
      { intros HB. destruct (binds_binder D2 e2 _ Hv2 ltac:(rewrite Hc2; by eexists) HB) as [Hn Hsrt].
        apply (le_scope_cont FD (b_atom b) (b_reg b) x t1 (fill E' r) e2 _ Hsb Hn Hsrt).
        apply expr_names_fill. rewrite Hr. apply (app_loc_names fn locs vs lout); [by eapply elem_of_list_lookup_2|].
        unfold loc_names. set_solver. }
      (* lem:cone-block on D₂: no position of the cone is written, so the conditions reach its output *)
      destruct (proj2 (lem_cone_block (FD := FD) Θ lout (ac_A Ω0) τR τo HΘR HT HAb) D2 (ac_A Ω1) (ac_N Ω1)
        (ac_A Ωo2) (ac_N Ωo2) Hv2 Hcc2 ltac:(by rewrite Hc2) ltac:(by rewrite Hc2) ltac:(by rewrite Hc2)
        ltac:(by rewrite Hc2) ltac:(by rewrite Hc2) ltac:(by rewrite Hc2) Hb Hci') as [Hwhole Hnone].
      assert (HnWc : ∀ q', InCone DD Θ (loc_pos lout) q' → ¬ W DD D2 q').
      { intros q' Hq' HW'. apply HnW2. exact (Hwhole q' Hq' HW' q (proj1 Hcp)). }
      pose proof (Hnone HnWc) as Hco2.
      rewrite <-(proj1 (proj2 HΩo2)). refine (ConeInv_transfer DD Θ lout _ _ _ _ _ _ Hco2).
      intros q' _. split; [done|]. apply obs_proper. exact (proj1 HΩo2).
    Qed.
  End wit.
End outer.
