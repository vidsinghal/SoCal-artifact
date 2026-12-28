(** * lem:preservation-le: 𝒱 added to the continuation, and the T-Let rebuilt

    lem:preservation-le's paragraphs "Extending the input by 𝒱" and
    "Rebuilding", read at the actual T-Let ([PresHyps]), the actual step
    with its linked metadata ([StepMeta] at [E_out ∘ (let x : t₁ = E' in
    e₂)]) and the inner package at the restriction [Q′ = le_Q (A_Ω)
    (E'[r]) e₂] of the first premise.

    ** What is proved

    - [le_cont_weakened]: lem:weaken-u ([lem_weaken_u]) applied
      to the transported continuation [D₂t] ([le_transport_cont_s]) with
      the inner package's own [𝒱]. Its two side conditions are
      [le_V_facts] (b) (every member avoids [e₂]'s binders) and (d) (no
      member is consumed by any valid derivation of [e₂], in particular by
      [D₂t]: the consumed census [consumed_regions] against the freshness of
      the step's region). The result [le_cont_wk 𝒱 D₂t] is valid and
      clause-complete, with input allocation [a_restore Q′ A'''] (the
      restored inner output), input pending set the inner reduct's actual
      output pending set [ρ(N₁)], input consumable set its actual output
      consumable set [ρ(U₁) ∪ 𝒱] (that is, 𝒱 included), and output
      consumable set [ρ(U_o) ∪ 𝒱] (𝒱 retained); the input is exactly
      [le_mid] — the restored first premise's output — Leibniz. The
      allocation transport characterization ([A₄]'s observations on and
      off [W(D₂w)], [dom A₄], [AOfSort A₄]) is re-exported untouched (the
      weakening moves no allocation environment); the traces are kept
      ([W_wk], [MustAgree_wk], [TrLab_traces]: [W] and [MustAgree] of the
      weakened tree are those of the carried [D₂w], so the images of
      [D₂]'s), the node structure ([IsNode_wk], [wk_rel]) and the consumed
      set ([consumed (le_cont_wk 𝒱 D₂t) = consumed D₂t]). The empty cases
      are [le_V_facts] (e)/(f), derived, not assumed; at D-LetRegion [𝒱]
      may be nonempty. No disjointness of [𝒱] from the existing [U] is
      assumed or used ([∪] is idempotent where they meet).
    - [le_rebuild]: the explicit T-Let tree
      [Dlet = le_let_tree mid J (rq_tree Q′ D'') (le_cont_wk 𝒱 D₂t)]
      ([adequacy_Let]), valid and clause-complete, with the root equation
      ([rlabel Dlet = (RLet mid, J)]) and both child roots exposed. Its
      subject is exactly [let x : t₁ = E'[r''] in e₂] — the actual step's
      reduct under the ORIGINAL annotation: the restored first premise is
      at [ρ(t₁)], rewritten to [t₁] by [le_annot_fixed]. The intermediate
      interfaces agree Leibniz: [Γ] and [Σ'' ∪ {loc t₁}], [C''] are the
      carried continuation's; the first premise's output and the second's
      input are both [mid = le_mid k Q′ A''' Ω₁ 𝒱] (so T-Let's [AEnvEq] at
      [A_mid] and [AlCtxEq mid] hold by reflexivity — no funext); the
      second premise's output equals the root's output Leibniz, its
      [N]/[U] read through [AlCtxEq Ω_o2 Ω_o]. The root input is
      [(Γ, Σ'', C''; a_restore Q′ A'', N'', U'')], the root output
      [(A₄, ρ(N_o), ρ(U_o) ∪ 𝒱)], the type [ρ(τ̂)]; the context linkage
      [E_out ∘ (let x = □ in e₂)][e₁''] = [E_out][let x = e₁'' in e₂] is
      exported. Γ is arbitrary, [Q] and [Q′] may be nonempty, the inner
      context [E'] is arbitrary (the inner package is taken as the
      induction input and linked through [StepMeta] and [e₁'' = E'[r'']]).
    - Re-export for the recursion: [AOfSort Θ'' (a_restore Q′ A'')] (the
      rebuilt let's input — the induction input of the next layer out),
      [AOfSort Θ'' (a_restore Q′ A''')], [AOfSort Θ'' A₄] (its output), and
      [le_restored_wf]'s facts at the rebuilt input: [AllocWF], [StoreWF],
      the write log, ⊢wfdecl — kept apart; adequacy is NOT claimed.

    ** Induction inputs vs proved facts

    Actual objects: [PresHyps] (the actual T-Let), [StepMeta] (the actual
    step), [D₁] and its conclusion. Induction inputs (beside the inner
    package, exactly [le_transport_cont_s]'s): the inner [ReductPackageAt]
    at [rs_tree Q′ D₁], its linkage [e₁'' = E'[r'']], and [AOfSort Θ'' A'']
    (the inner input's sort); and the source hypothesis of the call-site
    declaration typing at [Θ] (from ⊢ FD_i at clause-complete bodies). Neither the outer let package nor preservation is assumed.
    Everything else above is proved here or by the results cited above.

    ** The outer package, proved in later modules

    For [ReductPackageAt … Dstep (let x : t₁ = E'[r] in e₂) … (let x : t₁
    = e₁'' in e₂) E_out (let x = E' in e₂) sd Σ'' C'' (a_restore Q′ A'')
    N'' U'' A₄ 𝒱 Dlet], proved not here but in [SoCal.Results.LEOuterStatic],
    [SoCal.Results.LEOuterSingly], [SoCal.Results.LEOuterAenv] and
    [SoCal.Results.LEOuter]: rp:invariant adequacy (an
    [Adequate.le_merge] analogue and subject adequacy at [Θ'']); rp:pending
    address identification (the let's [ctx_addr] in [Dlet] against
    [rq_tree Q′ D''] at [ctx_addr E']); rp:outputs (b) (no member of
    [ρ(U_o)] at a region of [sd_QB]); rp:grounded at the restored input;
    rp:singly of [let x : t₁ = e₁'' in e₂]; rp:aenv agreement, entry names
    and the cone clause; rp:local at the let. lem:preservation-le is
    [lem_preservation_le].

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
  Results.LEValue Results.LERestore Results.LEReconcile Results.LEKeyRestrict Results.CallCone Results.TraceMap
  Results.TraceChain Results.LEInterface Results.LERestoreWF.

(** ** The objects *)

(** The carried continuation of [le_carry_rooted]: [D₂] renamed and read at [Θ''], its [Σ]
    and [C] weakened to the outer conclusion's [Σ'' ∪ {loc t₁}], [C'']. *)
Definition le_carried (k : StepRen) (Θ'' : Theta) (Σ'' : LocSet) (C'' : CEnv) (t1 : LTy) (D2 : rtree TLabel) :
    rtree TLabel :=
  wk_tree (MkWk ∅ (Σ'' ∪ {[lty_loc t1]}) C'' ∅) (sr_tree k Θ'' D2).

(** T-Let's intermediate context: the restored inner output. *)
Definition le_mid (k : StepRen) (Q' : gset Region) (A''' : AEnv) (Ω1 : AlCtx) (V : LocSet) : AlCtx :=
  MkAlCtx (a_restore Q' A''') (sr_locset k (ac_N Ω1)) (sr_locset k (ac_U Ω1) ∪ V).

(** The transported continuation with 𝒱 added (lem:weaken-u). *)
Definition le_cont_wk (V : LocSet) (D2t : rtree TLabel) : rtree TLabel := wk_tree (MkWk ∅ ∅ ∅ V) D2t.

(** The rebuilt let's conclusion. *)
Definition le_let_root (k : StepRen) (Q' : gset Region) (Θ'' : Theta) (Γ : TEnv) (Σ'' : LocSet) (C'' : CEnv)
    (A'' : AEnv) (N'' U'' : LocSet) (x : Var) (t1 : LTy) (e1 e2 : Expr) (τ : LTy) (A4 : AEnv) (Ωo : AlCtx)
    (V : LocSet) : EJ :=
  MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') (ELet x t1 e1 e2) (sr_lty k τ)
    (MkAlCtx A4 (sr_locset k (ac_N Ωo)) (sr_locset k (ac_U Ωo) ∪ V)).

(** The T-Let node over its two premises. *)
Definition le_let_tree (mid : AlCtx) (J : EJ) (Dl Dr : rtree TLabel) : rtree TLabel :=
  RNode (MkTLabel (RLet mid) (JExp J)) [Dl; Dr].

(** ** 1. 𝒱 added to the transported continuation *)

Theorem le_cont_weakened {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  (* the actual T-Let, general rooted *)
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  (* the actual step at the whole expression, with its linked metadata *)
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  (* the first premise *)
  subtree_at Dstep [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
  (* induction input: the inner package at the [le_Q] restriction of the first premise *)
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  (* induction input: the inner package's reduct is the step's *)
  e1'' = fill E' r'' →
  (* source hypothesis (⊢ FD_i at clause-complete bodies), read only at a call: the called declaration is typed at Θ *)
  (∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* induction input, beside the inner package: its input allocation's sort *)
  AOfSort DD Θ'' A'' →
  ∃ k D2 Ω1 Ωo2 D2t A4,
    StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
    subtree_at Dstep [1] = Some D2 ∧
    tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
    AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
    (* the restored first premise, whose output is [le_mid] *)
    TValid DD FD (rq_tree Q' D'') ∧ ClauseComplete (rq_tree Q' D'') ∧
    tconcl (rq_tree Q' D'') = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') e1''
      (rn_lty (sd_ren sd) t1) (le_mid k Q' A''' Ω1 V)) ∧
    (* [le_mid] is the inner reduct's actual output: restored A''', ρ(N₁), ρ(U₁) ∪ 𝒱 *)
    ac_A (le_mid k Q' A''' Ω1 V) = a_restore Q' A''' ∧
    ac_N (le_mid k Q' A''' Ω1 V) = rn_locset (sd_ren sd) (ac_N O1) ∧
    ac_U (le_mid k Q' A''' Ω1 V) = rn_locset (sd_ren sd) (ac_U O1) ∪ V ∧
    (* the transported continuation ([le_transport_cont_s]) *)
    TValid DD FD D2t ∧ ClauseComplete D2t ∧ rtree_rel (TrLab ∅) (le_carried k Θ'' Σ'' C'' t1 D2) D2t ∧
    tconcl D2t = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'')
        (MkAlCtx (a_restore Q' A''') (sr_locset k (ac_N Ω1)) (sr_locset k (ac_U Ω1))) e2 (sr_lty k τ̂)
        (MkAlCtx A4 (sr_locset k (ac_N Ωo2)) (sr_locset k (ac_U Ωo2)))) ∧
    (* lem:weaken-u's side conditions, at the actual 𝒱 *)
    (∀ l, l ∈ V → Avd l (expr_binders e2)) ∧ (∀ l, l ∈ V → l ∉ consumed D2t) ∧
    (* the weakened continuation *)
    TValid DD FD (le_cont_wk V D2t) ∧ ClauseComplete (le_cont_wk V D2t) ∧
    tconcl (le_cont_wk V D2t) = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'')
        (le_mid k Q' A''' Ω1 V) e2 (sr_lty k τ̂) (MkAlCtx A4 (sr_locset k (ac_N Ωo2)) (sr_locset k (ac_U Ωo2) ∪ V))) ∧
    consumed (le_cont_wk V D2t) = consumed D2t ∧
    (* the allocation transport characterization, untouched *)
    (∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q) ∧
    (∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q) ∧
    dom A4 = dom (a_restore Q' A''') ∧ AOfSort DD Θ'' A4 ∧
    (* structure and traces *)
    (∀ q, W DD (le_cont_wk V D2t) q ↔ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q) ∧
    (∀ q, MustAgree DD (le_cont_wk V D2t) q ↔ MustAgree DD (le_carried k Θ'' Σ'' C'' t1 D2) q) ∧
    (∀ q', W DD (le_cont_wk V D2t) q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
    (∀ q', MustAgree DD (le_cont_wk V D2t) q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
    rtree_rel (NodeKeeps DD) D2t (le_cont_wk V D2t) ∧ (∀ p', IsNode (le_cont_wk V D2t) p' ↔ IsNode D2t p').
Proof.
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
  pose proof (le_transport_cont_s H Hm HD1 Hc1 Hpkg He1 Hfun Hs) as Ht. cbv zeta in Ht.
  destruct Ht as (k & D2 & Ω1 & Ωo2 & D2t & A4 & Hk & Hρ & HD2 & Hc2 & HΩ1 & HΩo2 & Hv2w & Hcc2w & Hc2w & HW2w & HM2w &
    Hvq & Hccq & Hcq & _ & _ & _ & _ & Hv2t & Hcc2t & Hrel & Hc2t & HWon & HWoff & Hdom & Hs4 & _).
  destruct (le_V_facts H Hm Hpkg) as (_ & Havd & _ & Hunc & _).
  pose proof (Hunc D2t _ _ _ _ _ Hv2t Hc2t) as Hcons.
  destruct (lem_weaken_u DD FD D2t Θ'' _ _ _ _ _ _ _ _ _ V Hv2t Hc2t Havd Hcons) as (Hv & Hc & Hcc & Hcs).
  pose proof (TrLab_traces DD ∅ _ _ Hrel) as (_ & _ & Htr).
  pose proof HΩ1 as (_ & HN1 & HU1).
  assert (HmN : ac_N (le_mid k Q' A''' Ω1 V) = rn_locset (sd_ren sd) (ac_N O1)).
  { cbn [le_mid ac_N]. by rewrite Hρ, HN1. }
  assert (HmU : ac_U (le_mid k Q' A''' Ω1 V) = rn_locset (sd_ren sd) (ac_U O1) ∪ V).
  { cbn [le_mid ac_U]. by rewrite Hρ, HU1. }
  pose proof (Hcc Hcc2t) as Hccv.
  assert (HWw : ∀ q, W DD (le_cont_wk V D2t) q ↔ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q).
  { intros q. unfold le_cont_wk. rewrite W_wk. exact (proj1 (Htr q)). }
  assert (HMw : ∀ q, MustAgree DD (le_cont_wk V D2t) q ↔ MustAgree DD (le_carried k Θ'' Σ'' C'' t1 D2) q).
  { intros q. unfold le_cont_wk. rewrite MustAgree_wk. exact (proj2 (proj2 (proj2 (Htr q)))). }
  assert (HWD2 : ∀ q', W DD (le_cont_wk V D2t) q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q).
  { intros q'. rewrite HWw. exact (HW2w q'). }
  assert (HMD2 : ∀ q', MustAgree DD (le_cont_wk V D2t) q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q).
  { intros q'. rewrite HMw. exact (HM2w q'). }
  pose proof (wk_rel DD (MkWk ∅ ∅ ∅ V) D2t) as Hkeep.
  assert (Hnode : ∀ p', IsNode (le_cont_wk V D2t) p' ↔ IsNode D2t p') by (intros p'; apply IsNode_wk).
  exists k, D2, Ω1, Ωo2, D2t, A4. split_and!; done.
Qed.

(** ** 2. The T-Let rebuilt *)

Theorem le_rebuild {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  (* the actual T-Let, general rooted *)
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  (* the actual step at the whole expression, with its linked metadata *)
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  (* the first premise *)
  subtree_at Dstep [0] = Some D1 → tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) →
  (* induction input: the inner package at the [le_Q] restriction of the first premise *)
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  (* induction input: the inner package's reduct is the step's *)
  e1'' = fill E' r'' →
  (* source hypothesis (⊢ FD_i at clause-complete bodies), read only at a call: the called declaration is typed at Θ *)
  (∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* induction input, beside the inner package: its input allocation's sort *)
  AOfSort DD Θ'' A'' →
  ∃ k D2 Ω1 Ωo2 D2t A4 mid J Dlet,
    (* the step's renaming; the original second premise and the interfaces *)
    StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧ sd_ren sd = sr_ren k ∧
    subtree_at Dstep [1] = Some D2 ∧
    tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
    AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
    (* the annotation is fixed by the step *)
    rn_lty (sd_ren sd) t1 = t1 ∧
    (* the objects *)
    mid = le_mid k Q' A''' Ω1 V ∧
    J = le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V ∧
    Dlet = le_let_tree mid J (rq_tree Q' D'') (le_cont_wk V D2t) ∧
    (* the rebuilt T-Let *)
    TValid DD FD Dlet ∧ ClauseComplete Dlet ∧
    (* the root equation and both child roots *)
    rlabel Dlet = MkTLabel (RLet mid) (JExp J) ∧ tconcl Dlet = JExp J ∧
    subtree_at Dlet [0] = Some (rq_tree Q' D'') ∧ subtree_at Dlet [1] = Some (le_cont_wk V D2t) ∧
    (* the root's components: input (Γ, Σ'', C''; a_restore Q′ A'', N'', U''), output (A₄, ρ N_o, ρ U_o ∪ 𝒱) *)
    J = MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') (ELet x t1 e1'' e2) (sr_lty k τ̂)
          (MkAlCtx A4 (sr_locset k (ac_N Ωo)) (sr_locset k (ac_U Ωo) ∪ V)) ∧
    sr_lty k τ̂ = rn_lty (sd_ren sd) τ̂ ∧ sr_locset k (ac_N Ωo) = rn_locset (sd_ren sd) (ac_N Ωo) ∧
    sr_locset k (ac_U Ωo) = rn_locset (sd_ren sd) (ac_U Ωo) ∧
    (* the subject: the actual reduct under the original annotation, and its context linkage *)
    ej_e J = ELet x t1 (fill E' r'') e2 ∧ ej_e J = fill (CLet x t1 E' e2) r'' ∧
    fill (ctx_comp Eout (CLet x t1 CHole e2)) e1'' = fill Eout (ELet x t1 e1'' e2) ∧
    fill Eout (ej_e J) = fill (ctx_comp Eout (CLet x t1 E' e2)) r'' ∧
    (* the children's roots: the intermediate interfaces agree Leibniz *)
    tconcl (rq_tree Q' D'') = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') e1'' t1 mid) ∧
    tconcl (le_cont_wk V D2t) = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'') mid e2
        (sr_lty k τ̂) (MkAlCtx A4 (sr_locset k (ac_N Ωo2)) (sr_locset k (ac_U Ωo2) ∪ V))) ∧
    MkAlCtx A4 (sr_locset k (ac_N Ωo2)) (sr_locset k (ac_U Ωo2) ∪ V) = ej_out J ∧
    ac_A mid = a_restore Q' A''' ∧ ac_N mid = rn_locset (sd_ren sd) (ac_N O1) ∧
    ac_U mid = rn_locset (sd_ren sd) (ac_U O1) ∪ V ∧
    (* the children *)
    TValid DD FD (rq_tree Q' D'') ∧ ClauseComplete (rq_tree Q' D'') ∧
    TValid DD FD D2t ∧ ClauseComplete D2t ∧ rtree_rel (TrLab ∅) (le_carried k Θ'' Σ'' C'' t1 D2) D2t ∧
    TValid DD FD (le_cont_wk V D2t) ∧ ClauseComplete (le_cont_wk V D2t) ∧
    (* 𝒱 *)
    (∀ l, l ∈ V → Avd l (expr_binders e2) ∧ l ∉ consumed D2t) ∧ consumed (le_cont_wk V D2t) = consumed D2t ∧
    (* the continuation's transport characterization *)
    (∀ q, W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (sr_aenv k (ac_A Ωo2)) q) ∧
    (∀ q, ¬ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q → obs_at DD Θ'' A4 q = obs_at DD Θ'' (a_restore Q' A''') q) ∧
    dom A4 = dom (a_restore Q' A''') ∧
    (∀ q, W DD (le_cont_wk V D2t) q ↔ W DD (le_carried k Θ'' Σ'' C'' t1 D2) q) ∧
    (∀ q', W DD (le_cont_wk V D2t) q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
    (∀ q', MustAgree DD (le_cont_wk V D2t) q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
    (* the restored keys *)
    (∀ R, R ∈ Q' → a_restore Q' A'' !! R = Some Unstarted ∧ a_restore Q' A''' !! R = Some Unstarted) ∧
    (∀ R, R ∉ Q' → a_restore Q' A'' !! R = A'' !! R ∧ a_restore Q' A''' !! R = A''' !! R) ∧
    (* for the recursion: the rebuilt let's input and output sorts, and its input's well-formedness, kept apart;
       adequacy deliberately absent *)
    AOfSort DD Θ'' (a_restore Q' A'') ∧ AOfSort DD Θ'' (a_restore Q' A''') ∧ AOfSort DD Θ'' A4 ∧
    AllocWF DD Θ'' S'' M'' (a_restore Q' A'') N'' ∧ StoreWF DD Θ'' Σ'' C'' (a_restore Q' A'') N'' U'' M'' S'' ∧
    WLog (AllocPos DD Θ'' M'') S'' ∧ WfDecl DD.
Proof.
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun Hs.
  pose proof (le_annot_fixed H Hm) as Hann.
  destruct (le_cont_weakened H Hm HD1 Hc1 Hpkg He1 Hfun Hs) as (k & D2 & Ω1 & Ωo2 & D2t & A4 & Hk & Hρ & HD2 & Hc2 &
    HΩ1 & HΩo2 & Hvq & Hccq & Hcq & HmA & HmN & HmU & Hv2t & Hcc2t & Hrel & Hc2t & Havd & Hunc & Hv2v & Hcc2v & Hc2v &
    Hcs & HWon & HWoff & Hdom & Hs4 & HW & _ & HWD2 & HMD2 & _ & _).
  destruct (le_restored_wf H Hm Hpkg Hs) as (Hs1 & Hs2 & Hawf & Hswf & Hlog & Hwfd).
  pose proof (le_restore_absent Hm Hpkg) as Habs.
  change (le_Q (ac_A Ω) (fill E' r) e2) with Q' in Hcq. rewrite Hann in Hcq.
  pose proof HΩo2 as (_ & HNo & HUo).
  assert (Hlet : TValid DD FD (le_let_tree (le_mid k Q' A''' Ω1 V)
    (le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V) (rq_tree Q' D'') (le_cont_wk V D2t))).
  { unfold le_let_tree, le_let_root. apply adequacy_Let.
    exists (rq_tree Q' D''), (le_cont_wk V D2t). split_and!; [done|done|done| |].
    - rewrite Hcq. cbn [ExpPrem ac_A ac_N ac_U]. split_and!; try done; reflexivity.
    - rewrite Hc2v. cbn [ExpPrem ac_A ac_N ac_U]. rewrite <-HNo, <-HUo. split_and!; try done; reflexivity. }
  assert (Hcclet : ClauseComplete (le_let_tree (le_mid k Q' A''' Ω1 V)
    (le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V) (rq_tree Q' D'') (le_cont_wk V D2t))).
  { unfold le_let_tree. apply ClauseComplete_node. split; [intros n Hn; discriminate Hn|].
    by repeat constructor. }
  assert (Hτ : sr_lty k τ̂ = rn_lty (sd_ren sd) τ̂) by (by rewrite Hρ).
  assert (HN : sr_locset k (ac_N Ωo) = rn_locset (sd_ren sd) (ac_N Ωo)) by (by rewrite Hρ).
  assert (HU : sr_locset k (ac_U Ωo) = rn_locset (sd_ren sd) (ac_U Ωo)) by (by rewrite Hρ).
  assert (Hsub : ELet x t1 e1'' e2 = ELet x t1 (fill E' r'') e2) by (by rewrite He1).
  assert (Hlink : fill (ctx_comp Eout (CLet x t1 CHole e2)) e1'' = fill Eout (ELet x t1 e1'' e2))
    by (by rewrite fill_comp).
  assert (Hlink' : fill Eout (ELet x t1 e1'' e2) = fill (ctx_comp Eout (CLet x t1 E' e2)) r'')
    by (by rewrite He1, fill_comp).
  assert (Hout : MkAlCtx A4 (sr_locset k (ac_N Ωo2)) (sr_locset k (ac_U Ωo2) ∪ V) =
                 MkAlCtx A4 (sr_locset k (ac_N Ωo)) (sr_locset k (ac_U Ωo) ∪ V)) by (by rewrite HNo, HUo).
  assert (HV : ∀ l, l ∈ V → Avd l (expr_binders e2) ∧ l ∉ consumed D2t).
  { intros l Hl. split; [by apply Havd|by apply Hunc]. }
  assert (HQin : ∀ R, R ∈ Q' → a_restore Q' A'' !! R = Some Unstarted ∧ a_restore Q' A''' !! R = Some Unstarted).
  { intros R HR. destruct (Habs R HR) as [Ha1 Ha2]. split; by apply a_restore_new. }
  assert (HQout : ∀ R, R ∉ Q' → a_restore Q' A'' !! R = A'' !! R ∧ a_restore Q' A''' !! R = A''' !! R).
  { intros R HR. split; by apply a_restore_out. }
  exists k, D2, Ω1, Ωo2, D2t, A4, (le_mid k Q' A''' Ω1 V),
    (le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V),
    (le_let_tree (le_mid k Q' A''' Ω1 V) (le_let_root k Q' Θ'' Γ Σ'' C'' A'' N'' U'' x t1 e1'' e2 τ̂ A4 Ωo V)
       (rq_tree Q' D'') (le_cont_wk V D2t)).
  split_and!; done.
Qed.
