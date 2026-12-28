(** * lem:preservation-le: reconciling allocation environments, the transported continuation

    lem:preservation-le's paragraph "Reconciling the continuation's input".
    The carried continuation [D₂w] ([le_carry_rooted]: [D₂] renamed by
    the step, world-weakened to [Θ''], its [Σ] and [C] weakened) reads the
    renamed original intermediate environment [A_c = ρ(A₁)]. Its replacement
    input is the inner package's output with [Q′] restored,
    [a_restore Q′ A'''] (the previous file, [Results.LERestore]); the
    continuation is moved there by lem:transport at [ΔN = ∅]
    ([transport_core]). Lean: [le_reconcile] ([Results/LEReconcile.lean]).

    What is proved.
    - [CallConeAgreement DD FD]: a definition, the general statement of
      cor:call-cone-agreement at its own hypotheses (Lean
      [cor_call_cone_agreement], [CallCone.lean]): over every [⊢wfdecl],
      every valid, clause-complete T-Let derivation of a singly-bound term,
      every T-App node anywhere in its first premise and every input of the
      second premise meeting the three cone conditions relative to that
      node's input; both halves (agreement on [MustAgree(D₂) ∩ 𝒞°], and its
      emptiness at [π₀ = []]). It is NOT proved here; it is a premise of the
      D-App branch only. It is never instantiated at the desired agreement:
      the application derives the cone conditions and applies it.
    - [le_reconcile_r] (general; Lean [le_reconcile]): from the inner cone
      clause exactly as rp:aenv states it, the call-cone corollary's
      instance, the [Q′] facts, the off-[Q′] relation, the fresh regions'
      absence from [MustAgree] and the avoidance inputs: (a) agreement on
      [MustAgree] with a common DEFINED observation ([MustAgree_defined]
      gives the definedness; equality of optional observations alone is not
      used), (b) [TAvoid], (c) the replacement's sort, (d) [transport_core]
      at [ΔN = ∅]. Constructive: the one case split on observations decides
      [obs_at] equality ([Obs_eq_dec]); the cone clause is a Prop
      disjunction, eliminated into Prop goals.
    - [le_transport_cont] (the let-specific application, at the actual
      [Q′ = le_Q (A_Ω) (E'[r]) e₂], the actual [StepMeta], the actual
      T-Let ([PresHyps]) and the linked package at [rs_tree Q′ D₁]): an
      explicit valid, clause-complete [D₂t] with subject [e₂], the carried
      continuation's contexts and renamed result, input allocation
      environment Leibniz-equal to [a_restore Q′ A'''], input and output
      [N], [U] the carried continuation's, the output characterized on and
      off [W(D₂w)] by [obs_at] equalities, [rtree_rel (TrLab ∅) D₂w D₂t]
      (structure and traces: [lem_transport_shape]), the output's domain and
      sort, [W]/[MustAgree] of [D₂w] as images of [D₂]'s; and the restored
      first premise ([le_restore_q]) whose output [N] is [D₂t]'s input [N].

    General vs derived vs exposed (in [le_transport_cont]).
    - Derived from the package's actual clauses and the step metadata:
      every hypothesis of [le_reconcile_r]. The [Q′] facts: [A₁(R) = φ] at
      [D₁]'s output ([le_restriction]), moved to [A_c] through [Ω₁ ≈ O₁] and
      the renaming (its regions are not [Q′]'s: the renamed-from region is a
      binder of [E'[r]], the target is fresh); [A''' ∌ Q′] (rp:local,
      [le_restore_q]). Off [Q′]: removal commutes with the renaming
      ([sr_aenv_drop_eq], needing only that the renamed-from region is off
      [Q′]). The fresh regions [sd_QB] are off [MustAgree(D₂w)]:
      [MustAgree_dom] puts [MustAgree] in [A_c]'s keys, the cone clause
      keys none of [sd_QB] in [ρ(A_o∖Q′)], and [sd_QB ⊆ sd_regions] is fresh,
      so off [Q′]. Avoidance: region keys and the fresh family's entries by
      loc:aenv3 (rp:local) and [le_local_not_bound]; the cone's entries by
      the call's output location occurring in [E'[r]] ([le_scope_rev]). The
      D-App cone: [le_dapp_node] (the T-App at [ctx_addr E'], [k = SR_id],
      [Θ'' = Θ]), the package's cone conditions read at the restricted node
      and transferred to the original node's input and to [D₂]'s own input
      (the cone's region occurs in [E'[r]], so not in [Q′]; [Ω₁ ≈ O₁]), then
      [CallConeAgreement] at the actual T-Let.
    - Exposed premises (each one fact the package does not give):
      * [e₁'' = E'[r'']] and the called declaration's T-FunctionDef at a call
        (both [le_restore_q]'s, unchanged);
      * [AOfSort DD Θ'' A''']: the inner output's sort. Not derivable from
        [ReductPackageAt]: rp:invariant's [StoreWF]/[AllocWF] and every
        rp:aenv clause speak through observations only, which say nothing
        of a family's raw entries off [paths(τ_R)], of its totality on
        [paths(τ_R)], or of a started family's region being in [dom Θ'']
        (an unobserved region); the [sd_QB] exception leaves the fresh
        region's family unconstrained altogether. ([AOfSort Θ'' A''] would
        also do, by [output_aofsort] and [rpa_cc].)
      * [CallConeAgreement DD FD], read only when [sd_callOut sd = Some _].
    - General: [le_reconcile_r], [CallConeAgreement], the helpers.

    The four exceptional position classes (per position [q], never per
    region: off [Q′] every observation is compared at its own position,
    including unrelated positions of a region that has a cone or a fresh
    family elsewhere):
    - restored [Q′] keys: both sides [φ] ([A_c] by the [Q′] facts, the
      replacement by [a_restore] at an absent key); no avoidance obligation;
      restoration never replaces a started region;
    - the step's fresh regions [sd_QB] (D-LetRegion): not in [MustAgree];
      avoidance from loc:aenv3;
    - the D-App cone [𝒞°]: the cone clause's third disjunct, with
      [CallConeAgreement]'s instance where the observations differ;
      avoidance from the output location's names;
    - every other position: the cone clause's [ObsEq] disjunct, and [A_c]'s
      definedness on [MustAgree] ([MustAgree_defined]).
    Three readings of a region are kept apart (see [Results.LERestore]): an
    absent key (all observations undefined: [Q′] in [A'''], [sd_QB] in
    [ρ(A_o∖Q′)]); an unstarted entry ([φ] on paths: [Q′] in [A_c] and in the
    replacement); a started family whose observation is undefined (where
    the cone clause's [ObsEq] holds with both sides undefined — which is
    why agreement goes through [MustAgree_defined]).

    𝒱. The package's [V] is kept visible: the restored first premise's
    output [U] is [ρU₁ ∪ V], [D₂t]'s input [U] is [ρU₁]. This file does NOT
    add [V] to the continuation. Exported: [∀ l ∈ V, Avd l (binders e₂)]
    (loc:revealed). The remaining lem:weaken-u obligation,
    [V ∩ consumed(D₂t) = ∅], is discharged by [le_cont_weakened]
    ([SoCal.Results.LERebuild]).

    The rest of lem:preservation-le is proved elsewhere: the type equation
    [rn_lty (sd_ren sd) t1 = t1] that rebuilding T-Let needs (the restored
    first premise has the renamed type) is [le_annot_fixed_sb] ([SoCal.Results.LEInterface]); the outer
    cone clause through the transport (Lean [coneExR_step]) is in
    [SoCal.Results.LEOuterAenv]; the outer let package is in
    [SoCal.Results.LEOuter]; the preservation-core induction and the
    transfer of core:bound/core:callout are in
    [SoCal.Results.PreservationCore]; configuration preservation is in
    [SoCal.Results.CfgPreservation]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces StoreWF Results.StoreWF Alloc Effects KeyImage
  Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv Results.LSBridge
  Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge Results.PreservationDC Results.Rooted Results.Restriction Results.InertRestore Results.InertWeaken
  Results.BinderScope Results.Descent Results.Inversion Results.AllocDomain Results.Effects Results.Alloc
  Results.TraceDom Results.Transport Results.Weaken Results.CfgClause Results.TransportDefs Results.PreservationLV
  Results.LEScope Results.LECarry Results.StepMeta Results.PackageFocus Results.LERemoval Results.LELinked
  Results.ReductNames Results.LEWeaken Results.LEValue Results.LERestore.

(** ** cor:call-cone-agreement, as a statement *)

(** At [⊢wfdecl], for a valid, clause-complete T-Let derivation of a
    singly-bound [let x = e₁ in e₂] at [Θ], a T-App node [K] anywhere in its
    first premise [D₁] (output [L_out] at [ρ_out], input [A_•]), and the
    second premise [D₂]'s own input [A], [N] meeting the three cone
    conditions at [L_out], read at [Θ], relative to [A_•]: every
    [q ∈ MustAgree(D₂) ∩ 𝒞°] has [A_•(q) = L_out^q]; at [π₀ = []] that
    intersection is empty. *)
Definition CallConeAgreement (DD : Decls) (FD : list FunDecl) : Prop :=
  WfDecl DD →
  ∀ (mid : AlCtx) (Θ : Theta) (G : TyCtx) (Ω : AlCtx) (x : Var) (t1 : LTy) (e1 e2 : Expr) (τ : LTy) (Ωo : AlCtx)
    (D1 D2 : rtree TLabel) (Lb : Atom) (Rb : Region),
    TValid DD FD (RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ G Ω (ELet x t1 e1 e2) τ Ωo))) [D1; D2]) →
    ClauseComplete (RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ G Ω (ELet x t1 e1 e2) τ Ωo))) [D1; D2]) →
    SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb →
    ∀ (a : NodeAddr) (K : rtree TLabel) (jK j2 : EJ),
      subtree_at D1 a = Some K → rule_name (lrule (rlabel K)) = NAppR → tconcl K = JExp jK →
      tconcl D2 = JExp j2 →
      ConeInv DD Θ (lty_loc (ej_t jK)) (ac_A (ej_in jK)) (ac_A (ej_in j2)) (ac_N (ej_in j2)) →
      (∀ q, MustAgree DD D2 q → InConeProper DD Θ (loc_pos (lty_loc (ej_t jK))) q →
         ObsAt DD Θ (ac_A (ej_in jK)) q (OLoc (MkLoc (loc_atom (lty_loc (ej_t jK))) q))) ∧
      (pos_path (loc_pos (lty_loc (ej_t jK))) = [] →
         ∀ q, MustAgree DD D2 q → ¬ InConeProper DD Θ (loc_pos (lty_loc (ej_t jK))) q).

(** ** Helpers *)

(** Removing [Q] before a region renaming that maps [Q] into [Q] changes no
    lookup off [Q]: the preimages and collisions of a key off [Q] are off
    [Q]. *)
Lemma rg_aenv_drop (h : Region → Region) (Q : gset Region) (A : AEnv) R :
  (∀ k, k ∈ Q → h k ∈ Q) → R ∉ Q → rg_aenv h (a_drop Q A) !! R = rg_aenv h A !! R.
Proof.
  intros Hh HR. unfold rg_aenv.
  assert (Hoff : ∀ k, h k ∉ Q → k ∉ Q) by (intros k Hk HkQ; by apply Hk, Hh).
  assert (Hc : ∀ k, h k ∉ Q → kcollides h (a_drop Q A) k = kcollides h A k).
  { intros k Hk. destruct (kcollides h (a_drop Q A) k) eqn:E1, (kcollides h A k) eqn:E2; try done; exfalso.
    - apply kcollides_spec in E1 as (k2 & v2 & Hk2 & Hne & Heq). rewrite a_drop_lookup in Hk2.
      destruct (decide (k2 ∈ Q)); [done|].
      assert (kcollides h A k = true) as Hx by (apply kcollides_spec; by exists k2, v2). congruence.
    - apply kcollides_spec in E2 as (k2 & v2 & Hk2 & Hne & Heq).
      assert (Hk2Q : k2 ∉ Q) by (apply Hoff; by rewrite Heq).
      assert (kcollides h (a_drop Q A) k = true) as Hx; [|congruence].
      apply kcollides_spec. exists k2, v2. split_and!; [by rewrite a_drop_out|done|done]. }
  destruct (kimg h id A !! R) as [v|] eqn:E.
  - apply lookup_kimg in E as (k & v0 & Hk & Hcol & -> & ->). apply lookup_kimg. exists k, v0.
    split_and!; [rewrite a_drop_out; [done|by apply Hoff]|by rewrite Hc|done|done].
  - apply lookup_kimg_None. intros k v Hk Hcol Heq. subst R. rewrite a_drop_lookup in Hk.
    destruct (decide (k ∈ Q)) as [|HkQ]; [done|]. rewrite Hc in Hcol by done.
    assert (kimg h id A !! h k = Some (id v)) as Hx by (apply lookup_kimg; by exists k, v). congruence.
Qed.

(** The step renaming against removal, off [Q], needing only that the
    renamed-from region is off [Q] (no condition on the target). *)
Lemma sr_aenv_drop_eq k Q A R : R ∉ Q → (∀ R0 Rf, k = SR_region R0 Rf → R0 ∉ Q) →
  sr_aenv k (a_drop Q A) !! R = sr_aenv k A !! R.
Proof.
  intros HR Hk. destruct k as [|L Lf|R0 Rf]; cbn [sr_aenv].
  - by apply a_drop_out.
  - unfold am_aenv. rewrite !lookup_fmap. by rewrite a_drop_out.
  - apply rg_aenv_drop; [|done]. intros k Hk'. unfold rrepl.
    destruct (decide (k = R0)) as [->|]; [exfalso; by apply (Hk R0 Rf eq_refl)|done].
Qed.

(** A key fixed by the key map, alone in its preimage, keeps its entry. *)
Lemma kimg_fixed {K V} `{Countable K} (hk : K → K) (m : gmap K V) k :
  (∀ k', hk k' = k ↔ k' = k) → kimg hk id m !! k = m !! k.
Proof.
  intros Hk. destruct (m !! k) as [v|] eqn:E.
  - apply lookup_kimg. exists k, v. split_and!; [done| |by symmetry; apply Hk|done].
    destruct (kcollides hk m k) eqn:Hc; [|done]. apply kcollides_spec in Hc as (k2 & v2 & _ & Hne & Heq).
    exfalso. apply Hne, (proj1 (Hk k2)). rewrite Heq. by apply Hk.
  - apply lookup_kimg_None. intros k' v Hk' _ Heq. symmetry in Heq. apply (proj1 (Hk k')) in Heq. subst k'. congruence.
Qed.

(** An unstarted entry away from the renamed region and its target stays,
    with no condition on the target's key. *)
Lemma sr_aenv_unst k A R : A !! R = Some Unstarted →
  (∀ R0 Rf, k = SR_region R0 Rf → R ≠ R0 ∧ R ≠ Rf) → sr_aenv k A !! R = Some Unstarted.
Proof.
  intros HA Hk. destruct k as [|L Lf|R0 Rf]; cbn [sr_aenv].
  - done.
  - unfold am_aenv. by rewrite lookup_fmap, HA.
  - destruct (Hk R0 Rf eq_refl) as [H0 H1]. unfold rg_aenv. rewrite kimg_fixed; [done|].
    intros k'. unfold rrepl. destruct (decide (k' = R0)) as [->|Hne]; [|done].
    split; intros E; exfalso; [apply H1|apply H0]; by symmetry.
Qed.

(** A defined observation: [φ] at an unstarted entry, or the family's atom
    at the position. *)
Lemma obs_at_some DD Θ A q o : obs_at DD Θ A q = Some o →
  ∃ s, A !! pos_region q = Some s ∧
    ((s = Unstarted ∧ o = OPhi) ∨ ∃ f L, s = Started f ∧ f (pos_path q) = Some L ∧ o = OLoc (MkLoc L q)).
Proof.
  destruct q as [R π]. unfold obs_at, observe. cbn [pos_region pos_path].
  destruct (Θ !! R) as [τR|]; simpl; [|discriminate]. case_decide; [|discriminate].
  destruct (A !! R) as [[|f]|]; intros Ho; [| |discriminate].
  - injection Ho as <-. eexists; split; [done|]. by left.
  - destruct (f π) as [L|] eqn:F; simpl in Ho; [|discriminate]. injection Ho as <-.
    eexists; split; [done|]. right. by exists f, L.
Qed.

(** The cone conditions move between environments that observe alike on
    the cone. *)
Lemma ConeInv_transfer DD Θ lout Ab Ab' A A' N :
  (∀ q, InCone DD Θ (loc_pos lout) q → obs_at DD Θ Ab q = obs_at DD Θ Ab' q ∧ obs_at DD Θ A q = obs_at DD Θ A' q) →
  ConeInv DD Θ lout Ab A N → ConeInv DD Θ lout Ab' A' N.
Proof.
  intros H (H1 & H2 & H3). split_and!; [done|done|]. intros q Hq. rewrite ObsEq_obs_at.
  destruct (H q Hq) as [E1 E2]. rewrite <-E1, <-E2. by apply ObsEq_obs_at, H3.
Qed.

(** A call's location names occur in the call. *)
Lemma app_loc_names fn locs vs l n : l ∈ locs → n ∈ loc_names l → n ∈ expr_names (EApp fn locs vs).
Proof.
  intros Hl Hn. cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. left.
  apply elem_of_list_join. exists (loc_names l). split; [done|]. apply elem_of_list_fmap. by exists l.
Qed.

(** The regions a contraction allocates are among those it freshens. *)
Section qb.
  Context (DD : Decls) (FD : list FunDecl).

  Local Ltac unpack := repeat match goal with
    | H : ∃ _, _ |- _ => destruct H
    | H : _ ∧ _ |- _ => destruct H
    end.

  Lemma step_meta_QB Θ S M E r Θ' S' M' r' sd :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd → ∀ R, R ∈ sd_QB sd → R ∈ sd_regions sd.
  Proof.
    intros [_ H].
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    all: unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
           DAppStepOf in H; unpack; subst; simpl; set_solver.
  Qed.
End qb.

(** ** The reconciliation contract *)

(** [t₂] (the carried continuation) reads [A_c]; the inner package's output
    is [A'''], its renamed original output with [Q′] removed is [A_d], the
    call node's (restricted) input [A_b], pending set [N_d]. *)
Theorem le_reconcile_r DD FD t2 Θ'' G2 Ac N1 U1 e2 τ2 Ao2 No2 Uo2 (Q' : gset Region) (sd : StepData)
    (Ab Ad : AEnv) (Nd : LocSet) (A''' : AEnv) :
  TValid DD FD t2 → ClauseComplete t2 →
  tconcl t2 = JExp (MkEJ Θ'' G2 (MkAlCtx Ac N1 U1) e2 τ2 (MkAlCtx Ao2 No2 Uo2)) →
  (* the inner cone clause (rp:aenv): its two exceptions, then the cone conditions *)
  (∀ q, ObsEq DD Θ'' A''' Ad q ∨ pos_region q ∈ sd_QB sd ∨
     ∃ lout, sd_callOut sd = Some lout ∧ InConeProper DD Θ'' (loc_pos lout) q ∧
       ObsAt DD Θ'' A''' q (OLoc (MkLoc (loc_atom lout) q))) →
  (∀ lout, sd_callOut sd = Some lout →
     (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A''' Ad q) → ConeInv DD Θ'' lout Ab Ad Nd) →
  (* cor:call-cone-agreement's instance at this call *)
  (∀ lout, sd_callOut sd = Some lout → ConeInv DD Θ'' lout Ab Ad Nd →
     ∀ q, MustAgree DD t2 q → InConeProper DD Θ'' (loc_pos lout) q →
       ObsAt DD Θ'' Ab q (OLoc (MkLoc (loc_atom lout) q))) →
  (* Q′: unstarted in the carried input, absent from the package's output *)
  (∀ R, R ∈ Q' → Ac !! R = Some Unstarted ∧ A''' !! R = None) →
  (* off Q′: the removed output observes as the carried input, position by position *)
  (∀ q, pos_region q ∉ Q' → obs_at DD Θ'' Ad q = obs_at DD Θ'' Ac q) →
  (* the fresh regions are off MustAgree *)
  (∀ q, MustAgree DD t2 q → pos_region q ∉ sd_QB sd) →
  (* avoidance inputs: the call's output location; the fresh families; the new keys *)
  (∀ lout, sd_callOut sd = Some lout → Avd lout (expr_binders e2)) →
  (∀ q o, pos_region q ∈ sd_QB sd → obs_at DD Θ'' A''' q = Some o → ∀ n, n ∈ obs_names q o → n ∉ expr_binders e2) →
  (∀ R, is_Some (a_restore Q' A''' !! R) → Ac !! R = None → NRegion R ∉ expr_binders e2) →
  AOfSort DD Θ'' A''' →
  (* (a) agreement, with a common defined observation *)
  (∀ q, MustAgree DD t2 q → ∃ o, obs_at DD Θ'' Ac q = Some o ∧ obs_at DD Θ'' (a_restore Q' A''') q = Some o) ∧
  (* (b) avoidance *)
  TAvoid DD Θ'' Ac (a_restore Q' A''') (expr_binders e2) ∧
  (* (c) the replacement's sort *)
  AOfSort DD Θ'' (a_restore Q' A''') ∧
  (* (d) lem:transport at ΔN = ∅ *)
  ∃ t2' A4, TValid DD FD t2' ∧ ClauseComplete t2' ∧ rtree_rel (TrLab ∅) t2 t2' ∧
    tconcl t2' = JExp (MkEJ Θ'' G2 (MkAlCtx (a_restore Q' A''') N1 U1) e2 τ2 (MkAlCtx A4 No2 Uo2)) ∧
    TOut DD Θ'' (W DD t2) Ao2 (a_restore Q' A''') A4 ∧ dom A4 = dom (a_restore Q' A''') ∧ AOfSort DD Θ'' A4.
Proof.
  intros Hv Hcc Hc Hcone Hinv Hcca HQ Hoff Hfr Hout Hfav Hkey Hs.
  (* the replacement at a Q′ position reads the carried input's φ; elsewhere A''' *)
  assert (HrQ : ∀ q, pos_region q ∈ Q' → obs_at DD Θ'' (a_restore Q' A''') q = obs_at DD Θ'' Ac q).
  { intros q Hq. apply obs_at_region. destruct (HQ _ Hq) as [H1 H2]. rewrite H1. by apply a_restore_new. }
  assert (HrO : ∀ q, pos_region q ∉ Q' → obs_at DD Θ'' (a_restore Q' A''') q = obs_at DD Θ'' A''' q).
  { intros q Hq. apply obs_at_region. by apply a_restore_out. }
  (* off Q′, at MustAgree: the package's output observes as the carried input *)
  assert (Hagr : ∀ q, MustAgree DD t2 q → pos_region q ∉ Q' → obs_at DD Θ'' A''' q = obs_at DD Θ'' Ac q).
  { intros q HM Hq. rewrite <-(Hoff q Hq).
    destruct (Hcone q) as [He|[HB|(lout & Hco & Hcp & Hob)]].
    - by apply ObsEq_obs_at.
    - exfalso. by apply (Hfr q HM).
    - destruct (decide (obs_at DD Θ'' A''' q = obs_at DD Θ'' Ad q)) as [E|E]; [done|exfalso].
      assert (Hci : ConeInv DD Θ'' lout Ab Ad Nd).
      { apply (Hinv lout Hco). exists q. split; [done|]. by rewrite ObsEq_obs_at. }
      pose proof (Hcca lout Hco Hci q HM Hcp) as Hb.
      destruct Hci as (_ & _ & Hci). pose proof (proj2 (Hci q (proj1 Hcp) _) Hb) as Hd.
      apply E. apply obs_at_spec in Hob, Hd. by rewrite Hob, Hd. }
  (* (a) *)
  assert (Hag : ∀ q, MustAgree DD t2 q →
            ∃ o, obs_at DD Θ'' Ac q = Some o ∧ obs_at DD Θ'' (a_restore Q' A''') q = Some o).
  { intros q HM. pose proof (MustAgree_defined t2 Hv Hcc Ac q) as Hd. rewrite Hc in Hd.
    cbn [jin judg_theta ej_theta ej_in ac_A] in Hd. destruct (Hd eq_refl HM) as [o Ho]. exists o. split; [done|].
    destruct (decide (pos_region q ∈ Q')) as [Hq|Hq].
    - by rewrite HrQ.
    - rewrite HrO by done. by rewrite Hagr. }
  (* (b) *)
  assert (Hav : TAvoid DD Θ'' Ac (a_restore Q' A''') (expr_binders e2)).
  { split; [|exact Hkey].
    intros q o Ho Hne n Hn Hb. destruct (decide (pos_region q ∈ Q')) as [Hq|Hq].
    { apply Hne. by rewrite <-HrQ. }
    rewrite HrO in Ho by done.
    destruct (Hcone q) as [He|[HB|(lout & Hco & Hcp & Hob)]].
    - apply Hne. rewrite ObsEq_obs_at in He. rewrite <-(Hoff q Hq), <-He. exact Ho.
    - exact (Hfav q o HB Ho n Hn Hb).
    - apply obs_at_spec in Hob. rewrite Hob in Ho. injection Ho as <-.
      apply (Hout lout Hco n); [|done].
      destruct Hcp as [[Hreg _] _]. unfold obs_names, loc_names, pos_names in Hn. cbn [loc_atom loc_pos] in Hn.
      unfold loc_names, pos_names. rewrite <-Hreg. exact Hn. }
  (* (c) *)
  pose proof (AOfSort_restore DD Θ'' Q' A''' Hs) as Hsr.
  (* (d) *)
  assert (Hnil : ∀ P : Loc → Prop, ∀ x, x ∈ (∅ : LocSet) → P x) by set_solver.
  destruct (transport_core (DD := DD) (FD := FD) ∅ t2 Θ'' G2 Ac N1 U1 e2 τ2 Ao2 No2 Uo2 (a_restore Q' A''') Hv Hcc Hc
    Hsr ltac:(intros q HM; destruct (Hag q HM) as (o & H1 & H2); rewrite H1, H2; split; [done|by eexists]) Hav
    (Hnil _) (Hnil _) (Hnil _) (Hnil _)) as (t2' & A4 & Hv' & Hcc' & Hrel & Hc' & HT & Hdom & Hs4).
  rewrite !union_empty_r_L in Hc'.
  split_and!; [exact Hag|exact Hav|exact Hsr|]. exists t2', A4. split_and!; done.
Qed.

(** ** The transported continuation at the actual step *)

Theorem le_transport_cont {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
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
  (* exposed: the inner output's sort *)
  AOfSort DD Θ'' A''' →
  (* exposed, D-App only: cor:call-cone-agreement *)
  (∀ lout, sd_callOut sd = Some lout → CallConeAgreement DD FD) →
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
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun Hs''' Hccag.
  pose proof (ph_wf H) as Hwf.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  pose proof (TValid_subtree Dstep [0] D1 (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) HD1) as Hv1.
  destruct (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [Hfa Hfr].
  (* the restored first premise *)
  destruct (le_restore_q H Hm HD1 Hc1 Hpkg He1 Hfun) as (HQn & _ & Hvr & Hccr & Hcr & HQr & _ & _ & _).
  (* [le_carry_rooted]'s carried continuation *)
  destruct (le_carry_rooted (DD := DD) (FD := FD) b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd Q' D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D'' H Hm HD1 Hc1 Hpkg)
    as (k & mid & D1' & D2 & Ωin' & O1' & Ω1 & Ωo2 & Hk & Hρ & _ & HD & Hc1' & Hc2 & _ & HΩ1 & HΩo2 & Hcarry).
  assert (D1' = D1) as -> by (rewrite HD in HD1; by injection HD1).
  rewrite Hc1 in Hc1'. injection Hc1' as <- <-.
  destruct Hcarry as (Hv2 & Hcc2 & Hc2w & HW & _ & _ & HMA & _).
  set (D2w := wk_tree (MkWk ∅ (Σ'' ∪ {[lty_loc t1]}) C'' ∅) (sr_tree k Θ'' D2)) in *.
  destruct HΩ1 as (HA1 & HN1 & HU1).
  (* the package's clauses, at ρ = sr_ren k *)
  pose proof Hpkg as Hpk. unfold ReductPackageAt, LocallyProvided in Hpk. cbv zeta in Hpk.
  destruct Hpk as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HQB & Hcone & Hinv & _ & _ &
    Hrev & _ & _ & _ & _ & _ & _ & _ & Hokey).
  rewrite Hρ in HQB, Hcone, Hinv, Hokey.
  cbn [ej_in ej_out ej_e ej_t ej_ty ej_theta rn_aenv rn_locset sr_ren rs_al ac_A ac_N ac_U] in HQB, Hcone, Hinv, Hrev, Hokey.
  (* Q′'s regions occur in the whole expression, outside E'[r]; none is fresh *)
  assert (Hwhole : ∀ R, NRegion R ∈ expr_names e2 →
            NRegion R ∈ expr_names (fill (ctx_comp Eout (CLet x t1 E' e2)) r)).
  { intros R HR. rewrite fill_comp. apply expr_names_fill. cbn [fill expr_names]. set_solver. }
  assert (HQfresh : ∀ R, R ∈ Q' → ¬ FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R)).
  { intros R HR [Hf _]. apply elem_of_le_Q in HR as (H2 & _ & _). apply Hf. unfold transition_names.
    apply elem_of_app. right. apply elem_of_app. right. apply elem_of_app. left. by apply Hwhole. }
  assert (HQe1 : ∀ R, R ∈ Q' → NRegion R ∉ expr_names (fill E' r)).
  { intros R HR. by apply elem_of_le_Q in HR as (_ & _ & ?). }
  (* the renaming's regions are off Q′ *)
  assert (Hkoff : ∀ R0 Rf, k = SR_region R0 Rf → R0 ∉ Q' ∧ Rf ∉ Q').
  { intros R0 Rf ->. cbn in Hk. destruct Hk as (τ & e & Hr & _ & _ & Hf). split.
    - intros HR. apply (HQe1 R0 HR). apply expr_binders_names. rewrite Hr. apply le_from_binder_region.
    - intros HR. by apply (HQfresh Rf HR). }
  (* the fresh regions are off Q′ *)
  assert (HQBoff : ∀ R, R ∈ sd_QB sd → R ∉ Q').
  { intros R HB HR. apply (HQfresh R HR), Hfr. by apply (step_meta_QB DD FD _ _ _ _ _ _ _ _ _ _ Hm). }
  (* removal commutes with the renaming off Q′; Ω₁ ≈ O₁ *)
  assert (Hdrop : ∀ R, R ∉ Q' → sr_aenv k (a_drop Q' (ac_A O1)) !! R = sr_aenv k (ac_A O1) !! R).
  { intros R HR. apply sr_aenv_drop_eq; [done|]. intros R0 Rf Hk0. exact (proj1 (Hkoff R0 Rf Hk0)). }
  assert (HAc : AEnvEq (sr_aenv k (ac_A Ω1)) (sr_aenv k (ac_A O1))) by (by apply sr_aenv_proper).
  assert (HdN : ∀ R, R ∉ Q' → sr_aenv k (a_drop Q' (ac_A O1)) !! R = None → sr_aenv k (ac_A Ω1) !! R = None).
  { intros R HR HN. rewrite Hdrop in HN by done. apply eq_None_not_Some. intros Hs.
    apply (AEnvEq_dom _ _ R HAc) in Hs. rewrite HN in Hs. by destruct Hs. }
  (* the Q′ facts *)
  assert (HQf : ∀ R, R ∈ Q' → sr_aenv k (ac_A Ω1) !! R = Some Unstarted ∧ A''' !! R = None).
  { intros R HR. split; [|exact (proj2 (HQn R HR))].
    destruct (le_restriction H) as (mid0 & k0 & k1 & A0 & O0 & HD' & Hck0 & _ & _ & _ & _ & _ & _ & HQun).
    rewrite HD in HD'. injection HD' as _ <- <-. rewrite Hc1 in Hck0. injection Hck0 as _ <-.
    destruct (HQun R HR) as (Hun & _).
    pose proof (Results.Alloc.AEnvEq_unstarted (ac_A O1) (ac_A Ω1) R (symmetry HA1) Hun) as Hun1.
    apply sr_aenv_unst; [done|]. intros R0 Rf Hk0. destruct (Hkoff R0 Rf Hk0) as [H0 Hf0].
    split; intros ->; done. }
  (* off Q′, position by position *)
  assert (Hoffq : ∀ q, pos_region q ∉ Q' →
            obs_at DD Θ'' (sr_aenv k (a_drop Q' (ac_A O1))) q = obs_at DD Θ'' (sr_aenv k (ac_A Ω1)) q).
  { intros q Hq. rewrite (obs_at_region DD Θ'' _ (sr_aenv k (ac_A O1)) q (Hdrop _ Hq)). symmetry. by apply obs_proper. }
  (* the fresh regions are off MustAgree(D₂w) *)
  assert (HfrM : ∀ q, MustAgree DD D2w q → pos_region q ∉ sd_QB sd).
  { intros q HM HB. pose proof (MustAgree_dom D2w Hv2 Hcc2 (sr_aenv k (ac_A Ω1))) as Hd. rewrite Hc2w in Hd.
    destruct (Hd eq_refl q HM) as [s Hs]. rewrite (HdN _ (HQBoff _ HB) (HQB _ HB)) in Hs. discriminate. }
  (* names local to E'[r] or freshened are no binder of e₂ *)
  assert (Hloc : ∀ n, (∀ a, n = NAtom a → AtomLocal (fill E' r) (sd_atoms sd) a) →
            (∀ R, n = NRegion R → RegionLocal (fill E' r) (sd_regions sd) R) → sort_of n ≠ 2 → n ∉ expr_binders e2).
  { intros n Ha HR Hs. exact (le_local_not_bound FD Θ S M Eout x t1 E' r e2 (b_atom b) (b_reg b) (sd_atoms sd)
      (sd_regions sd) n Hsb Hfa Hfr Ha HR Hs). }
  (* avoidance: the call's output location occurs in E'[r] *)
  assert (Hout : ∀ lout, sd_callOut sd = Some lout → Avd lout (expr_binders e2)).
  { intros lout Hco n Hn.
    destruct (le_dapp_node DD FD Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' sd D1 (MkTyCtx Γ Σ C) Ωin O1 Q' lout
      Hm Hv1 Hc1 Hco) as (fn & locs & vs & _ & _ & _ & _ & _ & _ & _ & Hr & Hl & _).
    apply (le_scope_rev FD (b_atom b) (b_reg b) x t1 (fill E' r) e2 n Hsb).
    - apply expr_names_fill. rewrite Hr. apply (app_loc_names fn locs vs lout); [|done].
      by eapply elem_of_list_lookup_2.
    - unfold loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn]; [done|].
      by apply elem_of_list_singleton in Hn as ->. }
  (* avoidance: the fresh family's entries (loc:aenv3) *)
  assert (Hfav : ∀ q o, pos_region q ∈ sd_QB sd → obs_at DD Θ'' A''' q = Some o →
            ∀ n, n ∈ obs_names q o → n ∉ expr_binders e2).
  { intros q o HB Ho n Hn. destruct (obs_at_some DD Θ'' A''' q o Ho) as (s & Hs & Hcase).
    destruct (Hokey (pos_region q) s Hs (HQB _ HB)) as [HRl HAl].
    destruct Hcase as [(-> & ->)|(f & L & -> & HfL & ->)].
    - unfold obs_names, pos_names in Hn. apply elem_of_list_singleton in Hn as ->.
      apply Hloc; [done|by intros ? [= <-]|done].
    - unfold obs_names, loc_names, pos_names in Hn. cbn [loc_atom loc_pos] in Hn.
      apply elem_of_cons in Hn as [->|Hn].
      + apply Hloc; [intros ? [= <-]; by apply (HAl f (pos_path q))|done|done].
      + apply elem_of_list_singleton in Hn as ->. apply Hloc; [done|by intros ? [= <-]|done]. }
  (* avoidance: new region keys (loc:aenv3) *)
  assert (Hkey : ∀ R, is_Some (a_restore Q' A''' !! R) → sr_aenv k (ac_A Ω1) !! R = None → NRegion R ∉ expr_binders e2).
  { intros R [s Hs] HN. destruct (decide (R ∈ Q')) as [HR|HR].
    { rewrite (proj1 (HQf R HR)) in HN. discriminate. }
    rewrite a_restore_out in Hs by done.
    destruct (Hokey R s Hs) as [HRl _].
    { rewrite Hdrop by done. apply eq_None_not_Some. intros Hsm.
      apply (AEnvEq_dom _ _ R HAc) in Hsm. rewrite HN in Hsm. by destruct Hsm. }
    apply Hloc; [done|by intros ? [= <-]|done]. }
  (* the cone conditions and the call-cone instance (D-App only) *)
  assert (Hab : ∃ Ab,
    (∀ lout, sd_callOut sd = Some lout →
       (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A''' (sr_aenv k (a_drop Q' (ac_A O1))) q) →
       ConeInv DD Θ'' lout Ab (sr_aenv k (a_drop Q' (ac_A O1))) (sr_locset k (ac_N O1))) ∧
    (∀ lout, sd_callOut sd = Some lout →
       ConeInv DD Θ'' lout Ab (sr_aenv k (a_drop Q' (ac_A O1))) (sr_locset k (ac_N O1)) →
       ∀ q, MustAgree DD D2w q → InConeProper DD Θ'' (loc_pos lout) q →
         ObsAt DD Θ'' Ab q (OLoc (MkLoc (loc_atom lout) q)))).
  { destruct (sd_callOut sd) as [lout|] eqn:Eco; [|exists ∅; split; intros; discriminate].
    destruct (le_dapp_node DD FD Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' sd D1 (MkTyCtx Γ Σ C) Ωin O1 Q' lout
      Hm Hv1 Hc1 Eco) as (fn & locs & vs & ts & xs & ef & ks & Ω0 & t0 & Ω0' & Hr & Hl & HK & Hl0 & _ & HKr & HΘ &
      _ & _ & _ & Hkid).
    (* the cone's region occurs in E'[r] *)
    assert (HRl : pos_region (loc_pos lout) ∉ Q').
    { intros HR. apply (HQe1 _ HR). apply expr_names_fill. rewrite Hr.
      apply (app_loc_names fn locs vs lout); [by eapply elem_of_list_lookup_2|]. unfold loc_names, pos_names. set_solver. }
    exists (a_drop Q' (ac_A Ω0)). split.
    - intros lout' Hlo Hex. injection Hlo as <-.
      destruct (Hinv lout _ eq_refl HKr Hex) as (jB & HjB & Hci). rewrite tconcl_rs in HjB. cbn in HjB.
      injection HjB as <-. exact Hci.
    - intros lout' Hlo Hci q HM Hcp. injection Hlo as <-.
      pose proof (Hkid k Hk) as ->. subst Θ''. cbn [sr_aenv sr_locset] in Hci.
      assert (Hcone_reg : ∀ q', InCone DD Θ (loc_pos lout) q' → pos_region q' ∉ Q').
      { intros q' [Hq' _]. by rewrite Hq'. }
      (* the cone conditions at the original call node and D₂'s own input *)
      assert (Hci' : ConeInv DD Θ lout (ac_A Ω0) (ac_A Ω1) (ac_N Ω1)).
      { rewrite HN1. refine (ConeInv_transfer DD Θ lout _ _ _ _ _ _ Hci). intros q' Hq'.
        pose proof (Hcone_reg q' Hq') as HqQ. split.
        - apply obs_at_region. by rewrite a_drop_out.
        - rewrite (obs_at_region DD Θ _ (ac_A O1) q'); [|by rewrite a_drop_out]. symmetry. by apply obs_proper. }
      assert (HvD : TValid DD FD (RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo)))
                [D1; D2])).
      { rewrite <-HD. exact (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H). }
      assert (HccD : ClauseComplete (RNode (MkTLabel (RLet mid)
                (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo))) [D1; D2])).
      { rewrite <-HD. exact (proj1 (ph_rooted_facts H)). }
      pose proof (Hccag lout eq_refl Hwf mid Θ (MkTyCtx Γ Σ C) Ω x t1 (fill E' r) e2 τ̂ Ωo D1 D2 (b_atom b) (b_reg b)
        HvD HccD Hsb (ctx_addr E') _ _ _ HK eq_refl eq_refl Hc2) as Hcc0.
      cbn [ej_t ej_in] in Hcc0. rewrite Hl0 in Hcc0. destruct (Hcc0 Hci') as [Hagr _].
      apply HMA in HM as (q0 & -> & HM0). cbn [sr_pos] in Hcp |- *.
      pose proof (Hagr q0 HM0 Hcp) as Hob.
      apply obs_at_spec. apply obs_at_spec in Hob. rewrite <-Hob. apply obs_at_region.
      rewrite a_drop_out; [done|]. exact (Hcone_reg q0 (proj1 Hcp)). }
  destruct Hab as (Ab & Hinv' & Hcca').
  destruct (le_reconcile_r DD FD D2w Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ'' ∪ {[lty_loc t1]}) C'') (sr_aenv k (ac_A Ω1))
    (sr_locset k (ac_N Ω1)) (sr_locset k (ac_U Ω1)) e2 (sr_lty k τ̂) (sr_aenv k (ac_A Ωo2)) (sr_locset k (ac_N Ωo2))
    (sr_locset k (ac_U Ωo2)) Q' sd Ab (sr_aenv k (a_drop Q' (ac_A O1))) (sr_locset k (ac_N O1)) A'''
    Hv2 Hcc2 Hc2w Hcone Hinv' Hcca' HQf Hoffq HfrM Hout Hfav Hkey Hs''')
    as (Hag & Hav & Hsr & D2t & A4 & Hvt & Hcct & Hrel & Hct & [HT1 HT2] & Hdom & Hs4).
  exists k, D2, Ω1, Ωo2, D2t, A4. cbv zeta. split_and!; try done.
  - by rewrite HD.
  - etransitivity; [exact Hcr|]. rewrite Hρ. cbn [rn_locset sr_ren]. rewrite HN1, HU1. reflexivity.
  - intros R HR. split; [exact (proj1 (HQf R HR))|exact (proj2 (HQr R HR))].
  - intros l Hl n Hn. destruct (Hrev l Hl) as [Ha HR]. unfold loc_names, pos_names in Hn.
    apply elem_of_cons in Hn as [->|Hn].
    + apply Hloc; [by intros ? [= <-]|done|done].
    + apply elem_of_list_singleton in Hn as ->. apply Hloc; [done|by intros ? [= <-]|done].
Qed.
