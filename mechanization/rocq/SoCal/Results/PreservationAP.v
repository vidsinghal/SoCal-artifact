(** * lem:preservation-ap

    Lean [Results/PreservationAP.lean] ([lem_preservation_ap_package]).

    [lem_preservation_ap] is the source statement: at the source contract
    [APHyps] — a D_step deriving the call [f [L⃗] v⃗], rooted in a D_root of
    the whole expression [E_out[f [L⃗] v⃗]] through D₀, a finite inert set [Q]
    (possibly nonempty) and the descent's address, with lem:preservation-lv's
    configuration hypotheses at D_step's own components and D-App's own —
    and an actual D-App contraction of the subject under [E_out], the reduct
    package holds:
    - ρ the identity, [𝒱 = ∅], [Θ'' = Θ], [S'' = S], [M'' = M];
    - [Σ'' = Σ], [C'' = C], [U'' = U], [N'' = N ∪ F] for the output family
      [F];
    - [A''] the descendant override of D_step's own [A] at [ρ_out]
      ([call_aenv]): [L_out^q] at the output family's positions, [A]'s
      observation elsewhere; [A'''] pointwise equal to it;
    - rp:typing's derivation ending at T-App's own outputs [N_o = N ∖ F],
      [U_o = {L_out} ∪ U] — not the target pair, against which discharge is
      read;
    - the step data the step's own ([DAppStepOf]).

    The proof is [ap_package] ([SoCal.Results.ApRooted]): the call bounds
    are read at D_root's call occurrence, at the root's restored components,
    and every other fact at D_step's own.

    [cfg_ap_hyps]: at a configuration witness, the node selected along the
    evaluation context satisfies [APHyps] with [D_root] the witness,
    [D₀ = D_step], [Q = ∅], the target pair the witness's outputs.
    [dapp_package_cfg_of_ap]: the configuration-facing package [dapp_package_cfg] is the
    [Q = ∅] instance of [lem_preservation_ap]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic Results.SimSubst
  Results.CallTransport Results.Adequacy StoreWF Results.StoreWF Alloc Resolve Results.CfgClause Results.Descent
  Results.Inversion Results.StepReady Results.ReductSingly Results.DAppCfg Results.DAppReduct Package
  Results.DAppPackage Results.Restriction Results.Rooted Results.ApRooted Results.DAppCensus Effects Traces.

(** ** The source statement *)

Theorem lem_preservation_ap DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt Θ' S' M' r' :
  APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ F A1 t5 B sd,
    (* the output family *)
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    (* A'': D_step's own A, overridden on the output family's positions *)
    call_aenv (DD := DD) Θ (ac_A Ω) (lty_loc t0) = Some A1 ∧
    (∀ q, desc_set DD Θ (loc_pos (lty_loc t0)) q = true →
       obs_at DD Θ A1 q = Some (OLoc (MkLoc (loc_atom (lty_loc t0)) q))) ∧
    (∀ q, desc_set DD Θ (loc_pos (lty_loc t0)) q = false → obs_at DD Θ A1 q = obs_at DD Θ (ac_A Ω) q) ∧
    AEnvEq B A1 ∧
    (* T-App's own outputs *)
    ac_N Ωo = ac_N Ω ∖ F ∧ ac_U Ωo = {[lty_loc t0]} ∪ ac_U Ω ∧ AEnvEq (ac_A Ωo) (ac_A Ω) ∧
    ClauseComplete t5 ∧
    (* the step's own data: the output location, the result type, the reduct's binders as the supply *)
    sd = dapp_sd (lty_loc t0) (lty_ty t0) (expr_binders r') ∧ DAppStepOf FD (EApp fn locs vs) r' sd ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo) Ntgt Utgt S M Θ S M r' Eout CHole sd
      (tc_S G) (tc_C G) A1 (ac_N Ω ∪ F) (ac_U Ω) B ∅ t5.
Proof.
  intros H Hst. destruct (ap_package H Θ' S' M' r' Hst) as (-> & -> & -> & F & A1 & t5 & B & sd & HF & HA1 & HB & HNo & HUo &
    HAo & Hcc5 & Hsdeq & Hsd & Hpkg).
  do 3 (split; [done|]). exists F, A1, t5, B, sd. split_and!; try done.
  - intros q Hq. by apply (call_aenv_in Θ (ac_A Ω) (lty_loc t0) A1 q HA1).
  - intros q Hq. by apply (call_aenv_out Θ (ac_A Ω) (lty_loc t0) A1 q HA1).
Qed.

(** The package with its components existential (def:reduct-package's own
    form), at the step's own data. *)
Corollary lem_preservation_ap_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt Θ' S' M' r' :
  APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (EApp fn locs vs) Θ' S' M' r' →
  ∃ sd, DAppStepOf FD (EApp fn locs vs) r' sd ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo) Ntgt Utgt S M Θ' S' M' r' Eout CHole sd.
Proof.
  intros H Hst. destruct (lem_preservation_ap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & F & A1 & t5 & B & sd & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & Hpkg).
  exists sd. split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** The configuration's focused call: the [Q = ∅] instance *)

Theorem cfg_ap_hyps DD FD b Θ S M E fn locs vs τr t G Ω l Ω' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' →
  ∃ Dstep Ω0 t0 Ωc, subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧
    APHyps DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 fn locs vs t0 Ωc (ac_N Ω') (ac_U Ω').
Proof.
  intros Hcfg Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (EApp fn locs vs)) (τ := τr) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω l Ω' E (EApp fn locs vs) Hw eq_refl) as (k & Hk & Hrt).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (EApp fn locs vs) (MkLTy τr l) Ω' Hv Hc)
    as (k' & Ω0 & t0 & Ωc & Hk' & Hvk & Hck & HΩ & _).
  rewrite Hk in Hk'. injection Hk' as <-.
  exists k, Ω0, t0, Ωc. split_and!; [done|done|].
  destruct (tinv_app (DD := DD) (FD := FD) k Θ G Ω0 fn locs vs t0 Ωc Hvk Hck) as (ts & xs & ef & ks & Hke & Hr & _).
  assert (HlN : lty_loc t0 ∈ ac_N Ω0).
  { destruct G as [Γc Σc Cc], Ω0 as [A0 N0 U0], Ωc as [A0' N0' U0']. unfold Rule_App in Hr. simpl in Hr. tauto. }
  pose proof HΩ as (HA & HN & HU).
  constructor.
  - exact Hck.
  - exact Hvk.
  - split_and!; [done|done| |].
    + rewrite HN, HU. eapply StoreWF_proper; [symmetry; exact HA|exact Hswf].
    + destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
      apply (Adequate_frame_proper G Ar A0 Nr Ur None (Some (EApp fn locs vs)) S M FD (Some b)); [by symmetry|].
      by apply (Adequate_subject_fill (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) G _ E).
  - destruct Hdis as [HdN HdU]. split; [|done]. simpl in HdN. by rewrite HN.
  - destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
    apply (Grounded_proper G A0 Ar Nr Ur M _ FD HA). exact Hgr.
  - intros z s Hz. rewrite HG0 in Hz. by rewrite lookup_empty in Hz.
  - apply (SinglyBound_fill_inner E); [done|exact Hsb].
  - exact Hrt.
  - exact Hv.
  - exists G, Ω, (MkLTy τr l), Ω'. split; [done|exact Hsort].
  - exact Hcc.
  - by split.
  - exact Hboot.
  - intros x Hx. apply (root_output_atom DD FD b Θ S M _ τr t G Ω l Ω' (lty_loc t0) Hw); [|done]. by rewrite <-HN.
  - exact (cfg_fun_world _ _ _ _ _ _ _ _ fn Hcfg).
Qed.

(** The configuration-facing package [dapp_package_cfg], obtained from the general theorem at
    [Q = ∅]: the T-App node at [E]'s address, the components [Σ, C, A₁, N ∪ F, U, B],
    the step data [dapp_sd L_out τ (expr_binders r')] — [dapp_package_cfg]'s, whose
    supply is the reduct's binders — and the package. *)
Corollary dapp_package_cfg_of_ap DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ t G Ω l Ω' Dstep Ω0 t0 Ωc F A1 t5 B sd ts0 xs0 ef0 ks,
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧
    Dstep = RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks ∧ AlCtxEq Ω0 Ω ∧
    RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
    call_aenv (DD := DD) Θ (ac_A Ω0) (lty_loc t0) = Some A1 ∧ AEnvEq B A1 ∧ ClauseComplete t5 ∧
    sd = dapp_sd (lty_loc t0) (lty_ty t0) (expr_binders r') ∧ DAppStepOf FD (EApp fn locs vs) r' sd ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc) (ac_N Ω') (ac_U Ω') S M Θ S M r' E CHole sd
      (tc_S G) (tc_C G) A1 (ac_N Ω0 ∪ F) (ac_U Ω0) B ∅ t5.
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & l & Ω' & Hw).
  destruct (cfg_ap_hyps DD FD b Θ S M E fn locs vs τr t G Ω l Ω' Hcfg Hw) as (Dstep & Ω0 & t0 & Ωc & Hs & HΩ & H).
  destruct (lem_preservation_ap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & F & A1 & t5 & B & sd & HF & HA1 & _ & _ & HB & _ & _ & _ & Hcc5 & Hsdeq & Hsd & Hpkg).
  destruct (tinv_app (DD := DD) (FD := FD) Dstep Θ G Ω0 fn locs vs t0 Ωc (ap_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
    (ap_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (ts0 & xs0 & ef0 & ks & HDs & _).
  do 3 (split; [done|]).
  exists t, G, Ω, l, Ω', Dstep, Ω0, t0, Ωc, F, A1, t5, B, sd, ts0, xs0, ef0, ks. split_and!; try done.
  apply (ap_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
