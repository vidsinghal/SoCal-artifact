(** * lem:preservation-ap at a general rooted D_step: the hypotheses and the call's facts

    [APHyps] is lem:preservation-ap's source contract (lem:preservation-lv's
    configuration hypotheses with D-App's own), at a D_step rooted in a
    D_root through an explicit D₀, a finite inert set [Q] and the descent's
    address [p] ([RootedAt]). Nothing about a configuration is
    assumed: Γ need not be empty, D_step's allocation environment is D₀'s
    with [Q]'s keys removed, and D_root is any valid clause-complete
    derivation of the whole expression [E_out[f [L⃗] v⃗]].

    The call's facts are derived here, at D_step's own components:
    - [ap_node]: the actual T-App occurrence D₀ at [p] in D_root, its input
      D_root's, D_step's input its restriction; D_step clause-complete;
      store well-formedness at the root's components (lem:inert-restore);
    - [ap_obs_transfer]: what restoration preserves — location observations
      at every position, and nothing about [φ]: a member of [Q] is unstarted
      at the root and missing at D_step;
    - [ap_setup_rooted]: the [ApSetup] record at D_step's own components,
      lem:parta, lem:claim-below and lem:call-disjoint read at D_root's call
      occurrence (whose conclusions name [S], [M], [U] and [L_out] only),
      the record's other fields from D_step itself;
    - [ap_keyed]: D_step's pending regions keyed (cor:rooted-nursery-keyed). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Subst Results.Subst LocAction Results.LocAction Results.SubstLoc Rename
  Results.Rename Prepare Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Results.SubstFresh
  CallSplit Results.CallSplit Results.CallCensus Relocate Results.Relocate Results.SigmaPar Results.SigmaCarry
  Results.PendingOut Results.FunBodyFresh Results.ResultRoot Results.StartBound Results.CallStage Traces
  Results.SimSubst Results.ArgStage KeyImage Results.KeyImage Chains Results.Chains Flow Results.Flow Results.Weaken
  Results.Reconstruct Results.Census Results.DAppCensus StoreWF Results.Adequacy Results.Descent Results.Inversion
  Results.CfgClause Results.InitPrereq Results.Nursery Results.ClaimFlow Results.CEnv Results.CallDisjoint
  Results.DAppDisjoint Results.TraceMap Results.TraceChain
  Results.CrealWF Results.Adequacy Results.DAppCensus Results.DAppDisjoint Results.Descent Results.TraceMap
  Results.TraceDom Results.TraceChain Results.DAppCfg Results.TransportDefs Results.Transport Results.PendingCensus
  Results.WritesIn Results.CallTransport Effects Results.Effects Results.StoreWF Alloc Resolve Results.Resolve
  Results.DAppTransport Results.FreshenInv Results.ScopeTransport Results.ReductScope Results.ReductSingly Results.StepReady
  Results.ReductAdequacy Results.RootAtom Results.ApSetup Results.ApInvariant Results.DAppInvariant
  Results.DAppReduct Results.UnkeyedPending Package
  Results.DAppPackage Results.Restriction Results.InertRestore Results.Rooted Results.ClaimBelow Results.ClaimBelowCfg
  Results.PartA.

(** ** The source contract *)

Record APHyps (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv) (Eout : Ctx)
    (Dstep Droot D0 : rtree TLabel) (Q : gset Region) (p : NodeAddr)
    (G : TyCtx) (Ω : AlCtx) (fn : Var) (locs : list Loc) (vs : list Val) (t0 : LTy) (Ωo : AlCtx)
    (Ntgt Utgt : LocSet) : Prop := {
  (* D_step derives the call, at T-App's own outputs *)
  ap_concl : tconcl Dstep = JExp (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo);
  ap_valid : TValid DD FD Dstep;
  (* lem:preservation-lv's configuration hypotheses *)
  ap_inv : WfInv DD FD b Θ G Ω M S (EApp fn locs vs);
  ap_dis : Discharged (ac_N Ω) Ntgt Utgt;
  ap_gr : Grounded G Ω M (fill Eout (EApp fn locs vs)) FD;
  ap_locs : LocsIn (tc_G G) (tc_S G);
  ap_sb : SinglyBoundAgainst (EApp fn locs vs) FD (b_atom b) (b_reg b);
  ap_rooted : RootedAt DD FD b M Dstep Droot D0 Q p;
  ap_root_valid : TValid DD FD Droot;
  ap_root : ∃ Gr Ωr τr Ωr', tconcl Droot = JExp (MkEJ Θ Gr Ωr (fill Eout (EApp fn locs vs)) τr Ωr') ∧
    AOfSort DD Θ (ac_A Ωr);
  ap_root_cc : ClauseComplete Droot;
  ap_msort : MWF DD Θ M;
  (* lem:preservation-ap's own *)
  ap_boot : MDef DD Θ M (loc_root (b_atom b) (b_reg b));
  ap_tgt : ∀ x, x ∈ Ntgt → loc_atom x ≠ loc_atom (lty_loc t0);
  ap_fun : ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)
}.

Lemma AOfSort_drop DD Θ Q A : AOfSort DD Θ A → AOfSort DD Θ (a_drop Q A).
Proof. intros H R f Hf. rewrite a_drop_lookup in Hf. destruct (decide (R ∈ Q)); [done|]. by apply H. Qed.

(** ** What restoration preserves *)

(** Location observations agree between D_step's environment (D₀'s less
    [Q]'s keys, pointwise) and the root's; at a member of [Q] D_step's has no
    key. Nothing is said of [φ]: that the root holds [φ] at a member of [Q]
    is [ap_node]'s, from inert:unstarted. *)
Lemma ap_obs_transfer DD Θ Q (A A0 Ar : AEnv) :
  AEnvEq A (a_drop Q A0) → AEnvEq A0 Ar →
  (∀ R π E, Observe DD Θ A R π (OLoc E) → Observe DD Θ Ar R π (OLoc E)) ∧
  (∀ R π E, R ∉ Q → Observe DD Θ Ar R π (OLoc E) → Observe DD Θ A R π (OLoc E)) ∧
  (∀ R, R ∈ Q → A !! R = None).
Proof.
  intros HA HA0. split_and!.
  - intros R π E Ho. apply (Observe_proper_1 A0); [done|]. apply observe_drop_loc with (Q := Q).
    by apply (Observe_proper_1 A).
  - intros R π E HR Ho. apply (Observe_proper_1 (a_drop Q A0)); [by symmetry|].
    apply Observe_drop; [done|]. apply (Observe_proper_1 Ar); [by symmetry|done].
  - intros R HR. specialize (HA R). rewrite a_drop_in in HA by done. by destruct (A !! R).
Qed.


(** ** The reduct's binders: fresh for the caller's components *)

(** From containment for the whole expression alone (no configuration). *)
Theorem ap_binders_fresh Θ S M E fn locs vs FD G Ω ts xs e sup e1 :
  Grounded G Ω M (fill E (EApp fn locs vs)) FD →
  FunctionLookup FD fn ts xs e → FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  ∀ n, n ∈ expr_binders (dapp_stage2 ts locs e1) →
    n ∉ locset_names (tc_S G) ∧ n ∉ cenv_names (tc_C G) ∧ n ∉ locset_names (ac_U Ω) ∧
    (sort_of n ≠ 2 → AFresh n (ac_A Ω) ∧ Fresh n (locset_names (ac_N Ω))) ∧ (∀ R, n = NRegion R → Θ !! R = None).
Proof.
  intros Hgr (fd & Hfd & _ & Hts & _ & _ & _) Hpk Hfr n Hn.
  assert (Hn1 : n ∈ sup).
  { rewrite <-(freshen_binders _ _ _ Hfr). apply (proj1 (binders_ls (dapp_sigma ts locs)) e1); [|exact Hn].
    intros a Ha Hq. rewrite (freshen_binders _ _ _ Hfr) in Ha. simpl in Hq.
    apply elem_of_list_fmap in Hq as (q & -> & Hq).
    apply (qname_not_sup Θ S M E (EApp fn locs vs) FD sup fd ts (NAtom q.1) Hpk Hfd Hts); [|exact Ha].
    exists q. split; [done|by left]. }
  destruct Hpk as [_ Hpk]. rewrite Forall_forall in Hpk.
  assert (HR : ∀ R, n = NRegion R → Θ !! R = None).
  { intros R ->. destruct (Hpk _ Hn1) as [_ HR]. apply not_elem_of_dom. by apply HR. }
  destruct (decide (sort_of n = 2)) as [Hs|Hs].
  - destruct n as [a|r|x]; simpl in Hs; try done.
    split; [apply NVar_not_locset_names|]. split; [apply NVar_not_cenv_names|]. split; [apply NVar_not_locset_names|].
    split; [intros Hc; exfalso; apply Hc; reflexivity|intros R0 [=]].
  - destruct (grounded_transition_fresh Θ S M E (EApp fn locs vs) FD G Ω n Hgr (Hpk n Hn1) Hs)
      as (_ & H2 & H3 & H4 & H5 & H6).
    split_and!; try done; intros _; by split.
Qed.

Section ap.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {fn : Var} {locs : list Loc} {vs : list Val} {t0 : LTy} {Ωo : AlCtx}.
  Context {Ntgt Utgt : LocSet}.
  Context (H : APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt).

  (** The actual call occurrence in D_root, and D_step as its restriction. *)
  Theorem ap_node :
    ∃ Ωr τr Ωr' Ω0 Ωo0 ts0 xs0 ef0 ks ks0,
      tconcl Droot = JExp (MkEJ Θ G Ωr (fill Eout (EApp fn locs vs)) τr Ωr') ∧
      DischargedOutright (MkEJ Θ G Ωr (fill Eout (EApp fn locs vs)) τr Ωr') ∧
      SinglyBoundAgainst (fill Eout (EApp fn locs vs)) FD (b_atom b) (b_reg b) ∧ AOfSort DD Θ (ac_A Ωr) ∧
      (* D₀: the call occurrence at [p] *)
      LetPath Droot p ∧ subtree_at Droot p = Some D0 ∧
      D0 = RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωo0))) ks0 ∧
      TValid DD FD D0 ∧ ClauseComplete D0 ∧ AlCtxEq Ω0 Ωr ∧
      (* D_step: its restriction *)
      Dstep = RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo))) ks ∧
      Rule_App DD FD ts0 xs0 ef0 (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo) ∧ ClauseComplete Dstep ∧
      AlCtxEq Ω (rs_al Q Ω0) ∧ AlCtxEq Ωo (rs_al Q Ωo0) ∧
      (* the restored components *)
      (∀ R, R ∈ Q → ac_A Ω !! R = None ∧ ac_A Ωr !! R = Some Unstarted ∧ Unresolved DD Θ M R) ∧
      AEnvEq (a_restore Q (ac_A Ω)) (ac_A Ωr) ∧ ac_N Ω = ac_N Ωr ∧ ac_U Ω = ac_U Ωr ∧
      StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ωr) (ac_N Ωr) (ac_U Ωr) M S.
  Proof.
    destruct (rooted_node b M Dstep Droot D0 Q p (ap_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
      (ap_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) (ap_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as
      (Θ1 & G1 & Ωr & er & τr & Ωr' & Ω0 & e0 & τ0 & Ω0' & Ω1 & Ω1' & Hcr & Hdis & Hsb & Hp & Hs & Hv0 & Hcc0 & Hc0 &
       HΩ0 & Hrel & Hvs & Hccs & Hcs & HΩ & HΩ' & HQ & Hres & HNe & HUe & Hup & _).
    pose proof (ap_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc. rewrite Hc in Hcs.
    injection Hcs as <- <- <- <- <- <-.
    destruct (ap_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Gr & Ωr2 & τr2 & Ωr2' & Hcr2 & Hsort).
    rewrite Hcr in Hcr2. injection Hcr2 as <- <- <- <- <-.
    destruct (tinv_app (DD := DD) (FD := FD) Dstep Θ G Ω fn locs vs t0 Ωo
      (ap_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hc) as (ts0 & xs0 & ef0 & ks & HDs & Hr & _).
    destruct (tinv_app (DD := DD) (FD := FD) D0 Θ G Ω0 fn locs vs t0 Ω0' Hv0 Hc0) as (ts1 & xs1 & ef1 & ks0 & HD0 & Hr0 & _).
    assert (Heq : ts1 = ts0 ∧ xs1 = xs0 ∧ ef1 = ef0).
    { destruct G as [Γc Σc Cc], Ω as [Ac Nc Uc], Ωo as [Ac' Nc' Uc'], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0'].
      unfold Rule_App in Hr, Hr0. simpl in Hr, Hr0. destruct Hr as (Hf & _), Hr0 as (Hf0 & _).
      exact (FunctionLookup_unique _ _ _ _ _ _ _ _ Hf0 Hf). }
    destruct Heq as (-> & -> & ->).
    assert (Hw := ap_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H). destruct Hw as (_ & _ & Hswf & _).
    exists Ωr, τr, Ωr', Ω0, Ω0', ts0, xs0, ef0, ks, ks0. split_and!; try done.
    by apply Hup.
  Qed.

  Lemma ap_wf : WfDecl DD.
  Proof. by destruct (ap_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & ? & _). Qed.

  Lemma ap_log : WLog (AllocPos DD Θ M) S.
  Proof. by destruct (ap_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (? & _). Qed.

  Lemma ap_swf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S.
  Proof. by destruct (ap_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & ? & _). Qed.

  Lemma ap_frame : Adequate DD Θ (judg_frame G Ω None (Some (EApp fn locs vs)) S M FD (Some b)).
  Proof. by destruct (ap_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & ?). Qed.

  (** D_step's allocation environment is of its sort: the root's, less [Q]'s keys. *)
  Lemma ap_sort : AOfSort DD Θ (ac_A Ω).
  Proof.
    destruct ap_node as (Ωr & τr & Ωr' & Ω0 & Ωo0 & ts0 & xs0 & ef0 & ks & ks0 & _ & _ & _ & Hsort & _ & _ & _ & _ & _ &
      HΩ0 & _ & _ & _ & HΩ & _).
    apply (AOfSort_eq Θ (a_drop Q (ac_A Ω0))); [symmetry; apply HΩ|]. apply AOfSort_drop.
    apply (AOfSort_eq Θ (ac_A Ωr)); [symmetry; apply HΩ0|done].
  Qed.

  (** cor:rooted-nursery-keyed's input inclusion, at D_step. *)
  Lemma ap_keyed : ∀ x, x ∈ ac_N Ω → is_Some (ac_A Ω !! pos_region (loc_pos x)).
  Proof.
    refine (proj1 (cor_rooted_nursery_keyed (DD := DD) (FD := FD) b M Dstep Droot Θ G Ω (EApp fn locs vs) t0 Ωo
      ap_wf (ap_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) (ap_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)
      _ (ap_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H))).
    exists D0, Q, p. apply (ap_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  Qed.

  (** The call's facts at D_step's own components. lem:parta, lem:claim-below
      and lem:call-disjoint are read at D_root's call occurrence D₀, at the
      root's components, where store well-formedness holds by restoration;
      their conclusions name [S], [M], [U] and [L_out] only, and [U] is
      D_step's. Every other field is D_step's own. *)
  Theorem ap_setup_rooted :
    ApSetup DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S (lty_loc t0) (lty_ty t0).
  Proof.
    pose proof ap_wf as Hwf. pose proof ap_log as Hlog. pose proof ap_sort as Hsort0. pose proof ap_swf as Hswf0.
    destruct ap_node as (Ωr & τr & Ωr' & Ω0 & Ωo0 & ts0 & xs0 & ef0 & ks & ks0 & Hcr & Hdis & Hsb & Hsort & Hp & Hs & HD0 &
      Hv0 & Hcc0 & HΩ0 & HDs & Hr & Hccs & HΩ & HΩo & HQ & Hres & HNe & HUe & HswfR).
    pose proof (ap_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ap_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hcc.
    pose proof (ap_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HM.
    (* T-App's premises at D_step *)
    pose proof Hr as Hr'. destruct G as [Γc Σc Cc], Ω as [Ac Nc Uc], Ωo as [Ac' Nc' Uc']. unfold Rule_App in Hr'. simpl in Hr'.
    destruct Hr' as (_ & _ & _ & _ & _ & _ & _ & HT & HlN & Hlink & Hobs & Hlinks & _).
    (* the root's observation at [L_out]'s position and its region root *)
    destruct (ap_obs_transfer DD Θ Q Ac (ac_A Ω0) (ac_A Ωr) (proj1 HΩ) (proj1 HΩ0)) as (Hto & _ & _).
    assert (HobsR : ObsAt DD Θ (ac_A Ωr) (loc_pos (lty_loc t0)) (OLoc (lty_loc t0))) by (by apply Hto).
    destruct (observe_region_root DD Θ (ac_A Ωr) _ _ _ Hsort HobsR) as (E0 & HE0).
    assert (Hout : ∀ y, y ∈ ac_U Ωr' → pos_path (loc_pos y) = []) by (destruct Hdis as [_ Hd]; exact Hd).
    assert (Hl : label_at Droot p = Some (MkTLabel (RApp ts0 xs0 ef0)
              (JExp (MkEJ Θ (MkTyCtx Γc Σc Cc) Ω0 (EApp fn locs vs) t0 Ωo0)))) by (unfold label_at; by rewrite Hs, HD0).
    destruct HΩ0 as (HA0 & HN0 & HU0). destruct HΩ as (_ & HN & HU). unfold rs_al in HN, HU. simpl in HN, HU.
    constructor.
    - exact Hwf.
    - exact Hlog.
    - exact HM.
    - exact Hsort0.
    - exact Hswf0.
    - exact HlN.
    - exact Hobs.
    - exact HT.
    - exact Hlink.
    - intros πc Hp' Hne. destruct (Hlinks πc Hp' Hne) as (? & ? & _). done.
    - intros πc Hp' Hne Lx HLx. exact (proj2 (proj2 (Hlinks πc Hp' Hne)) Lx HLx).
    - (* lem:parta at D_root's call occurrence *)
      intros π Hπ. exact (lem_parta DD FD Droot Θ (MkTyCtx Γc Σc Cc) Ωr (fill Eout (EApp fn locs vs)) τr Ωr' S M
        (b_atom b) (b_reg b) p ts0 xs0 ef0 Θ (MkTyCtx Γc Σc Cc) Ω0 fn locs vs t0 Ωo0 E0 Hwf Hlog Hv Hcc Hcr Hsort HM
        HswfR Hsb Hout HE0 Hl eq_refl HA0 HN0 HU0 π Hπ).
    - (* lem:call-disjoint at D_root's call occurrence, its [U] D_step's *)
      intros π Hπ Hne. simpl. rewrite HU.
      destruct Ω0 as [A0 N0 U0], Ωo0 as [A0' N0' U0']. simpl in *.
      eapply call_disjoint_core; [exact Hv|exact Hcc|by rewrite Hcr| |exact Hl|by do 3 eexists|reflexivity|exact Hπ
        |exact Hne].
      intros y Hy. rewrite (BU_root_out Droot Θ _ Ωr τr Ωr' ltac:(by rewrite Hcr)) in Hy. by apply Hout.
    - (* lem:claim-below at D_root's call occurrence *)
      intros Lx π Hπ Hne HxU. simpl in HxU. rewrite HU, HU0 in HxU.
      refine (proj1 (proj2 (proj2 (lem_claim_below DD FD Droot Θ (MkTyCtx Γc Σc Cc) Ωr (fill Eout (EApp fn locs vs)) τr
        Ωr' S M (b_atom b) (b_reg b) p ts0 xs0 ef0 Θ (MkTyCtx Γc Σc Cc) Ω0 fn locs vs t0 Ωo0 E0 Lx π Hwf Hlog Hv Hcc Hcr
        Hsort HM HswfR Hsb Hout HE0 Hl eq_refl HA0 HN0 HU0 Hπ Hne HxU)))).
  Qed.

  (** The scheme agreement and the declaration's adequacy, from D_step's own frame. *)
  Lemma ap_agree : ∀ fd, fd ∈ FD → SchemeAgree DD Θ (fd_scheme fd).
  Proof. apply (scheme_agree_of_frame G Ω (EApp fn locs vs) S M b ap_frame). Qed.

  (** ** The transport: the exact reduct derivation ([reconstruct_dapp_enclosed],
      [dapp_state]), carried to D_step's replacement state *)

  Theorem ap_transport Θ' S' M' r' :
    BasicStep DD FD Θ S M Eout (EApp fn locs vs) Θ' S' M' r' →
    Θ' = Θ ∧ S' = S ∧ M' = M ∧
    ∃ ts xs e sup e1 θ ts0 xs0 ef0 ks fd Nb k F A1 t5 B,
      FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M Eout (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
      vec_subst xs vs = Some θ ∧ r' = vsub θ (dapp_stage2 ts locs e1) ∧
      Dstep = RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo))) ks ∧
      fd ∈ FD ∧ fd_name fd = fn ∧ fd_body fd = e ∧
      TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k]) ∧
      ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) [k]) ∧
      lty_ty t0 = lty_ty (sch_res ts) ∧
      (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
      call_aenv (DD := DD) Θ (ac_A Ω) (lty_loc t0) = Some A1 ∧
      TValid DD FD t5 ∧ ClauseComplete t5 ∧
      tconcl t5 = JExp (MkEJ Θ G (MkAlCtx A1 (ac_N Ω ∪ F) (ac_U Ω)) r' t0
        (MkAlCtx B (ac_N Ω ∖ F) ({[lty_loc t0]} ∪ ac_U Ω))) ∧
      AEnvEq B A1.
  Proof.
    intros Hst.
    pose proof ap_wf as Hwf. pose proof ap_sort as HsAc. pose proof ap_swf as Hswf. pose proof ap_frame as Hadq.
    pose proof ap_agree as Hagr.
    pose proof (ap_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hok.
    pose proof (ap_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
    pose proof (ap_locs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HLc.
    pose proof (ap_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [HMk _].
    pose proof (ap_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvR.
    pose proof (ap_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HccR.
    destruct ap_node as (Ωr & τr & Ωr' & Ω0 & Ωo0 & ts0 & xs0 & ef0 & ks & ks0 & Hcr & Hdis & Hsb & Hsort & Hp & Hs & HD0 &
      Hv0 & Hcc0 & HΩ0 & HDs & Hr & Hccs & HΩ & HΩo & HQ & Hres & HNe & HUe & HswfR).
    destruct (dapp_step_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
      as (-> & -> & -> & ts & xs & e & sup & e1 & θ & Hfl & HSF & Hvl & Hxl & Hll & Hcons & Hpk & Hfr & Hθ & ->).
    pose proof Hfl as (fd & Hfd & Hname & Hts & Hxs & Hbody & _).
    destruct (Hok fd Hfd Hname) as (Nb & kf & Hvf & Hccf).
    pose proof (ap_binders_fresh Θ S M Eout fn locs vs FD G Ω ts xs e sup e1 Hgr Hfl Hpk Hfr) as Hbf.
    assert (Happ : TValid DD FD Dstep) by exact (ap_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
    rewrite HDs in Happ.
    (* the call node's own rule *)
    pose proof Hr as Hr'. destruct G as [Γc Σc Cc], Ω as [Ac Nc Uc], Ωo as [Ac' Nc' Uc'].
    unfold Rule_App in Hr'. simpl in Hr'.
    destruct Hr' as (Hfl0 & _ & _ & _ & _ & Hty & _ & Hτ & HlN & _ & Hobs & Hoth & _).
    destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl0 Hfl) as (-> & -> & ->).
    destruct Ω0 as [A0 N0 U0], Ωo0 as [A0' Nq' U0'].
    destruct HΩ as (HAs & HN & HU). unfold rs_al in HAs, HN, HU. cbn [ac_A ac_N ac_U] in HAs, HN, HU. subst N0 U0.
    (* the exact reconstruction [reconstruct_dapp_enclosed], at the call occurrence in D_root *)
    rewrite HD0 in Hv0, Hs.
    destruct (reconstruct_dapp_enclosed DD FD Θ S M Eout fn locs vs ts xs e sup e1 θ (b_atom b) (b_reg b) ts xs e
      Γc Σc Cc A0 Nc Uc t0 (MkAlCtx A0' Nq' U0') ks0 fd Nb kf Droot Θ (MkTyCtx Γc Σc Cc) Ωr τr Ωr' p
      Hfl HSF Hll Hcons Hpk Hfr Hθ Hv0 Hsb Hok Hagr Hfd Hname Hvf Hccf Hwf HLc
      ltac:(intros n Hn; destruct (Hbf n Hn) as (? & ? & ? & _); by split_and!) HvR HccR ltac:(by rewrite Hcr)
      ltac:(destruct Hdis as [_ Hd]; exact Hd) Hs) as (k & A2 & N2 & Ω2 & -> & H5).
    cbv zeta in H5. destruct H5 as (_ & _ & HD5v & HD5cc & HD5c).
    (* the synthesized state, [dapp_state], at D_step's own node *)
    destruct (dapp_state DD FD Θ S M Eout fn locs vs ts xs e sup e1 (b_atom b) (b_reg b) ts xs e Γc Σc Cc Ac Nc Uc t0
      (MkAlCtx Ac' Nc' Uc') ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hagr Hfd Hname Hvf Hccf)
      as (k' & A2' & N0' & Ω2' & Hkk & H3).
    injection Hkk as <-. cbv zeta in H3.
    destruct H3 as (HD3v & HD3cc & HD3c & HSO & HAin & HobsIn & HNin & HUin & HobsOut & HNout & HUout).
    set (lout := lty_loc t0) in *. set (τ := lty_ty (sch_res ts)) in *.
    set (D3 := rl_tree _ _) in *.
    cbn [tc_G tc_S tc_C ac_U] in HD5c, HD5v, HD5cc |- *.
    pose proof HD5c as HE. rewrite tconcl_stree, tconcl_wk, HD3c in HE. simpl in HE.
    injection HE as _ _ HAi HNi HAo HNo HUo.
    set (Ωin := sl_alctx _ _ _ _ _ (MkAlCtx A2' N0' ∅)) in *. set (Ωout := sl_alctx _ _ _ _ _ Ω2') in *.
    rewrite Hty in Hτ, Hoth. fold τ in Hτ, Hoth.
    assert (Hin1 : ∀ q, desc_set DD Θ (loc_pos lout) q = true → obs_at DD Θ (ac_A Ωin) q = Some (OLoc (MkLoc (loc_atom lout) q))).
    { intros q Hq. apply (desc_set_out DD Θ _ τ q Hτ) in Hq as (πc & Hp' & ->). apply obs_at_spec.
      unfold ObsAt. apply HobsIn. split_and!; [done|by exists πc|done]. }
    assert (Hin0 : ∀ q, desc_set DD Θ (loc_pos lout) q = false → obs_at DD Θ (ac_A Ωin) q = None).
    { intros q Hq. destruct (obs_at DD Θ (ac_A Ωin) q) as [o|] eqn:Ho; [|done]. exfalso.
      apply obs_at_spec in Ho. unfold ObsAt in Ho. apply HobsIn in Ho as (Hrq & (πc & Hp' & Hpp) & _).
      apply not_true_iff_false in Hq. apply Hq. apply (desc_set_out DD Θ _ τ q Hτ). exists πc. split; [done|].
      destruct q as [Rq πq]. unfold pos_extend. simpl in *. by subst. }
    assert (Hout1 : ∀ q, obs_at DD Θ (ac_A Ωout) q = obs_at DD Θ (ac_A Ωin) q).
    { intros q. apply obs_eq_of_iff. intros o. rewrite HobsIn, HobsOut. done. }
    assert (HFam : ∀ x, x ∈ ac_N Ωin ↔ loc_atom x = loc_atom lout ∧ desc_set DD Θ (loc_pos lout) (loc_pos x) = true).
    { intros x. rewrite HNin. unfold OutFam. split.
      - intros (πc & Hp' & ->). split; [done|]. apply (desc_set_out DD Θ _ τ _ Hτ). by exists πc.
      - intros [Ha Hq]. apply (desc_set_out DD Θ _ τ _ Hτ) in Hq as (πc & Hp' & Hq). exists πc. split; [done|].
        destruct x. simpl in *. by subst. }
    assert (HAsdom : ∀ R0, is_Some (ac_A Ωin !! R0) → is_Some (Θ !! R0)).
    { intros R0 HR0. destruct (decide (R0 = pos_region (loc_pos lout))) as [->|Hne].
      - destruct Hτ as (τR & HτR & _). by eexists.
      - exfalso. rewrite HAin in HR0. unfold sl_aenv in HR0. rewrite lookup_insert_ne in HR0 by done.
        destruct HSO as (τR & _ & HSO). pose proof (HSO R0) as HR0'. apply lookup_delete_is_Some in HR0 as [HnR HR0].
        rewrite lookup_singleton_ne in HR0' by done. destruct (A2' !! R0); [done|by destruct HR0]. }
    (* the caller: D_step's own components *)
    assert (HAdom : ∀ R0, is_Some (Ac !! R0) → is_Some (Θ !! R0)).
    { intros R0 [s0 Hs0]. destruct Hadq as [Hcov _]. apply Hcov. simpl. left. right. right. right. left.
      exists R0, s0. split; [done|by left]. }
    assert (HNty : ∀ l0, l0 ∈ Nc → ∃ τ', TyAt DD Θ (loc_pos l0) τ').
    { intros l0 Hl0. destruct Hswf as (_ & _ & _ & Hnur & _). destruct (Hnur l0 Hl0) as (c & Hc & _).
      destruct (MRes_TyAt (DD := DD) (Θ := Θ) M l0 c HMk Hc) as (τ' & Hτ' & _). by exists τ'. }
    assert (Hbinders : expr_binders (vsub θ (dapp_stage2 ts locs e1)) = expr_binders (dapp_stage2 ts locs e1))
      by (exact (proj1 (proj1 vsub_binders_calls _ θ))).
    destruct (call_transport (DD := DD) (FD := FD) Θ (MkTyCtx Γc Σc Cc) (stree θ Γc (wk_tree (MkWk ∅ Σc Cc Uc) D3))
      (ac_A Ωin) (ac_A Ωout) (ac_N Ωin) (∅ ∪ Uc) ({[lout]} ∪ Uc) (vsub θ (dapp_stage2 ts locs e1))
      (MkLTy τ lout) Ac Nc lout τ HD5v HD5cc) as (A1 & t5 & B & HA1 & Hv5 & Hcc5 & Hrel5 & Hc5 & HB & HN1 & HN2).
    - rewrite HD5c. unfold wk_al, sl_alctx. simpl. rewrite <-HAi, <-HNi, <-HAo, <-HNo, <-HUo.
      unfold Ωin, Ωout, sl_alctx in HUin, HNout, HUout. simpl in HUin, HNout, HUout. by rewrite HUin, HNout, HUout.
    - exact Hin1.
    - exact Hin0.
    - exact Hout1.
    - exact HAsdom.
    - exact HFam.
    - exact HsAc.
    - exact HAdom.
    - by apply obs_at_spec.
    - exact Hτ.
    - intros πc Hp' Hne Lx HLx. by apply (proj2 (proj2 (Hoth πc Hp' Hne)) Lx).
    - exact HNty.
    - intros l0 Hl0 Hb. rewrite Hbinders in Hb. destruct (Hbf _ Hb) as (_ & _ & _ & Hf & _).
      destruct (Hf ltac:(done)) as [_ HfN]. apply HfN. apply elem_of_locset_names. exists l0. split; [done|by left].
    - intros q l0 Hq Hb. rewrite Hbinders in Hb. destruct (Hbf _ Hb) as (_ & _ & _ & Hf & _).
      destruct (Hf ltac:(done)) as [HfA _]. apply HfA. unfold obs_at in Hq.
      apply observe_spec in Hq as (τR & _ & _ & [[_ Hc0]|(f & L & HA0 & Hf0 & Hc0)]); [done|].
      injection Hc0 as ->. exists (pos_region q), (Started f). split; [done|]. right. by exists (pos_path q), L.
    - intros R0 Hb. rewrite Hbinders in Hb. by apply (proj2 (proj2 (proj2 (proj2 (Hbf _ Hb))))).
    - do 3 (split; [done|]).
      exists ts, xs, e, sup, e1, θ, ts, xs, e, ks, fd, Nb, k, (ac_N Ωin), A1, t5, B.
      split_and!; try done.
      + intros x. rewrite HNin, Hty. done.
      + rewrite Hc5, HN1, HN2, union_empty_l_L. subst τ lout. rewrite <-Hty. by destruct t0.
  Qed.

  (** The subject's adequacy and the coherent typing context, from D_step's frame. *)
  Lemma ap_subject_adq : ExprAdq DD Θ (EApp fn locs vs).
  Proof. pose proof ap_frame as Hadq. destruct Hadq as (_ & _ & Hs & _). unfold judg_frame in Hs. simpl in Hs. by inversion Hs. Qed.

  Lemma ap_coherent : CoherentCtx DD Θ G.
  Proof.
    pose proof ap_swf as Hswf. pose proof ap_frame as Hadq.
    destruct Hswf as (Hcomp & _). destruct Hadq as (_ & _ & _ & _ & Hst & _ & _ & Hlty & _). simpl in Hst, Hlty.
    split_and!.
    - intros x t' Hx. apply Hlty. left. by exists x.
    - intros l' Hl. destruct (Hcomp l' Hl) as (c & _ & τ' & c' & (τR & HR & HT) & _). exists τR. split; [done|].
      by eapply TypeAt_PathOf.
    - intros l' R τ' Hl. apply Hst. unfold cenv_starts. apply elem_of_list_bind. exists (l', LStart R τ'). split; [by left|].
      by apply elem_of_map_to_list.
    - intros l' le t' Hl Ht. apply Hlty. right. left. by exists l', le.
  Qed.

  (** ** The package *)

  (** lem:preservation-ap's conclusion at D_step: the reduct package with the
      identity renaming, no additional consumable location, [Σ'' = Σ],
      [C'' = C], [U'' = U], [N'' = N ∪ F], [A''] the descendant override of
      D_step's own [A] ([call_aenv]), [A'''] pointwise equal to it,
      rp:typing's derivation ending at T-App's own outputs [N_o], [U_o], and
      the step data the step's own. *)
  Theorem ap_package Θ' S' M' r' :
    BasicStep DD FD Θ S M Eout (EApp fn locs vs) Θ' S' M' r' →
    Θ' = Θ ∧ S' = S ∧ M' = M ∧
    ∃ F A1 t5 B sd,
      (∀ x, x ∈ F ↔ OutFam DD (lty_loc t0) (lty_ty t0) x) ∧
      call_aenv (DD := DD) Θ (ac_A Ω) (lty_loc t0) = Some A1 ∧ AEnvEq B A1 ∧
      ac_N Ωo = ac_N Ω ∖ F ∧ ac_U Ωo = {[lty_loc t0]} ∪ ac_U Ω ∧ AEnvEq (ac_A Ωo) (ac_A Ω) ∧
      ClauseComplete t5 ∧ sd = dapp_sd (lty_loc t0) (lty_ty t0) (expr_binders r') ∧ DAppStepOf FD (EApp fn locs vs) r' sd ∧
      ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (EApp fn locs vs) t0 Ωo) Ntgt Utgt S M Θ S M r' Eout CHole sd
        (tc_S G) (tc_C G) A1 (ac_N Ω ∪ F) (ac_U Ω) B ∅ t5.
  Proof.
    intros Hst.
    pose proof ap_wf as Hwf. pose proof ap_log as Hlog. pose proof ap_sort as Hsort0. pose proof ap_swf as Hswf0.
    pose proof ap_frame as Hadq0. pose proof ap_agree as Hagr. pose proof ap_subject_adq as Hold.
    pose proof ap_coherent as Hcoh. pose proof ap_keyed as Hkey. pose proof ap_setup_rooted as Hap.
    pose proof (ap_fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hok.
    pose proof (ap_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
    pose proof (ap_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hdis.
    pose proof (ap_tgt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Htgt.
    pose proof (ap_boot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hboot.
    pose proof (ap_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [HMk _].
    pose proof (ap_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HcS.
    pose proof (ap_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvS.
    pose proof ap_node as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsb & _).
    destruct (ap_transport Θ' S' M' r' Hst) as (-> & -> & -> & ts & xs & e & sup & e1 & θ & ts0 & xs0 & ef0 & ks & fd & Nb &
      k & F & A1 & t5 & B & Hfl & Hpk & Hfr & Hθ & Hr' & HDs & Hfd & Hname & Hbody & Hvf & Hccf & Hτ & HF & HA1 & Hv5 &
      Hcc5 & Hc5 & HB).
    destruct (dapp_step_inv _ _ _ _ _ _ _ _ _ _ _ _ _ Hst)
      as (_ & _ & _ & ts' & xs' & e' & sup' & e1' & θ' & Hfl' & HSF & _ & _ & Hll & Hcons & _).
    destruct (FunctionLookup_unique _ _ _ _ _ _ _ _ Hfl Hfl') as (<- & <- & <-).
    (* the replacement state's store well-formedness *)
    pose proof (rep_storewf _ _ _ _ _ _ _ _ _ Hap A1 HA1 F HF) as Hswf.
    pose proof HvS as Happ. rewrite HDs in Happ.
    destruct G as [Γc Σc Cc], Ω as [Ac Nc Uc], Ωo as [Ac' Nc' Uc'].
    (* scope, binders and names; binder uniqueness *)
    assert (Hcore : ScopeDisc r' ∧ expr_binders r' = sup ∧
              (∀ n, n ∈ expr_names r' → sort_of n ≠ 2 → n ∈ sup ∨ n ∈ expr_names (EApp fn locs vs)) ∧
              SinglyBoundAgainst r' FD (b_atom b) (b_reg b) ∧ SinglyBoundAgainst (fill Eout r') FD (b_atom b) (b_reg b)).
    { subst r'.
      destruct (reduct_scope_core DD FD Θ S M Eout fn locs vs ts xs e sup e1 θ (b_atom b) (b_reg b) ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc
        t0 (MkAlCtx Ac' Nc' Uc') ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hagr Hfd Hname Hvf Hccf Hθ) as (_ & H1 & _ & H2 & H3).
      destruct (dapp_singly DD FD Θ S M Eout fn locs vs ts xs e sup e1 θ (b_atom b) (b_reg b) ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc
        t0 (MkAlCtx Ac' Nc' Uc') ks fd Nb [k] Hfl HSF Hll Hcons Hpk Hfr Happ Hsb Hok Hagr Hfd Hname Hvf Hccf Hθ Hboot) as [H4 H5].
      done. }
    destruct Hcore as (HSr & Hbr & Hnr & HSB1 & HSB2).
    (* the reduct's adequacy, read at every node of t₅ *)
    assert (Hred : ExprAdq DD Θ r').
    { pose proof (lem_annotations_coherent Hwf t5 Hv5 Hcc5) as Han. rewrite Hc5 in Han.
      destruct (Han Hcoh) as (_ & _ & Hall).
      pose proof (typed_adequate_names (FD := FD) Hwf t5 Hv5 Hcc5 Hall) as Hta. rewrite Hc5 in Hta. apply Hta. split.
      - intros R τ HR HL. destruct (Hnr (NRegion R) HR ltac:(done)) as [Hp|He].
        + exfalso. apply (pick_region Θ S M Eout _ FD sup Hpk _ R Hp eq_refl). by apply elem_of_dom; eexists.
        + destruct (ExprAdq_declared_lr (DD := DD) Θ _ Hold) as [HD _]. by apply (HD R τ He HL).
      - subst r'. rewrite (lr_reduct ts locs sup e e1 θ Hfr). rewrite <-Hbody.
        destruct Hadq0 as (_ & _ & _ & Hbodies & _). simpl in Hbodies. rewrite Forall_forall in Hbodies.
        exact (proj2 (ExprAdq_declared_lr (DD := DD) Θ _ (Hbodies fd Hfd))). }
    (* the replacement's static occurrences are D_step's, or L_out's atom *)
    assert (Hocc : ∀ a, StaticOcc (MkTyCtx Γc Σc Cc) (MkAlCtx A1 (Nc ∪ F) Uc) a →
              StaticOcc (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) a ∨ a = NAtom (loc_atom (lty_loc t0))).
    { intros a Ha. exact (static_replacement DD Θ _ Ac A1 Nc Uc F (lty_loc t0) (lty_ty t0) a HA1 HF Ha). }
    (* T-App's own outputs *)
    pose proof Happ as Happ'. apply adequacy_App in Happ' as (Hrule & _). simpl in Hrule.
    destruct Hrule as (_ & _ & _ & _ & _ & _ & Hlast & HT & HlN & _ & Hobs & Hoth & HAo & HNo & HUo).
    assert (Hlo : lty_loc t0 ∈ locs) by (by eapply elem_of_list_lookup_2).
    destruct (call_out_names fn locs vs (lty_loc t0) Hlo) as [HLe HRe].
    assert (HNc : Nc' = Nc ∖ F).
    { apply set_eq. intros x. rewrite HNo, elem_of_difference, HF. unfold OutFam. tauto. }
    assert (HUc : Uc' = {[lty_loc t0]} ∪ Uc) by (rewrite HUo; set_solver).
    assert (Hsole : ∀ πc, PathOf DD (lty_ty t0) πc → πc ≠ [] → ∀ Lx,
              MkLoc Lx (pos_extend (loc_pos (lty_loc t0)) πc) ∈ Nc → Lx = loc_atom (lty_loc t0)).
    { intros πc Hp Hne Lx HLx. exact (proj2 (proj2 (Hoth πc Hp Hne)) Lx HLx). }
    assert (Hpath : ∀ x, x ∈ Nc → PathsReg DD Θ (pos_region (loc_pos x)) (pos_path (loc_pos x))).
    { intros x Hx. destruct Hswf0 as (_ & _ & _ & Hnur & _). destruct (Hnur x Hx) as (c & Hcx & _).
      destruct (MRes_TyAt (DD := DD) (Θ := Θ) M x c HMk Hcx) as (τ' & (τR & HR & Ht) & _). exists τR.
      split; [done|]. by eapply TypeAt_PathOf. }
    assert (HΘ : ∀ R, is_Some (Ac !! R) → is_Some (Θ !! R)).
    { intros R [s0 Hs']. destruct Hadq0 as [Hcov _]. apply Hcov. simpl. left. do 3 right. left.
      exists R, s0. split; [done|by left]. }
    assert (HAc : AEnvEq Ac' Ac) by exact HAo.
    assert (HlM : NAtom (loc_atom (lty_loc t0)) ∈ menv_names M).
    { destruct Hswf0 as (_ & _ & _ & Hnur & _). destruct (Hnur _ HlN) as (c & Hc' & _).
      exact (proj1 (MDef_names DD Θ M _ (ex_intro _ c Hc'))). }
    do 3 (split; [done|]).
    exists F, A1, t5, B, (dapp_sd (lty_loc t0) (lty_ty t0) sup). simpl.
    split_and!; try done.
    { by rewrite Hbr. }
    { rewrite <-Hbr. rewrite HDs in HvS. exact (dapp_sd_linked DD FD ts0 xs0 ef0 Θ _ _ fn locs vs t0 _ ks r' HvS). }
    unfold ReductPackageAt. simpl. split_and!.
    - done.
    - apply ThetaExt_refl.
    - done.
    - rewrite Hc5, HNc, HUc. rewrite union_empty_r_L. by destruct t0.
    - intros x Hx. by apply not_elem_of_empty in Hx.
    - intros x _ Hx. by apply not_elem_of_nil in Hx.
    - rewrite union_empty_r_L. apply (discharge_replacement _ _ _ _ (lty_loc t0)); [exact Hdis| |exact Htgt].
      intros x Hx. apply HF in Hx as (πc & _ & ->). done.
    - apply (grounded_replace _ (MkAlCtx Ac Nc Uc) _ M Eout (EApp fn locs vs) r' FD Hgr).
      + intros a Hs' Ha. destruct (Hocc a Ha) as [Hh| ->]; [by left|by right].
      + intros a Ha Hs'. left. destruct Hswf0 as (Hcomp & _ & _ & Hnur & _). simpl in Hcomp, Hnur.
        by apply (call_names_menv DD FD Θ S M ts0 xs0 ef0 Γc Σc Cc Ac Nc Uc fn locs vs t0 (MkAlCtx Ac' Nc' Uc') ks Happ Hcomp Hnur a).
    - done.
    - split_and!; [done|done|exact Hswf|].
      apply (adequate_replace DD Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) _ (EApp fn locs vs) r' S M FD (Some b) Hadq0); [|done].
      intros R HR. by destruct (Hocc _ HR).
    - done.
    - done.
    - intros x le H1 H2. by rewrite H2 in H1.
    - intros q Hq. rewrite HNc in Hq.
      eapply dapp_agree_pending; eassumption.
    - intros R HR.
      eapply dapp_agree_roots; eassumption.
    - intros R f π a HR Hf. assert (Hen : AEnvOcc Ac (NAtom a) ∨ a = loc_atom (lty_loc t0)) by (eapply dapp_entry_names; eassumption).
      destruct Hen as [Hh| ->].
      + left. do 3 right. by left.
      + by right; left.
    - intros R HR. by apply not_elem_of_nil in HR.
    - intros q. assert (Hcc : ObsEq DD Θ B Ac' q ∨ (InConeProper DD Θ (loc_pos (lty_loc t0)) q ∧
          ObsAt DD Θ B q (OLoc (MkLoc (loc_atom (lty_loc t0)) q)))) by (eapply dapp_cone_clause; eassumption).
      destruct Hcc as [Hh|[Hc' Ho]].
      + by left.
      + right; right. by exists (lty_loc t0).
    - intros lout' DB [= <-] HDB _. simpl in HDB. rewrite HDs in HDB. injection HDB as <-.
      exists (MkEJ Θ (MkTyCtx Γc Σc Cc) (MkAlCtx Ac Nc Uc) (EApp fn locs vs) t0 (MkAlCtx Ac' Nc' Uc')). split; [done|].
      simpl. rewrite HNc.
      eapply dapp_cone_inv; eassumption.
    - intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. rewrite HDs in HDB. injection HDB as <-. injection HDB'' as <-.
      rewrite Hc5 in HcB. injection HcB as <-. eexists. split; [done|]. simpl. intros x.
      rewrite elem_of_union, HF. done.
    - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
    - assert (HL := dapp_local_aenv (DD := DD) (Θ := Θ)). edestruct HL as (L1 & L2 & L3 & L4); [exact HA1|exact HB|exact HAc|exact HLe|exact HRe|].
      split_and!.
      + intros x Hx. set_solver.
      + intros x Hx Hn. by apply Hn in Hx.
      + intros x Hx Hn. apply elem_of_union in Hx as [Hx|Hx]; [done|]. apply HF in Hx as (πc & _ & ->).
        split; [left; done|left; done].
      + intros x Hx Hn. by apply Hn in Hx.
      + intros x le H1 H2. by rewrite H2 in H1.
      + exact L1.
      + exact L2.
      + exact L3.
      + exact L4.
  Qed.
End ap.
