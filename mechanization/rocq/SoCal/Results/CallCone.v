(** * cor:call-cone-agreement (continuation agreement on a call's descendant set)

    TeX: [main-fragments/results/cor-call-cone-agreement.tex] (+
    [.proof.tex]). Lean: [cor_call_cone_agreement] ([CallCone.lean]).

    - [cor_call_cone_agreement : ∀ DD FD, CallConeAgreement DD FD]: the
      definition [Results.LEReconcile.CallConeAgreement], unchanged, proved
      outright. Its two halves come from [Results.ConeBlock.cone_main] at
      [D₂] (read at the T-Let's [Θ], [A_•] the T-App node's own input):
      every [q ∈ MustAgree(D₂) ∩ 𝒞°] has [A_•(q) = L_out^q], and [π₀ ≠ []]
      wherever such a [q] exists (so at [π₀ = []] the intersection is
      empty).
    - One region typing (the proof's first paragraph): where [Θ] does not
      type [R'_out], [𝒞°] is empty at [Θ] and both halves hold outright;
      otherwise the call's [Θ] extends [Θ] ([theta_grows]) and agrees with
      it there, so the call's [TyAt] and [A_•(ρ_out) = L_out^{ρ_out}] are
      read at [Θ].
    - Binder exclusion: no [letloc] of [D₂] binds [L_out]'s atom
      ([binds_binder]: such a [letloc]'s atom is a binder of [e₂];
      [app_out_name]: the output atom occurs in [e₁], standing in the
      call's location vector; [le_scope_cont]: def:singlybound's
      main-expression scope keeps [e₂]'s binders out of [e₁]).
    - [⊢wfdecl] is a hypothesis of the definition and is not used
      (lem:trace-last-write is not needed, see [Results.ConeBlock]).
    - [le_transport_cont_nc]: [Results.LEReconcile.le_transport_cont]
      with its [CallConeAgreement] premise discharged; same conclusion.

    Constructive: the only case split besides [Results.ConeBlock]'s is on
    the option [Θ !! R'_out]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces StoreWF Results.StoreWF Alloc Effects KeyImage
  Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv Results.LSBridge
  Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge Results.PreservationDC
  Results.Rooted Results.Restriction Results.InertRestore Results.InertWeaken Results.BinderScope Results.Descent
  Results.Inversion Results.AllocDomain Results.Effects Results.Alloc Results.TraceDom Results.Transport
  Results.Weaken Results.CfgClause Results.TransportDefs Results.PreservationLV Results.LEScope Results.LECarry
  Results.StepMeta Results.PackageFocus Results.LERemoval Results.LELinked Results.ReductNames Results.LEWeaken
  Results.LEValue Results.LERestore Results.LEReconcile Results.Cursor Results.Traces Flow Results.Flow
  Results.OutputAtoms Results.Nursery Results.ClaimFlow Results.ConeBlock.

(** ** Binder exclusion *)

(** def:singlybound's main-expression scope at [let x = e₁ in e₂]: an atom
    or region a binder of [e₂] takes does not occur in [e₁]. *)
Lemma le_scope_cont FD Lb Rb x t1 e1 e2 n :
  SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb → n ∈ expr_binders e2 → sort_of n ≠ 2 → n ∉ expr_names e1.
Proof.
  intros (_ & _ & Hm & _) Hn Hs. destruct (binders_sites e2 n Hn Hs) as (bd & o & Hsite).
  assert (Hout : n ∉ (NVar x :: lty_names t1 ++ expr_names e1) ++ o ++ []).
  { apply (Hm n bd). cbn [sites]. apply elem_of_app. right. apply elem_of_site_out. by exists (n, bd, o). }
  intros Hn1. apply Hout. apply elem_of_app. left. apply elem_of_cons. right. apply elem_of_app. by right.
Qed.

Lemma letloc_bind_subj lab L ρ : letloc_bind lab = Some (L, ρ) →
  ∃ l le e0, jsubj (lconcl lab) = Some (SExp (ELetLoc l le e0)) ∧ loc_atom l = L.
Proof.
  unfold letloc_bind. destruct (is_letloc_rule (lrule lab)); [|done].
  destruct (lconcl lab) as [j| | |]; try done. destruct (ej_e j) as [| | | |l le e0| |] eqn:E; try done.
  intros [= <- _]. exists l, le, e0. split; [simpl; by rewrite E|done].
Qed.

Section exclusion.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A [letloc] of a derivation binds a binder of its subject. *)
  Lemma binds_binder t e L : TValid DD FD t → (∃ j, tconcl t = JExp j ∧ ej_e j = e) → BindsIn t L →
    NAtom L ∈ expr_binders e ∧ sort_of (NAtom L) ≠ 2.
  Proof.
    intros Hv (j & Hj & <-) (p & lab & ρ & Hl & Hlb).
    destruct (letloc_bind_subj lab L ρ Hlb) as (l & le & e0 & Hs & <-).
    destruct (desc_subject p t lab (SExp (ej_e j)) _ Hv ltac:(by rewrite Hj) ltac:(by rewrite Hj) Hl Hs)
      as (_ & Hb & _).
    pose proof (letloc_binder_binders l le e0) as Hlb'. apply scope_elem_of_ar in Hlb' as [Hn Hs'].
    split; [by apply Hb|done].
  Qed.

  (** A T-App node's output atom occurs in the subject of every derivation
      it stands in. *)
  Lemma app_out_name t e a K jK : TValid DD FD t → (∃ j, tconcl t = JExp j ∧ ej_e j = e) →
    subtree_at t a = Some K → rule_name (lrule (rlabel K)) = NAppR → tconcl K = JExp jK →
    NAtom (loc_atom (lty_loc (ej_t jK))) ∈ expr_names e.
  Proof.
    intros Hv (j & Hj & <-) HK Hn HjK.
    assert (Hl : label_at t a = Some (rlabel K)) by (unfold label_at; by rewrite HK).
    pose proof (TValid_subtree _ _ _ Hv HK) as HvK.
    destruct K as [[r JK] ksK]. unfold tconcl in HjK. simpl in HjK, Hn, Hl. subst JK.
    destruct r; try discriminate. apply TValid_RuleConcl in HvK. unfold RuleConcl in HvK. simpl in HvK.
    destruct jK as [ΘK [ΓK ΣK CK] [AK NK UK] eK tK [AK' NK' UK']]. simpl in HvK.
    destruct eK as [|f locs args| | | | |]; try done.
    destruct HvK as (_ & _ & _ & _ & _ & _ & Hlo & _).
    destruct (desc_subject a t _ (SExp (ej_e j)) (SExp (EApp f locs args)) Hv ltac:(by rewrite Hj)
      ltac:(by rewrite Hj) Hl eq_refl) as (Hnm & _ & _).
    apply Hnm, own_names_sub. simpl. right. apply (mjoin_fmap_elem _ _ _ (lty_loc tK)); [by eapply elem_of_list_lookup_2|].
    by left.
  Qed.
End exclusion.

(** ** cor:call-cone-agreement *)

Theorem cor_call_cone_agreement DD FD : CallConeAgreement DD FD.
Proof.
  intros _ mid Θ G Ω x t1 e1 e2 τ Ωo D1 D2 Lb Rb Hv Hcc Hsb a K jK j2 HK HKr HjK Hj2 Hinv.
  destruct G as [Γ Σ C]. pose proof Hv as Hv'.
  apply adequacy_Let in Hv' as (k0 & k1 & [= <- <-] & Hv1 & Hv2 & H0 & H1).
  pose proof (ExpPrem_theta _ _ _ _ _ _ _ _ _ H0) as HΘ1. pose proof (ExpPrem_theta _ _ _ _ _ _ _ _ _ H1) as HΘ2.
  apply ExpPrem_inv in H0 as (G1 & A1 & N1 & U1 & O1 & Hc1 & _).
  apply ExpPrem_inv in H1 as (G2 & A2 & N2 & U2 & O2 & Hc2 & _).
  (* the call's own premises, at its own Θ *)
  assert (Hlab : label_at D1 a = Some (rlabel K)) by (unfold label_at; by rewrite HK).
  pose proof (TValid_subtree _ _ _ Hv1 HK) as HvK.
  assert (HΘK : Θ ⊆ ej_theta jK).
  { pose proof (theta_grows (DD := DD) (FD := FD) D1 a (rlabel K) Hv1 ltac:(by rewrite Hc1) Hlab) as Hs.
    rewrite Hc1 in Hs. unfold tconcl in HjK. rewrite HjK in Hs. done. }
  assert (HK' : ∃ τK, TyAt DD (ej_theta jK) (loc_pos (lty_loc (ej_t jK))) τK ∧
    ObsAt DD (ej_theta jK) (ac_A (ej_in jK)) (loc_pos (lty_loc (ej_t jK))) (OLoc (lty_loc (ej_t jK)))).
  { destruct K as [[r JK] ksK]. unfold tconcl in HjK. simpl in HjK, HKr. subst JK.
    destruct r; try discriminate. apply TValid_RuleConcl in HvK. unfold RuleConcl in HvK. simpl in HvK.
    destruct jK as [ΘK [ΓK ΣK CK] [AK NK UK] eK tK [AK' NK' UK']]. simpl in HvK |- *.
    destruct eK as [|f locs args| | | | |]; try done.
    destruct HvK as (_ & _ & _ & _ & _ & _ & _ & HT & _ & _ & HO & _). by exists (lty_ty tK). }
  destruct HK' as (τK & (τR' & HΘK' & HT) & HO).
  (* binder exclusion: no letloc of D₂ binds the output atom *)
  assert (Hb : ¬ BindsIn D2 (loc_atom (lty_loc (ej_t jK)))).
  { intros HB. destruct (binds_binder D2 e2 _ Hv2 ltac:(rewrite Hc2; by eexists) HB) as [Hn Hs].
    apply (le_scope_cont FD Lb Rb x t1 e1 e2 _ Hsb Hn Hs).
    exact (app_out_name D1 e1 a K jK Hv1 ltac:(rewrite Hc1; by eexists) HK HKr HjK). }
  (* one region typing at the output's region *)
  destruct (Θ !! pos_region (loc_pos (lty_loc (ej_t jK)))) as [τR|] eqn:HΘR.
  2:{ split; [intros q _ [[_ (τ' & Hτ' & _)] _]; congruence|intros _ q _ [[_ (τ' & Hτ' & _)] _]; congruence]. }
  assert (τR' = τR) as -> by (pose proof (lookup_weaken _ _ _ _ HΘR HΘK); congruence).
  assert (HAb : obs_at DD Θ (ac_A (ej_in jK)) (loc_pos (lty_loc (ej_t jK))) = Some (OLoc (lty_loc (ej_t jK)))).
  { rewrite (obs_theta_agree Θ (ej_theta jK)); [by apply obs_at_spec|]. by rewrite HΘR, HΘK'. }
  assert (He2 : IsExpOrPat (tconcl D2)) by (by rewrite Hc2).
  pose proof (cone_main (FD := FD) Θ (lty_loc (ej_t jK)) (ac_A (ej_in jK)) τR _ HΘR HT HAb D2 Hv2
    (ClauseComplete_child _ _ 1 D2 Hcc eq_refl) He2 (ac_A (ej_in j2)) (ac_N (ej_in j2))
    ltac:(by rewrite Hj2) ltac:(by rewrite Hj2) ltac:(by rewrite HΘ2) Hb Hinv) as Hmain.
  split.
  - intros q HM HP. apply obs_at_spec. exact (proj2 (Hmain q HM HP)).
  - intros Hπ q HM HP. exact (proj1 (Hmain q HM HP) Hπ).
Qed.

(** ** lem:preservation-le's carried continuation, without the corollary's premise *)

Corollary le_transport_cont_nc {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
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
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun Hs'''.
  exact (le_transport_cont H Hm HD1 Hc1 Hpkg He1 Hfun Hs''' (λ _ _, cor_call_cone_agreement DD FD)).
Qed.
