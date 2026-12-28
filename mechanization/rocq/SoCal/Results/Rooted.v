(** * def:rooted, cor:rooted-nursery-keyed, the rooted node, and the
    configuration's focused node as the [Q = ∅] instance

    Lean [DerivDefs.lean] ([Rooted], [LetDescends]), [Results/RootedKeyed.lean]
    ([cor_rooted_nursery_keyed]), [Results/RootNode.lean] ([Rooted.node]).

    - [RootedAt DD FD b M D_step D_root D₀ Q p]: def:rooted at explicit
      witnesses. rt:descent: [p] follows T-Let first premises from
      [D_root]'s root to [D₀] ([LetPath], [subtree_at]); rt:restrict:
      [D_step] the [Q]-restriction of [D₀] against [M]
      ([InertRestriction]); rt:discharged: [D_root] an expression derivation
      discharged outright; rt:binders: its subject singly bound against the
      declarations and the bootstrap data. [Rooted] hides the witnesses;
      [Rooted_iff] is the source's form, with [LetDescent].
    - [cor_rooted_nursery_keyed]: both inclusions, at [D_step]'s own input
      and output, and the observation-definedness consequence where the
      input allocation environment is of its sort.
    - [rooted_node]: what [D_root] gives at [D_step]: the selected node
      [D₀] and its address, the restricted tree and its validity, the
      root's components as [D_step]'s with [Q]'s keys restored, and store
      well-formedness carried from [D_step]'s components to the root's
      (lem:inert-restore) and back ([storewf_drop]).
    - [cfg_rooted]: at a configuration witness, every node selected along
      the evaluation context is rooted in the witness with [Q = ∅]; and
      [dapp_package_rooted]: the D-App package [dapp_package_cfg] is at
      such a node, with its step data the step's own ([DAppStepOf]).

    [dapp_package_rooted] is read at the configuration's witness only; the
    package at an arbitrary rooted [D_step], [Q ≠ ∅], is
    [SoCal.Results.PreservationAP.lem_preservation_ap]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Names Envs Results.Envs Resolve StoreView Traversal
  Deriv Results.Deriv Typing Results.Typing Coherent Admission Alloc StoreWF Results.StoreWF Results.AllocDomain
  Results.Coherent Results.Descent Results.CfgClause Results.UnkeyedPending Results.Restriction Results.InertRestore
  Package Results.DAppPackage Dynamic.

(** ** def:rooted *)

Definition RootedAt (DD : Decls) (FD : list FunDecl) (b : Boot) (M : MEnv) (Dstep Droot D0 : rtree TLabel)
    (Q : gset Region) (p : NodeAddr) : Prop :=
  LetPath Droot p ∧ subtree_at Droot p = Some D0 ∧
  InertRestriction DD FD Q M Dstep D0 ∧
  ∃ j, tconcl Droot = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) FD (b_atom b) (b_reg b).

Definition Rooted (DD : Decls) (FD : list FunDecl) (b : Boot) (M : MEnv) (Dstep Droot : rtree TLabel) : Prop :=
  ∃ D0 Q p, RootedAt DD FD b M Dstep Droot D0 Q p.

(** The source's form: some [D₀ ⪯_let D_root] and some finite [Q]. *)
Lemma Rooted_iff DD FD b M Dstep Droot :
  Rooted DD FD b M Dstep Droot ↔
  ∃ D0 Q, LetDescent D0 Droot ∧ InertRestriction DD FD Q M Dstep D0 ∧
    ∃ j, tconcl Droot = JExp j ∧ DischargedOutright j ∧ SinglyBoundAgainst (ej_e j) FD (b_atom b) (b_reg b).
Proof.
  split.
  - intros (D0 & Q & p & Hp & Hs & Hr & Hj). exists D0, Q. split_and!; [by exists p|done|done].
  - intros (D0 & Q & (p & Hp & Hs) & Hr & Hj). by exists D0, Q, p.
Qed.

(** ** A let-descendant reads the root's [Θ], typing context and input
    allocation context *)

Lemma letpath_inputs DD FD p : ∀ t d Θ G Ω e τ Ω',
  TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω e τ Ω') → LetPath t p → subtree_at t p = Some d →
  TValid DD FD d ∧ ∃ Ω0 e0 τ0 Ω0', tconcl d = JExp (MkEJ Θ G Ω0 e0 τ0 Ω0') ∧ AlCtxEq Ω0 Ω.
Proof.
  induction p as [|i p IH]; intros t d Θ G Ω e τ Ω' Hv Hc Hp Hs.
  - simpl in Hs. injection Hs as <-. split; [done|]. exists Ω, e, τ, Ω'. split; [done|]. split_and!; done.
  - destruct Hp as (-> & (mid & Hr) & k & Hk & Hp'). destruct t as [[r J] ks]. unfold tconcl in Hc.
    simpl in Hr, Hc, Hk. subst r J. simpl in Hs. rewrite Hk in Hs. simpl in Hs. destruct G as [Γ Σ C].
    destruct e as [| | |x t1 e1 e2| | |];
      try (apply TValid_adequacy in Hv as [Hrc _]; unfold RuleConcl in Hrc; simpl in Hrc; contradiction).
    apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & _ & H0 & _). simpl in Hk. injection Hk as <-.
    apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA & <- & <- & _).
    destruct (IH k0 d Θ (MkTyCtx Γ Σ C) (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) e1 t1 O0 Hv0 Hc0 Hp' Hs)
      as (Hvd & Ω0 & e0 & τ0 & Ω0' & Hcd & HΩ). split; [done|].
    exists Ω0, e0, τ0, Ω0'. split; [done|]. destruct HΩ as (H1 & H2 & H3). simpl in *.
    split_and!; [by etrans; [|symmetry; exact HA]|done|done].
Qed.

(** ** Store well-formedness across the removal and the restoration *)

Section storewf.
  Context (DD : Decls) (Θ : Theta).

  Lemma observe_drop_loc Q A R π E : Observe DD Θ (a_drop Q A) R π (OLoc E) → Observe DD Θ A R π (OLoc E).
  Proof.
    intros (τR & HR & Hp & [[_ ?]|(f & L & Hf & HL & Ho)]); [done|]. exists τR. split_and!; [done|done|].
    right. exists f, L. split_and!; [|done|done]. rewrite a_drop_lookup in Hf. by destruct (decide (R ∈ Q)).
  Qed.

  (** Removing keys: every clause reading the allocation environment loses
      instances only. *)
  Theorem storewf_drop Σ C A N U M S Q :
    StoreWF DD Θ Σ C A N U M S → StoreWF DD Θ Σ C (a_drop Q A) N U M S.
  Proof.
    intros (H1 & H2 & (Hu & He) & H4 & H5 & H6 & H7 & (Hc1 & Hc2 & Hc3) & H9 & H10 & H11 & H12 & H13 & H14).
    assert (Ho : ∀ R π E, Observe DD Θ (a_drop Q A) R π (OLoc E) → Observe DD Θ A R π (OLoc E)).
    { intros R π E. apply observe_drop_loc. }
    split_and!; try done.
    - split.
      + intros R HR. apply Hu. rewrite a_drop_lookup in HR. by destruct (decide (R ∈ Q)).
      + intros R π E HO. exact (He R π E (Ho _ _ _ HO)).
    - split_and!; [done|done|]. intros R π E HO. exact (Hc3 R π E (Ho _ _ _ HO)).
    - intros R π E x cx cE HO. apply (H9 R π E x cx cE), Ho, HO.
    - intros R π E x HO. apply (H12 R π E x), Ho, HO.
    - intros R π E lx HO. apply (H13 R π E lx), Ho, HO.
  Qed.
End storewf.

Section rooted.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** The rooted node *)

  (** What [D_root] gives at a rooted [D_step]: the selected node, the
      restricted tree, and the root's components as [D_step]'s with [Q]'s
      keys restored. *)
  Theorem rooted_node b M Dstep Droot D0 Q p :
    TValid DD FD Droot → ClauseComplete Droot → RootedAt DD FD b M Dstep Droot D0 Q p →
    ∃ Θ G Ωr er τr Ωr' Ω0 e0 τ0 Ω0' Ω Ω',
      tconcl Droot = JExp (MkEJ Θ G Ωr er τr Ωr') ∧
      DischargedOutright (MkEJ Θ G Ωr er τr Ωr') ∧ SinglyBoundAgainst er FD (b_atom b) (b_reg b) ∧
      (* the selected node, on the let descent *)
      LetPath Droot p ∧ subtree_at Droot p = Some D0 ∧ TValid DD FD D0 ∧ ClauseComplete D0 ∧
      tconcl D0 = JExp (MkEJ Θ G Ω0 e0 τ0 Ω0') ∧ AlCtxEq Ω0 Ωr ∧
      (* the restricted tree *)
      rtree_rel LabelEq Dstep (rs_tree Q D0) ∧ TValid DD FD Dstep ∧ ClauseComplete Dstep ∧
      tconcl Dstep = JExp (MkEJ Θ G Ω e0 τ0 Ω') ∧ AlCtxEq Ω (rs_al Q Ω0) ∧ AlCtxEq Ω' (rs_al Q Ω0') ∧
      (* the restored components *)
      (∀ R, R ∈ Q → ac_A Ω !! R = None ∧ ac_A Ωr !! R = Some Unstarted ∧ Unresolved DD Θ M R) ∧
      AEnvEq (a_restore Q (ac_A Ω)) (ac_A Ωr) ∧ ac_N Ω = ac_N Ωr ∧ ac_U Ω = ac_U Ωr ∧
      (∀ S, StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S →
         StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ωr) (ac_N Ωr) (ac_U Ωr) M S) ∧
      (∀ S, StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ωr) (ac_N Ωr) (ac_U Ωr) M S →
         StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S).
  Proof.
    intros Hv Hcc (Hp & Hs & Hr & [[Θ G Ωr er τr Ωr'] (Hc & Hdis & Hsb)]).
    destruct (letpath_inputs DD FD p Droot D0 Θ G Ωr er τr Ωr' Hv Hc Hp Hs) as (Hv0 & Ω0 & e0 & τ0 & Ω0' & Hc0 & HΩ0).
    pose proof (restriction_root Q M Dstep D0 Hr) as Hroot. rewrite Hc0 in Hroot.
    destruct (tconcl Dstep) as [[Θ1 G1 Ω e1 t1 Ω']| | |] eqn:Hcs; try done.
    destruct Hroot as (H1 & H2 & HΩ & H4 & H5 & HΩ'). cbn in H1, H2, H4, H5, HΩ, HΩ'. subst Θ1 G1 e1 t1.
    pose proof Hr as (_ & _ & HQ & Hrel). rewrite Hc0 in HQ.
    assert (Hcc0 : ClauseComplete D0) by (by eapply ClauseComplete_subtree).
    assert (HQA : ∀ R, R ∈ Q → ac_A Ω0 !! R = Some Unstarted) by (intros R HR; by destruct (HQ R HR) as [((? & _) & _) _]).
    destruct HΩ as (HA & HN & HU). unfold rs_al in HA, HN, HU. cbn [ac_A ac_N ac_U] in HA, HN, HU.
    destruct HΩ0 as (HA0 & HN0 & HU0).
    assert (Hres : AEnvEq (a_restore Q (ac_A Ω)) (ac_A Ωr)).
    { etrans; [by apply a_restore_eq|exact HA0]. }
    assert (HQn : ∀ R, R ∈ Q → ac_A Ω !! R = None).
    { intros R HR. specialize (HA R). rewrite a_drop_in in HA by done. by destruct (ac_A Ω !! R). }
    exists Θ, G, Ωr, er, τr, Ωr', Ω0, e0, τ0, Ω0', Ω, Ω'. split_and!; try done.
    - by eapply restriction_valid.
    - by eapply restriction_cc.
    - intros R HR. split_and!; [by apply HQn| |by destruct (HQ R HR)].
      apply (proj1 (AEnvEq_unstarted _ _ R HA0)). by apply HQA.
    - by rewrite HN, HN0.
    - by rewrite HU, HU0.
    - intros S Hw. rewrite <-HN0, <-HU0, <-HN, <-HU. eapply StoreWF_proper; [exact Hres|].
      apply inert_restore_storewf; [done|done|]. intros R HR Lx π _. by destruct (HQ R HR) as [_ Hu].
    - intros S Hw. rewrite HN, HU, HN0, HU0. eapply StoreWF_proper; [symmetry; exact HA|].
      apply storewf_drop. eapply StoreWF_proper; [symmetry; exact HA0|exact Hw].
  Qed.

  (** ** cor:rooted-nursery-keyed *)

  Theorem cor_rooted_nursery_keyed b M Dstep Droot Θ G Ω e τ Ω' :
    WfDecl DD → TValid DD FD Droot → ClauseComplete Droot → Rooted DD FD b M Dstep Droot →
    tconcl Dstep = JExp (MkEJ Θ G Ω e τ Ω') →
    (∀ x, x ∈ ac_N Ω → is_Some (ac_A Ω !! pos_region (loc_pos x))) ∧
    (∀ x, x ∈ ac_N Ω' → is_Some (ac_A Ω' !! pos_region (loc_pos x))) ∧
    (AOfSort DD Θ (ac_A Ω) → ∀ x, x ∈ ac_N Ω ∨ x ∈ ac_N Ω' →
       PathsReg DD Θ (pos_region (loc_pos x)) (pos_path (loc_pos x)) →
       (∃ o, Observe DD Θ (ac_A Ω) (pos_region (loc_pos x)) (pos_path (loc_pos x)) o) ∧
       (∃ o, Observe DD Θ (ac_A Ω') (pos_region (loc_pos x)) (pos_path (loc_pos x)) o)).
  Proof.
    intros _ Hv Hcc (D0 & Q & p & Hrt) Hcs.
    destruct (rooted_node b M Dstep Droot D0 Q p Hv Hcc Hrt) as
      (Θ1 & G1 & Ωr & er & τr & Ωr' & Ω0 & e0 & τ0 & Ω0' & Ω1 & Ω1' & Hc & Hdis & _ & _ & _ & Hv0 & Hcc0 & Hc0 & HΩ0 &
       _ & Hvs & Hccs & Hcs' & HΩ & HΩ' & HQ & _ & HNe & _ & _ & _).
    rewrite Hcs in Hcs'. injection Hcs' as <- <- <- <- <- <-.
    pose proof Hrt as (_ & _ & (_ & _ & HQi & _) & _). rewrite Hc0 in HQi.
    (* the root's own input pending regions are keyed *)
    assert (Hroot := cor_unkeyed_not_settled (DD := DD) (FD := FD) Droot Θ G Ωr er τr Ωr' Hv Hcc Hc Hdis).
    assert (Hin : ∀ x, x ∈ ac_N Ω → is_Some (ac_A Ω !! pos_region (loc_pos x))).
    { intros x Hx. assert (Hxr : x ∈ ac_N Ωr) by (by rewrite <-HNe).
      assert (HRQ : pos_region (loc_pos x) ∉ Q).
      { intros HRQ. destruct (HQi _ HRQ) as [((_ & HN0 & _) & _) _]. apply (HN0 x); [|done].
        destruct HΩ0 as (_ & HN0' & _). rewrite HN0'. done. }
      destruct HΩ as (HA & _). eapply keyed_eq; [symmetry; exact HA|]. unfold rs_al. cbn [ac_A].
      rewrite a_drop_out by done. destruct HΩ0 as (HA0 & _). eapply keyed_eq; [symmetry; exact HA0|]. by apply Hroot. }
    assert (Hout : ∀ x, x ∈ ac_N Ω' → is_Some (ac_A Ω' !! pos_region (loc_pos x))).
    { apply (unkeyed_keyed (DD := DD) (FD := FD) Dstep Hvs Hccs (ac_A Ω) (ac_N Ω)); try (by rewrite Hcs). done. }
    split_and!; [done|done|]. intros Hsort x Hx Hpath.
    assert (Hdom : dom (ac_A Ω') = dom (ac_A Ω)).
    { apply (lem_aenv_domain_grows (DD := DD) (FD := FD) Dstep); try done; by rewrite Hcs. }
    assert (Hsort' : AOfSort DD Θ (ac_A Ω')).
    { pose proof (output_aofsort (DD := DD) (FD := FD) Dstep Hvs Hccs) as Ho. rewrite Hcs in Ho. exact (Ho Hsort). }
    assert (Hk : is_Some (ac_A Ω !! pos_region (loc_pos x)) ∧ is_Some (ac_A Ω' !! pos_region (loc_pos x))).
    { destruct Hx as [Hx|Hx].
      - split; [by apply Hin|]. eapply keyed_dom; [exact Hdom|by apply Hin].
      - split; [|by apply Hout]. eapply keyed_dom; [symmetry; exact Hdom|by apply Hout]. }
    split; apply obs_defined; try done; apply Hk.
  Qed.

  (** ** The configuration's focused node: the [Q = ∅] instance *)

  Lemma restriction_empty M D : TValid DD FD D → (∃ j, tconcl D = JExp j) → InertRestriction DD FD ∅ M D D.
  Proof. intros Hv Hj. split_and!; [done|done| |]; [intros R HR; set_solver|symmetry; apply rs_tree_empty]. Qed.

  (** Every node of a configuration witness selected along an evaluation
      context is rooted in the witness, with [D₀ = D_step] and [Q = ∅]. *)
  Theorem cfg_rooted b Θ S M e τ t G Ω l Ω' E e0 :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' → e = fill E e0 →
    ∃ k, subtree_at t (ctx_addr E) = Some k ∧ RootedAt DD FD b M k t k ∅ (ctx_addr E).
  Proof.
    intros Hw ->. pose proof Hw as (_ & Hv & Hc & Hdis & Hsb & _).
    destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω e0 (MkLTy τ l) Ω' Hv Hc)
      as (k & Ω0 & t0 & Ω0' & Hk & Hvk & Hck & _ & Hp).
    exists k. split; [done|]. split_and!; [done|done| |].
    - apply restriction_empty; [done|by eexists].
    - exists (MkEJ Θ G Ω (fill E e0) (MkLTy τ l) Ω'). split_and!; done.
  Qed.
End rooted.

(** ** D-App's step data, linked to the step *)

(** The step data of a D-App contraction of [EApp fn locs vs] to [r']: the
    call's output location [locs[|vs|]], the result type of the scheme
    [Function(fn)] names, and the reduct's binders as the supply. Every
    component is read off the redex, the declarations and the reduct; none
    is chosen. *)
Definition DAppStepOf (FD : list FunDecl) (r : Expr) (r' : Expr) (sd : StepData) : Prop :=
  ∃ fn locs vs ts xs ef lout, r = EApp fn locs vs ∧ FunctionLookup FD fn ts xs ef ∧
    locs !! length vs = Some lout ∧ sd = dapp_sd lout (lty_ty (sch_res ts)) (expr_binders r').

(** It determines the step data. *)
Lemma DAppStepOf_unique FD r r' sd1 sd2 : DAppStepOf FD r r' sd1 → DAppStepOf FD r r' sd2 → sd1 = sd2.
Proof.
  intros (fn & locs & vs & ts & xs & ef & lout & -> & (fd & Hfd & Hn & Hts & _ & _ & Hu) & Hl & ->)
         (fn' & locs' & vs' & ts' & xs' & ef' & lout' & [= <- <- <-] & (fd' & Hfd' & Hn' & Hts' & _ & _ & _) & Hl' & ->).
  rewrite Hl in Hl'. injection Hl' as <-. assert (fd' = fd) as -> by (apply Hu; [done|congruence]).
  by rewrite <-Hts, <-Hts'.
Qed.

(** The step data [dapp_package_cfg] reads at the focused T-App node is
    the step's own. *)
Lemma dapp_sd_linked DD FD ts xs ef Θ G Ω0 fn locs vs t0 Ωc ks r' :
  TValid DD FD (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks) →
  DAppStepOf FD (EApp fn locs vs) r' (dapp_sd (lty_loc t0) (lty_ty t0) (expr_binders r')).
Proof.
  destruct G as [Γ Σ C], Ω0 as [A N U], Ωc as [A' N' U'].
  intros (Hr & _)%adequacy_App. simpl in Hr. destruct Hr as (Hf & _ & _ & _ & _ & Hty & Hl & _).
  exists fn, locs, vs, ts, xs, ef, (lty_loc t0). split_and!; [done|done|done|]. by rewrite Hty.
Qed.

(** The configuration-facing package [dapp_package_cfg], read through the rooted machinery:
    [D_step] is rooted in the configuration witness with [Q = ∅], at the
    evaluation context's address, and the package's step data is the
    step's own. *)
Theorem dapp_package_rooted DD FD b Θ S M E fn locs vs τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τr →
  BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ t G Ω l Ω' Dstep J sd,
    CfgWFAt DD FD b Θ S M (fill E (EApp fn locs vs)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ tconcl Dstep = JExp J ∧
    RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    DAppStepOf FD (EApp fn locs vs) r' sd ∧
    ReductPackage DD FD b Dstep J (ac_N Ω') (ac_U Ω') S M Θ S M r' E CHole sd.
Proof.
  intros Hcfg Hst.
  destruct (dapp_package_cfg DD FD b Θ S M E fn locs vs τr Θ' S' M' r' Hcfg Hst)
    as (-> & -> & -> & t & G & Ω & l & Ω' & ts0 & xs0 & ef0 & ks & Ω0 & t0 & Ωc & F & A1 & t5 & B & sup &
        Hw & Hs & _ & _ & _ & _ & _ & Hsup & _ & _ & _ & Hpkg).
  split_and!; [done|done|done|].
  set (Dstep := RNode (MkTLabel (RApp ts0 xs0 ef0) (JExp (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc))) ks).
  exists t, G, Ω, l, Ω', Dstep, (MkEJ Θ G Ω0 (EApp fn locs vs) t0 Ωc), (dapp_sd (lty_loc t0) (lty_ty t0) sup).
  pose proof Hw as (_ & Hv & _).
  assert (Hvs : TValid DD FD Dstep) by (by eapply TValid_subtree).
  split_and!; [done|done|done| | |].
  - destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω l Ω' E (EApp fn locs vs) Hw eq_refl) as (k & Hk & Hr).
    rewrite Hs in Hk. injection Hk as <-. exact Hr.
  - rewrite <-Hsup. exact (dapp_sd_linked DD FD ts0 xs0 ef0 Θ G Ω0 fn locs vs t0 Ωc ks r' Hvs).
  - eexists _, _, _, _, _, _, _, _. exact Hpkg.
Qed.
