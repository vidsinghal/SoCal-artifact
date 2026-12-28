(** * lem:preservation-lr at a general rooted D_step

    Lean [Results/PreservationLR.lean] ([lem_preservation_lr],
    [lem_preservation_lr_package]).

    The contract is [PresHyps] (lem:preservation-lv's), at a D_step deriving
    [letregion R : τ in e], rooted in a D_root of [E_out[letregion R : τ in e]]
    through an explicit D₀, a finite inert set [Q] and an address. [Γ] is
    arbitrary and [Q] may be nonempty. No configuration is assumed. [Q] is
    the rooted restriction set. It is kept apart from the singleton [{R}]
    that the typing strengthens off ([lem_strengthen_region_fin]),
    which is finite, so no excluded middle is read.

    The step is the actual D-LetRegion contraction: its fresh region [R_f]
    and its exact lexical reduct [region_rename R R_f e]. The reduct is
    lem:subst-reg's textual image [rg_expr (rrepl R R_f) e]
    ([SoCal.Results.LRBridge.lr_textual]: the redex's binder discipline
    puts [R] on no binder of [e]).

    - [lr_inversion]: T-LetRegion, with its body premise at [Θ[R ↦ τ]], its
      input [A[R ↦ φ]], and its rule data [A₂], [U₂], the body's outputs.
    - [lr_typing_used] ([R] occurs in [e]): lem:subst-reg on the body
      ([R_f] fresh for every node: [tree_regions], [theta_fresh_nodes]),
      then strengthening off [{R}] to [Θ'' = Θ[R_f ↦ τ]]. The input is
      [A[R_f ↦ φ]]. The outputs are [A₂ρ], [N_oρ], and [U_oρ ∪ 𝒱], where
      [𝒱] is the body's members at [R], renamed to [R_f].
    - [lr_typing_unused] ([R] does not occur in [e]): strengthening the body
      off [{R}] to [Θ], then lem:world-weaken to [Θ'']. The input is [A]
      itself, the outputs are the redex's own, and [𝒱 = ∅]
      (by the consumable census [u_census]). A key [R_f ↦ φ] would be
      grounded in nothing (the [lrA] reading).
    - [lem_preservation_lr]: the complete package at D_step's own subject
      and components against the target pair.
    - [lem_preservation_lr_package]: the existential form.
    - [cfg_lr_hyps], [lr_package_cfg]: at a configuration whose focus is a
      D-LetRegion redex, the [Q = ∅] instance. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Rename Results.Rename Results.Adequacy StoreWF Results.StoreWF Alloc Resolve Results.Resolve Results.CfgClause
  Results.Descent Results.Inversion Results.StepReady Results.ReductSingly Results.DAppCfg Results.DAppReduct Package
  Results.DAppPackage Results.Restriction Results.InertRestore Results.Rooted Results.UnkeyedPending
  Results.PendingPaths Results.TsFacts Results.ApRooted Prepare Results.Prepare Results.PendingOut
  Results.PreservationLV KeyImage Results.KeyImage RegionMap Results.RegionMap Results.RegionEquiv
  Results.SubstReg Results.RegionSupport Results.StrengthenRegion Results.StrengthenMasks Results.WorldWeaken
  Results.EnvInConfig Results.LRCensus Results.LRBridge Results.ScopeTransport Results.ReductAdequacy
  Results.ReductScope.

(** ** Inversion at the redex *)

Theorem lr_inversion DD FD Dstep Θ G A N U R τ e τ̂ Ao No Uo :
  TValid DD FD Dstep → tconcl Dstep = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τ e) τ̂ (MkAlCtx Ao No Uo)) →
  ∃ A2 U2 k Ab Ob,
    Dstep = RNode (MkTLabel (RLetRegion A2 U2) (JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τ e) τ̂ (MkAlCtx Ao No Uo)))) [k] ∧
    TValid DD FD k ∧ tconcl k = JExp (MkEJ (<[R := τ]> Θ) G (MkAlCtx Ab N U) e τ̂ Ob) ∧
    A !! R = None ∧ AEnvEq Ab (<[R := Unstarted]> A) ∧ AEnvEq (ac_A Ob) A2 ∧ ac_N Ob = No ∧ ac_U Ob = U2 ∧
    Θ !! R = None ∧ FreshCtx (NRegion R) G (MkAlCtx A N U) ∧ R ≠ pos_region (loc_pos (lty_loc τ̂)) ∧
    (∀ x, x ∈ No → pos_region (loc_pos x) ≠ R) ∧
    (∀ x, x ∈ U2 → pos_region (loc_pos x) = R → pos_path (loc_pos x) = []) ∧
    AEnvEq Ao (a_remove A2 R) ∧ Uo = filter (λ x, pos_region (loc_pos x) ≠ R) U2.
Proof.
  intros Hv Hc. destruct (tinv_letregion (DD := DD) (FD := FD) Dstep Θ G A N U R τ e τ̂ Ao No Uo Hv Hc)
    as (A2 & U2 & k & -> & Hr & Hvk & Hp).
  apply ExpPrem_inv in Hp as (G' & Ab & Nb & Ub & Ob & Hck & <- & HA & <- & <- & HO & HNo & HUo).
  apply insert_cases in HA as [HRn HAb].
  destruct Hr as (HΘR & Hfr & Hres & HNo' & HU2 & HAo & HUo').
  exists A2, U2, k, Ab, Ob. by split_and!.
Qed.

(** ** The additional output consumable set *)

(** [𝒱]: the body's consumable members at [R], renamed to [R_f]. *)
Definition lr_V (R Rf : Region) (U2 : LocSet) : LocSet :=
  rg_locset (rrepl R Rf) (filter (λ x, pos_region (loc_pos x) = R) U2).

Lemma elem_of_lr_V R Rf U2 x :
  x ∈ lr_V R Rf U2 ↔ ∃ y, y ∈ U2 ∧ pos_region (loc_pos y) = R ∧ x = MkLoc (loc_atom y) (MkPos Rf (pos_path (loc_pos y))).
Proof.
  unfold lr_V, rg_locset. rewrite elem_of_map. setoid_rewrite elem_of_filter. split.
  - intros (y & -> & HR & Hy). exists y. split_and!; [done|done|]. destruct y as [a [Ry π]]. simpl in *. subst.
    unfold rg_loc, rg_pos. simpl. by rewrite rrepl_self.
  - intros (y & Hy & HR & ->). exists y. split; [|done]. destruct y as [a [Ry π]]. simpl in *. subst.
    unfold rg_loc, rg_pos. simpl. by rewrite rrepl_self.
Qed.

(** The renamed output set splits at [R_f]: the members off [R], fixed,
    and [𝒱]. *)
Lemma rg_U2_split R Rf U2 :
  R ≠ Rf →
  rg_locset (rrepl R Rf) U2 = rg_locset (rrepl R Rf) (filter (λ x, pos_region (loc_pos x) ≠ R) U2) ∪ lr_V R Rf U2.
Proof.
  intros Hne. unfold lr_V, rg_locset. apply set_eq. intros x. rewrite elem_of_union, !elem_of_map.
  setoid_rewrite elem_of_filter. split.
  - intros (y & -> & Hy). destruct (decide (pos_region (loc_pos y) = R)); [right|left]; by exists y.
  - intros [(y & -> & _ & Hy)|(y & -> & _ & Hy)]; by exists y.
Qed.

(** ** Facts the two branches share *)

Section shared.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma fresh_ctx_loc R X x :
    Fresh (NRegion R) (locset_names X) → x ∈ X → pos_region (loc_pos x) ≠ R.
  Proof.
    intros Hf Hx HR. apply Hf. apply elem_of_locset_names. exists x. split; [done|].
    unfold loc_names, pos_names. rewrite HR. set_solver.
  Qed.

  (** No component of the inputs names [R]. *)
  Lemma fresh_ctx_static R G Ω : FreshCtx (NRegion R) G Ω → ¬ StaticOcc G Ω (NRegion R).
  Proof. intros (H1 & H2 & H3 & H4 & H5 & H6) [H|[H|[H|[H|[H|H]]]]]; by eauto. Qed.

  Lemma fresh_ctx_static0 R G Ω : FreshCtx (NRegion R) G Ω → ¬ StaticOcc G (MkAlCtx ∅ ∅ ∅) (NRegion R).
  Proof.
    intros H Ho. apply (fresh_ctx_static R G Ω H).
    destruct Ho as [Ho|[Ho|[Ho|[(R' & s & Hl & _)|[Ho|Ho]]]]]; [by left|by right; left|by right; right; left| | |];
      simpl in *; [by rewrite lookup_empty in Hl| |]; apply elem_of_locset_names in Ho as (? & Hx & _); set_solver.
  Qed.

  (** A location set not naming [R_f] holds nothing at it. *)
  Lemma fresh_set_loc Rf X x : ¬ (NRegion Rf ∈ locset_names X) → x ∈ X → pos_region (loc_pos x) ≠ Rf.
  Proof.
    intros Hf Hx HR. apply Hf. apply elem_of_locset_names. exists x. split; [done|].
    unfold loc_names, pos_names. rewrite HR. set_solver.
  Qed.
End shared.

(** The body's derivation is fresh for [R_f], at every node. *)
Lemma lr_body_fresh DD FD Θ G A N U R τ e τ̂ Rf k Ab Ob :
  Θ !! Rf = None → R ≠ Rf → NRegion Rf ∉ expr_names e → ¬ StaticOcc G (MkAlCtx A N U) (NRegion Rf) →
  NRegion Rf ∉ fundecls_names FD →
  TValid DD FD k → ClauseComplete k → tconcl k = JExp (MkEJ (<[R := τ]> Θ) G (MkAlCtx Ab N U) e τ̂ Ob) →
  AEnvEq Ab (<[R := Unstarted]> A) → DerivFresh (NRegion Rf) k.
Proof.
  intros HΘf HRRf Hef HSf HFDf Hvk Hcck Hck HAb.
  assert (Hno : ∀ p lab, label_at k p = Some lab → ¬ LabNOcc lab (NRegion Rf)).
  { intros p lab Hl Ho. pose proof (tree_regions (DD := DD) (FD := FD) k Hvk Hcck ltac:(by rewrite Hck) p lab Rf Hl Ho)
      as Hin. rewrite Hck in Hin. simpl in Hin. destruct Hin as [Hin|[Hin|Hin]]; [by apply Hef|apply HSf|done].
    destruct Hin as [H|[H|[H|[H|[H|H]]]]]; [by left|by right; left|by right; right; left| |by do 4 right; left|by do 5 right].
    do 3 right. left. apply (AEnvOcc_proper _ _ _ HAb) in H as (R' & s & HR' & [[= <-]|Hs]).
    - rewrite lookup_insert_ne in HR' by done. exists Rf, s. by split; [|left].
    - destruct (decide (R' = R)) as [->|Hne]; [rewrite lookup_insert in HR'; injection HR' as <-; done|].
      rewrite lookup_insert_ne in HR' by done. exists R', s. by split; [|right]. }
  intros p lab Hl. split; [by apply (Hno p lab)|]. intros R' [= <-].
  refine (theta_fresh_nodes DD FD Rf k Hvk Hno _ p lab Hl). rewrite Hck. simpl.
  by rewrite lookup_insert_ne.
Qed.

(** ** Typing of the exact reduct, where [R] occurs in [e] *)

Section used.
  Context (DD : Decls) (FD : list FunDecl).
  Context (Dstep : rtree TLabel) (Θ : Theta) (G : TyCtx) (A : AEnv) (N U : LocSet) (R : Region) (τ : Ty) (e : Expr).
  Context (τ̂ : LTy) (Ao : AEnv) (No Uo : LocSet) (Rf : Region).
  Context (Hv : TValid DD FD Dstep) (Hcc : ClauseComplete Dstep).
  Context (Hc : tconcl Dstep = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τ e) τ̂ (MkAlCtx Ao No Uo))).
  Context (HΘf : Θ !! Rf = None) (Hef : NRegion Rf ∉ expr_names (ELetRegion R τ e)).
  Context (HSf : ¬ StaticOcc G (MkAlCtx A N U) (NRegion Rf)) (HFDf : NRegion Rf ∉ fundecls_names FD).

  Local Notation h := (rrepl R Rf).
  Local Notation Θ'' := (<[Rf := τ]> Θ).

  Lemma lr_RRf : R ≠ Rf.
  Proof. intros ->. apply Hef. by left. Qed.

  Lemma lr_ef : NRegion Rf ∉ expr_names e.
  Proof. intros H. apply Hef. by right. Qed.

  Lemma lr_A_Rf : A !! Rf = None.
  Proof.
    destruct (A !! Rf) as [s|] eqn:E; [|done]. exfalso. apply HSf. do 3 right. left. exists Rf, s. by split; [|left].
  Qed.

  Theorem lr_typing_used :
    NRegion R ∈ expr_names e →
    ∃ A2 U2, lrule (rlabel Dstep) = RLetRegion A2 U2 ∧
      AEnvEq Ao (a_remove A2 R) ∧ Uo = filter (λ x, pos_region (loc_pos x) ≠ R) U2 ∧
      A2 !! Rf = None ∧ is_Some (A2 !! R) ∧
      Typing DD FD (JExp (MkEJ Θ'' G (MkAlCtx (<[Rf := Unstarted]> A) N U) (rg_expr h e) (rg_lty h τ̂)
        (MkAlCtx (rg_aenv h A2) (rg_locset h No) (rg_locset h Uo ∪ lr_V R Rf U2)))).
  Proof.
    intros HRe.
    destruct (lr_inversion DD FD Dstep Θ G A N U R τ e τ̂ Ao No Uo Hv Hc)
      as (A2 & U2 & k & Ab & Ob & HDs & Hvk & Hck & HAR & HAb & HOb & HNo & HUo & HΘR & Hfr & Hres & HNo' & HU2 & HAo & HUo').
    assert (Hcck : ClauseComplete k) by (rewrite HDs in Hcc; by eapply (ClauseComplete_child _ _ 0 k Hcc)).
    pose proof lr_RRf as HRRf.
    pose proof (lr_body_fresh DD FD Θ G A N U R τ e τ̂ Rf k Ab Ob HΘf HRRf lr_ef HSf HFDf Hvk Hcck Hck HAb) as Hf.
    (* the domains: the body's input keys [A]'s regions and [R]; so its output *)
    assert (HAbRf : Ab !! Rf = None).
    { specialize (HAb Rf). rewrite lookup_insert_ne in HAb by done. rewrite lr_A_Rf in HAb.
      destruct (Ab !! Rf); [done|done]. }
    assert (Hdom : dom (ac_A Ob) = dom Ab).
    { apply (lem_aenv_domain_grows (DD := DD) (FD := FD) k); [done|done|by rewrite Hck|by rewrite Hck]. }
    assert (HObRf : ac_A Ob !! Rf = None) by (apply not_elem_of_dom; rewrite Hdom; by apply not_elem_of_dom).
    assert (HA2Rf : A2 !! Rf = None).
    { specialize (HOb Rf). rewrite HObRf in HOb. destruct (A2 !! Rf); [done|done]. }
    assert (HA2R : is_Some (A2 !! R)).
    { assert (HObR : is_Some (ac_A Ob !! R)).
      { apply elem_of_dom. rewrite Hdom. apply elem_of_dom. specialize (HAb R). rewrite lookup_insert in HAb.
        destruct (Ab !! R); [by eexists|done]. }
      destruct HObR as [s Hs]. specialize (HOb R). rewrite Hs in HOb. destruct (A2 !! R); [by eexists|done]. }
    exists A2, U2. split_and!; [by rewrite HDs|done|done|done|done|].
    (* lem:subst-reg on the body *)
    destruct (lem_subst_reg DD FD R Rf k (<[R := τ]> Θ) G (MkAlCtx Ab N U) e τ̂ Ob Hvk Hck Hf HFDf)
      as [Hv1 Hc1]; [rewrite lookup_insert_ne by done; exact HΘf|].
    assert (Hth : theta_ext R Rf (<[R := τ]> Θ) = <[Rf := τ]> (<[R := τ]> Θ)) by (unfold theta_ext; by rewrite lookup_insert).
    rewrite Hth in Hc1.
    assert (HG : rg_tyctx h G = G) by (apply rg_tyctx_fix; by apply (fresh_ctx_static0 R G (MkAlCtx A N U))).
    rewrite HG in Hc1.
    (* strengthening off [{R}], to [Θ''] *)
    destruct (lem_strengthen_region_fin DD FD {[R]} (subst_reg_tree R Rf k) (<[Rf := τ]> (<[R := τ]> Θ)) Θ'' G
      (rg_alctx h (MkAlCtx Ab N U)) (rg_expr h e) (rg_lty h τ̂) (rg_alctx h Ob) Hv1 Hc1) as [Hv2 Hc2].
    - intros R' HR'. apply elem_of_singleton in HR' as ->. rewrite (proj1 (names_map h)).
      intros Hin. apply rg_name_in in Hin as [[_ Hn]|[[= Hn] _]]; [done|done].
    - intros l Hl. destruct Hfr as (_ & HΣ & _). intros HR. apply elem_of_singleton in HR.
      by apply (fresh_ctx_loc R (tc_S G) l HΣ Hl).
    - intros R' HR'. apply not_elem_of_singleton in HR'.
      destruct (decide (R' = Rf)) as [->|Hne]; [by rewrite !lookup_insert|].
      rewrite !lookup_insert_ne; [done|done|by intros ->|done].
    - pose proof (tree_Typing (DD := DD) (FD := FD) _ Hv2) as HT. rewrite Hc2 in HT.
      apply (Typing_proper (DD := DD) (FD := FD) _ HT). destruct Hfr as (HΓ & HΣ & HC & HAf & HN & HUf).
      unfold JudgEq, EJEq, AlCtxEq, o_mask, rg_alctx. simpl. split_and!; [done|done| | | |done|done| | |].
      + (* the input allocation environment: [A[R_f ↦ φ]] *)
        intros R'. pose proof (a_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) (rg_aenv h Ab) R') as [H1 H2].
        destruct (decide (R' = R)) as [->|HR'].
        * rewrite H1 by set_solver. rewrite lookup_insert_ne by done. by rewrite HAR.
        * rewrite H2 by set_solver. rewrite (rg_aenv_swp R Rf Ab HAbRf).
          destruct (decide (R' = Rf)) as [->|HRf].
          -- rewrite rg_aenv_swp_Rf, lookup_insert. pose proof (HAb R) as HR. by rewrite lookup_insert in HR.
          -- rewrite rg_aenv_swp_other by done. pose proof (HAb R') as HR.
             rewrite !lookup_insert_ne in HR |- * by done. done.
      + simpl. apply rg_locset_fix. intros Hn. by apply HN.
      + simpl. apply set_eq. intros x. rewrite (u_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) _ x).
        rewrite rg_locset_fix by (intros Hn; by apply HUf). split; [by intros [? _]|].
        intros Hx. split; [done|]. intros HR. apply elem_of_singleton in HR.
        by apply (fresh_ctx_loc R U x HUf Hx).
      + (* the output allocation environment: [A₂ρ] *)
        intros R'. pose proof (a_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) (rg_aenv h (ac_A Ob)) R') as [H1 H2].
        rewrite (rg_aenv_swp R Rf A2 HA2Rf).
        destruct (decide (R' = R)) as [->|HR'].
        * rewrite H1 by set_solver. rewrite rg_aenv_swp_R, HA2Rf. done.
        * rewrite H2 by set_solver. rewrite (rg_aenv_swp R Rf (ac_A Ob) HObRf).
          by apply (rg_aenv_proper (σ := rswp R Rf)).
      + simpl. by rewrite HNo.
      + simpl. rewrite HUo, HUo'. apply set_eq. intros x.
        rewrite (u_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) _ x), <-rg_U2_split by done.
        split; [by intros [? _]|]. intros Hx. split; [done|]. intros HR. apply elem_of_singleton in HR.
        unfold rg_locset in Hx. apply elem_of_map in Hx as (y & -> & _). simpl in HR.
        unfold rrepl in HR. case_decide; congruence.
  Qed.
End used.

(** ** Typing of the exact reduct, where [R] does not occur in [e] *)

Section unused.
  Context (DD : Decls) (FD : list FunDecl).
  Context (Dstep : rtree TLabel) (Θ : Theta) (G : TyCtx) (A : AEnv) (N U : LocSet) (R : Region) (τ : Ty) (e : Expr).
  Context (τ̂ : LTy) (Ao : AEnv) (No Uo : LocSet) (Rf : Region).
  Context (Hv : TValid DD FD Dstep) (Hcc : ClauseComplete Dstep).
  Context (Hc : tconcl Dstep = JExp (MkEJ Θ G (MkAlCtx A N U) (ELetRegion R τ e) τ̂ (MkAlCtx Ao No Uo))).
  Context (HΘf : Θ !! Rf = None) (Hef : NRegion Rf ∉ expr_names (ELetRegion R τ e)).

  Local Notation h := (rrepl R Rf).
  Local Notation Θ'' := (<[Rf := τ]> Θ).

  Theorem lr_typing_unused :
    NRegion R ∉ expr_names e →
    ∃ A2 U2, lrule (rlabel Dstep) = RLetRegion A2 U2 ∧
      AEnvEq Ao (a_remove A2 R) ∧ Uo = filter (λ x, pos_region (loc_pos x) ≠ R) U2 ∧ lr_V R Rf U2 = ∅ ∧
      rg_expr h e = e ∧ rg_lty h τ̂ = τ̂ ∧ rg_locset h No = No ∧ rg_locset h Uo = Uo ∧
      Typing DD FD (JExp (MkEJ Θ'' G (MkAlCtx A N U) (rg_expr h e) (rg_lty h τ̂)
        (MkAlCtx Ao (rg_locset h No) (rg_locset h Uo ∪ lr_V R Rf U2)))).
  Proof.
    intros HRe.
    destruct (lr_inversion DD FD Dstep Θ G A N U R τ e τ̂ Ao No Uo Hv Hc)
      as (A2 & U2 & k & Ab & Ob & HDs & Hvk & Hck & HAR & HAb & HOb & HNo & HUo & HΘR & Hfr & Hres & HNo' & HU2 & HAo & HUo').
    assert (Hcck : ClauseComplete k) by (rewrite HDs in Hcc; by eapply (ClauseComplete_child _ _ 0 k Hcc)).
    pose proof Hfr as (HΓ & HΣ & HC & HAf & HN & HUf).
    (* 𝒱 is empty: the body's members at [R] would be input members or name [R] in [e] *)
    assert (HV : lr_V R Rf U2 = ∅).
    { apply set_eq. intros x. rewrite elem_of_lr_V. split; [|set_solver]. intros (y & Hy & HyR & _).
      rewrite <-HUo in Hy. destruct (u_census (DD := DD) (FD := FD) k _ _ _ _ _ _ Hvk Hcck Hck y Hy) as [Hin|[_ Hr]].
      - simpl in Hin. exfalso. by apply (fresh_ctx_loc R U y HUf Hin).
      - exfalso. apply HRe. by rewrite <-HyR. }
    assert (He : rg_expr h e = e) by (by apply rg_expr_fix).
    assert (Ht : rg_lty h τ̂ = τ̂).
    { apply rg_lty_fix. unfold lty_names, loc_names, pos_names. intros Hin.
      apply elem_of_cons in Hin as [Hin|Hin]; [done|]. apply elem_of_list_singleton in Hin. injection Hin as Hin.
      by apply Hres. }
    assert (HNoF : rg_locset h No = No).
    { apply rg_locset_fix. intros (x & Hx & Hn)%elem_of_locset_names. apply (HNo' x Hx).
      unfold loc_names, pos_names in Hn. set_solver. }
    assert (HUoF : rg_locset h Uo = Uo).
    { apply rg_locset_fix. intros (x & Hx & Hn)%elem_of_locset_names. rewrite HUo' in Hx.
      apply elem_of_filter in Hx as [Hx _]. apply Hx. unfold loc_names, pos_names in Hn. set_solver. }
    exists A2, U2. split_and!; try done; [by rewrite HDs|].
    (* strengthening the body off [{R}], to [Θ] *)
    destruct (lem_strengthen_region_fin DD FD {[R]} k (<[R := τ]> Θ) Θ G (MkAlCtx Ab N U) e τ̂ Ob Hvk Hck) as [Hv2 Hc2].
    - intros R' HR'. by apply elem_of_singleton in HR' as ->.
    - intros l Hl HR. apply elem_of_singleton in HR. by apply (fresh_ctx_loc R (tc_S G) l HΣ Hl).
    - intros R' HR'. apply not_elem_of_singleton in HR'. by rewrite lookup_insert_ne.
    - (* lem:world-weaken to [Θ''] *)
      destruct (lem_world_weaken DD FD _ Θ Θ'' G _ e τ̂ _ Hv2 Hc2) as (Hv3 & Hc3 & _).
      + intros R' τ' HR'. rewrite lookup_insert_ne; [done|]. intros ->. congruence.
      + intros R' HR' [τ' HR'']. destruct (decide (R' = Rf)) as [->|Hne];
          [|rewrite lookup_insert_ne in HR'' by congruence; congruence].
        intros Hb. apply Hef. right. by apply expr_binders_names.
      + pose proof (tree_Typing (DD := DD) (FD := FD) _ Hv3) as HT. rewrite Hc3 in HT.
        apply (Typing_proper (DD := DD) (FD := FD) _ HT). rewrite He, Ht, HNoF, HUoF, HV, union_empty_r_L.
        unfold JudgEq, EJEq, AlCtxEq, o_mask. simpl. split_and!; [done|done| |done| |done|done| | |].
        * intros R'. pose proof (a_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) Ab R') as [H1 H2].
          destruct (decide (R' = R)) as [->|HR'].
          -- rewrite H1 by set_solver. by rewrite HAR.
          -- rewrite H2 by set_solver. specialize (HAb R'). by rewrite lookup_insert_ne in HAb.
        * apply set_eq. intros x. rewrite (u_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) _ x). split; [by intros [? _]|].
          intros Hx. split; [done|]. intros HR. apply elem_of_singleton in HR.
          by apply (fresh_ctx_loc R U x HUf Hx).
        * intros R'. pose proof (a_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) (ac_A Ob) R') as [H1 H2].
          specialize (HAo R'). unfold a_remove in HAo. destruct (decide (R' = R)) as [->|HR'].
          -- rewrite H1 by set_solver. rewrite lookup_delete in HAo. by destruct (Ao !! R).
          -- rewrite H2 by set_solver. rewrite lookup_delete_ne in HAo by done. specialize (HOb R').
             eapply opt_rel_trans; [exact HOb|]. by apply opt_rel_sym.
        * by rewrite HNo.
        * rewrite HUo, HUo'. apply set_eq. intros x. rewrite (u_mask_spec (λ R0, R0 ∈ ({[R]} : gset Region)) _ x), elem_of_filter.
          rewrite elem_of_singleton. tauto.
  Qed.
End unused.

(** ** Helpers for the package *)

Lemma rg_names_fix R Rf (l : list Name) : NRegion R ∉ l → rg_name (rrepl R Rf) <$> l = l.
Proof.
  induction l as [|n l IH]; [done|]. intros Hn. rewrite fmap_cons, rg_name_fix, IH; [done|set_solver|set_solver].
Qed.

Lemma Observe_rel DD Θ A1 A2 R π o :
  opt_rel AStateEq (A1 !! R) (A2 !! R) → Observe DD Θ A1 R π o → Observe DD Θ A2 R π o.
Proof.
  intros Hr (τR & HΘ & Hp & [[Ha ->]|(f & L & Ha & Hf & ->)]); exists τR; split_and!; try done;
    rewrite Ha in Hr; destruct (A2 !! R) as [[|g]|] eqn:E; simpl in Hr; try done.
  - by left.
  - right. exists g, L. split_and!; [done| |done]. by rewrite <-(Hr π).
Qed.

Lemma ObsEq_of_rel DD Θ A1 A2 q : opt_rel AStateEq (A1 !! pos_region q) (A2 !! pos_region q) → ObsEq DD Θ A1 A2 q.
Proof. intros H o. unfold ObsAt. split; apply Observe_rel; [done|by apply opt_rel_sym]. Qed.

Lemma Observe_none DD Θ A R π o : A !! R = None → ¬ Observe DD Θ A R π o.
Proof. intros H (τR & _ & _ & [[Ha _]|(f & L & Ha & _)]); congruence. Qed.

Lemma AOfSort_insert_phi DD Θ A R : AOfSort DD Θ A → AOfSort DD Θ (<[R := Unstarted]> A).
Proof.
  intros H R' f Hf. destruct (decide (R' = R)) as [->|Hne]; [by rewrite lookup_insert in Hf|].
  rewrite lookup_insert_ne in Hf by congruence. by apply H.
Qed.

(** An allocation environment of its sort at [Θ₁], with no key [R_f], under
    the transposition, at a [Θ₂] typing [R_f] as [Θ₁] types [R] and agreeing
    elsewhere. *)
Lemma AOfSort_swp DD Θ1 Θ2 R Rf A :
  AOfSort DD Θ1 A → A !! Rf = None → Θ2 !! Rf = Θ1 !! R → (∀ R', R' ≠ R → R' ≠ Rf → Θ2 !! R' = Θ1 !! R') →
  AOfSort DD Θ2 (rg_aenv (rswp R Rf) A).
Proof.
  intros H HRf HΘRf HΘ R' f Hf. destruct (decide (R' = Rf)) as [->|H1].
  - rewrite rg_aenv_swp_Rf in Hf. rewrite HΘRf. by apply H.
  - destruct (decide (R' = R)) as [->|H2].
    + rewrite rg_aenv_swp_R, HRf in Hf. done.
    + rewrite rg_aenv_swp_other in Hf by done. rewrite HΘ by done. by apply H.
Qed.

(** Containment at the reduct: [A''] gains at most a key the reduct names. *)
Lemma grounded_lr G Ω A'' M Eout R τ e e'' FD :
  Grounded G Ω M (fill Eout (ELetRegion R τ e)) FD → ¬ StaticOcc G Ω (NRegion R) →
  (∀ a, AEnvOcc A'' a → AEnvOcc (ac_A Ω) a ∨ a ∈ expr_names e'') →
  (∀ a, a ∈ expr_names e → a ≠ NRegion R → a ∈ expr_names e'') →
  Grounded G (MkAlCtx A'' (ac_N Ω) (ac_U Ω)) M (fill Eout e'') FD.
Proof.
  intros Hgr HR HA He a Hs Ho.
  assert (Hfill : a ∈ expr_names e'' → a ∈ menv_names M ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Hn. apply elem_of_app. right. apply elem_of_app. left. by apply expr_names_fill. }
  assert (Hold : StaticOcc G Ω a → a ∈ menv_names M ++ expr_names (fill Eout e'') ++ fundecls_names FD).
  { intros Ho'. pose proof (Hgr a Hs Ho') as Hin. rewrite !elem_of_app in Hin |- *.
    destruct Hin as [Hin|[Hin|Hin]]; [by left| |by right; right].
    apply (fill_names_inv Eout _ e'') in Hin as [Hin|Hin]; [by right; left|].
    cbn [expr_names] in Hin. apply elem_of_cons in Hin as [->|Hin]; [by exfalso|].
    destruct (decide (a = NRegion R)) as [->|Hne]; [by exfalso|].
    right; left. apply expr_names_fill. by apply He. }
  destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; simpl in Ho.
  - apply Hold. by left.
  - apply Hold. by right; left.
  - apply Hold. by right; right; left.
  - destruct (HA a Ho) as [Ho'|Hn]; [apply Hold; do 3 right; by left|by apply Hfill].
  - apply Hold. by do 4 right; left.
  - apply Hold. by do 5 right.
Qed.

(** Adequacy at the reduct: a new region of its frame is typed and declared. *)
Lemma adequate_lr DD Θ G Ω Ω'' e e'' S M FD b :
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD b) →
  (∀ R, StaticOcc G Ω'' (NRegion R) → StaticOcc G Ω (NRegion R) ∨ ∃ τ, Θ !! R = Some τ ∧ Declared DD τ) →
  ExprAdq DD Θ e'' → Adequate DD Θ (judg_frame G Ω'' None (Some e'') S M FD b).
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10) Hocc He. simpl in *. split_and!; try done.
  - intros R [HR|HR]; [destruct (Hocc R HR) as [H|(τ & Hτ & _)]; [apply H1; by left|by eexists]|apply H1; by right].
  - by constructor.
  - intros R [HR|HR]; [destruct (Hocc R HR) as [H|(τ & Hτ & Hd)]; [apply H9; by left|by exists τ]|apply H9; by right].
Qed.

(** ** lem:preservation-lr *)

Theorem lem_preservation_lr DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω R τ e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetRegion R τ e) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetRegion R τ e) Θ' S' M' r' →
  ∃ Rf A2 U2 A''' D'',
    (* the actual step: its fresh region, its post-state, its exact lexical reduct *)
    FreshForTransition Θ S M Eout (ELetRegion R τ e) FD (NRegion Rf) ∧
    Θ' = <[Rf := τ]> Θ ∧ S' = S ∧ M' = M ∧ r' = region_rename R Rf e ∧
    (* the bridge to the textual renaming *)
    r' = rg_expr (rrepl R Rf) e ∧
    (* the step's own data *)
    LetRegionStepOf Θ Θ' (ELetRegion R τ e) r' (lr_sd R Rf) ∧
    (* T-LetRegion's rule data, the body's outputs *)
    lrule (rlabel Dstep) = RLetRegion A2 U2 ∧
    A''' = (if decide (NRegion R ∈ expr_names e) then rg_aenv (rrepl R Rf) A2 else ac_A Ωo) ∧
    (* 𝒱: at R_f's root, on atoms of the subject; empty where R does not occur *)
    (∀ x, x ∈ lr_V R Rf U2 →
       pos_region (loc_pos x) = Rf ∧ pos_path (loc_pos x) = [] ∧ NAtom (loc_atom x) ∈ expr_names e) ∧
    (NRegion R ∉ expr_names e → lr_V R Rf U2 = ∅) ∧
    (* the sorts *)
    AOfSort DD Θ' (lrA (ac_A Ω) R Rf e) ∧ AOfSort DD Θ' A''' ∧ MWF DD Θ' M ∧
    (* def:reduct-package *)
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (ELetRegion R τ e) τ̂ Ωo) Ntgt Utgt S M Θ' S M r' Eout CHole
      (lr_sd R Rf) (tc_S G) (tc_C G) (lrA (ac_A Ω) R Rf e) (ac_N Ω) (ac_U Ω) A''' (lr_V R Rf U2) D''.
Proof.
  intros H Hst.
  pose proof (ph_wf H) as Hwf. pose proof (ph_swf H) as Hswf. pose proof (ph_frame H) as Hadq.
  destruct (ph_rooted_facts H) as (Hcc & HsA & HsAo & Hk1 & Hk2 & Hdom).
  pose proof (ph_out_paths H) as Hpaths.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hdis.
  pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hinv.
  pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HMs.
  destruct (LetRegionStepOf_step DD FD Θ S M Eout R τ e Θ' S' M' r' Hst) as (Rf & Hfr & -> & -> & -> & Hr' & Hsd).
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo].
  (* the fresh region *)
  assert (HΘf : Θ !! Rf = None) by (apply not_elem_of_dom; by apply (proj2 Hfr)).
  assert (Hef : NRegion Rf ∉ expr_names (ELetRegion R τ e)) by exact (fresh_redex _ _ _ _ _ _ _ Hfr).
  pose proof (proj1 (FreshTr_parts S M _ FD _) (proj1 Hfr)) as (_ & HMf & _ & HFDf).
  assert (HSf : ¬ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) (NRegion Rf)).
  { apply (lem_env_in_config _ _ S M _ FD _ Hgr); [done|exact (proj1 Hfr)]. }
  assert (HRRf : R ≠ Rf) by (intros ->; apply Hef; by left).
  assert (Hef' : NRegion Rf ∉ expr_names e) by (intros Hn; apply Hef; by right).
  assert (HARf : A !! Rf = None).
  { destruct (A !! Rf) as [s|] eqn:E; [|done]. exfalso. apply HSf. do 3 right. left. exists Rf, s. by split; [|left]. }
  assert (Hext : ThetaExt Θ (<[Rf := τ]> Θ)).
  { intros R' τ' HR'. rewrite lookup_insert_ne; [done|]. intros ->. congruence. }
  pose proof (lr_textual R τ e Rf FD _ _ Hsb) as Htext.
  (* T-LetRegion *)
  destruct (lr_inversion DD FD Dstep Θ _ A N U R τ e τ̂ Ao No Uo Hv Hc)
    as (A2 & U2 & k & Ab & Ob & HDs & Hvk & Hck & HAR & HAb & HOb & HNo & HUo & HΘR & Hfrc & Hres & HNo' & HU2 & HAo & HUo').
  assert (Hcck : ClauseComplete k) by (rewrite HDs in Hcc; by eapply (ClauseComplete_child _ _ 0 k Hcc)).
  pose proof Hfrc as (HΓR & HΣR & HCR & HAR' & HNR & HUR).
  (* what the renaming fixes *)
  assert (HΣf : rg_locset (rrepl R Rf) Σ = Σ) by (apply rg_locset_fix; intros Hn; by apply HΣR).
  assert (HCf : rg_cenv (rrepl R Rf) C = C) by (apply rg_cenv_fix; intros Hn; by apply HCR).
  assert (HNf : rg_locset (rrepl R Rf) N = N) by (apply rg_locset_fix; intros Hn; by apply HNR).
  assert (HUf : rg_locset (rrepl R Rf) U = U) by (apply rg_locset_fix; intros Hn; by apply HUR).
  assert (HAf : rg_aenv (rrepl R Rf) A = A) by (apply rg_aenv_fix; exact HAR').
  assert (HAoR : Ao !! R = None).
  { specialize (HAo R). unfold a_remove in HAo. rewrite lookup_delete in HAo. by destruct (Ao !! R). }
  assert (HAof : rg_aenv (rrepl R Rf) Ao = Ao).
  { apply rg_aenv_fix. intros (R' & s & HR' & [[= <-]|Hs]); [congruence|]. destruct s as [|f]; [done|].
    by destruct Hs as (π & L & _ & ?). }
  assert (HNof : rg_locset (rrepl R Rf) No = No).
  { apply rg_locset_fix. intros (x & Hx & HxR)%region_locset. by apply (HNo' x Hx). }
  assert (HUof : rg_locset (rrepl R Rf) Uo = Uo).
  { apply rg_locset_fix. intros (x & Hx & HxR)%region_locset. rewrite HUo' in Hx.
    apply elem_of_filter in Hx as [Hx _]. by apply Hx. }
  assert (Htf : rg_lty (rrepl R Rf) τ̂ = τ̂).
  { apply rg_lty_fix. unfold lty_names. intros Hin%region_loc_names. by apply Hres. }
  (* the body's environments hold nothing at R_f *)
  assert (HAbRf : Ab !! Rf = None).
  { specialize (HAb Rf). rewrite lookup_insert_ne, HARf in HAb by done. by destruct (Ab !! Rf). }
  assert (Hdomk : dom (ac_A Ob) = dom Ab).
  { apply (lem_aenv_domain_grows (DD := DD) (FD := FD) k); [done|done|by rewrite Hck|by rewrite Hck]. }
  assert (HObRf : ac_A Ob !! Rf = None) by (apply not_elem_of_dom; rewrite Hdomk; by apply not_elem_of_dom).
  assert (HA2Rf : A2 !! Rf = None) by (specialize (HOb Rf); rewrite HObRf in HOb; by destruct (A2 !! Rf)).
  assert (HAoRf : Ao !! Rf = None) by (apply not_elem_of_dom; simpl in Hdom; rewrite Hdom; by apply not_elem_of_dom).
  pose proof (lr_body_fresh DD FD Θ (MkTyCtx Γ Σ C) A N U R τ e τ̂ Rf k Ab Ob HΘf HRRf Hef' HSf HFDf Hvk Hcck Hck HAb)
    as Hbf.
  assert (HOout : ¬ OutOcc Ob (NRegion Rf)).
  { intros Ho. destruct k as [labk ks]. destruct (Hbf [] labk eq_refl) as [Hn _]. apply Hn. left.
    change (lconcl labk) with (tconcl (RNode labk ks)). rewrite Hck. simpl. by do 3 right. }
  assert (HNoRf : ∀ x, x ∈ No → pos_region (loc_pos x) ≠ Rf).
  { intros x Hx HxRf. apply HOout. right. left. rewrite HNo. apply region_locset. by exists x. }
  assert (HUoRf : ∀ x, x ∈ Uo → pos_region (loc_pos x) ≠ Rf).
  { intros x Hx HxRf. apply HOout. right. right. rewrite HUo. apply region_locset. exists x. split; [|done].
    rewrite HUo' in Hx. by apply elem_of_filter in Hx as [_ Hx]. }
  (* 𝒱 *)
  assert (HV : ∀ x, x ∈ lr_V R Rf U2 →
    pos_region (loc_pos x) = Rf ∧ pos_path (loc_pos x) = [] ∧ NAtom (loc_atom x) ∈ expr_names e).
  { intros x Hx. apply elem_of_lr_V in Hx as (y & Hy & HyR & ->). simpl. split_and!; [done|by apply HU2|].
    rewrite <-HUo in Hy. destruct (u_census (DD := DD) (FD := FD) k _ _ _ _ _ _ Hvk Hcck Hck y Hy) as [Hin|[Ha _]];
      [|done]. exfalso. by apply (fresh_ctx_loc R U y HUR Hin). }
  (* the redex's adequacy, at its body *)
  pose proof (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq) as Hea.
  destruct Hea as (_ & Hdecl & Hea).
  (* the two occurrence branches *)
  assert (Hcore : ∃ A''', A''' = (if decide (NRegion R ∈ expr_names e) then rg_aenv (rrepl R Rf) A2 else Ao) ∧
    Typing DD FD (JExp (MkEJ (<[Rf := τ]> Θ) (MkTyCtx Γ Σ C) (MkAlCtx (lrA A R Rf e) N U) (rg_expr (rrepl R Rf) e)
      (rg_lty (rrepl R Rf) τ̂) (MkAlCtx A''' (rg_locset (rrepl R Rf) No) (rg_locset (rrepl R Rf) Uo ∪ lr_V R Rf U2)))) ∧
    (NRegion R ∉ expr_names e → lr_V R Rf U2 = ∅) ∧
    (∀ q, pos_region q ≠ Rf → ObsEq DD (<[Rf := τ]> Θ) A''' Ao q) ∧
    (∀ R' s, A''' !! R' = Some s → Ao !! R' = None → R' = Rf) ∧
    (∀ R' f π a, A''' !! R' = Some (Started f) → f π = Some a →
       (R' = Rf ∧ NAtom a ∈ expr_names e) ∨ (∃ f', Ao !! R' = Some (Started f') ∧ f' π = Some a)) ∧
    AOfSort DD (<[Rf := τ]> Θ) A''').
  { destruct (decide (NRegion R ∈ expr_names e)) as [HRe|HRe].
    - destruct (lr_typing_used DD FD Dstep Θ (MkTyCtx Γ Σ C) A N U R τ e τ̂ Ao No Uo Rf Hv Hcc Hc HΘf Hef HSf HFDf HRe)
        as (A2' & U2' & Hl & _ & _ & _ & _ & HT). rewrite HDs in Hl. simpl in Hl. injection Hl as <- <-.
      exists (rg_aenv (rrepl R Rf) A2). unfold lrA. rewrite decide_True by done. split_and!; [done|done|done| | | |].
      + intros q Hq. apply ObsEq_of_rel. rewrite (rg_aenv_swp R Rf A2 HA2Rf).
        destruct (decide (pos_region q = R)) as [->|HqR].
        * rewrite rg_aenv_swp_R, HA2Rf, HAoR. done.
        * rewrite rg_aenv_swp_other by done. specialize (HAo (pos_region q)). unfold a_remove in HAo.
          rewrite lookup_delete_ne in HAo by done. by apply opt_rel_sym.
      + intros R' s Hs HR'. rewrite (rg_aenv_swp R Rf A2 HA2Rf) in Hs.
        destruct (decide (R' = Rf)) as [->|H1]; [done|]. exfalso.
        destruct (decide (R' = R)) as [->|H2]; [rewrite rg_aenv_swp_R, HA2Rf in Hs; done|].
        rewrite rg_aenv_swp_other in Hs by done. specialize (HAo R'). unfold a_remove in HAo.
        rewrite lookup_delete_ne, Hs, HR' in HAo by done. done.
      + intros R' f π a Hs Hf. rewrite (rg_aenv_swp R Rf A2 HA2Rf) in Hs.
        destruct (decide (R' = Rf)) as [->|H1].
        * left. split; [done|]. rewrite rg_aenv_swp_Rf in Hs.
          pose proof (HOb R) as HOR. rewrite Hs in HOR. destruct (ac_A Ob !! R) as [[|g]|] eqn:Eg; simpl in HOR; try done.
          assert (Hfam : FamIn Ab R (λ _, False)).
          { intros f0 π0 a0 Hf0 _. specialize (HAb R). rewrite Hf0, lookup_insert in HAb. done. }
          destruct (fam_census_exp (DD := DD) (FD := FD) k _ _ _ _ _ _ R Hvk Hcck Hck _ Hfam g π a Eg) as [[]|Ha];
            [|done]. by rewrite (HOR π).
        * destruct (decide (R' = R)) as [->|H2]; [rewrite rg_aenv_swp_R, HA2Rf in Hs; done|].
          rewrite rg_aenv_swp_other in Hs by done. right. specialize (HAo R'). unfold a_remove in HAo.
          rewrite lookup_delete_ne, Hs in HAo by done. destruct (Ao !! R') as [[|f']|] eqn:Ef; simpl in HAo; try done.
          exists f'. split; [done|]. by rewrite (HAo π).
      + rewrite (rg_aenv_swp R Rf A2 HA2Rf). apply (AOfSort_swp DD (<[R := τ]> Θ)); [| |by rewrite lookup_insert, lookup_insert|].
        * apply (AOfSort_eq _ (ac_A Ob) A2 HOb). pose proof (output_aofsort (DD := DD) (FD := FD) k Hvk Hcck) as Ho.
          rewrite Hck in Ho. apply Ho. apply (AOfSort_eq _ (<[R := Unstarted]> A)); [by symmetry|].
          apply AOfSort_insert_phi. apply (AOfSort_mono DD Θ); [|done].
          intros R' τ' HR'. rewrite lookup_insert_ne; [done|]. intros ->. congruence.
        * done.
        * intros R' H1 H2. by rewrite !lookup_insert_ne.
    - destruct (lr_typing_unused DD FD Dstep Θ (MkTyCtx Γ Σ C) A N U R τ e τ̂ Ao No Uo Rf Hv Hcc Hc HΘf Hef HRe)
        as (A2' & U2' & Hl & _ & _ & HV0 & _ & _ & _ & _ & HT). rewrite HDs in Hl. simpl in Hl. injection Hl as <- <-.
      exists Ao. unfold lrA. rewrite decide_False by done. split_and!; [done|done|done| | | |].
      + intros q _ o. done.
      + intros R' s Hs HR'. congruence.
      + intros R' f π a Hs Hf. right. by exists f.
      + by apply (AOfSort_mono DD Θ). }
  destruct Hcore as (A''' & HA3 & HT & HV0 & HC2 & HC3 & HC4 & HC5).
  destruct (Typing_tree (DD := DD) (FD := FD) _ HT) as (D'' & HvD & HcD).
  rewrite Htf, HNof, HUof in HcD.
  exists Rf, A2, U2, A''', D''.
  do 5 (split; [done|]). split; [by rewrite Hr'|]. split; [done|]. split; [by rewrite HDs|]. do 3 (split; [done|]).
  split; [unfold lrA; destruct (decide _); [apply AOfSort_insert_phi|]; by apply (AOfSort_mono DD Θ)|].
  split; [done|]. split; [by apply (MWF_mono DD Θ)|].
  subst r'. rewrite Htext. unfold ReductPackageAt.
  cbn [sd_ren lr_sd lr_ren rn_locset rn_cenv rn_aenv rn_lty sd_QB sd_callOut sd_bound sd_atoms sd_regions sd_wdest
    sd_row ej_theta ej_ty ej_in ej_out ej_e ej_t tc_G tc_S tc_C ac_A ac_N ac_U].
  rewrite HΣf, HCf, HNf, HUf, HAf, HAof, HNof, HUof, Htf.
  split_and!.
  - exact Hc.
  - exact Hext.
  - exact HvD.
  - exact HcD.
  - intros l Hl. destruct (HV l Hl) as (H1 & H2 & _). split; [rewrite H1; by left|done].
  - intros l Hl Hin. apply elem_of_list_singleton in Hin. by apply (HUoRf l Hl).
  - (* rp:settled *)
    split.
    + apply leibniz_equiv. intros x. rewrite elem_of_intersection. split; [|set_solver]. intros [HxN Hx]. exfalso.
      unfold rg_locset in Hx. apply elem_of_map in Hx as (z & -> & Hz).
      destruct (decide (pos_region (loc_pos z) = R)) as [HzR|HzR].
      * apply (fresh_set_loc Rf N _ ltac:(intros Hn; apply HSf; do 4 right; by left) HxN). simpl.
        unfold rrepl. by rewrite decide_True.
      * rewrite rg_loc_fix in HxN by done. destruct Hdis as [Hd _]. set_solver.
    + intros l Hl. apply elem_of_union in Hl as [Hl|Hl].
      * unfold rg_locset in Hl. apply elem_of_map in Hl as (z & -> & Hz). simpl. by apply (proj2 Hdis).
      * by apply HV.
  - (* rp:grounded *)
    apply (grounded_lr (MkTyCtx Γ Σ C) (MkAlCtx A N U) (lrA A R Rf e) M Eout R τ e _ FD Hgr).
    + by apply (fresh_ctx_static R _ _ Hfrc).
    + intros a Ha. unfold lrA in Ha. destruct (decide (NRegion R ∈ expr_names e)) as [HRe|HRe]; [|by left].
      destruct Ha as (R'' & s & HR'' & Ho). destruct (decide (R'' = Rf)) as [->|Hne].
      * rewrite lookup_insert in HR''. injection HR'' as <-. destruct Ho as [->|[]]. right.
        rewrite (proj1 (names_map _)). replace (NRegion Rf) with (rg_name (rrepl R Rf) (NRegion R))
          by (simpl; by rewrite rrepl_self). by apply rg_name_mem.
      * left. rewrite lookup_insert_ne in HR'' by congruence. by exists R'', s.
    + intros a Ha Hne. rewrite (proj1 (names_map _)). replace a with (rg_name (rrepl R Rf) a) at 1
        by (by apply rg_name_fix). by apply rg_name_mem.
  - (* rp:singly *)
    assert (Hbe : expr_binders (rg_expr (rrepl R Rf) e) = expr_binders e).
    { rewrite (proj1 (binders_map _)). apply rg_names_fix. by apply (lr_binder_free R τ e FD _ _ Hsb). }
    pose proof Hsb as (Ha & Hrg & Hms & Hds). split_and!.
    + unfold sb_atoms in *. rewrite Hbe. change (atoms_of (NRegion R :: expr_binders e)) with (atoms_of (expr_binders e)) in Ha.
      exact Ha.
    + unfold sb_regions in *. rewrite Hbe. change (regions_of (NRegion R :: expr_binders e)) with (R :: regions_of (expr_binders e)) in Hrg.
      by apply NoDup_cons in Hrg as [_ Hrg].
    + apply ScopeDisc_MainScope_main. apply (proj1 (ScopeDisc_rg _)); [|by apply NInj_rrepl].
      pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsc. cbn [ScopeDisc] in Hsc. apply Hsc.
    + apply (DeclScope_replace (ELetRegion R τ e) _ FD Hds). intros n Hn Hs. rewrite (proj1 (names_map _)) in Hn.
      apply rg_name_in in Hn as [[Hn _]|[-> _]]; [left; by right|by right].
  - (* rp:invariant *)
    assert (HnaE : NewAvoid Θ (<[Rf := τ]> Θ) (expr_binders (ELetRegion R τ e))).
    { intros R' HR' [τ' HR'']. destruct (decide (R' = Rf)) as [->|Hne];
        [|rewrite lookup_insert_ne in HR'' by congruence; congruence].
      intros Hb. apply Hef. by apply expr_binders_names. }
    assert (HnaFD : ∀ fd, fd ∈ FD → NewAvoid Θ (<[Rf := τ]> Θ) (expr_binders (fd_body fd))).
    { intros fd Hfd R' HR' [τ' HR'']. destruct (decide (R' = Rf)) as [->|Hne];
        [|rewrite lookup_insert_ne in HR'' by congruence; congruence].
      intros Hb. apply HFDf. apply (body_names_fd FD fd); [done|]. by apply expr_binders_names. }
    destruct (WfInv_ww DD FD b Θ (<[Rf := τ]> Θ) _ _ M S _ Hext HnaE HnaFD Hinv) as (Hlog' & Hwf' & Hswf' & Hadq').
    split_and!; [done|done| |].
    + unfold lrA. destruct (decide (NRegion R ∈ expr_names e)) as [HRe|HRe]; [|done].
      assert (Hrst : StoreWF DD (<[Rf := τ]> Θ) Σ C (a_restore {[Rf]} A) N U M S).
      { apply (lem_inert_restore DD (<[Rf := τ]> Θ) _ _ A _ _ M S {[Rf]} Hwf' Hlog' Hswf').
        - intros R' HR'. apply elem_of_singleton in HR' as ->. done.
        - intros R' HR' Lx π _ HMd. apply elem_of_singleton in HR' as ->. apply MDef_names in HMd as [_ Hn].
          simpl in Hn. by apply HMf. }
      eapply StoreWF_proper; [|exact Hrst]. intros R'. simpl. destruct (decide (R' = Rf)) as [->|Hne].
      * rewrite a_restore_new, lookup_insert; [done|done|set_solver].
      * rewrite a_restore_out, lookup_insert_ne; [apply opt_rel_refl|congruence|set_solver].
    + apply (adequate_lr DD (<[Rf := τ]> Θ) (MkTyCtx Γ Σ C) (MkAlCtx A N U) _ (ELetRegion R τ e) _ S M FD (Some b) Hadq').
      * intros R' Ho. destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]].
        -- left. by left.
        -- left. by right; left.
        -- left. by right; right; left.
        -- simpl in Ho. unfold lrA in Ho. destruct (decide (NRegion R ∈ expr_names e)) as [HRe|HRe];
             [|left; do 3 right; by left].
           destruct Ho as (R'' & s & HR'' & Ho). destruct (decide (R'' = Rf)) as [->|Hne].
           ++ destruct Ho as [[= <-]|Ho]; [right; exists τ; by rewrite lookup_insert|].
              rewrite lookup_insert in HR''. injection HR'' as <-. done.
           ++ left. do 3 right. left. rewrite lookup_insert_ne in HR'' by congruence. by exists R'', s.
        -- left. by do 4 right; left.
        -- left. by do 5 right.
      * apply ((proj1 (ExprAdq_rg (rrepl R Rf) DD)) e (<[R := τ]> Θ)); [|by apply NInj_rrepl|done].
        intros R' HR'. destruct (decide (R' = R)) as [->|Hne]; [by rewrite rrepl_self, !lookup_insert|].
        rewrite rrepl_off by done. rewrite !lookup_insert_ne; [done|congruence|]. intros ->. done.
  - done.
  - intros l le Hl. done.
  - intros l le H1 H2. by rewrite H2 in H1.
  - (* agreement at every output pending position *)
    intros q (l & Hl & <-). destruct (obs_defined DD Θ Ao _ _ HsAo (Hk2 l Hl) (Hpaths l Hl)) as [o Ho].
    apply (Observe_mono DD Θ _ Hext) in Ho. exists o. split; [|done]. by apply (HC2 _ (HNoRf l Hl)).
  - (* agreement at the root of every key of D_step's own input *)
    intros R' HR'.
    assert (HΘR' : ∃ τR, Θ !! R' = Some τR).
    { destruct HR' as [s0 Hs']. destruct Hadq as [Hcov _]. destruct (Hcov R') as [τR HR]; [|by exists τR].
      simpl. left. do 3 right. left. exists R', s0. split; [done|by left]. }
    destruct HΘR' as [τR HτR].
    assert (HkR : is_Some (Ao !! R')) by (apply elem_of_dom; simpl in Hdom; rewrite Hdom; by apply elem_of_dom).
    destruct (obs_defined DD Θ Ao R' [] HsAo HkR (ex_intro _ τR (conj HτR (PathOf_nil _ _)))) as [o Ho].
    apply (Observe_mono DD Θ _ Hext) in Ho. exists o. split; [|done].
    apply (HC2 (MkPos R' [])); [|done]. simpl. intros ->. destruct HR' as [? HR']. congruence.
  - (* entry names *)
    intros R' f π a HR' Hf. destruct (HC4 R' f π a HR' Hf) as [[_ Ha]|(f' & Hf' & Ha)].
    + right. left. by right.
    + assert (Hocc : OutOcc (MkAlCtx Ao No Uo) (NAtom a)).
      { left. exists R', (Started f'). split; [done|]. right. by exists π, a. }
      destruct (lem_output_atoms (DD := DD) (FD := FD) Dstep Θ _ _ _ τ̂ _ Hwf Hv Hcc Hc a Hocc) as [He|Hs].
      * by right; left.
      * by left.
  - intros R' HR'. apply elem_of_list_singleton in HR' as ->. done.
  - intros q. destruct (decide (pos_region q = Rf)) as [Hq|Hq]; [right; left; rewrite Hq; by left|left; by apply HC2].
  - intros lout DB [=].
  - intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite HcD in HcB. injection HcB as <-.
    exists (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELetRegion R τ e) τ̂ (MkAlCtx Ao No Uo)). split; [done|]. done.
  - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - (* rp:local *)
    split_and!.
    + intros l Hl. destruct (HV l Hl) as (H1 & _ & H3). split; [left; by right|rewrite H1; right; by left].
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l le H1 H2. by rewrite H2 in H1.
    + intros R' s H1 H2. unfold lrA in H1. destruct (decide (NRegion R ∈ expr_names e)); [|congruence].
      destruct (decide (R' = Rf)) as [->|Hne]; [|rewrite lookup_insert_ne in H1 by congruence; congruence].
      rewrite lookup_insert in H1. injection H1 as <-. split; [right; by left|]. by intros f π a [=].
    + intros q l1 l2 H1 H2 Hne. exfalso. unfold lrA in H1. unfold ObsAt in H1, H2.
      destruct (decide (NRegion R ∈ expr_names e)).
      * destruct (decide (pos_region q = Rf)) as [Hq|Hq]; [by apply (Observe_none DD _ A (pos_region q) _ _ ltac:(by rewrite Hq) H2)|].
        apply (Observe_rel _ _ _ A) in H1; [|by rewrite lookup_insert_ne by congruence; apply opt_rel_refl].
        apply Hne. by injection (Observe_functional _ _ _ _ _ H1 H2).
      * apply Hne. by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros q l1 l2 H1 H2 Hne. exfalso. destruct (decide (pos_region q = Rf)) as [Hq|Hq].
      * unfold ObsAt in H2. by apply (Observe_none DD _ Ao (pos_region q) _ _ ltac:(by rewrite Hq) H2).
      * apply (HC2 q Hq) in H1. unfold ObsAt in H1, H2. apply Hne. by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros R' s H1 H2. pose proof (HC3 R' s H1 H2) as ->. split; [right; by left|].
      intros f π a -> Hf. destruct (HC4 Rf f π a H1 Hf) as [[_ Ha]|(f' & Hf' & _)]; [left; by right|congruence].
Qed.

(** The package with its components existential (def:reduct-package's own
    form), at the step's own data. *)
Corollary lem_preservation_lr_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω R τ e τ̂ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELetRegion R τ e) τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELetRegion R τ e) Θ' S' M' r' →
  ∃ Rf, LetRegionStepOf Θ Θ' (ELetRegion R τ e) r' (lr_sd R Rf) ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (ELetRegion R τ e) τ̂ Ωo) Ntgt Utgt S M Θ' S' M' r' Eout CHole (lr_sd R Rf).
Proof.
  intros H Hst. destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (Rf & A2 & U2 & A''' & D'' & _ & HΘ & -> & -> & _ & _ & Hsd & _ & _ & _ & _ & _ & _ & _ & Hpkg).
  exists Rf. split; [done|]. subst Θ'. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** The configuration's focused D-LetRegion redex: the [Q = ∅] instance *)

Theorem cfg_lr_hyps DD FD b Θ S M E R τa e0 τr t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M (fill E (ELetRegion R τa e0)) τr t G Ω l Ω' →
  ∃ Dstep Ω0 τ Ωc, subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧
    PresHyps DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 (ELetRegion R τa e0) τ Ωc (ac_N Ω') (ac_U Ω').
Proof.
  intros Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ELetRegion R τa e0)) (τ := τr) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω l Ω' E (ELetRegion R τa e0) Hw eq_refl) as (k & Hk & Hrt).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (ELetRegion R τa e0) (MkLTy τr l) Ω' Hv Hc)
    as (k' & Ω0 & τ & Ωc & Hk' & Hvk & Hck & HΩ & _).
  rewrite Hk in Hk'. injection Hk' as <-.
  exists k, Ω0, τ, Ωc. split_and!; [done|done|].
  pose proof HΩ as (HA & HN & HU).
  constructor.
  - exact Hck.
  - exact Hvk.
  - split_and!; [done|done| |].
    + rewrite HN, HU. eapply StoreWF_proper; [symmetry; exact HA|exact Hswf].
    + destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
      apply (Adequate_frame_proper G Ar A0 Nr Ur None (Some (ELetRegion R τa e0)) S M FD (Some b)); [by symmetry|].
      by apply (Adequate_subject_fill (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) G _ E).
  - destruct Hdis as [HdN HdU]. split; [|done]. simpl in HdN. by rewrite HN.
  - destruct Ω0 as [A0 N0 U0], Ω as [Ar Nr Ur]. simpl in HA, HN, HU. subst N0 U0.
    apply (Grounded_proper G A0 Ar Nr Ur M _ FD HA). exact Hgr.
  - intros z s Hz. rewrite HG0 in Hz. by rewrite lookup_empty in Hz.
  - by apply (SinglyBound_fill_sub E).
  - exact Hrt.
  - exact Hv.
  - exists G, Ω, (MkLTy τr l), Ω'. split; [done|exact Hsort].
  - exact Hcc.
  - by split.
Qed.

(** At a configuration whose focus is a D-LetRegion redex, the package
    from the general theorem at [Q = ∅], against the witness's outputs. *)
Corollary lr_package_cfg DD FD b Θ S M E R τa e0 τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ELetRegion R τa e0)) τr →
  BasicStep DD FD Θ S M E (ELetRegion R τa e0) Θ' S' M' r' →
  ∃ Rf t G Ω l Ω' Dstep Ω0 τ Ωc A2 U2 A''' D'',
    CfgWFAt DD FD b Θ S M (fill E (ELetRegion R τa e0)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    Θ' = <[Rf := τa]> Θ ∧ S' = S ∧ M' = M ∧ r' = region_rename R Rf e0 ∧
    LetRegionStepOf Θ Θ' (ELetRegion R τa e0) r' (lr_sd R Rf) ∧
    lrule (rlabel Dstep) = RLetRegion A2 U2 ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (ELetRegion R τa e0) τ Ωc) (ac_N Ω') (ac_U Ω') S M Θ' S M r' E CHole
      (lr_sd R Rf) (tc_S G) (tc_C G) (lrA (ac_A Ω0) R Rf e0) (ac_N Ω0) (ac_U Ω0) A''' (lr_V R Rf U2) D''.
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & l & Ω' & Hw).
  destruct (cfg_lr_hyps DD FD b Θ S M E R τa e0 τr t G Ω l Ω' Hw) as (Dstep & Ω0 & τ & Ωc & Hs & HΩ & H).
  destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (Rf & A2 & U2 & A''' & D'' & _ & HΘ & HS & HM & Hr & _ & Hsd & Hl & _ & _ & _ & _ & _ & _ & Hpkg).
  exists Rf, t, G, Ω, l, Ω', Dstep, Ω0, τ, Ωc, A2, U2, A''', D''. split_and!; try done.
  apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
