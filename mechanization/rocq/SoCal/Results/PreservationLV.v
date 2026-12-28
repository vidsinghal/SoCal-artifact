(** * lem:preservation-lv at a general rooted D_step

    Lean [Results/PreservationLV.lean] ([lv_packageAt], [lem_preservation_lv],
    [lem_preservation_lv_package]).

    [PresHyps] is lem:preservation-lv's configuration hypotheses at a D_step
    deriving any subject [e], rooted in a D_root of the whole expression
    [E_out[e]] through an explicit D₀, a finite inert set [Q] and the
    descent's address ([RootedAt]): the invariant at D_step's own
    components, discharge against the target pair, containment for the
    whole expression, Γ's range in Σ, the subject singly bound, D_root valid,
    clause-complete, its input allocation environment and [M] of their sorts.
    No configuration is assumed and Γ is arbitrary. The contextual freshness
    the source asks is the step's own: D-Let-Val freshens no atom or region.
    [osub]'s fresh variable is drawn avoiding the transition footprint
    ([vrep_avoid] appends it); what is exported and used here is only that
    it differs from [x], from [v₁]'s variable and from every name of [e₂]
    ([osub_singleton]), a bound variable no atom or region check reads.
    [APHyps] (lem:preservation-ap) extends it ([aphyps_pres]).

    The reduct is the exact operational one, [osub (footprint …) {x ↦ v₁} e₂]
    (the D-Let-Val step's own), which is [ts x v₁ y_f true false e₂] at a
    fresh variable [y_f] ([osub_singleton]); its typing is
    [dletval_bridge]. Variable arguments, a [Γ] binding [x], and binders of
    [e₂] that capture [v₁]'s variable (renamed to [y_f]) are covered.

    - [lv_inversion]: T-Let, the value premise repeating its input triple,
      its location in Σ, so the continuation's [Σ ∪ {L}] is [Σ].
    - [lv_sd], [LetValStepOf]: D-Let-Val's step data (identity renaming, no
      allocated region, no output location, no key bound, no atom or region
      freshened, no write, the row [N'' = N]) and their relation to the
      actual step. [osub]'s fresh variable is a variable: it is not among the
      step's freshened atoms or regions.
    - [lem_preservation_lv]: the complete package, every item at D_step's
      own subject and components, against the target pair.
    - [lem_preservation_lv_package]: the existential form.
    - [cfg_lv_hyps], [lv_package_cfg]: at a configuration whose focus is a
      D-Let-Val redex, the [Q = ∅] instance. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent
  Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic Results.SimSubst
  Rename Results.Rename ValSubst Results.ValSubst OpSubst Results.OpSubst Results.SubstVal Results.SubstBridge
  Results.Adequacy StoreWF Results.StoreWF Alloc Resolve Results.Resolve Results.CfgClause Results.Descent
  Results.Inversion Results.StepReady Results.ReductSingly Results.DAppCfg Results.DAppReduct Package
  Results.DAppPackage Results.Restriction Results.InertRestore Results.Rooted Results.UnkeyedPending
  Results.PendingPaths Results.TsFacts Results.ApRooted Prepare Results.PendingOut.

(** ** The common source contract *)

Record PresHyps (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv) (Eout : Ctx)
    (Dstep Droot D0 : rtree TLabel) (Q : gset Region) (p : NodeAddr)
    (G : TyCtx) (Ω : AlCtx) (e : Expr) (τ : LTy) (Ωo : AlCtx) (Ntgt Utgt : LocSet) : Prop := {
  ph_concl : tconcl Dstep = JExp (MkEJ Θ G Ω e τ Ωo);
  ph_valid : TValid DD FD Dstep;
  ph_inv : WfInv DD FD b Θ G Ω M S e;
  ph_dis : Discharged (ac_N Ω) Ntgt Utgt;
  ph_gr : Grounded G Ω M (fill Eout e) FD;
  ph_locs : LocsIn (tc_G G) (tc_S G);
  ph_sb : SinglyBoundAgainst e FD (b_atom b) (b_reg b);
  ph_rooted : RootedAt DD FD b M Dstep Droot D0 Q p;
  ph_root_valid : TValid DD FD Droot;
  ph_root : ∃ Gr Ωr τr Ωr', tconcl Droot = JExp (MkEJ Θ Gr Ωr (fill Eout e) τr Ωr') ∧ AOfSort DD Θ (ac_A Ωr);
  ph_root_cc : ClauseComplete Droot;
  ph_msort : MWF DD Θ M
}.

(** lem:preservation-ap's contract is this one at the call, with D-App's own. *)
Lemma aphyps_pres DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt :
  APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt →
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (EApp fn locs vs) t0 Ωo Ntgt Utgt.
Proof. intros H. destruct H. by constructor. Qed.

(** ** The rooted facts every case reads at D_step *)

Section pres.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {e : Expr} {τ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt).

  Lemma ph_wf : WfDecl DD.
  Proof. by destruct (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & ? & _). Qed.

  Lemma ph_swf : StoreWF DD Θ (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) M S.
  Proof. by destruct (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & ? & _). Qed.

  Lemma ph_frame : Adequate DD Θ (judg_frame G Ω None (Some e) S M FD (Some b)).
  Proof. by destruct (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & _ & _ & ?). Qed.

  (** D_step is clause-complete, its input environment of its sort (the
      root's, less [Q]'s keys), its pending regions keyed at its input and
      its output. *)
  Theorem ph_rooted_facts :
    ClauseComplete Dstep ∧ AOfSort DD Θ (ac_A Ω) ∧ AOfSort DD Θ (ac_A Ωo) ∧
    (∀ x, x ∈ ac_N Ω → is_Some (ac_A Ω !! pos_region (loc_pos x))) ∧
    (∀ x, x ∈ ac_N Ωo → is_Some (ac_A Ωo !! pos_region (loc_pos x))) ∧
    dom (ac_A Ωo) = dom (ac_A Ω).
  Proof.
    pose proof ph_wf as Hwf.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ph_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvR.
    pose proof (ph_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HccR.
    pose proof (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hrt.
    destruct (ph_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Gr & Ωr & τr & Ωr' & Hcr & Hsort).
    destruct (rooted_node b M Dstep Droot D0 Q p HvR HccR Hrt) as
      (Θ1 & G1 & Ωr1 & er & τr1 & Ωr1' & Ω0 & e0 & τ0 & Ω0' & Ω1 & Ω1' & Hcr1 & _ & _ & _ & _ & _ & _ & _ &
       HΩ0 & _ & _ & Hccs & Hcs & HΩ & _).
    rewrite Hc in Hcs. injection Hcs as <- <- <- <- <- <-. rewrite Hcr in Hcr1. injection Hcr1 as HG1 HΩr1 _ _ _. subst Gr Ωr.
    assert (HsA : AOfSort DD Θ (ac_A Ω)).
    { apply (AOfSort_eq Θ (a_drop Q (ac_A Ω0))); [symmetry; apply HΩ|]. apply AOfSort_drop.
      apply (AOfSort_eq Θ (ac_A Ωr1)); [symmetry; apply HΩ0|done]. }
    assert (HsAo : AOfSort DD Θ (ac_A Ωo)).
    { pose proof (output_aofsort (DD := DD) (FD := FD) Dstep Hv Hccs) as Ho. rewrite Hc in Ho. exact (Ho HsA). }
    destruct (cor_rooted_nursery_keyed (DD := DD) (FD := FD) b M Dstep Droot Θ G Ω e τ Ωo Hwf HvR HccR
      (ex_intro _ D0 (ex_intro _ Q (ex_intro _ p Hrt))) Hc) as (Hk1 & Hk2 & _).
    split_and!; try done.
    apply (lem_aenv_domain_grows (DD := DD) (FD := FD) Dstep); try done; by rewrite Hc.
  Qed.

  (** Every input pending location stands at a path of its region's type
      (the nursery clause resolves it), hence every output one. *)
  Lemma ph_out_paths : ∀ x, x ∈ ac_N Ωo → AtPath (DD := DD) Θ x.
  Proof.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    destruct ph_rooted_facts as (Hcc & _).
    pose proof ph_swf as (_ & _ & _ & Hnur & _).
    pose proof (lem_pending_paths (DD := DD) (FD := FD) Dstep Hv Hcc (ac_N Ω) (ac_N Ωo)) as Hp. rewrite Hc in Hp. simpl in Hp.
    apply Hp; [done|done|]. intros x Hx. destruct (Hnur x Hx) as (c & (π0 & π1 & τR & τ0 & c0 & _ & Hpath & HR & Ht & Hp1 & _) & _).
    exists τR. split; [done|]. rewrite Hpath. by eapply PathOf_app.
  Qed.
End pres.

(** ** D-Let-Val's step data, linked to the step *)

(** The identity renaming, no allocated region, no output location, no key
    bound, no atom or region freshened, no write, the row [N'' = N]. *)
Definition lv_sd : StepData := MkSD ren_id [] None None [] [] None PR_Same.

(** The step data of a D-Let-Val contraction of [r] to [r'] under [E]: [r]
    is [let x : τ̂₁ = v₁ in e₂], [r'] is [osub]'s exact reduct at the
    transition footprint, and the data are [lv_sd]. *)
Definition LetValStepOf (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r r' : Expr)
    (sd : StepData) : Prop :=
  ∃ x t1 v e2, r = ELet x t1 (EVal v) e2 ∧ r' = osub (footprint FD Θ S M E r) {[x := v]} e2 ∧ sd = lv_sd.

Lemma LetValStepOf_step DD FD Θ S M E x t1 v e2 Θ' S' M' r' :
  BasicStep DD FD Θ S M E (ELet x t1 (EVal v) e2) Θ' S' M' r' → LetValStepOf FD Θ S M E (ELet x t1 (EVal v) e2) r' lv_sd.
Proof. intros (_ & _ & _ & ->)%inv_letval. by exists x, t1, v, e2. Qed.

Lemma LetValStepOf_unique FD Θ S M E r r' sd1 sd2 : LetValStepOf FD Θ S M E r r' sd1 → LetValStepOf FD Θ S M E r r' sd2 → sd1 = sd2.
Proof. by intros (? & ? & ? & ? & _ & _ & ->) (? & ? & ? & ? & _ & _ & ->). Qed.

(** ** Inversion at the redex *)

Lemma value_out DD FD k Θ G Ω v s Ω' : TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ω (EVal v) s Ω') → AlCtxEq Ω' Ω.
Proof.
  destruct k as [[r J] ks]. unfold tconcl. simpl. intros Hv ->. destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U'].
  destruct r; try (apply TValid_adequacy in Hv as [Hr _]; unfold RuleConcl in Hr; simpl in Hr; contradiction).
  - apply adequacy_Var in Hv as [Hr _]. destruct v as [y|l]; simpl in Hr; [|done]. by destruct Hr as (_ & _ & _ & ?).
  - apply adequacy_ConcLoc in Hv as [Hr _]. destruct v as [y|l]; simpl in Hr; [done|]. by destruct Hr as (_ & _ & _ & ?).
Qed.

(** T-Let; the value premise repeats D_step's input triple; its location
    is in Σ, so the continuation's Σ is Σ. *)
Theorem lv_inversion DD FD Dstep Θ Γ Σ C Ω x t1 v e2 τ Ωo :
  TValid DD FD Dstep → tconcl Dstep = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (EVal v) e2) τ Ωo) →
  ∃ mid k0 k1 Ω0 O0 Ω1 O1,
    Dstep = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (EVal v) e2) τ Ωo))) [k0; k1] ∧
    (* the value premise *)
    TValid DD FD k0 ∧ tconcl k0 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 (EVal v) t1 O0) ∧
    AlCtxEq Ω0 Ω ∧ AlCtxEq O0 Ω ∧ AlCtxEq mid Ω ∧
    lty_loc t1 ∈ Σ ∧ Σ ∪ {[lty_loc t1]} = Σ ∧
    (∀ l, v = VLoc l → lty_loc t1 = l) ∧ (∀ y, v = VVar y → Γ !! y = Some t1) ∧
    (* the continuation, at D_step's own input triple and Σ *)
    TValid DD FD k1 ∧ tconcl k1 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) Σ C) Ω1 e2 τ O1) ∧
    AlCtxEq Ω1 Ω ∧ AlCtxEq Ωo O1.
Proof.
  intros Hv Hc. destruct (tinv_let (DD := DD) (FD := FD) Dstep Θ Γ Σ C Ω x t1 (EVal v) e2 τ Ωo Hv Hc)
    as (mid & k0 & k1 & -> & Hv0 & Hv1 & H0 & H1).
  apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & HU0 & HO0). subst N0 U0.
  apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & HU1 & HO1). subst N1 U1.
  destruct (value_premise (DD := DD) (FD := FD) k0 Θ (MkTyCtx Γ Σ C) _ v t1 O0 Hv0 Hc0) as (_ & HΣ & Hvl).
  pose proof (value_out DD FD k0 Θ (MkTyCtx Γ Σ C) _ v t1 O0 Hv0 Hc0) as HO.
  assert (HΣe : Σ ∪ {[lty_loc t1]} = Σ) by (apply leibniz_equiv; simpl in HΣ; set_solver).
  assert (HΩ0 : AlCtxEq (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) Ω) by (destruct Ω; split_and!; [by symmetry|done|done]).
  assert (HO0' : AlCtxEq O0 Ω) by (by etrans).
  assert (Hmid : AlCtxEq mid Ω) by (by etrans).
  exists mid, k0, k1, (MkAlCtx A0 (ac_N Ω) (ac_U Ω)), O0, (MkAlCtx A1 (ac_N mid) (ac_U mid)), O1.
  rewrite HΣe in Hc1. split_and!; try done.
  - intros l ->. done.
  - intros y ->. done.
  - destruct mid as [Am Nm Um]. destruct Hmid as (HAm & HNm & HUm). simpl in *. split_and!; [|done|done].
    by etrans; [symmetry; exact HA1|].
Qed.

(** ** The exact reduct *)

(** [osub]'s reduct is [ts x v y_f true false e₂] at a variable [y_f] fresh
    for [x], [v] and [e₂] (the first branch: typing makes [v] capture no
    atom or region). *)
Lemma lv_reduct DD FD Θ S M E Γ Σ C Ω x t1 v e2 τ Ωo :
  Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (EVal v) e2) τ Ωo)) →
  ∃ yf, yf ≠ x ∧ is_y v yf = false ∧ NVar yf ∉ expr_names e2 ∧
    osub (footprint FD Θ S M E (ELet x t1 (EVal v) e2)) {[x := v]} e2 = ts x v yf true false e2.
Proof.
  intros HT. destruct (Typing_let_inv DD FD _ _ _ _ _ _ _ _ _ _ _ HT) as (Ω1 & H1 & H2).
  assert (Hpart : Σ ∪ {[lty_loc t1]} = Σ ∧ Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω1 (EVal v) t1 Ω1))).
  { destruct (Typing_val_inv' DD FD _ _ _ _ _ _ H1) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr; try done.
    - destruct Hr as (Hy & HS & HT' & HΩ). split; [apply leibniz_equiv; set_solver|].
      apply T_Var. simpl. split_and!; try done; reflexivity.
    - destruct Hr as (Hl & HS & HT' & HΩ). split; [apply leibniz_equiv; rewrite Hl; set_solver|].
      apply T_ConcLoc. simpl. split_and!; try done; reflexivity. }
  destruct Hpart as (HΣ & Hv). rewrite HΣ in H2.
  exact (osub_singleton _ x v e2 (typed_ArFree DD FD _ _ _ _ _ _ _ _ _ _ _ H2 Hv)).
Qed.

(** ** lem:preservation-lv *)

Theorem lem_preservation_lv DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω x t1 v e2 τ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 (EVal v) e2) τ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELet x t1 (EVal v) e2) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  (* the exact operational reduct, and its representative *)
  r' = osub (footprint FD Θ S M Eout (ELet x t1 (EVal v) e2)) {[x := v]} e2 ∧
  (∃ yf, yf ≠ x ∧ is_y v yf = false ∧ NVar yf ∉ expr_names e2 ∧ r' = ts x v yf true false e2) ∧
  (* the step's own data *)
  LetValStepOf FD Θ S M Eout (ELet x t1 (EVal v) e2) r' lv_sd ∧
  (* the sorts: A'' = A and A''' = A_o of their sort, M'' = M of its sort *)
  AOfSort DD Θ (ac_A Ω) ∧ AOfSort DD Θ (ac_A Ωo) ∧ MWF DD Θ M ∧
  (* def:reduct-package: Σ, C, A, N, U unchanged, A''' = A_o, 𝒱 = ∅ *)
  ∃ D'', ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (ELet x t1 (EVal v) e2) τ Ωo) Ntgt Utgt S M Θ S M r' Eout CHole lv_sd
    (tc_S G) (tc_C G) (ac_A Ω) (ac_N Ω) (ac_U Ω) (ac_A Ωo) ∅ D''.
Proof.
  intros H Hst.
  pose proof (ph_wf H) as Hwf. pose proof (ph_swf H) as Hswf. pose proof (ph_frame H) as Hadq.
  destruct (ph_rooted_facts H) as (Hcc & HsA & HsAo & Hk1 & Hk2 & Hdom).
  pose proof (ph_out_paths H) as Hpaths.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hdis.
  pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
  pose proof (ph_locs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HΓ.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & _).
  pose proof (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HMs.
  pose proof (LetValStepOf_step DD FD Θ S M Eout x t1 v e2 Θ' S' M' r' Hst) as Hsd.
  pose proof Hst as Hst'. apply inv_letval in Hst' as (-> & -> & -> & Hr').
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [Ao No Uo].
  assert (HT : Typing DD FD (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 (EVal v) e2) τ (MkAlCtx Ao No Uo))))
    by (rewrite <-Hc; by apply (tree_Typing (DD := DD) (FD := FD))).
  (* the exact reduct, typed at D_step's own components and T-Let's own outputs *)
  destruct (dletval_bridge DD FD Θ S M Eout Γ Σ C (MkAlCtx A N U) x t1 v e2 τ (MkAlCtx Ao No Uo) Θ S M r' Hst HT HΓ)
    as (_ & _ & _ & HTr).
  destruct (Typing_tree (DD := DD) (FD := FD) _ HTr) as (D'' & HvD & HcD).
  destruct (lv_reduct DD FD Θ S M Eout Γ Σ C (MkAlCtx A N U) x t1 v e2 τ (MkAlCtx Ao No Uo) HT) as (yf & Hyx & Hyv & Hyn & Hts).
  rewrite Hts in Hr'.
  destruct (lv_inversion DD FD Dstep Θ Γ Σ C (MkAlCtx A N U) x t1 v e2 τ (MkAlCtx Ao No Uo) Hv Hc)
    as (mid & k0 & k1 & Ω0 & O0 & Ω1 & O1 & HDs & Hv0 & Hc0 & HΩ0 & HO0 & Hmid & HlΣ & HΣe & Hvl & Hvy & Hv1 & Hc1 & HΩ1 & HO1).
  (* adequacy of the exact reduct *)
  assert (Hold : ExprAdq DD Θ (ELet x t1 (EVal v) e2))
    by exact (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq).
  destruct Hold as (_ & Hvadq & He2adq).
  assert (Hred : ExprAdq DD Θ r') by (subst r'; by apply (proj1 (ts_adq x v yf DD))).
  (* binder discipline of the exact reduct *)
  assert (Hsb' : SinglyBoundAgainst r' FD (b_atom b) (b_reg b)) by (subst r'; exact (singly_letval x t1 v e2 yf FD (b_atom b) (b_reg b) Hsb)).
  (* the annotation's location is complete, so M names it *)
  assert (HlM : NAtom (loc_atom (lty_loc t1)) ∈ menv_names M ∧ NRegion (pos_region (loc_pos (lty_loc t1))) ∈ menv_names M).
  { destruct Hswf as (Hcomp & _). destruct (Hcomp _ HlΣ) as (c & Hcx & _). apply (MDef_names DD Θ M). by exists c. }
  assert (Hnames : ∀ a, a ∈ expr_names (ELet x t1 (EVal v) e2) → sort_of a ≠ 2 → a ∈ menv_names M ∨ a ∈ expr_names r').
  { intros a Ha Hs. cbn [expr_names] in Ha. apply elem_of_cons in Ha as [->|Ha]; [done|].
    assert (Hloc : ∀ a, a ∈ loc_names (lty_loc t1) → a ∈ menv_names M).
    { intros a' Ha'. unfold loc_names, pos_names in Ha'. apply elem_of_cons in Ha' as [->|Ha']; [apply HlM|].
      apply elem_of_list_singleton in Ha' as ->. apply HlM. }
    apply elem_of_app in Ha as [Ha|Ha]; [left; by apply Hloc|]. apply elem_of_app in Ha as [Ha|Ha].
    - destruct v as [y|l]; simpl in Ha; [apply elem_of_list_singleton in Ha as ->; done|].
      left. apply Hloc. by rewrite (Hvl l eq_refl).
    - right. subst r'. by apply (proj1 (ts_names_sup x v yf)). }
  (* T-Let's own outputs: the target pair is distinct *)
  assert (HΘR : ∀ R, is_Some (A !! R) → ∃ τR, Θ !! R = Some τR).
  { intros R [s0 Hs']. destruct Hadq as [Hcov _]. destruct (Hcov R) as [τR HR]; [|by exists τR].
    simpl. left. do 3 right. left. exists R, s0. split; [done|by left]. }
  do 3 (split; [done|]). split; [by rewrite Hr', Hts|]. split; [exists yf; by split_and!|]. split; [done|]. split_and!; [done|done|done|].
  exists D''. unfold ReductPackageAt. simpl. split_and!.
  - exact Hc.
  - intros R τR HR. done.
  - exact HvD.
  - rewrite HcD. by rewrite union_empty_r_L.
  - intros l Hl. by apply not_elem_of_empty in Hl.
  - intros l _ Hl. by apply not_elem_of_nil in Hl.
  - by rewrite union_empty_r_L.
  - apply (grounded_replace (MkTyCtx Γ Σ C) (MkAlCtx A N U) _ M Eout (ELet x t1 (EVal v) e2) r' FD Hgr).
    + intros a _ Ha. by left.
    + exact Hnames.
  - exact Hsb'.
  - split_and!; [done|done|exact Hswf|].
    exact (Adequate_subject (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ r' Hred Hadq).
  - done.
  - intros l le Hl. done.
  - intros l le H1 H2. by rewrite H2 in H1.
  - (* agreement at every output pending position: both defined *)
    intros q (l & Hl & <-). destruct (obs_defined DD Θ Ao _ _ HsAo (Hk2 l Hl) (Hpaths l Hl)) as [o Ho].
    by exists o.
  - (* agreement at the root of every key of D_step's own input *)
    intros R HR. destruct (HΘR R HR) as [τR HτR].
    assert (HkR : is_Some (Ao !! R)) by (apply elem_of_dom; simpl in Hdom; rewrite Hdom; by apply elem_of_dom).
    destruct (obs_defined DD Θ Ao R [] HsAo HkR (ex_intro _ τR (conj HτR (PathOf_nil _ _)))) as [o Ho].
    by exists o.
  - (* entry names: lem:output-atoms *)
    intros R f π a HR Hf.
    assert (Hocc : OutOcc (MkAlCtx Ao No Uo) (NAtom a)).
    { left. exists R, (Started f). split; [done|]. right. by exists π, a. }
    destruct (lem_output_atoms (DD := DD) (FD := FD) Dstep Θ _ _ _ τ _ Hwf Hv Hcc Hc a Hocc) as [He|Hs].
    + by right; left.
    + by left.
  - intros R HR. by apply not_elem_of_nil in HR.
  - intros q. left. intros o. done.
  - intros lout DB [=].
  - intros DB DB'' jB'' HDB HDB'' HcB. simpl in HDB, HDB''. injection HDB as <-. injection HDB'' as <-.
    rewrite HcD in HcB. injection HcB as <-. exists (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (ELet x t1 (EVal v) e2) τ
      (MkAlCtx Ao No Uo)). split; [done|]. done.
  - intros n ev Hn Hev. rewrite lookup_ge_None_2 in Hev; [done|lia].
  - split_and!.
    + intros l Hl. by apply not_elem_of_empty in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l Hl Hn. by apply Hn in Hl.
    + intros l le H1 H2. by rewrite H2 in H1.
    + intros R s0 H1 H2. by rewrite H2 in H1.
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros q l1 l2 H1 H2 Hne. exfalso. apply Hne. unfold ObsAt in H1, H2.
      by injection (Observe_functional _ _ _ _ _ H1 H2).
    + intros R s0 H1 H2. by rewrite H2 in H1.
Qed.

(** The package with its components existential (def:reduct-package's own
    form), at the step's own data. *)
Corollary lem_preservation_lv_package DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω x t1 v e2 τ Ωo Ntgt Utgt Θ' S' M' r' :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 (EVal v) e2) τ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout (ELet x t1 (EVal v) e2) Θ' S' M' r' →
  LetValStepOf FD Θ S M Eout (ELet x t1 (EVal v) e2) r' lv_sd ∧
  ReductPackage DD FD b Dstep (MkEJ Θ G Ω (ELet x t1 (EVal v) e2) τ Ωo) Ntgt Utgt S M Θ' S' M' r' Eout CHole lv_sd.
Proof.
  intros H Hst. destruct (lem_preservation_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & _ & _ & Hsd & _ & _ & _ & D'' & Hpkg).
  split; [done|]. by eexists _, _, _, _, _, _, _, _.
Qed.

(** ** Binder discipline of a subterm under a context *)

Lemma SinglyBound_let_first x t e1 e2 FD Lb Rb :
  SinglyBoundAgainst (ELet x t e1 e2) FD Lb Rb → SinglyBoundAgainst e1 FD Lb Rb.
Proof.
  intros (Ha & Hr & Hm & Hd). split_and!.
  - unfold sb_atoms in *. cbn [expr_binders] in Ha. rewrite atoms_of_cons, atoms_of_app, <-app_assoc in Ha.
    by apply NoDup_drop_mid in Ha.
  - unfold sb_regions in *. cbn [expr_binders] in Hr. rewrite regions_of_cons, regions_of_app, <-app_assoc in Hr.
    by apply NoDup_drop_mid in Hr.
  - intros n bd o Hs Ho. apply (Hm n bd (NVar x :: lty_names t ++ o ++ expr_names e2)).
    + cbn [sites]. apply elem_of_app. left. apply elem_of_site_out. by exists (n, bd, o).
    + set_solver.
  - intros i fd Hfd. destruct (Hd i fd Hfd) as [Hq Hb]. split.
    + intros n Hn. destruct (Hq n Hn) as [Hne Hoth]. split; [|done]. intros He. apply Hne. cbn [expr_names]. set_solver.
    + intros n bd o Hs. destruct (Hb n bd o Hs) as (H1 & H2 & Hne & Hoth). split_and!; [done|done|]. split; [|done].
      intros He. apply Hne. cbn [expr_names]. set_solver.
Qed.

Lemma SinglyBound_fill_sub E e0 FD Lb Rb :
  SinglyBoundAgainst (fill E e0) FD Lb Rb → SinglyBoundAgainst e0 FD Lb Rb.
Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros H. by apply IH, (SinglyBound_let_first x t _ e2). Qed.

(** ** The configuration's focused D-Let-Val redex: the [Q = ∅] instance *)

Theorem cfg_lv_hyps DD FD b Θ S M E x t1 v e2 τr t G Ω l Ω' :
  CfgWFAt DD FD b Θ S M (fill E (ELet x t1 (EVal v) e2)) τr t G Ω l Ω' →
  ∃ Dstep Ω0 τ Ωc, subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧
    PresHyps DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 (ELet x t1 (EVal v) e2) τ Ωc (ac_N Ω') (ac_U Ω').
Proof.
  intros Hw.
  pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
    (e := fill E (ELet x t1 (EVal v) e2)) (τ := τr) t G Ω l Ω' Hw) as Hcc.
  pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & (Hlog & Hwf & Hswf & Hadq) & Hboot & (HMk & Hu & Hsort & _)).
  destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M _ τr t G Ω l Ω' E (ELet x t1 (EVal v) e2) Hw eq_refl) as (k & Hk & Hrt).
  destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω (ELet x t1 (EVal v) e2) (MkLTy τr l) Ω' Hv Hc)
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
      apply (Adequate_frame_proper G Ar A0 Nr Ur None (Some (ELet x t1 (EVal v) e2)) S M FD (Some b)); [by symmetry|].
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

(** At a configuration whose focus is a D-Let-Val redex, the package from
    the general theorem at [Q = ∅], against the witness's outputs. *)
Corollary lv_package_cfg DD FD b Θ S M E x t1 v e2 τr Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ELet x t1 (EVal v) e2)) τr →
  BasicStep DD FD Θ S M E (ELet x t1 (EVal v) e2) Θ' S' M' r' →
  Θ' = Θ ∧ S' = S ∧ M' = M ∧
  ∃ t G Ω l Ω' Dstep Ω0 τ Ωc D'',
    CfgWFAt DD FD b Θ S M (fill E (ELet x t1 (EVal v) e2)) τr t G Ω l Ω' ∧
    subtree_at t (ctx_addr E) = Some Dstep ∧ AlCtxEq Ω0 Ω ∧ RootedAt DD FD b M Dstep t Dstep ∅ (ctx_addr E) ∧
    LetValStepOf FD Θ S M E (ELet x t1 (EVal v) e2) r' lv_sd ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω0 (ELet x t1 (EVal v) e2) τ Ωc) (ac_N Ω') (ac_U Ω') S M Θ S M r' E CHole
      lv_sd (tc_S G) (tc_C G) (ac_A Ω0) (ac_N Ω0) (ac_U Ω0) (ac_A Ωc) ∅ D''.
Proof.
  intros Hcfg Hst. pose proof Hcfg as (_ & _ & t & G & Ω & l & Ω' & Hw).
  destruct (cfg_lv_hyps DD FD b Θ S M E x t1 v e2 τr t G Ω l Ω' Hw) as (Dstep & Ω0 & τ & Ωc & Hs & HΩ & H).
  destruct (lem_preservation_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
    as (-> & -> & -> & _ & _ & Hsd & _ & _ & _ & D'' & Hpkg).
  do 3 (split; [done|]). exists t, G, Ω, l, Ω', Dstep, Ω0, τ, Ωc, D''. split_and!; try done.
  apply (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
Qed.
