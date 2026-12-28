(** * lem:preservation-le: the removal stage, the restricted first premise and its hypotheses

    lem:preservation-le's paragraph "Unstarted families the inner term does
    not name" and the first half of its step into the first premise: the
    Rocq counterpart of Lean's [Qle] ([Skeleton/Support.lean]),
    [le_removal_absent] and [lem_preservation_le_removal] ([Results/LERemoval.lean]),
    and of the [letC] case of [core_of_cases] up to the recursive call
    ([Skeleton/Core.lean]: [D₁.qRestriction], the rooted composition, the
    hypotheses at [D_1^-]).

    - The removal set ([le_Q], [elem_of_le_Q]): at a T-Let with first
      subject [e₁], continuation [e₂] and input allocation environment
      [A] (the T-Let's own input, [D_step]'s restricted one, not a
      restored or output environment),
      [Q' = {R | A(R) = φ, R occurs in e₂, R does not occur in e₁}].
      "Occurs" is [NRegion R ∈ expr_names]: locations' regions, [start]'s
      bare region, annotations, letregion binders. A finite set ([gset]),
      computed: [e₂]'s regions filtered by two decidable conditions.
    - The absences ([le_removal_absent]), from [PresHyps] at the T-Let:
      for [R ∈ Q'], [M] resolves nothing in [R] (allocation
      well-formedness's unstarted item; a resolution's path is a path of
      [R]'s type), hence [R] is the region of no location of [Γ] (through
      [Σ]), [Σ] (swf:complete), [N] (swf:nursery), [U] (swf:claims-walk),
      and of no key and no recorded argument of [C] (swf:constraints: a
      key resolves; a predecessor stands at its key's position; a [start]
      entry at its key's region — def:creal's pattern). An [advanceField]
      annotation is not asked ([CEntryAvoids]). The annotation's region:
      the annotation is in [Σ] (resolved), or, by lem:result-loc, the
      destination of a T-DataConstructor or T-App node of [D₁], named in
      that node's subject, so in [e₁] ([dest_names], [desc_subject]).
      [lem_preservation_le_removal]: the source-facing form (Lean's), with containment
      at the whole expression after removal.
    - [D₁⁻ = rs_tree Q' D₁] ([le_restriction]): an inert restriction of
      the actual first premise against [M]; valid, clause-complete, the
      same subject, result, [Γ, Σ, C, N, U], allocation environments less
      [Q'], node by node ([restriction_node_exp]); [D₁]'s outputs hold
      [Q'] unstarted ([inert_step]), so the removed output equation is
      kept for restoration.
    - The rooted composition (inside [le_inner_hyps], with [LetPath_snoc]): [D₁⁻] stands at [D_root]'s
      descendant [D₀]'s first premise, one T-Let link deeper, restricted
      by [Q ∪ Q'] ([Q ## Q']).
    - The inner contract ([le_inner_hyps]): [PresHyps] at [D₁⁻], against
      the same target pair, at the enlarged outer context
      [E_out ∘ (let x = □ in e₂)], whose fill with [e₁] is the same whole
      expression ([le_fill]). Three pairs are kept apart: [D₁]'s outputs
      (the restricted [O₁]), the T-Let's outputs, the target pair.
    - The transition footprint ([le_ctx_footprint], [le_linked_step]): the
      actual basic step reads [E_out ∘ (let x = E' in e₂)], which is
      [(E_out ∘ (let x = □ in e₂)) ∘ E'] — the same step, moved into the
      first premise by an equation of contexts, not recreated at a shorter
      context. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Decide Layout Results.Layout Store Results.Store Syntax
  Results.Syntax Names Results.Names Envs Results.Envs Traversal Deriv Results.Deriv Typing Results.Typing Coherent
  Results.Coherent Results.AllocDomain Results.OutputAtoms Admission Results.Admission Dynamic Results.Dynamic
  Flow Results.Adequacy StoreWF Results.StoreWF Alloc Results.Alloc Resolve Results.Resolve Chains Results.Chains
  Results.CfgClause Results.Descent Results.Inversion Results.StepReady Results.Nursery Results.BinderScope
  Results.SimSubst Results.Restriction Results.Rooted Results.PreservationLV Package Results.PackageFocus.

(** ** The removal set *)

Definition unst_b (A : AEnv) (R : Region) : bool := match A !! R with Some Unstarted => true | _ => false end.

Lemma unst_b_spec A R : unst_b A R = true ↔ A !! R = Some Unstarted.
Proof. unfold unst_b. destruct (A !! R) as [[|f]|]; split; congruence. Qed.

(** [Q' = {R | A(R) = φ, R occurs in e₂, R does not occur in e₁}], as a
    finite set computed from [e₂]'s names. *)
Definition le_Q (A : AEnv) (e1 e2 : Expr) : gset Region :=
  filter (λ R, unst_b A R = true ∧ NRegion R ∉ expr_names e1) (list_to_set (regions_of (expr_names e2))).

Lemma elem_of_le_Q A e1 e2 R :
  R ∈ le_Q A e1 e2 ↔ NRegion R ∈ expr_names e2 ∧ A !! R = Some Unstarted ∧ NRegion R ∉ expr_names e1.
Proof.
  unfold le_Q. rewrite elem_of_filter, elem_of_list_to_set, elem_of_regions_of, unst_b_spec. tauto.
Qed.

(** Membership is decidable (a [gset]); the set is the one read off [A]. *)
Lemma le_Q_proper A1 A2 e1 e2 : AEnvEq A1 A2 → le_Q A1 e1 e2 = le_Q A2 e1 e2.
Proof.
  intros H. apply set_eq. intros R. rewrite !elem_of_le_Q.
  assert (A1 !! R = Some Unstarted ↔ A2 !! R = Some Unstarted).
  { split; intros HR; [exact (Results.Alloc.AEnvEq_unstarted A1 A2 R H HR)|].
    exact (Results.Alloc.AEnvEq_unstarted A2 A1 R (symmetry H) HR). }
  tauto.
Qed.

(** ** A destination is named in its node's subject *)

Section dest.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma dest_names t p lab x :
    TValid DD FD t → label_at t p = Some lab → DestReq lab x →
    ∃ e, jsubj (lconcl lab) = Some (SExp e) ∧ ∀ n, n ∈ loc_names x → n ∈ expr_names e.
  Proof.
    intros Hv Hl Hd. unfold label_at in Hl. destruct (subtree_at t p) as [s|] eqn:Hs; [|done]. simpl in Hl.
    injection Hl as <-. pose proof (TValid_subtree t p s Hv Hs) as Hvs. destruct s as [lab ks].
    apply TValid_node in Hvs as [[HR _] _]. cbn [rlabel] in Hd |- *.
    unfold DestReq, RuleConcl in *. destruct lab as [r J]. cbn [lrule lconcl] in *.
    destruct r; try done; destruct J as [j| | |]; try done; destruct Hd as [Hx _];
      destruct j as [Θj [Γj Σj Cj] [Aj Nj Uj] ej tj [Aj' Nj' Uj']]; cbn in Hx, HR |- *; subst x.
    - (* T-App: the output location is one of the subject's locations *)
      destruct ej; try contradiction. destruct HR as (_ & _ & _ & _ & _ & _ & Hout & _).
      eexists. split; [reflexivity|]. intros n Hn. cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. left.
      apply elem_of_list_join. exists (loc_names (lty_loc tj)). split; [done|].
      apply elem_of_list_fmap. exists (lty_loc tj). split; [done|]. by eapply elem_of_list_lookup_2.
    - (* T-DataConstructor: the destination is the subject's location *)
      destruct ej; try contradiction. destruct HR as (Hloc & _).
      eexists. split; [reflexivity|]. intros n Hn. cbn [expr_names]. apply elem_of_app. left. by rewrite <-Hloc.
  Qed.
End dest.

(** ** The absences *)

(** [M] resolves no location in a region [A] holds unstarted. *)
Lemma unstarted_unresolved DD Θ S M A N R :
  AllocWF DD Θ S M A N → A !! R = Some Unstarted → ∀ l, MDef DD Θ M l → pos_region (loc_pos l) ≠ R.
Proof.
  intros [Hun _] HA [L [Rl π]] [c Hc] HR. simpl in HR. subst Rl. apply (Hun R HA). exists L, π, c. split; [|done].
  destruct Hc as (π0 & π1 & τR & τ0 & c0 & _ & Hp & HΘ & HT & HP & _). simpl in Hp, HΘ.
  exists τR. split; [done|]. rewrite Hp. by eapply PathOf_app.
Qed.

Section absent.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {x : Var} {t1 : LTy} {e1 e2 : Expr} {τ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 e1 e2) τ Ωo Ntgt Utgt).

  Local Notation Q' := (le_Q (ac_A Ω) e1 e2).

  (** The T-Let at [D_step]: its first premise [k0], at [D_step]'s own
      typing context and pending and consumable sets. *)
  Lemma le_first_premise :
    ∃ mid k0 k1 A0 O0, Dstep = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ G Ω (ELet x t1 e1 e2) τ Ωo))) [k0; k1] ∧
      TValid DD FD k0 ∧ ClauseComplete k0 ∧ tconcl k0 = JExp (MkEJ Θ G (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) e1 t1 O0) ∧
      AEnvEq A0 (ac_A Ω) ∧ AlCtxEq mid O0.
  Proof.
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    destruct (ph_rooted_facts H) as (Hcc & _).
    destruct G as [Γ Σ C].
    destruct (tinv_let (DD := DD) (FD := FD) Dstep Θ Γ Σ C Ω x t1 e1 e2 τ Ωo Hv Hc)
      as (mid & k0 & k1 & HD & Hv0 & _ & H0 & _).
    apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & <- & <- & HO0).
    exists mid, k0, k1, A0, O0. split_and!; try done.
    rewrite HD in Hcc. exact (ClauseComplete_child _ [k0; k1] 0 k0 Hcc eq_refl).
  Qed.

  Theorem le_removal_absent R :
    R ∈ Q' →
    ac_A Ω !! R = Some Unstarted ∧ NRegion R ∉ expr_names e1 ∧ NRegion R ∈ expr_names e2 ∧
    (∀ y s, tc_G G !! y = Some s → pos_region (loc_pos (lty_loc s)) ≠ R) ∧ LocsAvoid R (tc_S G) ∧
    (∀ k le, tc_C G !! k = Some le → CEntryAvoids R k le) ∧ LocsAvoid R (ac_N Ω) ∧ LocsAvoid R (ac_U Ω) ∧
    pos_region (loc_pos (lty_loc t1)) ≠ R ∧ Unresolved DD Θ M R.
  Proof.
    intros HR. apply elem_of_le_Q in HR as (He2 & Hun & He1).
    pose proof (ph_swf H) as (Hcomp & Hcr & Halloc & Hnur & Hwalk & _).
    pose proof (ph_locs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HΓ.
    pose proof (unstarted_unresolved DD Θ S M _ _ R Halloc Hun) as Hno.
    assert (HΣ : LocsAvoid R (tc_S G)).
    { intros l Hl. destruct (Hcomp l Hl) as (c & Hc & _). apply Hno. by exists c. }
    split_and!; try done.
    - intros y s Hy. apply HΣ. exact (HΓ y s Hy).
    - intros k le Hk. pose proof (Hcr k le Hk) as Hre. split.
      { destruct Hre as [? ? c Hc| ? ? c c' _ Hc _ _| ? ? c c' _ Hc _ _| ? ? ? ? c c' cj g _ Hc _ _ _ _];
          apply Hno; by exists c. }
      destruct Hre as [R' τ' c Hc _ HkR|l' K c c' Hpos Hc Hc' _|τ' l' c c' Hpos Hc Hc' _|l' K j t0 c c' cj g Hpos Hc Hc' _ _ _].
      + rewrite <-HkR. apply Hno. by exists c.
      + rewrite Hpos. apply Hno. by exists c.
      + simpl. rewrite Hpos. apply Hno. by exists c.
      + rewrite Hpos. apply Hno. by exists c.
    - intros l Hl. destruct (Hnur l Hl) as (c & Hc & _). apply Hno. by exists c.
    - intros l Hl. destruct (Hwalk l Hl) as (c & Hc & _). apply Hno. by exists c.
    - (* the annotation: in Σ, or a destination its first subject names *)
      destruct (decide (lty_loc t1 ∈ tc_S G)) as [HtΣ|HtΣ]; [by apply HΣ|].
      destruct le_first_premise as (mid & k0 & k1 & A0 & O0 & _ & Hv0 & Hcc0 & Hc0 & _).
      destruct (result_dest (DD := DD) (FD := FD) k0 Hv0 Hcc0 ltac:(by rewrite Hc0) Θ G _ t1 O0
        ltac:(by rewrite Hc0) HtΣ) as (p0 & lab & Hl & Hd).
      destruct (dest_names k0 p0 lab _ Hv0 Hl Hd) as (e & Hs & Hn).
      destruct (desc_subject (DD := DD) (FD := FD) p0 k0 lab (SExp e1) (SExp e) Hv0 ltac:(by rewrite Hc0)
        ltac:(by rewrite Hc0) Hl Hs) as (Hsub & _ & _).
      intros Heq. apply He1. apply (Hsub (NRegion R)). simpl. apply Hn. rewrite <-Heq. apply loc_region_names.
    - intros L π Hdef. exact (Hno _ Hdef eq_refl).
  Qed.
End absent.

(** ** The restricted first premise *)

Section restrict.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {x : Var} {t1 : LTy} {e1 e2 : Expr} {τ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 e1 e2) τ Ωo Ntgt Utgt).

  Local Notation Q' := (le_Q (ac_A Ω) e1 e2).

  (** Every [R ∈ Q'] is inert at [D₁]'s own judgment and unresolved. *)
  Lemma le_inert k0 A0 O0 :
    tconcl k0 = JExp (MkEJ Θ G (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) e1 t1 O0) → AEnvEq A0 (ac_A Ω) →
    ∀ R, R ∈ Q' → InertJ R (tconcl k0) ∧ Unresolved DD Θ M R.
  Proof.
    intros Hc0 HA0 R HR. destruct (le_removal_absent H R HR)
      as (Hun & He1 & _ & HΓ & HΣ & HC & HN & HU & Ht & Hres).
    rewrite Hc0. split; [|done]. cbn.
    refine (conj (conj _ (conj HN HU)) (conj He1 (conj (conj HΓ (conj HΣ HC)) Ht))).
    exact (Results.Alloc.AEnvEq_unstarted (ac_A Ω) A0 R (symmetry HA0) Hun).
  Qed.

  (** [D₁⁻ = rs_tree Q' D₁], an inert restriction of the actual first
      premise, with its exact root and the restored output's inertness. *)
  Theorem le_restriction :
    ∃ mid k0 k1 A0 O0,
      Dstep = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ G Ω (ELet x t1 e1 e2) τ Ωo))) [k0; k1] ∧
      tconcl k0 = JExp (MkEJ Θ G (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) e1 t1 O0) ∧ AEnvEq A0 (ac_A Ω) ∧ AlCtxEq mid O0 ∧
      InertRestriction DD FD Q' M (rs_tree Q' k0) k0 ∧
      TValid DD FD (rs_tree Q' k0) ∧ ClauseComplete (rs_tree Q' k0) ∧
      tconcl (rs_tree Q' k0) = JExp (MkEJ Θ G (rs_al Q' (MkAlCtx A0 (ac_N Ω) (ac_U Ω))) e1 t1 (rs_al Q' O0)) ∧
      (∀ R, R ∈ Q' → ac_A O0 !! R = Some Unstarted ∧ ac_A (rs_al Q' O0) !! R = None ∧
         A0 !! R = Some Unstarted ∧ ac_A (rs_al Q' (MkAlCtx A0 (ac_N Ω) (ac_U Ω))) !! R = None).
  Proof.
    destruct (le_first_premise H) as (mid & k0 & k1 & A0 & O0 & HD & Hv0 & Hcc0 & Hc0 & HA0 & Hmid).
    assert (Hr : InertRestriction DD FD Q' M (rs_tree Q' k0) k0).
    { split_and!; [done|by eexists| |apply rtree_rel_refl; intros; reflexivity].
      intros R HR. destruct (le_inert k0 A0 O0 Hc0 HA0 R HR) as [HI Hres]. split; [done|]. by rewrite Hc0. }
    exists mid, k0, k1, A0, O0. split_and!; try done.
    - exact (restriction_valid _ _ _ _ Hr).
    - exact (restriction_cc _ _ _ _ Hr Hcc0).
    - by rewrite tconcl_rs, Hc0.
    - intros R HR. destruct (le_inert k0 A0 O0 Hc0 HA0 R HR) as [HI _].
      destruct (inert_step (DD := DD) (FD := FD) R k0 Hv0 Hcc0 HI) as [Ho _]. rewrite Hc0 in Ho, HI.
      destruct Ho as (HoU & _). destruct HI as ((HiU & _) & _). cbn in HoU, HiU.
      split_and!; [done|cbn; by apply a_drop_in|done|cbn; by apply a_drop_in].
  Qed.
End restrict.

(** ** The let descent one link deeper *)

Lemma LetPath_snoc t p lab0 ks mid :
  LetPath t p → subtree_at t p = Some (RNode lab0 ks) → lrule lab0 = RLet mid → (∃ k, ks !! 0 = Some k) →
  LetPath t (p ++ [0]).
Proof.
  revert t. induction p as [|i p IH]; intros t Hp Hs Hr Hk; simpl.
  - simpl in Hs. injection Hs as ->. destruct Hk as [k Hk]. split_and!; [done|by exists mid|]. exists k. by split.
  - destruct Hp as (-> & Hm & k & Hk0 & Hp'). split_and!; [done|done|]. exists k. split; [done|].
    apply (IH k); [done| |done|done]. simpl in Hs. by rewrite Hk0 in Hs.
Qed.

(** ** The transition footprint *)

(** The actual step's context, [E_out ∘ (let x = E' in e₂)], is the
    inner focus's [(E_out ∘ (let x = □ in e₂)) ∘ E']: one context. *)
Lemma le_ctx_footprint Eout x t1 E' e2 :
  ctx_comp Eout (CLet x t1 E' e2) = ctx_comp (ctx_comp Eout (CLet x t1 CHole e2)) E'.
Proof. by rewrite ctx_comp_assoc. Qed.

(** The same whole expression, before and after the focus moves. *)
Lemma le_fill Eout x t1 e1 e2 : fill (ctx_comp Eout (CLet x t1 CHole e2)) e1 = fill Eout (ELet x t1 e1 e2).
Proof. by rewrite fill_comp. Qed.

(** The linkage moves into the first premise with the same basic step,
    reduct and data: only the split of one context changes. *)
Lemma le_linked_step DD FD Θ S M J J1 e'' Eout x t1 E' e2 r r'' Θ' S' M' :
  LinkedStep DD FD Θ S M J e'' Eout (CLet x t1 E' e2) r r'' Θ' S' M' → ej_e J1 = fill E' r →
  LinkedStep DD FD Θ S M J1 (fill E' r'') (ctx_comp Eout (CLet x t1 CHole e2)) E' r r'' Θ' S' M' ∧
  ej_e J = ELet x t1 (fill E' r) e2 ∧ e'' = ELet x t1 (fill E' r'') e2.
Proof.
  intros (Hb & HJ & He) HJ1. split_and!.
  - split; [by rewrite <-le_ctx_footprint|by split].
  - exact HJ.
  - exact He.
Qed.

(** ** Adequacy and containment at fewer allocation keys *)

Lemma AEnvOcc_drop Q A a : AEnvOcc (a_drop Q A) a → AEnvOcc A a.
Proof.
  intros (R & s & HR & Ho). exists R, s. split; [|done]. rewrite a_drop_lookup in HR. by case_decide.
Qed.

Lemma adequate_sub_frame DD Θ G Ω Ω' e e' S M FD b :
  Adequate DD Θ (judg_frame G Ω None (Some e) S M FD b) →
  (∀ R, StaticOcc G Ω' (NRegion R) → StaticOcc G Ω (NRegion R)) → ExprAdq DD Θ e' →
  Adequate DD Θ (judg_frame G Ω' None (Some e') S M FD b).
Proof.
  intros Hold Hocc He. destruct Hold as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  assert (Hsub : ∀ R, af_occ (judg_frame G Ω' None (Some e') S M FD b) R → af_occ (judg_frame G Ω None (Some e) S M FD b) R).
  { cbn [judg_frame af_occ]. intros R [HR|HR]; [left; by apply Hocc|by right]. }
  refine (conj _ (conj H2 (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj _ H10))))))))).
  - intros R HR. exact (H1 R (Hsub R HR)).
  - cbn [judg_frame af_subjects from_option]. by constructor.
  - intros R HR. exact (H9 R (Hsub R HR)).
Qed.

(** ** One link deeper: the restricted first premise's contract *)

Section inner.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot} {Θ : Theta} {S : Store} {M : MEnv} {Eout : Ctx}.
  Context {Dstep Droot D0 : rtree TLabel} {Q : gset Region} {p : NodeAddr}.
  Context {G : TyCtx} {Ω : AlCtx} {x : Var} {t1 : LTy} {e1 e2 : Expr} {τ : LTy} {Ωo : AlCtx} {Ntgt Utgt : LocSet}.
  Context (H : PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 e1 e2) τ Ωo Ntgt Utgt).

  Local Notation Q' := (le_Q (ac_A Ω) e1 e2).

  Lemma StaticOcc_drop_le A0 :
    AEnvEq A0 (ac_A Ω) → ∀ n, StaticOcc G (rs_al Q' (MkAlCtx A0 (ac_N Ω) (ac_U Ω))) n → StaticOcc G Ω n.
  Proof.
    intros HA n Ho. destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; cbn in Ho.
    - by left.
    - by right; left.
    - by right; right; left.
    - do 3 right. left. apply (AEnvOcc_proper _ _ _ HA). by apply AEnvOcc_drop in Ho.
    - do 4 right. by left.
    - by do 5 right.
  Qed.

  (** lem:preservation-le's step into the first premise, up to the
      recursive call: [D₁⁻], its rooted relation one link deeper at
      [Q ∪ Q'], and [PresHyps] at it against the same target pair, at
      the enlarged outer context. *)
  Theorem le_inner_hyps :
    ∃ mid k0 k1 A0 O0 D01,
      Dstep = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ G Ω (ELet x t1 e1 e2) τ Ωo))) [k0; k1] ∧
      tconcl k0 = JExp (MkEJ Θ G (MkAlCtx A0 (ac_N Ω) (ac_U Ω)) e1 t1 O0) ∧ AEnvEq A0 (ac_A Ω) ∧ AlCtxEq mid O0 ∧
      InertRestriction DD FD Q' M (rs_tree Q' k0) k0 ∧
      subtree_at D0 [0] = Some D01 ∧ Q ## Q' ∧
      RootedAt DD FD b M (rs_tree Q' k0) Droot D01 (Q ∪ Q') (p ++ [0]) ∧
      PresHyps DD FD b Θ S M (ctx_comp Eout (CLet x t1 CHole e2)) (rs_tree Q' k0) Droot D01 (Q ∪ Q') (p ++ [0])
        G (rs_al Q' (MkAlCtx A0 (ac_N Ω) (ac_U Ω))) e1 t1 (rs_al Q' O0) Ntgt Utgt.
  Proof.
    destruct (le_restriction H) as (mid & k0 & k1 & A0 & O0 & HD & Hc0 & HA0 & Hmid & Hr' & Hvm & Hccm & Hcm & _).
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_root_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HvR.
    pose proof (ph_root_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HccR.
    pose proof (ph_rooted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hrt.
    pose proof Hrt as (Hlp & Hsub & Hir & Hj).
    destruct (rooted_node b M Dstep Droot D0 Q p HvR HccR Hrt) as
      (Θ1 & G1 & Ωr & er & τr & Ωr' & Ω0 & e0 & τ0 & Ω0' & Ωs & Ωs' & _ & _ & _ & _ & _ & Hv0 & Hcc0 & HcD0 & _ & _ & _ &
       _ & Hcs & _ & _ & _ & _ & _ & _ & _ & _).
    rewrite Hc in Hcs. injection Hcs as <- <- <- <- <- <-.
    pose proof (StaticOcc_drop_le A0 HA0) as Hso.
    destruct G as [Γ Σ C].
    destruct (tinv_let (DD := DD) (FD := FD) D0 Θ Γ Σ C Ω0 x t1 e1 e2 τ Ω0' Hv0 HcD0)
      as (mid0 & k00 & k01 & HD0 & _ & _ & H00 & _).
    apply ExpPrem_inv in H00 as (G00 & A00 & N00 & U00 & O00 & Hc00 & _).
    destruct (lem_restriction_premise Q M Dstep D0 Hir Hcc0 [] Dstep D0 eq_refl eq_refl) as (_ & _ & Hkids).
    assert (Hk : InertRestriction DD FD Q M k0 k00).
    { apply (Hkids 0); [by rewrite HD|by rewrite HD0|by eexists]. }
    destruct (lem_restriction_compose Q Q' M k00 k0 (rs_tree Q' k0) Hk Hr') as [Hdisj Hcomp].
    assert (Hrt' : RootedAt DD FD b M (rs_tree Q' k0) Droot k00 (Q ∪ Q') (p ++ [0])).
    { split_and!; [|by rewrite subtree_at_app, Hsub, HD0|done|done].
      apply (LetPath_snoc Droot p (MkTLabel (RLet mid0) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω0 (ELet x t1 e1 e2) τ Ω0')))
        [k00; k01] mid0); [done|by rewrite Hsub, HD0|done|by exists k00]. }
    exists mid, k0, k1, A0, O0, k00. split_and!; try done; [by rewrite HD0|].
    pose proof (ph_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hlog & Hwf & Hswf & Hadq).
    assert (Hea : ExprAdq DD Θ (ELet x t1 e1 e2))
      by exact (Adequate_subject_adq (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M) _ _ _ Hadq).
    constructor.
    - (* the conclusion *) exact Hcm.
    - exact Hvm.
    - (* the invariant: the store clauses with Q' dropped, adequacy at the first subject *)
      split_and!; [done|done| |].
      + cbn. apply storewf_drop. eapply StoreWF_proper; [symmetry; exact HA0|exact Hswf].
      + apply (adequate_sub_frame DD Θ (MkTyCtx Γ Σ C) Ω _ (ELet x t1 e1 e2) e1 S M FD (Some b) Hadq);
          [intros R HR; by apply Hso|exact (proj1 (proj2 Hea))].
    - (* discharge, against the same target pair *) exact (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
    - (* containment, at the same whole expression *)
      rewrite le_fill. intros a Hs Ho. apply (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H a Hs).
      by apply Hso.
    - exact (ph_locs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
    - (* binder discipline at the first subject *)
      exact (SinglyBound_let_first x t1 e1 e2 FD _ _ (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)).
    - exact Hrt'.
    - exact HvR.
    - destruct (ph_root _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Gr & Ωr2 & τr2 & Ωr2' & Hcr & Hsort).
      exists Gr, Ωr2, τr2, Ωr2'. by rewrite le_fill.
    - exact HccR.
    - exact (ph_msort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H).
  Qed.
End inner.

(** ** The source-comparison form *)

(** Lean's [lem_preservation_le_removal] ([LERemovalStmt]): at every [R ∈ Q'], [R] is
    absent from [Γ], [Σ], [C] (its keys and recorded arguments, the
    [advanceField] annotation aside), [N], [U] and the annotation's
    region; and containment holds at the whole expression with [Q']'s keys
    removed. [le_removal_absent] is the stronger core (it also exhibits
    [A(R) = φ], the subject and continuation occurrences and
    [Unresolved]). *)
Theorem lem_preservation_le_removal {DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω x t1 e1 e2 τ Ωo Ntgt Utgt} :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (ELet x t1 e1 e2) τ Ωo Ntgt Utgt →
  (∀ R, R ∈ le_Q (ac_A Ω) e1 e2 →
     (∀ y s, tc_G G !! y = Some s → pos_region (loc_pos (lty_loc s)) ≠ R) ∧ LocsAvoid R (tc_S G) ∧
     (∀ k le, tc_C G !! k = Some le → CEntryAvoids R k le) ∧ LocsAvoid R (ac_N Ω) ∧ LocsAvoid R (ac_U Ω) ∧
     pos_region (loc_pos (lty_loc t1)) ≠ R) ∧
  Grounded G (MkAlCtx (a_drop (le_Q (ac_A Ω) e1 e2) (ac_A Ω)) (ac_N Ω) (ac_U Ω)) M (fill Eout (ELet x t1 e1 e2)) FD.
Proof.
  intros H. split.
  - intros R HR. destruct (le_removal_absent H R HR) as (_ & _ & _ & HΓ & HΣ & HC & HN & HU & Ht & _).
    split_and!; done.
  - intros a Hs Ho. apply (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H a Hs).
    destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]; cbn in Ho.
    + by left.
    + by right; left.
    + by right; right; left.
    + do 3 right. left. by apply AEnvOcc_drop in Ho.
    + do 4 right. by left.
    + by do 5 right.
Qed.
