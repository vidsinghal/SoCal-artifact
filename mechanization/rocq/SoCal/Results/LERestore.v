(** * lem:preservation-le: restoring Q′ at the inner package's actual reduct

    lem:preservation-le's paragraph "Restoring them": the regions [Q′] that
    the removal stage ([SoCal.Results.LERemoval]) took out of the first
    premise ([le_Q], read at the T-Let's own input) come back, as unstarted
    entries, in every allocation environment of the inner package's
    derivation [D''] ([rq_tree], [a_restore]). Lean: [HasType.restoreQ']
    ([Results/RestoreQ.lean]), whose result is only [Nonempty]; here the
    restored tree is the explicit [rq_tree Q′ D''].

    Three readings of a region [R] in an allocation environment are kept
    apart throughout:
    - an absent key ([A !! R = None]): every observation at [R] undefined.
      [Q′]'s regions are absent from the inner package's [A''] and [A''']
      (conclusion (a) of [le_restore_q]);
    - an unstarted entry ([A !! R = Some Unstarted]): the observation [φ] at
      every path of [R]'s type. Restoration turns exactly the absent [Q′]
      keys into such entries ([a_restore] is a left-biased union: an
      existing key is never overwritten, which is why (a) is needed for
      (d));
    - a started family whose observation is undefined (off the paths of
      [R]'s type, or where the family is undefined). Restoration never
      produces one: it adds only [Unstarted] at absent keys.

    General helpers (no step, no package):
    - [AOfSort_restore]; [ObsEq_obs_at], [ObsEq_decide] (equality of the
      optional observations is decidable); [obs_at_region];
    - the step renaming against removal ([sr_aenv_drop_off],
      [sr_aenv_drop_in], [sr_aenv_unstarted], [sr_aenv_proper]), through
      [kimg_rel] for the region renaming's key image;
    - [rq_tree]'s preservation facts: node-local [Θ], context, subject,
      located type, [N], [U], the rule constructor, the tree's shape at
      every address ([rq_rule_keeps], [rq_lab_keeps], [label_at_rq],
      [IsNode_rq]); only [A] changes, by [a_restore];
    - [rpa_cc]: the package derivation is clause-complete, derived from
      rp:invariant ([WfInv]'s ⊢wfdecl and the adequate frame:
      lem:clause-complete-declared). No premise is exposed for it.

    Linkage (closes at this interface the reduct caveat of
    [SoCal.Results.LELinked]: there the inner reduct is tied to the step
    only through the step data):
    - [le_link_inner]: the actual [StepMeta] at the whole expression's
      context [E_out ∘ (let x = E' in e₂)] is the same step at
      [(E_out ∘ (let x = □ in e₂)) ∘ E']; with the explicit subject
      equation [e₁'' = E'[r'']] it is the inner [LinkedStep], and the
      footprint and freshness are those of the one basic step.
    - [le_dapp_node] (D-App): the redex node of [D₁] at [ctx_addr E'] is the
      T-App whose output is [sd_callOut]; its restricted counterpart is the
      restriction of that node; the step renames nothing ([SR_id]) and
      keeps [Θ].

    [le_restore_q], at the actual T-Let ([PresHyps]), the actual linked step
    and the actual [Q′ = le_Q (A_Ω) (E'[r]) e₂] (kept distinct from the
    outer rooted set [Q]):
    - derived from the actual package and step: (a) [A''], [A'''] key no
      [Q′] region (rp:local's two new-key clauses against
      [sr_aenv k (a_drop Q′ _)], which keys none, the renaming's target
      being fresh); (b) the reduct subject [e₁''] avoids [Q′] — from the
      reduct-names census ([Results.ReductNames]), the subject equation, the
      definition of [Q′] (in [e₂], not in [E'[r]]) and the step's freshness,
      not from the first premise's avoidance; (c) [rq_tree Q′ D''] valid,
      clause-complete ([rpa_cc]), with its exact root; (d) restored keys read
      [φ], every other key unchanged; (e) restriction undoes restoration;
      (f) the label correspondence;
    - general: (e), (f) and the shape facts;
    - exposed premises: [e₁'' = E'[r'']] (the inner package's reduct, which
      [ReductPackageAt] alone does not tie to the step), and, only when the
      redex is a call, the called declaration's T-FunctionDef derivation at
      [Θ] (lem:preservation-ap's [ap_fun]). The census needs it: a region
      free in an untyped body would survive into the reduct.

    Nothing here reconciles allocation environments or transports the
    continuation (the next file). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces StoreWF Results.StoreWF Alloc Effects KeyImage
  Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv Results.LSBridge
  Results.LRBridge Results.Restriction Results.InertRestore Results.InertWeaken Results.BinderScope Results.Descent
  Results.Inversion
  Results.CfgClause Results.TransportDefs Results.PreservationLV Results.LEScope Results.LECarry Results.StepMeta
  Results.PackageFocus Results.LERemoval Results.LELinked Results.ReductNames.

(** ** Sorts and observations *)

Lemma AOfSort_restore DD Θ Q A : AOfSort DD Θ A → AOfSort DD Θ (a_restore Q A).
Proof. intros H R f Hf. apply a_restore_cases in Hf as [Hf|(_ & _ & ?)]; [by apply H|done]. Qed.

(** [ObsEq] is equality of the optional observations. *)
Lemma ObsEq_obs_at DD Θ A1 A2 q : ObsEq DD Θ A1 A2 q ↔ obs_at DD Θ A1 q = obs_at DD Θ A2 q.
Proof.
  split.
  - intros H. destruct (obs_at DD Θ A1 q) as [o|] eqn:E1.
    + symmetry. apply obs_at_spec, H, obs_at_spec, E1.
    + destruct (obs_at DD Θ A2 q) as [o|] eqn:E2; [|done].
      apply obs_at_spec, H, obs_at_spec in E2. congruence.
  - intros H o. rewrite <-!obs_at_spec, H. done.
Qed.

Lemma ObsEq_decide DD Θ A1 A2 q : {ObsEq DD Θ A1 A2 q} + {¬ ObsEq DD Θ A1 A2 q}.
Proof.
  destruct (decide (obs_at DD Θ A1 q = obs_at DD Θ A2 q)) as [H|H]; [left|right]; rewrite ObsEq_obs_at; done.
Qed.

(** The observation at [q] reads only [q]'s region's entry. *)
Lemma obs_at_region DD Θ A1 A2 q : A1 !! pos_region q = A2 !! pos_region q → obs_at DD Θ A1 q = obs_at DD Θ A2 q.
Proof. intros H. unfold obs_at, observe. by rewrite H. Qed.

(** ** The step renaming against removal *)

(** A key image respects a pointwise relation (collisions read only keys). *)
Lemma kimg_rel {K V} `{Countable K} (hk : K → K) (P : V → V → Prop) (m1 m2 : gmap K V) :
  (∀ k, opt_rel P (m1 !! k) (m2 !! k)) → ∀ k, opt_rel P (kimg hk id m1 !! k) (kimg hk id m2 !! k).
Proof.
  intros Hm.
  assert (Hc : ∀ k, kcollides hk m1 k = kcollides hk m2 k).
  { intros k. destruct (kcollides hk m1 k) eqn:E1, (kcollides hk m2 k) eqn:E2; try done; exfalso.
    - apply kcollides_spec in E1 as (k2 & v2 & Hk2 & Hne & Heq). specialize (Hm k2). rewrite Hk2 in Hm.
      destruct (m2 !! k2) as [w2|] eqn:E; [|done].
      assert (kcollides hk m2 k = true) as Hx by (apply kcollides_spec; by exists k2, w2). congruence.
    - apply kcollides_spec in E2 as (k2 & v2 & Hk2 & Hne & Heq). specialize (Hm k2). rewrite Hk2 in Hm.
      destruct (m1 !! k2) as [w1|] eqn:E; [|done].
      assert (kcollides hk m1 k = true) as Hx by (apply kcollides_spec; by exists k2, w1). congruence. }
  intros k'. destruct (kimg hk id m1 !! k') as [v1|] eqn:E1.
  - apply lookup_kimg in E1 as (k & v & Hk & Hcol & -> & ->). specialize (Hm k). rewrite Hk in Hm.
    destruct (m2 !! k) as [v2|] eqn:Hk2; [|done].
    rewrite (proj2 (lookup_kimg hk id m2 (hk k) v2)); [done|]. exists k, v2. by rewrite <-Hc.
  - destruct (kimg hk id m2 !! k') as [v2|] eqn:E2; [exfalso|done].
    apply lookup_kimg in E2 as (k & v & Hk & Hcol & -> & ->). specialize (Hm k). rewrite Hk in Hm.
    destruct (m1 !! k) as [v1|] eqn:Hk1; [|done].
    assert (kimg hk id m1 !! hk k = Some (id v1)) as Hx; [|congruence].
    apply lookup_kimg. exists k, v1. by rewrite Hc.
Qed.

Lemma sr_aenv_proper k A B : AEnvEq A B → AEnvEq (sr_aenv k A) (sr_aenv k B).
Proof.
  intros H. destruct k as [|L Lf|R0 Rf]; cbn [sr_aenv].
  - done.
  - by apply am_aenv_proper_g.
  - unfold rg_aenv. exact (kimg_rel (rrepl R0 Rf) AStateEq A B H).
Qed.

Lemma a_drop_None Q A R : A !! R = None → a_drop Q A !! R = None.
Proof. intros H. rewrite a_drop_lookup. by case_decide. Qed.

(** Off [Q], removing [Q] before the renaming changes no lookup, when the
    renamed-from region is off [Q] and the target is not yet a key. *)
Lemma sr_aenv_drop_off k Q A R : R ∉ Q → (∀ R0 Rf, k = SR_region R0 Rf → R0 ∉ Q ∧ A !! Rf = None) →
  sr_aenv k (a_drop Q A) !! R = sr_aenv k A !! R.
Proof.
  intros HR Hk. destruct k as [|L Lf|R0 Rf]; cbn [sr_aenv].
  - by apply a_drop_out.
  - unfold am_aenv. rewrite !lookup_fmap. by rewrite a_drop_out.
  - destruct (Hk R0 Rf eq_refl) as [H0 Hf].
    rewrite (rg_aenv_swp R0 Rf A Hf), (rg_aenv_swp R0 Rf (a_drop Q A) (a_drop_None Q A Rf Hf)).
    destruct (decide (R = R0)) as [->|Hne0]; [rewrite !rg_aenv_swp_R; by rewrite (a_drop_None Q A Rf Hf), Hf|].
    destruct (decide (R = Rf)) as [->|HneF]; [rewrite !rg_aenv_swp_Rf; by apply a_drop_out|].
    rewrite !rg_aenv_swp_other by done. by apply a_drop_out.
Qed.

(** On [Q], the renamed environment with [Q] removed keys nothing, when
    the renaming's target is off [Q]. *)
Lemma sr_aenv_drop_in k Q A R : R ∈ Q → (∀ R0 Rf, k = SR_region R0 Rf → Rf ∉ Q) → sr_aenv k (a_drop Q A) !! R = None.
Proof.
  intros HR Hk. destruct k as [|L Lf|R0 Rf]; cbn [sr_aenv].
  - by apply a_drop_in.
  - unfold am_aenv. rewrite lookup_fmap. by rewrite a_drop_in.
  - unfold rg_aenv. destruct (kimg (rrepl R0 Rf) id (a_drop Q A) !! R) as [s|] eqn:E; [exfalso|done].
    apply lookup_kimg in E as (k' & v & Hk' & _ & Heq & _). rewrite a_drop_lookup in Hk'.
    destruct (decide (k' ∈ Q)) as [|Hk'Q]; [done|]. unfold rrepl in Heq.
    destruct (decide (k' = R0)) as [->|]; subst R; [by apply (Hk R0 Rf eq_refl)|done].
Qed.

(** An unstarted entry away from the renamed region and its target stays. *)
Lemma sr_aenv_unstarted k A R : A !! R = Some Unstarted →
  (∀ R0 Rf, k = SR_region R0 Rf → R ≠ R0 ∧ R ≠ Rf ∧ A !! Rf = None) → sr_aenv k A !! R = Some Unstarted.
Proof.
  intros HA Hk. destruct k as [|L Lf|R0 Rf]; cbn [sr_aenv].
  - done.
  - unfold am_aenv. by rewrite lookup_fmap, HA.
  - destruct (Hk R0 Rf eq_refl) as (H0 & H1 & Hf). rewrite (rg_aenv_swp R0 Rf A Hf), rg_aenv_swp_other by done. done.
Qed.

(** ** What restoration keeps *)

Lemma rq_al_parts Q Ω : ac_A (rq_al Q Ω) = a_restore Q (ac_A Ω) ∧ ac_N (rq_al Q Ω) = ac_N Ω ∧ ac_U (rq_al Q Ω) = ac_U Ω.
Proof. done. Qed.

(** The rule constructor is kept; only [let]'s intermediate context and
    [letregion]'s recorded environment are restored. *)
Lemma rq_rule_keeps Q r :
  rule_name (rq_rule Q r) = rule_name r ∧
  (∀ mid, r = RLet mid → rq_rule Q r = RLet (rq_al Q mid)) ∧
  (∀ A2 U2, r = RLetRegion A2 U2 → rq_rule Q r = RLetRegion (a_restore Q A2) U2) ∧
  ((∀ mid, r ≠ RLet mid) → (∀ A2 U2, r ≠ RLetRegion A2 U2) → rq_rule Q r = r).
Proof.
  destruct r; cbn [rq_rule rule_name]; (split; [done|]); split_and!; intros; try congruence; exfalso; eauto.
Qed.

(** At every node: the same rule constructor, [Θ], typing context,
    subject, located type, [N] and [U] in and out; the allocation
    environments restored. *)
Lemma rq_lab_keeps Q lab :
  lrule (rq_lab Q lab) = rq_rule Q (lrule lab) ∧ lconcl (rq_lab Q lab) = rq_judg Q (lconcl lab) ∧
  rule_name (lrule (rq_lab Q lab)) = rule_name (lrule lab) ∧
  judg_theta (lconcl (rq_lab Q lab)) = judg_theta (lconcl lab) ∧
  jsubj (lconcl (rq_lab Q lab)) = jsubj (lconcl lab) ∧
  (∀ Θ G Ω e t Ω', lconcl lab = JExp (MkEJ Θ G Ω e t Ω') →
     lconcl (rq_lab Q lab) = JExp (MkEJ Θ G (rq_al Q Ω) e t (rq_al Q Ω'))) ∧
  (∀ Θ s G Ω p t Ω', lconcl lab = JPat (MkPJ Θ s G Ω p t Ω') →
     lconcl (rq_lab Q lab) = JPat (MkPJ Θ s G (rq_al Q Ω) p t (rq_al Q Ω'))) ∧
  ((∀ j, lconcl lab ≠ JExp j) → (∀ j, lconcl lab ≠ JPat j) → lconcl (rq_lab Q lab) = lconcl lab).
Proof.
  destruct lab as [r J]. unfold rq_lab. cbn [lrule lconcl]. split_and!; [done|done|apply rq_rule_keeps| | | | |].
  - by destruct J as [[]|[]| |].
  - by destruct J as [[]|[]| |].
  - by intros ?????? ->.
  - by intros ??????? ->.
  - intros H1 H2. destruct J as [j|j| |]; [by destruct (H1 j)|by destruct (H2 j)|done|done].
Qed.

Lemma IsNode_rq Q t p : IsNode (rq_tree Q t) p ↔ IsNode t p.
Proof. unfold IsNode. rewrite subtree_at_rq. apply fmap_is_Some. Qed.

(** ** The package's own facts *)

Section proj.
  Context (DD : Decls) (FD : list FunDecl) (b : Boot) (Dstep : rtree TLabel) (J : EJ) (Ntgt Utgt : LocSet)
    (S : Store) (M : MEnv) (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (e'' : Expr) (Fout E : Ctx) (sd : StepData)
    (Σ'' : LocSet) (C'' : CEnv) (A'' : AEnv) (N'' U'' : LocSet) (A''' : AEnv) (V : LocSet) (D'' : rtree TLabel).
  Context (H : ReductPackageAt DD FD b Dstep J Ntgt Utgt S M Θ'' S'' M'' e'' Fout E sd Σ'' C'' A'' N'' U'' A''' V D'').

  Local Ltac proj := unfold ReductPackageAt, LocallyProvided in H; cbv zeta in H; decompose [and] H; assumption.

  Lemma rpa_valid : TValid DD FD D''.
  Proof. proj. Qed.

  Lemma rpa_concl : tconcl D'' = JExp (MkEJ Θ'' (MkTyCtx (tc_G (ej_ty J)) Σ'' C'') (MkAlCtx A'' N'' U'') e''
    (rn_lty (sd_ren sd) (ej_t J))
    (MkAlCtx A''' (rn_locset (sd_ren sd) (ac_N (ej_out J))) (rn_locset (sd_ren sd) (ac_U (ej_out J)) ∪ V))).
  Proof. proj. Qed.

  Lemma rpa_inv : WfInv DD FD b Θ'' (MkTyCtx (tc_G (ej_ty J)) Σ'' C'') (MkAlCtx A'' N'' U'') M'' S'' e''.
  Proof. proj. Qed.

  (** loc:aenv and loc:aenv3: a new region key, against the renamed input
      and output, is locally provided. *)
  Lemma rpa_akey : ∀ R s, A'' !! R = Some s → rn_aenv (sd_ren sd) (ac_A (ej_in J)) !! R = None →
    RegionLocal (ej_e J) (sd_regions sd) R ∧ ∀ f π a, s = Started f → f π = Some a → AtomLocal (ej_e J) (sd_atoms sd) a.
  Proof. proj. Qed.

  Lemma rpa_okey : ∀ R s, A''' !! R = Some s → rn_aenv (sd_ren sd) (ac_A (ej_out J)) !! R = None →
    RegionLocal (ej_e J) (sd_regions sd) R ∧ ∀ f π a, s = Started f → f π = Some a → AtomLocal (ej_e J) (sd_atoms sd) a.
  Proof. proj. Qed.

  (** The package derivation is clause-complete: rp:invariant's ⊢wfdecl
      and adequate frame give lem:clause-complete-declared's hypotheses at
      its root (the subject's regions and [letregion] annotations, [Γ]'s
      regions). *)
  Theorem rpa_cc : ClauseComplete D''.
  Proof.
    pose proof rpa_inv as (_ & Hwf & _ & Hadq).
    pose proof Hadq as (_ & _ & H3 & _ & _ & _ & _ & _ & H9 & _).
    cbn [judg_frame af_subjects from_option] in H3. apply Forall_cons in H3 as [He _].
    destruct (ExprAdq_declared_lr (DD := DD) Θ'' e'' He) as [HD Hlr].
    apply (lem_clause_complete_declared_exp D'' Θ'' _ _ e'' _ _ Hwf rpa_valid rpa_concl); [|exact Hlr].
    intros R τ [HR|HR] HL; [exact (HD R τ HR HL)|].
    destruct (H9 R (or_introl (or_introl HR))) as (τ' & HL' & Hd). rewrite HL in HL'. by injection HL' as <-.
  Qed.
End proj.

(** ** The linkage *)

(** The actual step at the whole expression's context is the inner linked
    step under [E'], with the explicit subject equation; the footprint and
    freshness are the one basic step's. *)
Lemma le_link_inner DD FD Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' sd (J1 : EJ) e1'' :
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  ej_e J1 = fill E' r → e1'' = fill E' r'' →
  StepMeta DD FD Θ S M (ctx_comp (ctx_comp Eout (CLet x t1 CHole e2)) E') r Θ'' S'' M'' r'' sd ∧
  LinkedStep DD FD Θ S M J1 e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' r r'' Θ'' S'' M'' ∧
  fill (ctx_comp Eout (CLet x t1 CHole e2)) e1'' = fill Eout (ELet x t1 e1'' e2) ∧
  fill (ctx_comp Eout (CLet x t1 E' e2)) r'' = fill (ctx_comp Eout (CLet x t1 CHole e2)) e1'' ∧
  footprint FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r =
    footprint FD Θ S M (ctx_comp (ctx_comp Eout (CLet x t1 CHole e2)) E') r ∧
  (∀ n, FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD n ↔
     FreshForTransition Θ S M (ctx_comp (ctx_comp Eout (CLet x t1 CHole e2)) E') r FD n).
Proof.
  intros Hm HJ ->. rewrite (le_ctx_footprint Eout x t1 E' e2) in Hm |- *. split_and!; try done.
  - split; [exact (proj1 Hm)|by split].
  - apply le_fill.
  - by rewrite fill_comp.
Qed.

(** At a D-App step, the redex node of [D₁] is the actual T-App, whose
    output is the step's call output; the restricted first premise has its
    restriction there; the step renames nothing and keeps [Θ], [S], [M]. *)
Lemma le_dapp_node DD FD Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' sd D1 G Ωin O1 (Q' : gset Region) lout :
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  TValid DD FD D1 → tconcl D1 = JExp (MkEJ Θ G Ωin (fill E' r) t1 O1) →
  sd_callOut sd = Some lout →
  ∃ fn locs vs ts xs ef ks Ω0 t0 Ω0',
    r = EApp fn locs vs ∧ locs !! length vs = Some lout ∧
    subtree_at D1 (ctx_addr E') = Some (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 r t0 Ω0'))) ks) ∧
    lty_loc t0 = lout ∧ AlCtxEq Ω0 Ωin ∧
    subtree_at (rs_tree Q' D1) (ctx_addr E') =
      Some (rs_tree Q' (RNode (MkTLabel (RApp ts xs ef) (JExp (MkEJ Θ G Ω0 r t0 Ω0'))) ks)) ∧
    Θ'' = Θ ∧ S'' = S ∧ M'' = M ∧ sd_ren sd = sr_ren SR_id ∧
    (∀ k, StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k → k = SR_id).
Proof.
  intros Hm Hv Hc Hco. destruct (step_meta_row DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [Hb Hnb].
  destruct (sd_bound sd) as [[l le]|] eqn:Eb.
  { destruct (Hb l le eq_refl) as (_ & Hn & _). congruence. }
  destruct (Hnb eq_refl) as [(_ & Hn & _)|[(K & l & vs & _ & _ & _ & Hn & _)|Happ]]; [congruence|congruence|].
  destruct Happ as (fn & locs & vs & ts & xs & ef & lout' & -> & Hfl & Hl & Hco' & _).
  rewrite Hco in Hco'. injection Hco' as <-.
  destruct (inv_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Hm)) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & HΘ & HS & HM & _).
  assert (Hk : ∀ k, StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) (EApp fn locs vs) Θ'' M'' r'' k → k = SR_id).
  { intros [|L Lf|R0 Rf] Hk; [done| |]; cbn in Hk.
    - destruct Hk as (_ & ρ & le' & e & c & Hr & _). discriminate.
    - destruct Hk as (τ & e & Hr & _). discriminate. }
  destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ (proj1 Hm)) as [k0 Hk0].
  pose proof (Hk k0 Hk0) as ->.
  destruct (descent_node (DD := DD) (FD := FD) E' D1 Θ G Ωin (EApp fn locs vs) t1 O1 Hv Hc)
    as (u & Ω0 & t0 & Ω0' & Hu & Hvu & Hcu & HΩ & _).
  destruct (tinv_app (DD := DD) (FD := FD) u Θ G Ω0 fn locs vs t0 Ω0' Hvu Hcu) as (ts' & xs' & ef' & ks & -> & Hrule & _).
  assert (Hout : lty_loc t0 = lout).
  { destruct G as [Γ Σ C], Ω0 as [A0 N0 U0], Ω0' as [A0' N0' U0']. cbn in Hrule.
    destruct Hrule as (_ & _ & _ & _ & _ & _ & Hlo & _). rewrite Hl in Hlo. by injection Hlo. }
  exists fn, locs, vs, ts', xs', ef', ks, Ω0, t0, Ω0'. split_and!; try done.
  - by rewrite subtree_at_rs, Hu.
  - exact (step_meta_ren DD FD _ _ _ _ _ _ _ _ _ _ _ Hm Hk0).
Qed.

(** ** Restoration at the actual reduct *)

Theorem le_restore_q {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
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
  (* exposed: the inner package's reduct is the step's *)
  e1'' = fill E' r'' →
  (* exposed, read only at a call: the called declaration is typed at Θ *)
  (∀ fn locs vs, r = EApp fn locs vs → ∀ fd, fd ∈ FD → fd_name fd = fn → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  (* (a) absent keys: neither of the package's environments keys Q′ *)
  (∀ R, R ∈ Q' → A'' !! R = None ∧ A''' !! R = None) ∧
  (* (b) the reduct subject avoids Q′ *)
  QAvoids Q' (expr_names e1'') ∧
  (* (c) the restored derivation *)
  TValid DD FD (rq_tree Q' D'') ∧ ClauseComplete (rq_tree Q' D'') ∧
  tconcl (rq_tree Q' D'') = JExp (MkEJ Θ'' (MkTyCtx Γ Σ'' C'') (MkAlCtx (a_restore Q' A'') N'' U'') e1''
      (rn_lty (sd_ren sd) t1)
      (MkAlCtx (a_restore Q' A''') (rn_locset (sd_ren sd) (ac_N O1)) (rn_locset (sd_ren sd) (ac_U O1) ∪ V))) ∧
  (* (d) unstarted entries exactly at Q′, every other key unchanged *)
  (∀ R, R ∈ Q' → a_restore Q' A'' !! R = Some Unstarted ∧ a_restore Q' A''' !! R = Some Unstarted) ∧
  (∀ R, R ∉ Q' → a_restore Q' A'' !! R = A'' !! R ∧ a_restore Q' A''' !! R = A''' !! R) ∧
  (* (e) restriction undoes restoration *)
  rs_tree Q' (rq_tree Q' D'') = rs_tree Q' D'' ∧
  (* (f) node by node, the restored label *)
  (∀ p, label_at (rq_tree Q' D'') p = rq_lab Q' <$> label_at D'' p).
Proof.
  intros Q' H Hm HD1 Hc1 Hpkg He1 Hfun.
  (* the step's renaming *)
  destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ (proj1 Hm)) as [k Hk].
  pose proof (step_meta_ren DD FD _ _ _ _ _ _ _ _ _ _ _ Hm Hk) as Hρ.
  (* Q′'s regions occur in the whole expression, so none is fresh at the step *)
  assert (Hwhole : ∀ R, NRegion R ∈ expr_names e2 →
            NRegion R ∈ expr_names (fill (ctx_comp Eout (CLet x t1 E' e2)) r)).
  { intros R HR. rewrite fill_comp. apply expr_names_fill. cbn [fill expr_names]. set_solver. }
  assert (HQfresh : ∀ R, R ∈ Q' → ¬ FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R)).
  { intros R HR [Hf _]. apply elem_of_le_Q in HR as (H2 & _ & _). apply Hf. unfold transition_names.
    apply elem_of_app. right. apply elem_of_app. right. apply elem_of_app. left. by apply Hwhole. }
  assert (HQsd : ∀ R, R ∈ Q' → R ∉ sd_regions sd).
  { intros R HR Hin. apply (HQfresh R HR). exact (proj2 (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) R Hin). }
  assert (HQloc : ∀ R, R ∈ Q' → ¬ RegionLocal (fill E' r) (sd_regions sd) R).
  { intros R HR [Hin|Hin]; [apply elem_of_le_Q in HR as (_ & _ & Hn); by apply Hn|by apply (HQsd R HR)]. }
  assert (Hrfree : ∀ R0 Rf, k = SR_region R0 Rf → Rf ∉ Q').
  { intros R0 Rf -> HRf. cbn in Hk. destruct Hk as (τ & e & _ & _ & _ & Hf). by apply (HQfresh Rf HRf). }
  (* (a) *)
  assert (Ha : ∀ R, R ∈ Q' → A'' !! R = None ∧ A''' !! R = None).
  { pose proof (rpa_akey _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hak.
    pose proof (rpa_okey _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hok.
    cbn [ej_in ej_out ej_e ac_A rs_al] in Hak, Hok. rewrite Hρ in Hak, Hok. cbn [rn_aenv sr_ren] in Hak, Hok.
    intros R HR. split.
    - destruct (A'' !! R) as [s|] eqn:E; [exfalso|done].
      destruct (Hak R s E) as [Hl _]; [by apply sr_aenv_drop_in|]. by apply (HQloc R HR).
    - destruct (A''' !! R) as [s|] eqn:E; [exfalso|done].
      destruct (Hok R s E) as [Hl _]; [by apply sr_aenv_drop_in|]. by apply (HQloc R HR). }
  (* (b): the census at the linked step, not the first premise's avoidance *)
  assert (Hb : QAvoids Q' (expr_names e1'')).
  { intros R HR Hn. rewrite He1 in Hn. pose proof HR as HR'. apply elem_of_le_Q in HR' as (H2 & _ & Hn1).
    pose proof Hm as Hm'. rewrite step_meta_ctx in Hm'.
    refine (fill_reduct_avoids DD FD _ _ _ _ _ _ _ _ _ _ _ R Hm' _ Hn1 _ Hn).
    - rewrite <-le_ctx_footprint. by apply Hwhole.
    - intros fn locs vs ts xs ef Hr (fd & Hfd & Hname & _ & _ & Hbody & _) Hf. subst ef.
      destruct (Hfun fn locs vs Hr fd Hfd Hname) as (Nb & ks & Hv & Hcc).
      apply (body_free_isolated DD FD Θ (ELet x t1 (fill E' r) e2) (b_atom b) (b_reg b) fd Nb ks (NRegion R)
        (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hfd Hv Hcc Hf); [done|]. cbn [expr_names]. set_solver. }
  pose proof (rpa_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hv''.
  pose proof (rpa_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hc''.
  pose proof (rpa_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hcc''.
  split_and!.
  - exact Ha.
  - exact Hb.
  - apply TValid_rq; [done|]. rewrite Hc''. exact Hb.
  - by apply ClauseComplete_rq.
  - rewrite tconcl_rq, Hc''. reflexivity.
  - intros R HR. destruct (Ha R HR) as [H1 H2]. split; by apply a_restore_new.
  - intros R HR. split; by apply a_restore_out.
  - apply rs_rq_tree.
  - intros p0. apply label_at_rq.
Qed.
