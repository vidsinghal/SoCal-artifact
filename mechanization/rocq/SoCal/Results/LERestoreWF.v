(** * lem:preservation-le: well-formedness of the restored input at the inner package's post-state

    lem:preservation-le's paragraph "Restoring them" and the store half of
    its rebuilt invariant: the regions [Q′ = le_Q (A_Ω) (E'[r]) e₂] that
    the removal stage ([SoCal.Results.LERemoval]) took out of the first
    premise come back, as unstarted entries, in the inner package's input
    [A''] ([a_restore Q′ A'']), and store well-formedness holds there —
    read at the inner package's own post-state [Θ''], [S''], [M''] (its
    rp:invariant, which is the actual step's post-state: the package and
    [StepMeta] share it), never at [D_root]'s restored components.

    ** Positions, not atom freshness

    awf:unstarted at a restored key [R] asks that [M''] resolve no
    [L^{R.π}]. A resolution ([MRes]) walks a key of [M''] at a prefix
    position [R.π₀] of the same region [R]. So what matters is the region
    of every key the step adds to [M], not whether its atom is fresh:
    - [step_menv_region]: read off the actual [BasicStep], a key of [M'']
      is a key of [M] with the same cursor, or stands at a position whose
      region the redex names. The four [letloc] contractions add one key at
      the redex binder's own position [loc_pos l] ([step_menv]); D-Case
      adds its field bindings at [case_pos (loc_pos ls) …], the
      scrutinee's region ([case_binds_cases], [case_pos_region]); every
      other rule keeps [M]. (No rule freshens a region while extending [M]:
      D-LetRegion keeps [M], so the "or a region the step freshens"
      alternative is not needed.)
    - [step_theta_keep]: a region the step does not freshen keeps its [Θ]
      entry (only D-LetRegion changes [Θ], at its fresh [R_f]).
    - [unresolved_step], [unresolved_step_fresh]: a region the redex does
      not name (and, for the move of [Θ], the step does not freshen),
      unresolved at [(Θ, M)], is unresolved at [(Θ'', M'')].

    ** The three readings at a region of [Q′]

    - absent key: [A'' !! R = None], [A''' !! R = None]
      ([le_restore_absent], le_restore_q's (a), here without its two exposed
      premises and without [PresHyps]: rp:local against the renamed,
      [Q′]-free input, the region being neither a name of [E'[r]] nor fresh
      at the step);
    - unstarted entry: [a_restore Q′ A'' !! R = Some Unstarted]
      (le_restore_q's (d)); its awf:unstarted obligation is
      [Unresolved DD Θ'' M'' R] ([le_restored_unresolved]: from
      [le_removal_absent]'s [Unresolved DD Θ M R] — the outer awf:unstarted
      at [A_Ω(R) = φ] — with [R] named by [e₂] but not by [E'[r]], so not by
      the redex and not fresh at the step);
    - started family with undefined observation: restoration never makes
      one ([a_restore] adds only [Unstarted] at absent keys), and the
      clauses guarded by a location observation are unchanged
      ([observe_restore_loc] inside [inert_restore_storewf]).

    ** What [le_restored_wf] establishes, kept apart

    At the inner package's [Θ''], [Σ''], [C''], [N''], [U''], [M''], [S''],
    given the induction input [AOfSort Θ'' A''] (supplied beside the
    package, [Results.LEInterface]):
    - allocation sort: [AOfSort Θ'' (a_restore Q′ A'')] and
      [AOfSort Θ'' (a_restore Q′ A''')] ([rpa_restored_sorts]);
    - [AllocWF] at [a_restore Q′ A''] (StoreWF's allocation conjunct);
    - [StoreWF] at [a_restore Q′ A''] ([lem_inert_restore] with the inner
      [StoreWF], ⊢wfdecl and write log from [rpa_inv]);
    - the write log at [AllocPos Θ'' M''] and ⊢wfdecl, the inner package's
      verbatim.
    [WfInv]'s store item reads the input only, so nothing is claimed of the
    restored output's [AllocWF]/[StoreWF]. Adequacy is proved separately
    ([le_adequacy], [SoCal.Results.LEOuterStatic]), so the outer package's
    [WfInv] (rp:invariant) is not claimed here.

    Constructive; no new axiom. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Rename Prepare
  Results.Prepare Dynamic Results.Dynamic Package Traces StoreWF Results.StoreWF Alloc Effects KeyImage
  Results.KeyImage AtomMap Results.AtomMap RegionMap Results.RegionMap Results.RegionEquiv Resolve
  Results.Rooted Results.Restriction Results.InertRestore Results.InertWeaken Results.BinderScope Results.Descent
  Results.Inversion Results.AllocDomain Results.Effects Results.Alloc Results.StoreCase
  Results.CfgClause Results.TransportDefs Results.PreservationLV Results.LEScope Results.LECarry
  Results.StepMeta Results.PackageFocus Results.LERemoval Results.LELinked Results.ReductNames
  Results.LERestore Results.LEInterface.

(** ** The step's own allocation *)

Section step.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Every key of [M'] is a key of [M] with the same cursor, or stands at
      a position whose region the redex names. *)
  Theorem step_menv_region Θ S M E r Θ' S' M' r' l c :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → M' !! l = Some c →
    M !! l = Some c ∨ NRegion (pos_region (loc_pos l)) ∈ expr_names r.
  Proof.
    intros Hst Hl.
    assert (Hcase : ∀ v pats, r = ECase v pats → M !! l = Some c ∨ NRegion (pos_region (loc_pos l)) ∈ expr_names r).
    { intros v pats ->. apply inv_case in Hst.
      destruct Hst as (ls & i & CF & K & τ & τs & κ & bs & eκ & n & m & p & d & g & f & τf & cj & Lfs & θ & Hrest).
      destruct_and! Hrest. subst.
      apply lookup_union_Some_raw in Hl as [Hb|[_ HM]]; [right|by left].
      apply case_binds_cases in Hb as (h & L & _ & -> & _).
      cbn [expr_names val_names loc_pos]. rewrite case_pos_region. apply elem_of_app. left. apply loc_region_names. }
    destruct (step_menv _ _ _ _ _ _ _ _ _ Hst) as [->|[(l0 & le & e & lf & c0 & -> & -> & _ & Hp)|(v & pats & _ & Hr & _)]].
    - by left.
    - destruct (decide (l = lf)) as [->|Hne].
      + right. rewrite Hp. cbn [expr_names]. apply elem_of_app. left. apply loc_region_names.
      + left. by rewrite lookup_insert_ne in Hl.
    - exact (Hcase v pats Hr).
  Qed.

  (** A region the step does not freshen keeps its [Θ] entry. *)
  Lemma step_theta_keep Θ S M E r Θ' S' M' r' R :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → ¬ FreshForTransition Θ S M E r FD (NRegion R) → Θ' !! R = Θ !! R.
  Proof.
    intros Hst Hnf. destruct (step_theta _ _ _ _ _ _ _ _ _ Hst) as [->|(R0 & τ & e & Rf & Hr & _ & _)]; [done|].
    subst r. apply inv_letregion in Hst as (Rf' & Hf & -> & _).
    rewrite lookup_insert_ne; [done|]. intros ->. by apply Hnf.
  Qed.

  (** A region the redex does not name stays unresolved as [M] grows. *)
  Lemma unresolved_step Θ S M E r Θ' S' M' r' R :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → NRegion R ∉ expr_names r →
    Unresolved DD Θ' M R → Unresolved DD Θ' M' R.
  Proof.
    intros Hst Hn Hu L π (c & π0 & π1 & τR & τ0 & c0 & HM & Hp & HR & HT & HP & Hc). cbn in HM, Hp, HR.
    destruct (step_menv_region _ _ _ _ _ _ _ _ _ _ _ Hst HM) as [HM0|Hin].
    - apply (Hu L π). exists c, π0, π1, τR, τ0, c0. cbn. by split_and!.
    - by apply Hn.
  Qed.

  (** Both moves: [(Θ, M)] to [(Θ', M')]. *)
  Corollary unresolved_step_fresh Θ S M E r Θ' S' M' r' R :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → NRegion R ∉ expr_names r →
    ¬ FreshForTransition Θ S M E r FD (NRegion R) →
    Unresolved DD Θ M R → Unresolved DD Θ' M' R.
  Proof.
    intros Hst Hn Hnf Hu. apply (unresolved_step _ _ _ _ _ _ _ _ _ _ Hst Hn).
    apply (Unresolved_theta DD Θ); [symmetry; exact (step_theta_keep _ _ _ _ _ _ _ _ _ _ Hst Hnf)|done].
  Qed.
End step.

(** ** At the actual T-Let and step *)

(** A region of [Q′] is named by [e₂], so by the whole expression: it is
    not fresh at the step. *)
Lemma le_Q_not_fresh FD Θ S M Eout x t1 E' r e2 (A : AEnv) R :
  R ∈ le_Q A (fill E' r) e2 →
  ¬ FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R).
Proof.
  intros HR [Hf _]. apply elem_of_le_Q in HR as (H2 & _ & _). apply Hf. unfold transition_names.
  apply elem_of_app. right. apply elem_of_app. right. apply elem_of_app. left.
  rewrite fill_comp. apply expr_names_fill. cbn [fill expr_names]. set_solver.
Qed.

(** le_restore_q's (a), from the step metadata and the package alone:
    neither of the inner package's allocation environments keys [Q′]. *)
Lemma le_restore_absent {DD FD b Θ S M Eout Γ Σ C Ω x t1 E' r e2 Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  ∀ R, R ∈ Q' → A'' !! R = None ∧ A''' !! R = None.
Proof.
  intros Q' Hm Hpkg.
  destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ (proj1 Hm)) as [k Hk].
  pose proof (step_meta_ren DD FD _ _ _ _ _ _ _ _ _ _ _ Hm Hk) as Hρ.
  assert (HQfresh : ∀ R, R ∈ Q' → ¬ FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R)).
  { intros R HR. exact (le_Q_not_fresh FD Θ S M Eout x t1 E' r e2 (ac_A Ω) R HR). }
  assert (HQsd : ∀ R, R ∈ Q' → R ∉ sd_regions sd).
  { intros R HR Hin. apply (HQfresh R HR). exact (proj2 (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) R Hin). }
  assert (HQloc : ∀ R, R ∈ Q' → ¬ RegionLocal (fill E' r) (sd_regions sd) R).
  { intros R HR [Hin|Hin]; [apply elem_of_le_Q in HR as (_ & _ & Hn); by apply Hn|by apply (HQsd R HR)]. }
  assert (Hrfree : ∀ R0 Rf, k = SR_region R0 Rf → Rf ∉ Q').
  { intros R0 Rf -> HRf. cbn in Hk. destruct Hk as (τ & e & _ & _ & _ & Hf). by apply (HQfresh Rf HRf). }
  pose proof (rpa_akey _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hak.
  pose proof (rpa_okey _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as Hok.
  cbn [ej_in ej_out ej_e ac_A rs_al] in Hak, Hok. rewrite Hρ in Hak, Hok. cbn [rn_aenv sr_ren] in Hak, Hok.
  intros R HR. split.
  - destruct (A'' !! R) as [s|] eqn:E; [exfalso|done].
    destruct (Hak R s E) as [Hl _]; [by apply sr_aenv_drop_in|]. by apply (HQloc R HR).
  - destruct (A''' !! R) as [s|] eqn:E; [exfalso|done].
    destruct (Hok R s E) as [Hl _]; [by apply sr_aenv_drop_in|]. by apply (HQloc R HR).
Qed.

(** Every region of the actual [le_Q] set [Q′] is unresolved at the step's
    post-state [(Θ'', M'')]: not named by the redex, not freshened, and
    unresolved at [(Θ, M)] by the outer awf:unstarted. *)
Theorem le_restored_unresolved {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  ∀ R, R ∈ Q' →
    NRegion R ∉ expr_names r ∧
    ¬ FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R) ∧
    Θ'' !! R = Θ !! R ∧ Unresolved DD Θ M R ∧ Unresolved DD Θ'' M'' R.
Proof.
  intros Q' H Hm R HR. destruct (le_removal_absent H R HR) as (_ & He1 & _ & _ & _ & _ & _ & _ & _ & Hu).
  assert (Hr : NRegion R ∉ expr_names r) by (intros Hn; apply He1; by apply expr_names_fill).
  pose proof (le_Q_not_fresh FD Θ S M Eout x t1 E' r e2 (ac_A Ω) R HR) as Hnf.
  split_and!; [done|done| |done|].
  - exact (step_theta_keep _ _ _ _ _ _ _ _ _ _ (proj1 Hm) Hnf).
  - exact (unresolved_step_fresh _ _ _ _ _ _ _ _ _ _ (proj1 Hm) Hr Hnf Hu).
Qed.

(** The restored input at the inner package's post-state: sort, [AllocWF],
    [StoreWF], and the write log and ⊢wfdecl verbatim. Adequacy is not
    claimed. *)
Theorem le_restored_wf {DD FD b Θ S M Eout Dstep Droot D0 Q p Γ Σ C Ω x t1 E' r e2 τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r'' sd D1 Ωin O1 e1'' Σ'' C'' A'' N'' U'' A''' V D''} :
  let Q' := le_Q (ac_A Ω) (fill E' r) e2 in
  (* the actual T-Let, general rooted *)
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo Ntgt Utgt →
  (* the actual step at the whole expression, with its linked metadata *)
  StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' sd →
  (* the inner package at the [le_Q] restriction of the first premise *)
  ReductPackageAt DD FD b (rs_tree Q' D1) (MkEJ Θ (MkTyCtx Γ Σ C) (rs_al Q' Ωin) (fill E' r) t1 (rs_al Q' O1))
    Ntgt Utgt S M Θ'' S'' M'' e1'' (ctx_comp Eout (CLet x t1 CHole e2)) E' sd Σ'' C'' A'' N'' U'' A''' V D'' →
  (* the induction input: the inner input's sort *)
  AOfSort DD Θ'' A'' →
  (* allocation sort, input and output restored *)
  AOfSort DD Θ'' (a_restore Q' A'') ∧ AOfSort DD Θ'' (a_restore Q' A''') ∧
  (* AllocWF at the restored input *)
  AllocWF DD Θ'' S'' M'' (a_restore Q' A'') N'' ∧
  (* StoreWF at the restored input *)
  StoreWF DD Θ'' Σ'' C'' (a_restore Q' A'') N'' U'' M'' S'' ∧
  (* the write log and ⊢wfdecl, the inner package's *)
  WLog (AllocPos DD Θ'' M'') S'' ∧ WfDecl DD.
Proof.
  intros Q' H Hm Hpkg Hs.
  pose proof (rpa_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg) as (Hlog & Hwf & Hswf & _).
  cbn [tc_S tc_C ac_A ac_N ac_U] in Hswf.
  destruct (rpa_restored_sorts Q' Hpkg Hs) as (_ & Hs1 & Hs2).
  assert (Hst : StoreWF DD Θ'' Σ'' C'' (a_restore Q' A'') N'' U'' M'' S'').
  { apply (lem_inert_restore DD Θ'' Σ'' C'' A'' N'' U'' M'' S'' Q' Hwf Hlog Hswf).
    - intros R HR. exact (proj1 (le_restore_absent Hm Hpkg R HR)).
    - intros R HR. apply unresolved_paths.
      destruct (le_restored_unresolved H Hm R HR) as (_ & _ & _ & _ & Hu). exact Hu. }
  split_and!; try done. destruct Hst as (_ & _ & Ha & _). exact Ha.
Qed.
