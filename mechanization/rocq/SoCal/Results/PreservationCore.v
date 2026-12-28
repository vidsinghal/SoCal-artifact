(** * lem:preservation-core: strengthened preservation, by induction on the evaluation context

    lem:preservation-core (Lean [core_of_cases], [lem_preservation_core],
    [Skeleton/Core.lean]), at its source hypotheses, every case proved:

    - [CoreOut]: the conclusion at an evaluation context [E] — linked
      metadata [sd] for the actual basic contraction at the whole
      expression's context [E_out ∘ E] ([StepMeta]: its renaming ρ =
      [sd_ren sd], its recorded entry, fresh names, row), the reduct
      package at [D_step], [E_out], [E], [sd], the exact reduct subject
      [E[r'']], the package's input and output allocation environments of
      their sorts at [Θ''], [M''] of its sort, and the package derivation
      clause-complete. ρ and the data are the step's own: any other linked
      data equals [sd] or, at D-Case, differs from it only by permuting the
      picks ([core_out_meta]).
    - [core_ctx]: the reusable induction, on the context's depth
      [ctx_depth E] (the number of [let] layers). Every hypothesis is the
      source's: [PresHyps] (general rooted: any [Γ], [D₀], possibly
      nonempty [Q], address [p], containment against [E_out[e]]; its
      [ph_root] has [D_root] derive the whole expression [E_out[e]], as
      the corrected statement, lem:preservation-lv's statement and every
      case lemma state it; Lean proves the more general contract without
      that linkage), the
      function world at [Θ] ([FunWorld]), the bootstrap binding ([MDef]),
      core:bound and core:callout ([CoreBound], [CoreCallout]), the
      supplied target pair (inside [PresHyps]), no location of [N_tgt] on
      an atom the contraction freshens ([StepFreshens]), and the actual
      [BasicStep] at [E_out ∘ E] (whose footprint is the whole expression:
      freshness against [E_out[e]] is the step's own).
      - [E = □]: [core_hole] (the nine cases).
      - [E = let x = E' in e₂]: [le_inner_hyps] gives [D₁⁻ = rs_tree Q′ D₁]
        at the [le_Q] set [Q′] with [PresHyps] one link deeper ([D₀]'s first
        premise, [Q ∪ Q′], [p ++ [0]], context [E_out ∘ (let x = □ in e₂)]);
        [core_conditions_let] (lem:pair-conditions items 2–3) carries
        core:bound and core:callout to its output; the step is the same
        [BasicStep] read at [(E_out ∘ (let x = □ in e₂)) ∘ E'] (the same
        context, [le_ctx_footprint]: nothing is re-chosen); the induction
        hypothesis at [E'] returns the inner package with its [sd], exact
        subject [E'[r'']] and input sort; [lem_preservation_le] gives
        the outer package at the same [sd] and [𝒱].
    - [lem_preservation_core]: the source-facing statement, with the whole
      expression's reduction ([Step], D-Ctx) exported beside it.
    - [lem_preservation_core_package]: the existential form ([ReductPackage]).
    - [lem_preservation_core_focus]: the focused nodes of the original and
      reduct derivations at [ctx_addr E], with the actual row's [PendUp]
      and the cone condition, for reading rp:pending and the cone clause.

    Configuration preservation is [SoCal.Results.CfgPreservation]: it
    derives these hypotheses from a configuration witness ([cfg_core_hyps])
    and rebuilds the configuration (thm:preservation). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Dynamic
  Results.Dynamic Package StoreWF Results.StoreWF Alloc Resolve Results.Inversion Results.AllocDomain
  Results.PendingOut Results.PairConditions Results.PreservationLV Results.ApRooted Results.Rooted
  Results.Restriction Results.InertRestore Results.Descent Results.StepMeta Results.LERemoval Results.LERestore Results.LEInterface Results.PackageFocus
  Results.LEOuter Results.CABridge Results.CoreHole.

(** ** The conclusion at a context *)

Definition CoreOut (DD : Decls) (FD : list FunDecl) (b : Boot) (Θ : Theta) (S : Store) (M : MEnv) (Eout E : Ctx)
    (Dstep : rtree TLabel) (G : TyCtx) (Ω : AlCtx) (r : Expr) (τ̂ : LTy) (Ωo : AlCtx) (Ntgt Utgt : LocSet)
    (Θ'' : Theta) (S'' : Store) (M'' : MEnv) (r'' : Expr) : Prop :=
  ∃ sd Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' sd ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (fill E r) τ̂ Ωo) Ntgt Utgt S M Θ'' S'' M'' (fill E r'') Eout E sd
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    AOfSort DD Θ'' A'' ∧ AOfSort DD Θ'' A''' ∧ MWF DD Θ'' M'' ∧ ClauseComplete D''.

(** The returned data is the step's own, up to D-Case's pick order. *)
Lemma core_out_meta {DD FD Θ S M E r Θ'' S'' M'' r'' sd sd0} :
  StepMeta DD FD Θ S M E r Θ'' S'' M'' r'' sd → StepMeta DD FD Θ S M E r Θ'' S'' M'' r'' sd0 →
  sd0 = sd ∨ ∃ L1 L2, sd0 = ca_sd L1 ∧ sd = ca_sd L2 ∧ L1 ≡ₚ L2.
Proof. intros H H0. exact (step_meta_unique DD FD _ _ _ _ _ _ _ _ _ _ _ H0 H). Qed.

(** ** The induction on the context's depth *)

Theorem core_ctx {DD FD b Θ S M Θ'' S'' M'' r r'' Ntgt Utgt} :
  FunWorld DD FD Θ → MDef DD Θ M (loc_root (b_atom b) (b_reg b)) →
  ∀ n E, ctx_depth E = n →
  ∀ Eout Dstep Droot D0 Q p G Ω τ̂ Ωo,
    PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (fill E r) τ̂ Ωo Ntgt Utgt →
    BasicStep DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' →
    CoreBound Ntgt (fill E r) Ωo → CoreCallout Ntgt (fill E r) Ωo →
    (∀ x, x ∈ Ntgt → ¬ StepFreshens DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' (loc_atom x)) →
    CoreOut DD FD b Θ S M Eout E Dstep G Ω r τ̂ Ωo Ntgt Utgt Θ'' S'' M'' r''.
Proof.
  intros Hfw Hboot n. induction n as [|n IH]; intros E Hn Eout Dstep Droot D0 Q p G Ω τ̂ Ωo H Hst Hb Hco Hfr.
  - (* the empty context: the nine cases *)
    destruct E as [|x t1 E' e2]; [|discriminate]. unfold CoreOut. cbn [fill] in *. rewrite ctx_comp_hole_r in *.
    exact (core_hole H Hst Hfw Hboot Hb Hco Hfr).
  - (* a let layer *)
    destruct E as [|x t1 E' e2]; [discriminate|]. injection Hn as Hn. cbn [fill] in *.
    destruct G as [Γ Σ C].
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
    destruct (ph_rooted_facts H) as (Hcc & _).
    (* the [le_Q]-restricted first premise and its contract, one link deeper *)
    destruct (le_inner_hyps H) as (mid & k0 & k1 & A0 & O0 & D01 & HD & Hc0 & _ & Hmid & _ & _ & _ & _ & H1).
    (* core:bound and core:callout at the first premise (lem:pair-conditions 2–3) *)
    destruct (core_conditions_let (DD := DD) (FD := FD) Dstep Θ Γ Σ C Ω x t1 (fill E' r) e2 τ̂ Ωo _ _ Ntgt
      Hv Hcc Hc Hsb Hb Hco) as (mid' & k0' & k1' & HD' & Hb1 & Hco1).
    rewrite HD in HD'. injection HD' as <- <- <-.
    assert (HN : ac_N (rs_al (le_Q (ac_A Ω) (fill E' r) e2) O0) = ac_N mid) by (destruct Hmid as (_ & HN & _); done).
    assert (Hb1' : CoreBound Ntgt (fill E' r) (rs_al (le_Q (ac_A Ω) (fill E' r) e2) O0))
      by (intros l Hl Ha; rewrite HN; by apply Hb1).
    assert (Hco1' : CoreCallout Ntgt (fill E' r) (rs_al (le_Q (ac_A Ω) (fill E' r) e2) O0))
      by (intros l Hl Ha; rewrite HN; by apply Hco1).
    (* the same basic step, the context presented one layer further in *)
    rewrite le_ctx_footprint in Hst, Hfr.
    destruct (IH E' Hn _ _ _ _ _ _ _ _ _ _ H1 Hst Hb1' Hco1' Hfr)
      as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & _ & HMs & _).
    (* lem:preservation-le at the T-Let *)
    destruct (lem_preservation_le (DD := DD) (FD := FD) (b := b) (Eout := Eout) (D1 := k0)
      (Ωin := MkAlCtx A0 (ac_N Ω) (ac_U Ω)) (O1 := O0) (e1'' := fill E' r'') (r'' := r'') H
      (proj2 (step_meta_ctx DD FD _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hm) ltac:(by rewrite HD) Hc0 Hpkg eq_refl
      (λ fn locs vs _ fd Hfd _, Hfw fd Hfd) HsA)
      as (A3 & D' & Hpkg' & HsA' & HsA3 & Hcc' & _ & _).
    exists sd, Σ'', C'', (a_restore (le_Q (ac_A Ω) (fill E' r) e2) A''), N'', U'', A3, V, D'.
    split_and!; try done. rewrite le_ctx_footprint. exact Hm.
Qed.

(** ** lem:preservation-core *)

(** As the source states it: the reduction of [e = E[r]] at the
    evaluation context [E] its one D-Ctx instance selects, over the basic
    contraction that instance lifts, read at the whole expression
    [E_out[e]] — the actual [BasicStep] at [E_out ∘ E], which is the whole
    expression's [Step]. Every hypothesis is the source's, [PresHyps]'s
    [ph_root] included: [D_root] derives [E_out[e]] (the statement's
    corrected hypothesis, matching the case lemmas' contracts). *)
Theorem lem_preservation_core {DD FD b Θ S M Eout E Dstep Droot D0 Q p G Ω r τ̂ Ωo Ntgt Utgt Θ'' S'' M'' r''} :
  (* ⊢fun_Θ FD_i at clause-complete bodies; M binds the bootstrap location *)
  FunWorld DD FD Θ → MDef DD Θ M (loc_root (b_atom b) (b_reg b)) →
  (* lem:preservation-lv's configuration hypotheses, ⊢wfdecl, D_root, D_step ⊑_rt D_root, the sorts,
     discharge against the supplied target pair *)
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (fill E r) τ̂ Ωo Ntgt Utgt →
  (* core:bound and core:callout *)
  CoreBound Ntgt (fill E r) Ωo → CoreCallout Ntgt (fill E r) Ωo →
  (* the actual contraction at the whole expression's context *)
  BasicStep DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' →
  (* N_tgt holds no location on an atom the contraction freshens *)
  (∀ x, x ∈ Ntgt → ¬ StepFreshens DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' (loc_atom x)) →
  Step DD FD (MkCfg Θ S M (fill Eout (fill E r))) (MkCfg Θ'' S'' M'' (fill Eout (fill E r''))) ∧
  CoreOut DD FD b Θ S M Eout E Dstep G Ω r τ̂ Ωo Ntgt Utgt Θ'' S'' M'' r''.
Proof.
  intros Hfw Hboot H Hb Hco Hst Hfr. split.
  - rewrite <-!fill_comp. by constructor.
  - exact (core_ctx Hfw Hboot (ctx_depth E) E eq_refl Eout Dstep Droot D0 Q p G Ω τ̂ Ωo H Hst Hb Hco Hfr).
Qed.

(** The existential form, with the step's own data. *)
Corollary lem_preservation_core_package {DD FD b Θ S M Eout E Dstep Droot D0 Q p G Ω r τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r''} :
  FunWorld DD FD Θ → MDef DD Θ M (loc_root (b_atom b) (b_reg b)) →
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (fill E r) τ̂ Ωo Ntgt Utgt →
  CoreBound Ntgt (fill E r) Ωo → CoreCallout Ntgt (fill E r) Ωo →
  BasicStep DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' →
  (∀ x, x ∈ Ntgt → ¬ StepFreshens DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' (loc_atom x)) →
  ∃ sd, StepMeta DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' sd ∧
    ReductPackage DD FD b Dstep (MkEJ Θ G Ω (fill E r) τ̂ Ωo) Ntgt Utgt S M Θ'' S'' M'' (fill E r'') Eout E sd.
Proof.
  intros Hfw Hboot H Hb Hco Hst Hfr.
  destruct (lem_preservation_core Hfw Hboot H Hb Hco Hst Hfr)
    as (_ & sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & _).
  exists sd. split; [done|]. by exists Σ'', C'', A'', N'', U'', A''', V, D''.
Qed.

(** The focused form: the actual nodes at [ctx_addr E] in [D_step] and in
    the package derivation, the actual row's [PendUp] (rp:pending) and the
    cone condition relative to the original node's allocation input. *)
Corollary lem_preservation_core_focus {DD FD b Θ S M Eout E Dstep Droot D0 Q p G Ω r τ̂ Ωo Ntgt Utgt
    Θ'' S'' M'' r''} :
  FunWorld DD FD Θ → MDef DD Θ M (loc_root (b_atom b) (b_reg b)) →
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (fill E r) τ̂ Ωo Ntgt Utgt →
  CoreBound Ntgt (fill E r) Ωo → CoreCallout Ntgt (fill E r) Ωo →
  BasicStep DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' →
  (∀ x, x ∈ Ntgt → ¬ StepFreshens DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' (loc_atom x)) →
  ∃ sd Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD FD Θ S M (ctx_comp Eout E) r Θ'' S'' M'' r'' sd ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω (fill E r) τ̂ Ωo) Ntgt Utgt S M Θ'' S'' M'' (fill E r'') Eout E sd
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    AOfSort DD Θ'' A'' ∧ AOfSort DD Θ'' A''' ∧ MWF DD Θ'' M'' ∧ ClauseComplete D'' ∧
    ∃ DB DB'' ΩB tB ΩB' ΩB2 tB2 ΩB2',
      subtree_at Dstep (ctx_addr E) = Some DB ∧ subtree_at D'' (ctx_addr E) = Some DB'' ∧
      TValid DD FD DB ∧ TValid DD FD DB'' ∧
      tconcl DB = JExp (MkEJ Θ G ΩB r tB ΩB') ∧
      tconcl DB'' = JExp (MkEJ Θ'' (MkTyCtx (tc_G G) Σ'' C'') ΩB2 r'' tB2 ΩB2') ∧
      AlCtxEq ΩB Ω ∧ AlCtxEq ΩB2 (MkAlCtx A'' N'' U'') ∧
      PendUp DD (sd_row sd) DB (ac_N ΩB2) ∧ PendUp DD (sd_row sd) DB N'' ∧
      (∀ lout, sd_callOut sd = Some lout →
         (∃ q, InConeProper DD Θ'' (loc_pos lout) q ∧ ¬ ObsEq DD Θ'' A''' (rn_aenv (sd_ren sd) (ac_A Ωo)) q) →
         ConeInv DD Θ'' lout (ac_A ΩB) (rn_aenv (sd_ren sd) (ac_A Ωo)) (rn_locset (sd_ren sd) (ac_N Ωo))).
Proof.
  intros Hfw Hboot H Hb Hco Hst Hfr.
  destruct (lem_preservation_core Hfw Hboot H Hb Hco Hst Hfr)
    as (_ & sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hpkg & HsA & HsA3 & HMs & Hcc).
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (package_focus (DD := DD) (FD := FD) b Dstep Θ G Ω E r τ̂ Ωo Ntgt Utgt S M Θ'' S'' M'' (fill E r'') r''
    Eout sd Σ'' C'' A'' N'' U'' A''' V D'' Hv (conj eq_refl eq_refl) Hpkg) as Hfoc.
  exists sd, Σ'', C'', A'', N'', U'', A''', V, D''. split_and!; done.
Qed.
