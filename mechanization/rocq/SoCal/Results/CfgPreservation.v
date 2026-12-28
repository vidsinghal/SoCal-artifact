(** * thm:preservation and lem:preservation-compose: configuration preservation

    thm:preservation (Lean [thm_preservation_witnesses], [thm_preservation],
    [Skeleton/Core.lean]) and lem:preservation-compose (Lean
    [lem_preservation_compose], [Results/TypeSafety.lean]), from
    configuration well-formedness and the actual reduction only: no core
    condition, function world, package or post-state invariant is supplied.

    - The step's immediate effects on the configuration: [M] only grows
      ([step_menv_sub], from [step_menv]: the added keys are on atoms
      picked fresh for [M]); [Θ] only grows ([step_theta_ext]); a new
      region of [Θ'] is no [letregion] binder of any declaration body
      ([step_new_avoid_fd]: it is fresh for the declarations); the
      bootstrap binding survives ([step_boot_keep]: [MRes] reads only
      lookups, [MDef_mono] reads [Θ] only at the key's region); the
      renaming leaves the type of a located type alone ([step_meta_lty_ty]).
    - Function typing at [Θ'] ([fun_typing_ww]): lem:world-weaken at the
      function judgment ([fun_ww]), its binder side condition from the
      step ([step_new_avoid_fd]).
    - The core hypotheses at the root ([cfg_core_hyps]): one witness
      [CfgWFAt … t G Ω l Ω'] read with [E_out = □], [D_step = D_root =
      D₀ = t], [Q = ∅], address [[]], target pair [t]'s own outputs
      [(N_o, U_o)]: the trivial rooted relation ([cfg_rooted] at [□]),
      [D_root] deriving the whole expression [□[e] = e], clause-completeness
      ([CfgWFAt_clause_complete]), the sorts (formation), [Γ = ∅],
      discharge against [(N_o, U_o)] being discharge outright. The function
      world is [cfg_fun_trees]; core:bound and core:callout hold because
      the target set is [N_o] itself ([cfg_core_bound], [cfg_core_callout]);
      no location of [N_o] is on an atom the step freshens
      ([cfg_target_fresh]: lem:pair-conditions item 1 against the step's
      own fresh names, [step_meta_fresh], read against the whole expression
      [E[r] = e]).
    - [thm_preservation_witnesses]: at any given witness and the actual
      step (inverted by [step_inv] to the D-Ctx instance it is: [E], [r],
      [r'']), the
      witness after the step: the package's derivation [D''] at the
      package's components, its result type [τ] unchanged and its result
      location [ρ] applied to the old one; discharged outright at the new
      outputs [(ρ N_o, ρ U_o ∪ 𝒱)] (rp:settled at the target pair
      [(N_o, U_o)]); binder discipline, containment at [□[E[r'']]] and the
      invariant from the package; the bootstrap binding kept; formation
      from the package's sorts and [MWF Θ'' M'']; the declarations typed
      at [Θ''] by world weakening. The theorem also returns the witness
      relations of the statement's "moreover" (Σ' ⊇ Σρ; C' agrees with Cρ
      and has at most the contraction's own bound key besides; the result
      location renamed), the step metadata [sd] (ρ = [sd_ren sd]) with its
      uniqueness up to D-Case's pick order, and the package itself.
    - [thm_preservation]: [CfgWF] and the actual step give [Θ ⊑ Θ'] and
      [CfgWF] at the same [τ].
    - [lem_preservation_compose]: by induction on [Steps = rtc Step]
      (def:multistep's MS-Refl and MS-Step are [rtc_refl] and [rtc_l]),
      each intermediate configuration's well-formedness derived by
      [thm_preservation]; [⊑] reflexive and transitive. No renaming is
      claimed for the sequence as a whole. [steps_all_wf]: a configuration
      between the start and the end of a sequence, and the end, are both
      well formed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Prepare Dynamic
  Results.Dynamic Package StoreWF Results.StoreWF Alloc Resolve Results.Inversion Results.AllocDomain
  Results.PendingOut Results.EnvInConfig Results.PairConditions Results.PreservationLV Results.PreservationDC
  Results.ApRooted Results.Rooted Results.Descent Results.CfgClause Results.DAppCfg Results.WorldWeaken
  Results.ReductScope Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge
  Results.CABridge Results.DAppPackage Results.StepMeta Results.CoreHole Results.PreservationCore.

Local Ltac unpack := repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end.

(** ** The step's immediate effects *)

Lemma MRes_subseteq DD Θ (M M' : MEnv) l c : M ⊆ M' → MRes DD Θ M l c → MRes DD Θ M' l c.
Proof.
  intros Hs (π0 & π1 & τR & τ0 & c0 & Hk & H). exists π0, π1, τR, τ0, c0. split; [|done].
  by eapply lookup_weaken.
Qed.

Lemma MDef_subseteq DD Θ (M M' : MEnv) l : M ⊆ M' → MDef DD Θ M l → MDef DD Θ M' l.
Proof. intros Hs [c Hc]. exists c. by eapply MRes_subseteq. Qed.

Section effects.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Every contraction keeps [M]'s bindings: the keys it adds are on atoms
      picked fresh for [M]. *)
  Lemma step_menv_sub Θ S M E r Θ' S' M' r' : BasicStep DD FD Θ S M E r Θ' S' M' r' → M ⊆ M'.
  Proof.
    intros Hst. destruct (step_menv Θ S M E r Θ' S' M' r' Hst)
      as [->|[(l & le & e & lf & c & _ & -> & Hn & _)|(v & pats & binds & _ & -> & _ & Hn)]].
    - done.
    - by apply insert_subseteq.
    - apply map_union_subseteq_r. apply map_disjoint_list_to_map_l. apply Forall_forall.
      intros [k c] Hkc. by apply (Hn k c).
  Qed.

  Lemma step_theta_ext Θ S M E r Θ' S' M' r' : BasicStep DD FD Θ S M E r Θ' S' M' r' → ThetaExt Θ Θ'.
  Proof.
    intros Hst. destruct (step_theta Θ S M E r Θ' S' M' r' Hst) as [->|(R & τ & e & Rf & _ & -> & HRf)].
    - by intros R τ.
    - intros R' τ' HR'. rewrite lookup_insert_ne; [done|]. intros ->. congruence.
  Qed.

  (** A region the step adds to [Θ] is fresh for the declarations, so no
      declaration body binds it. *)
  Lemma step_new_avoid_fd Θ S M E r Θ' S' M' r' : BasicStep DD FD Θ S M E r Θ' S' M' r' →
    ∀ fd, fd ∈ FD → NewAvoid Θ Θ' (expr_binders (fd_body fd)).
  Proof.
    intros Hst fd Hfd. destruct (step_theta Θ S M E r Θ' S' M' r' Hst) as [->|(R & τ & e & Rf & -> & _ & _)].
    - intros R HR [τ HR']. congruence.
    - apply inv_letregion in Hst as (Rf' & [Hf _] & -> & _).
      intros R' HR' [τ' HR''] Hb. destruct (decide (R' = Rf')) as [->|Hne];
        [|rewrite lookup_insert_ne in HR'' by congruence; congruence].
      change (FreshTr S M (fill E (ELetRegion R τ e)) FD (NRegion Rf')) in Hf.
      apply FreshTr_parts in Hf as (_ & _ & _ & Hf). apply Hf, (body_names_fd FD fd); [done|].
      by apply expr_binders_names.
  Qed.

  (** cfgwf:boot after the step. *)
  Theorem step_boot_keep Θ S M E r Θ' S' M' r' l : BasicStep DD FD Θ S M E r Θ' S' M' r' →
    MDef DD Θ M l → MDef DD Θ' M' l.
  Proof.
    intros Hst Hd. apply (MDef_mono DD Θ Θ' (step_theta_ext _ _ _ _ _ _ _ _ _ Hst)).
    by apply (MDef_subseteq DD Θ M M' l (step_menv_sub _ _ _ _ _ _ _ _ _ Hst)).
  Qed.

  (** The induced renaming changes a located type's location only. *)
  Lemma step_meta_lty_ty Θ S M E r Θ' S' M' r' sd : StepMeta DD FD Θ S M E r Θ' S' M' r' sd →
    ∀ t, lty_ty (rn_lty (sd_ren sd) t) = lty_ty t.
  Proof.
    intros [_ H] t.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & _)]|H]]]]]]]];
      unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf,
        DAppStepOf in H; unpack; subst; reflexivity.
  Qed.

  (** lem:world-weaken at the function judgment. *)
  Lemma fun_typing_ww Θ Θ' fd : ThetaExt Θ Θ' → NewAvoid Θ Θ' (expr_binders (fd_body fd)) →
    Typing DD FD (JFun (MkFJ Θ fd)) → Typing DD FD (JFun (MkFJ Θ' fd)).
  Proof.
    intros Hext Hn (t & Hv & Hc)%Typing_iff_tree. apply Typing_iff_tree. exists (ww_tree Θ' t).
    exact (fun_ww DD FD t Θ Θ' fd Hv Hc Hext Hn).
  Qed.

  (** cfgwf:tcfun after the step. *)
  Theorem step_fun_typing Θ S M E r Θ' S' M' r' : BasicStep DD FD Θ S M E r Θ' S' M' r' →
    (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) → ∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ' fd)).
  Proof.
    intros Hst Hf fd Hfd. apply (fun_typing_ww Θ); [by eapply step_theta_ext|by eapply step_new_avoid_fd|by apply Hf].
  Qed.
End effects.

(** ** The core hypotheses at the root of a configuration witness *)

Section root.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot}.

  (** lem:preservation-core's [PresHyps] at [E_out = □], [D_step = D_root =
      D₀ = t], [Q = ∅], address [[]], target pair [(N_o, U_o)]. *)
  Theorem cfg_core_hyps Θ S M e τ t G Ω l Ω' :
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
    PresHyps DD FD b Θ S M CHole t t t ∅ [] G Ω e (MkLTy τ l) Ω' (ac_N Ω') (ac_U Ω').
  Proof.
    intros Hw.
    pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
      (e := e) (τ := τ) t G Ω l Ω' Hw) as Hcc.
    pose proof Hw as (HG0 & Hv & Hc & Hdis & Hsb & Hgr & Hinv & Hboot & (HMk & Hu & Hsort & _)).
    destruct (cfg_rooted (DD := DD) (FD := FD) b Θ S M e τ t G Ω l Ω' CHole e Hw eq_refl) as (k & Hk & Hrt).
    simpl in Hk. injection Hk as <-.
    constructor; try done.
    - intros z s Hz. rewrite HG0 in Hz. by rewrite lookup_empty in Hz.
    - exists G, Ω, (MkLTy τ l), Ω'. by split.
  Qed.

  (** core:bound and core:callout: the target set is [N_o] itself. *)
  Lemma cfg_core_bound e Ω' : CoreBound (ac_N Ω') e Ω'.
  Proof. intros x Hx _. done. Qed.

  Lemma cfg_core_callout e Ω' : CoreCallout (ac_N Ω') e Ω'.
  Proof. intros x Hx _. done. Qed.

  (** No location of [N_o] is on an atom the actual step freshens:
      lem:pair-conditions item 1 at the witness, against the step's own
      fresh names, which are fresh for the whole expression [E[r] = e]. *)
  Theorem cfg_target_fresh Θ S M E r τ t G Ω l Ω' Θ'' S'' M'' r'' :
    CfgWFAt DD FD b Θ S M (fill E r) τ t G Ω l Ω' →
    ∀ x, x ∈ ac_N Ω' → ¬ StepFreshens DD FD Θ S M (ctx_comp CHole E) r Θ'' S'' M'' r'' (loc_atom x).
  Proof.
    intros Hw x Hx (sd & Hm & Ha).
    pose proof (CfgWFAt_clause_complete (DD := DD) (FD := FD) (b := b) (Θ := Θ) (S := S) (M := M)
      (e := fill E r) (τ := τ) t G Ω l Ω' Hw) as Hcc.
    pose proof Hw as (_ & Hv & Hc & _ & _ & Hgr & _).
    destruct (step_meta_fresh DD FD _ _ _ _ _ _ _ _ _ _ Hm) as [Hfa _]. destruct (Hfa _ Ha) as [Hf _].
    exact (proj2 (lem_pair_conditions_census t Θ G Ω (fill E r) (MkLTy τ l) Ω' S M (loc_atom x) Hv Hcc Hc) Hgr Hf x Hx eq_refl).
  Qed.
End root.

(** ** thm:preservation *)

Section preservation.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot}.

  (** The witness level: at any given witness of the configuration before
      the step, and the actual step, the witness after it, with the
      statement's three witness relations, the step's metadata and the
      reduct package it is read from. *)
  Theorem thm_preservation_witnesses Θ S M e τ t G Ω l Ω' Θ' S' M' e' :
    WfDecl DD → (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) →
    CfgWFAt DD FD b Θ S M e τ t G Ω l Ω' →
    Step DD FD (MkCfg Θ S M e) (MkCfg Θ' S' M' e') →
    ∃ E r r'' sd Σ'' C'' A'' N'' U'' A''' V D'' l'',
      (* the actual step: its one D-Ctx instance and its metadata, unique up to D-Case's pick order *)
      e = fill E r ∧ e' = fill E r'' ∧ BasicStep DD FD Θ S M E r Θ' S' M' r'' ∧
      StepMeta DD FD Θ S M E r Θ' S' M' r'' sd ∧
      (∀ sd0, StepMeta DD FD Θ S M E r Θ' S' M' r'' sd0 →
         sd0 = sd ∨ ∃ L1 L2, sd0 = ca_sd L1 ∧ sd = ca_sd L2 ∧ L1 ≡ₚ L2) ∧
      (* Θ ⊑ Θ', the declarations at Θ' *)
      ThetaExt Θ Θ' ∧ WfDecl DD ∧ (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ' fd))) ∧
      (* the witness after the step, at the same τ *)
      CfgWFAt DD FD b Θ' S' M' e' τ D'' (MkTyCtx (tc_G G) Σ'' C'') (MkAlCtx A'' N'' U'') l''
        (MkAlCtx A''' (rn_locset (sd_ren sd) (ac_N Ω')) (rn_locset (sd_ren sd) (ac_U Ω') ∪ V)) ∧
      (* the result location: ρ applied to the old one, the type unchanged *)
      rn_lty (sd_ren sd) (MkLTy τ l) = MkLTy τ l'' ∧
      (* Σ' ⊇ Σρ *)
      rn_locset (sd_ren sd) (tc_S G) ⊆ Σ'' ∧
      (* C' agrees with Cρ at its keys, and has at most the contraction's own bound key besides *)
      (∀ k le, rn_cenv (sd_ren sd) (tc_C G) !! k = Some le → C'' !! k = Some le) ∧
      (∀ k le, C'' !! k = Some le → rn_cenv (sd_ren sd) (tc_C G) !! k = None →
         sd_bound sd = Some (k, le) ∧
         ∃ L e0 c, r = ELetLoc (MkLoc L (loc_pos k)) le e0 ∧ M !! k = None ∧ M' = <[k := c]> M) ∧
      (* the reduct package it is read from *)
      ReductPackageAt DD FD b t (MkEJ Θ G Ω e (MkLTy τ l) Ω') (ac_N Ω') (ac_U Ω') S M Θ' S' M' e' CHole E sd
        Σ'' C'' A'' N'' U'' A''' V D''.
  Proof.
    intros Hwf Hfun Hw Hstep.
    apply step_inv in Hstep as (Θ0 & S0 & M0 & E & r & Θ1 & S1 & M1 & r'' & Hc0 & Hc1 & Hst).
    injection Hc0 as <- <- <- ->. injection Hc1 as -> -> -> ->.
    pose proof Hw as (HG0 & _ & _ & _ & _ & _ & _ & Hboot & _).
    pose proof (cfg_core_hyps (FD := FD) (b := b) Θ S M (fill E r) τ t G Ω l Ω' Hw) as Hph.
    assert (Hfw : FunWorld DD FD Θ).
    { intros fd Hfd. apply (cfg_fun_trees DD FD b Θ S M (fill E r) τ); [|done].
      split; [done|]. split; [done|]. by exists t, G, Ω, l, Ω'. }
    destruct (lem_preservation_core (Eout := CHole) Hfw Hboot Hph (cfg_core_bound _ _) (cfg_core_callout _ _) Hst
      (cfg_target_fresh Θ S M E r τ t G Ω l Ω' Θ1 S1 M1 r'' Hw)) as [_ Hout].
    destruct Hout as (sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & Hm & Hrp & HsA & HsA' & HsM & _).
    pose proof Hrp as (_ & Hth & Hv'' & Hc'' & _ & _ & Hset & Hgr & Hsb & Hinv & Hsenv & Hcenv1 & Hcenv2 & _).
    set (ρ := sd_ren sd) in *.
    destruct (rn_lty ρ (MkLTy τ l)) as [τ1 l''] eqn:Hrl.
    assert (Hτ : τ1 = τ).
    { pose proof (step_meta_lty_ty _ _ _ _ _ _ _ _ _ _ Hm (MkLTy τ l)) as H. fold ρ in H. by rewrite Hrl in H. }
    subst τ1.
    exists E, r, r'', sd, Σ'', C'', A'', N'', U'', A''', V, D'', l''. split_and!; try done.
    - intros sd0 Hm0. destruct (step_meta_unique DD FD _ _ _ _ _ _ _ _ _ _ _ Hm0 Hm) as [->|H]; [by left|by right].
    - by apply (step_fun_typing (FD := FD) Θ S M E r Θ1 S1 M1 r'').
    - split_and!; try done.
      + simpl in Hc''. by rewrite Hrl in Hc''.
      + by apply (step_boot_keep (FD := FD) Θ S M E r Θ1 S1 M1 r'').
      + destruct HsM as [HMk HMu]. by split_and!.
    - intros k le Hk Hn. pose proof (Hcenv2 k le Hk Hn) as Hb. split; [done|].
      destruct (step_meta_bound DD FD _ _ _ _ _ _ _ _ _ _ _ _ Hm Hb) as (L & e0 & c & Hr & HMk & HM' & _).
      by exists L, e0, c.
  Qed.

  (** The source-facing statement. *)
  Theorem thm_preservation Θ S M e τ Θ' S' M' e' :
    CfgWF DD FD b Θ S M e τ → Step DD FD (MkCfg Θ S M e) (MkCfg Θ' S' M' e') →
    ThetaExt Θ Θ' ∧ CfgWF DD FD b Θ' S' M' e' τ.
  Proof.
    intros (Hwf & Hfun & t & G & Ω & l & Ω' & Hw) Hstep.
    destruct (thm_preservation_witnesses Θ S M e τ t G Ω l Ω' Θ' S' M' e' Hwf Hfun Hw Hstep)
      as (E & r & r'' & sd & Σ'' & C'' & A'' & N'' & U'' & A''' & V & D'' & l'' & _ & _ & _ & _ & _ &
          Hth & Hwf' & Hfun' & Hw' & _).
    split; [done|]. split; [done|]. split; [done|]. by do 5 eexists.
  Qed.
End preservation.

(** ** lem:preservation-compose *)

Section compose.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot}.

  (** def:multistep's two constructors: [Steps] is [rtc Step], whose
      constructors are MS-Refl and MS-Step (one reduction prepended). *)
  Lemma ms_refl c : Steps DD FD c c.
  Proof. apply rtc_refl. Qed.

  Lemma ms_step c c1 c2 : Step DD FD c c1 → Steps DD FD c1 c2 → Steps DD FD c c2.
  Proof. apply rtc_l. Qed.

  (** By induction on the actual reduction sequence ([Steps = rtc Step]):
      every intermediate configuration is shown well formed, at the same [τ]. *)
  Lemma steps_preservation τ c c' : Steps DD FD c c' →
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ →
    ThetaExt (cf_theta c) (cf_theta c') ∧ CfgWF DD FD b (cf_theta c') (cf_store c') (cf_menv c') (cf_expr c') τ.
  Proof.
    induction 1 as [c|c c1 c2 Hst _ IH]; intros H.
    - split; [apply ThetaExt_refl|done].
    - destruct c as [Θ S M e], c1 as [Θ1 S1 M1 e1].
      destruct (thm_preservation Θ S M e τ Θ1 S1 M1 e1 H Hst) as [Hext1 H1].
      destruct (IH H1) as [Hext2 H2]. split; [|done]. exact (ThetaExt_trans _ _ _ Hext1 Hext2).
  Qed.

  Theorem lem_preservation_compose Θ0 S0 M0 e0 τ Θn Sn Mn en :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → Steps DD FD (MkCfg Θ0 S0 M0 e0) (MkCfg Θn Sn Mn en) →
    ThetaExt Θ0 Θn ∧ CfgWF DD FD b Θn Sn Mn en τ.
  Proof. intros H Hs. exact (steps_preservation τ _ _ Hs H). Qed.

  (** A configuration [c] standing between the start and the end [c'] of a
      sequence: [c] and [c'] are both well formed at the same [τ], and [Θ]
      grows along both segments. *)
  Corollary steps_all_wf Θ0 S0 M0 e0 τ c c' :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → Steps DD FD (MkCfg Θ0 S0 M0 e0) c → Steps DD FD c c' →
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ ∧
    CfgWF DD FD b (cf_theta c') (cf_store c') (cf_menv c') (cf_expr c') τ ∧
    ThetaExt Θ0 (cf_theta c) ∧ ThetaExt (cf_theta c) (cf_theta c').
  Proof.
    intros H Hs Hs'. destruct (steps_preservation τ _ _ Hs H) as [He1 H1].
    destruct (steps_preservation τ _ _ Hs' H1) as [He2 H2]. by split_and!.
  Qed.
End compose.
