(** * lem:preservation-le, carrying the continuation: the step's renaming and the scope readings

    lem:preservation-le's paragraph "Carrying the continuation", its first
    part: the renaming the contracted step induces, and why it can be
    applied to the continuation [D₂] (Lean: [BStep.renaming],
    [BStep.renaming_cases], [renaming_atom_fresh], [renaming_region_fresh],
    [singlyBound_let_scope_atom/region], [Results/LEScope.lean]; the
    freshness hypotheses [hfa], [hfr] of [le_carry_rename],
    [Results/LECarry.lean], derived here).

    - The renaming ([StepRen], [StepRenOf]): def:step-renaming read off the
      actual [BasicStep]: the identity, an atom renaming [L ↦ L_f] at the
      four [letloc] contractions ([L] the redex's bound atom, [L_f] the
      atom of the one key the step adds to [M]), or a region renaming
      [R ↦ R_f] at D-LetRegion ([R] the redex's binder, [R_f] the one key
      the step adds to [Θ]). Every step has one ([step_ren_exists]) and
      only one ([step_ren_unique]): [L_f] and [R_f] are fixed by the
      step's own outputs, so no caller chooses them.
    - Its region typing environment ([step_ren_theta]).
    - The scope readings ([le_scope]): a name a binder of [e₁] takes
      occurs neither in the annotation nor in [e₂] and no binder of [e₂]
      takes it (def:singlybound's scope discipline at the [let]); the
      renamed-from name is such a binder ([le_from_binder]).
    - The redex's own rule keeps the renamed-from name off the six input
      components of any derivation of [E'[r]] ([le_redex_fresh_atom],
      [le_redex_fresh_region]; [lem_descent] reads the redex's inputs as
      the root's).
    - The renamed-to name is fresh for the six components, the whole
      [let], the declarations and [dom Θ] ([le_target_fresh]): the step's
      freshness is read against the whole expression, and
      lem:env-in-config ([lem_env_in_config]) through environment-name
      containment at that whole expression. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs Deriv
  Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Rename Prepare Results.Prepare Admission Results.Admission
  Dynamic Results.Dynamic Results.Descent Results.Inversion Results.EnvInConfig.

(** ** The renaming a basic contraction induces (def:step-renaming) *)

Inductive StepRen := SR_id | SR_atom (L Lf : Atom) | SR_region (R Rf : Region).

Section ren.
  Context (DD : Decls) (FD : list FunDecl).

  (** [k] is the renaming of the step [Θ;S;M;E[r] → Θ';S';M';E[r']]: read
      off the redex and the step's outputs. *)
  Definition StepRenOf (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) (Θ' : Theta) (M' : MEnv) (r' : Expr)
      (k : StepRen) : Prop :=
    match k with
    | SR_id => Θ' = Θ ∧ (∀ l le e, r ≠ ELetLoc l le e) ∧ (∀ R τ e, r ≠ ELetRegion R τ e)
    | SR_atom L Lf =>
        Θ' = Θ ∧ ∃ ρ le e c, r = ELetLoc (MkLoc L ρ) le e ∧ r' = atom_rename L Lf e ∧ M' = <[MkLoc Lf ρ := c]> M ∧
          FreshForTransition Θ S M E r FD (NAtom Lf)
    | SR_region R Rf =>
        ∃ τ e, r = ELetRegion R τ e ∧ Θ' = <[Rf := τ]> Θ ∧ r' = region_rename R Rf e ∧
          FreshForTransition Θ S M E r FD (NRegion Rf)
    end.

  Theorem step_ren_exists Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → ∃ k, StepRenOf Θ S M E r Θ' M' r' k.
  Proof.
    inversion 1; subst.
    - exists SR_id. split_and!; [done|by intros ???|by intros ???].
    - exists (SR_region R Rf). by eexists _, _.
    - exists (SR_atom L Lf). split; [done|]. by eexists _, _, _, _.
    - exists (SR_atom L Lf). split; [done|]. by eexists _, _, _, _.
    - exists (SR_atom L Lf). split; [done|]. by eexists _, _, _, _.
    - exists (SR_atom L Lf). split; [done|]. by eexists _, _, _, _.
    - exists SR_id. split_and!; [done|by intros ???|by intros ???].
    - exists SR_id. split_and!; [done|by intros ???|by intros ???].
    - exists SR_id. split_and!; [done|by intros ???|by intros ???].
  Qed.

  (** The renaming is the step's: [L_f] is the atom of the key the step
      adds to [M] (fresh, so not already there), [R_f] the key it adds to
      [Θ]. *)
  Theorem step_ren_unique Θ S M E r Θ' M' r' k1 k2 :
    StepRenOf Θ S M E r Θ' M' r' k1 → StepRenOf Θ S M E r Θ' M' r' k2 → k1 = k2.
  Proof.
    destruct k1 as [|L1 Lf1|R1 Rf1], k2 as [|L2 Lf2|R2 Rf2]; simpl.
    - done.
    - intros (_ & Hl & _) (_ & ρ & le & e & c & -> & _). by destruct (Hl _ _ _ eq_refl).
    - intros (_ & _ & Hr) (τ & e & -> & _). by destruct (Hr _ _ _ eq_refl).
    - intros (_ & ρ & le & e & c & -> & _) (_ & Hl & _). by destruct (Hl _ _ _ eq_refl).
    - intros (_ & ρ1 & le1 & e1 & c1 & Hr1 & _ & HM1 & Hf1) (_ & ρ2 & le2 & e2 & c2 & Hr2 & _ & HM2 & Hf2).
      rewrite Hr1 in Hr2. injection Hr2 as <- <- <- <-.
      destruct (decide (Lf1 = Lf2)) as [<-|Hne]; [done|exfalso].
      assert (H1 : M' !! MkLoc Lf1 ρ1 = Some c1) by (rewrite HM1; apply lookup_insert).
      rewrite HM2, lookup_insert_ne in H1 by congruence.
      by rewrite (fresh_menv_none (FD := FD) Θ S M E r Lf1 Hf1 ρ1) in H1.
    - intros (_ & ρ & le & e & c & -> & _) (τ & e' & ? & _). discriminate.
    - intros (τ & e & -> & _) (_ & _ & Hr). by destruct (Hr _ _ _ eq_refl).
    - intros (τ & e & -> & _) (_ & ρ & le & e' & c & ? & _). discriminate.
    - intros (τ1 & e1 & Hr1 & HΘ1 & _ & Hf1) (τ2 & e2 & Hr2 & HΘ2 & _ & Hf2).
      rewrite Hr1 in Hr2. injection Hr2 as <- <- <-.
      destruct (decide (Rf1 = Rf2)) as [<-|Hne]; [done|exfalso].
      assert (H1 : Θ' !! Rf1 = Some τ1) by (rewrite HΘ1; apply lookup_insert).
      rewrite HΘ2, lookup_insert_ne in H1 by congruence.
      by rewrite (fresh_theta_none (FD := FD) Θ S M E r Rf1 Hf1) in H1.
  Qed.

  (** The region typing environment after the step. *)
  Lemma step_ren_theta Θ S M E r Θ' M' r' k :
    StepRenOf Θ S M E r Θ' M' r' k →
    match k with SR_region R Rf => ∃ τ e, r = ELetRegion R τ e ∧ Θ' = <[Rf := τ]> Θ | _ => Θ' = Θ end.
  Proof. destruct k; simpl; [tauto|tauto|]. intros (τ & e & ? & ? & _). by exists τ, e. Qed.
End ren.

(** ** The scope readings at a [let] *)

Section scope.
  Context (FD : list FunDecl) (Lb : Atom) (Rb : Region).

  (** def:singlybound's scope discipline at the [let] [let x : t₁ = e₁ in
      e₂]: an atom or region a binder of [e₁] takes occurs neither in the
      annotation nor in [e₂], and no binder of [e₂] takes it. *)
  Theorem le_scope x t1 e1 e2 n :
    SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb → n ∈ expr_binders e1 → sort_of n ≠ 2 →
    n ∉ lty_names t1 ∧ n ∉ expr_names e2 ∧ n ∉ expr_binders e2.
  Proof.
    intros (_ & _ & Hm & _) Hn Hs. destruct (binders_sites e1 n Hn Hs) as (bd & o & Hsite).
    assert (Hout : n ∉ (NVar x :: lty_names t1) ++ o ++ expr_names e2).
    { apply (Hm n bd). cbn [sites]. apply elem_of_app. left. apply elem_of_site_out. by exists (n, bd, o). }
    split_and!; [set_solver|set_solver|].
    intros Hn2. destruct (binders_sites e2 n Hn2 Hs) as (bd2 & o2 & Hsite2).
    assert (Hout2 : n ∉ (NVar x :: lty_names t1 ++ expr_names e1) ++ o2 ++ []).
    { apply (Hm n bd2). cbn [sites]. apply elem_of_app. right. apply elem_of_site_out. by exists (n, bd2, o2). }
    apply Hout2. apply elem_of_app. left. apply elem_of_cons. right. apply elem_of_app. right.
    by apply expr_binders_names.
  Qed.
End scope.

(** A binder of [r] is a binder of [E[r]] (the reading of
    [Results.PreservationLS]'s [binders_fill], restated here so that this
    module does not wait on that one). *)
Lemma le_binders_fill E e n : n ∈ expr_binders e → n ∈ expr_binders (fill E e).
Proof. induction E as [|x t E IH e2]; simpl; [done|]. intros Hn. right. apply elem_of_app. left. by apply IH. Qed.

(** The renamed-from name is a binder of [e₁ = E'[r]]. *)
Lemma le_from_binder_atom E L ρ le e : NAtom L ∈ expr_binders (fill E (ELetLoc (MkLoc L ρ) le e)).
Proof. apply le_binders_fill. cbn [expr_binders loc_atom]. set_solver. Qed.

Lemma le_from_binder_region E R τ e : NRegion R ∈ expr_binders (fill E (ELetRegion R τ e)).
Proof. apply le_binders_fill. cbn [expr_binders]. set_solver. Qed.

(** ** The redex's own rule *)

Section redex.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma FreshCtx_alctx a G Ω1 Ω2 : AlCtxEq Ω1 Ω2 → FreshCtx a G Ω1 → FreshCtx a G Ω2.
  Proof.
    intros (HA & HN & HU) (H1 & H2 & H3 & H4 & H5 & H6). split_and!; try done.
    - by apply (AFresh_proper (ac_A Ω1)); [symmetry|].
    - by rewrite <-HN.
    - by rewrite <-HU.
  Qed.

  (** The atom a [letloc] redex binds is fresh for the six input
      components of any derivation of [E'[r]] (T-Let threads them into its
      first premise; the redex's rule asks it). *)
  Theorem le_redex_fresh_atom t Θ G Ω E L ρ le e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E (ELetLoc (MkLoc L ρ) le e)) τ̂ Ω') →
    FreshCtx (NAtom L) G Ω.
  Proof.
    intros Hv Hc. destruct (descent_node E t Θ G Ω _ τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & _ & Hvk & Hck & HΩ & _).
    apply (FreshCtx_alctx _ _ Ω0); [done|]. destruct G as [Γ Σ C], Ω0 as [A N U].
    destruct le as [R τ|l' K|t'|l' K j t''].
    - destruct (tinv_start k Θ Γ Σ C A N U _ R τ e t0 Ω0' Hvk Hck) as (? & _ & HR & _). simpl in HR. tauto.
    - destruct (tinv_tags k Θ Γ Σ C A N U _ l' K e t0 Ω0' Hvk Hck) as (? & ? & ? & _ & HR & _). simpl in HR. tauto.
    - destruct (tinv_after k Θ Γ Σ C A N U _ t' e t0 Ω0' Hvk Hck) as (? & _ & HR & _). simpl in HR. tauto.
    - destruct (tinv_field k Θ Γ Σ C A N U _ l' K j t'' e t0 Ω0' Hvk Hck) as (? & _ & HR & _). simpl in HR. tauto.
  Qed.

  (** The region a [letregion] redex binds is outside [dom Θ] and fresh for
      the six input components. *)
  Theorem le_redex_fresh_region t Θ G Ω E R τ e τ̂ Ω' :
    TValid DD FD t → tconcl t = JExp (MkEJ Θ G Ω (fill E (ELetRegion R τ e)) τ̂ Ω') →
    Θ !! R = None ∧ FreshCtx (NRegion R) G Ω.
  Proof.
    intros Hv Hc. destruct (descent_node E t Θ G Ω _ τ̂ Ω' Hv Hc) as (k & Ω0 & t0 & [A' N' U'] & _ & Hvk & Hck & HΩ & _).
    destruct Ω0 as [A N U].
    destruct (tinv_letregion k Θ G A N U R τ e t0 A' N' U' Hvk Hck) as (? & ? & ? & _ & HR & _).
    simpl in HR. destruct HR as (H1 & H2 & _). split; [done|]. by apply (FreshCtx_alctx _ _ (MkAlCtx A N U)).
  Qed.
End redex.

(** ** The renamed-to name *)

(** The step's freshness is read against the whole expression
    [E_out[let x = E'[r] in e₂]]; through environment-name containment at
    that whole expression (lem:env-in-config) it keeps the name off the
    [let]'s six input components, off the whole [let], off the
    declarations, and (a region) off [dom Θ]. *)
Theorem le_target_fresh FD Θ S M Eout x t1 E' e2 r a G Ω :
  FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD a → sort_of a ≠ 2 →
  Grounded G Ω M (fill Eout (ELet x t1 (fill E' r) e2)) FD →
  ¬ StaticOcc G Ω a ∧ a ∉ expr_names (ELet x t1 (fill E' r) e2) ∧ a ∉ fundecls_names FD ∧
  ∀ R, a = NRegion R → Θ !! R = None.
Proof.
  intros [Hf HΘ] Hs Hg. rewrite fill_comp in Hf. cbn [fill] in Hf.
  assert (Htr : FreshTr S M (fill Eout (ELet x t1 (fill E' r) e2)) FD a) by exact Hf.
  pose proof (proj1 (FreshTr_parts _ _ _ _ _) Htr) as (_ & _ & He & HF).
  split_and!.
  - by apply (lem_env_in_config G Ω S M (fill Eout (ELet x t1 (fill E' r) e2)) FD a).
  - intros Hin. by apply He, expr_names_fill.
  - done.
  - intros R ->. apply not_elem_of_dom. by apply HΘ.
Qed.
