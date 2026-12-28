(** * The actual step's metadata: the reduct package's step data read off the basic contraction

    def:reduct-package reads its renaming, the entry the contraction
    records, the names it freshens and the pending-update row off the
    basic contraction [B] (def:step-renaming, def:pending-update). A
    [ReductPackageAt] for a freely supplied [StepData] says nothing about
    the step; the per-rule package theorems tie their [sd] to the step
    through a per-rule relation ([LetValStepOf], [LetRegionStepOf],
    [StartStepOf], [TagsStepOf], [FieldStepOf], [AfterStepOf],
    [DataStepOf], [CaseStepOf] with [CasePicks], [DAppStepOf]). Here the
    nine relations are gathered into one ([StepMeta]) and everything
    continuation weakening reads is derived from it (Lean: [BStep] is
    Type-valued and every field is a function of the step,
    [Results/LEPackage.lean], [DerivDefs.lean]).

    - Existence ([step_meta_exists]): every [BasicStep] has step data so
      linked, by the per-rule existence lemmas; D-App's from the redex,
      the declaration and the reduct.
    - Uniqueness ([step_meta_unique]): the step data is determined, except
      at D-Case, whose picks are determined only up to permutation
      ([step_meta_case]: two linked data are [ca_sd L₁], [ca_sd L₂] with
      [L₁ ≡ₚ L₂]); the reduct alone does not fix them.
    - The renaming ([step_meta_ren]): [sd_ren sd] is the action [sr_ren k]
      of [StepRenOf k] ([SoCal.Results.LEScope]; an equality of the four
      component maps).
    - The recorded entry ([step_meta_bound]): [sd_bound] is [None] except at
      the four [letloc] contractions, where it is [(L_f^ρ, le)] with [le] the
      redex's own location expression, [L_f^ρ] the one key the step adds to
      [M] and [L_f ∈ sd_atoms].
    - The fresh names ([step_meta_fresh]): every member of [sd_atoms] and
      [sd_regions] is fresh at the step, read against the whole expression
      [E[r]]. The lists are exactly the per-rule ones ([[L_f]], [[R_f]],
      the picks up to permutation, the supply's names), the data being
      pinned by [step_meta_unique]; no unrelated name is in either. D-App's
      lists are the
      reduct's binders, which are the step's supply
      ([dapp_reduct_binders], the binder part of [reduct_scope_core],
      without its typing hypotheses).
    - The row, call output and written destination ([step_meta_row]).
    - The renaming fixes [Σ] and [C] when the renamed-from name is off them
      ([sd_ren_fix]).
    - The context ([step_meta_ctx]): the metadata at
      [E_out ∘ (let x = E' in e₂)] is the metadata at
      [(E_out ∘ (let x = □ in e₂)) ∘ E'] — the same step, only the
      context's presentation changes. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Rename Prepare Results.Prepare Subst Dynamic
  Results.Dynamic Results.Subst Package AtomMap Results.AtomMap RegionMap Results.RegionMap CallSplit Results.CallSplit
  Results.CallCensus Results.ReductScope Results.ScopeTransport Results.CallStage Results.DAppCensus
  Results.LSBridge Results.LTBridge Results.LFBridge Results.LABridge Results.LRBridge Results.CABridge
  Results.PreservationLV Results.PreservationDC Results.Rooted Results.DAppPackage Results.LEScope Results.LECarry.

(** ** The step renaming as a package renaming *)

Definition sr_ren (k : StepRen) : Renaming := MkRen (sr_locset k) (sr_cenv k) (sr_aenv k) (sr_lty k).

(** ** The link *)

Definition StepMeta (DD : Decls) (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr)
    (Θ' : Theta) (S' : Store) (M' : MEnv) (r' : Expr) (sd : StepData) : Prop :=
  BasicStep DD FD Θ S M E r Θ' S' M' r' ∧
  (LetValStepOf FD Θ S M E r r' sd ∨ LetRegionStepOf Θ Θ' r r' sd ∨ StartStepOf M M' r r' sd ∨
   TagsStepOf M M' r r' sd ∨ FieldStepOf M M' r r' sd ∨ AfterStepOf M M' r r' sd ∨ DataStepOf DD Θ S M r r' S' sd ∨
   (CaseStepOf DD FD Θ S M E r r' sd ∧ ∃ Lfs, sd = ca_sd Lfs ∧ CasePicks M M' Lfs) ∨ DAppStepOf FD r r' sd).

(** ** D-App's supply is the reduct's binders *)

Lemma dapp_reduct_binders FD Θ S M E fn locs vs ts xs e sup e1 θ :
  FunctionLookup FD fn ts xs e → FreshPicks Θ S M E (EApp fn locs vs) FD sup → freshen sup e = Some e1 →
  expr_binders (vsub θ (ls_expr (dapp_sigma ts locs) e1)) = sup.
Proof.
  intros Hfl Hpk Hfr. pose proof Hfl as (fd' & Hfd' & _ & Hts & _).
  assert (Hb1 : expr_binders e1 = sup) by exact (freshen_binders _ _ _ Hfr).
  set (σ := dapp_sigma ts locs).
  assert (Hkeep : ∀ l, NAtom (loc_atom l) ∈ expr_binders e1 → loc_atom (ls_loc σ l) = loc_atom l).
  { intros l Hl. apply ls_loc_atom_not_root. rewrite Hb1 in Hl. intros Hq. simpl in Hq.
    apply elem_of_list_fmap in Hq as (q & Hq & Hqin).
    apply (qname_not_sup Θ S M E (EApp fn locs vs) FD sup fd' ts (NAtom (loc_atom l)) Hpk Hfd' Hts); [|done].
    exists q. split; [done|]. left. by rewrite Hq. }
  rewrite (proj1 (proj1 vsub_binders_calls _ _)), (proj1 (lm_expr_ls σ)).
  by rewrite (proj1 (lm_binders (ls_loc σ) _ (ls_loc_names σ)) e1 Hkeep).
Qed.

Section meta.
  Context (DD : Decls) (FD : list FunDecl).

  Local Ltac peel H := repeat match type of H with ∃ _, _ => destruct H as [? H] | _ ∧ _ => destruct H as [_ H] end.

  (** Every step has linked metadata. *)
  Theorem step_meta_exists Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → ∃ sd, StepMeta DD FD Θ S M E r Θ' S' M' r' sd.
  Proof.
    intros Hst. pose proof Hst as Hst0. inversion Hst0; subst.
    - exists lv_sd. split; [done|]. left. exact (LetValStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ _ Hst).
    - pose proof (LetRegionStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ Hst) as Hso. peel Hso.
      eexists. split; [done|]. right; left. exact Hso.
    - pose proof (StartStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ _ Hst) as Hso. peel Hso.
      eexists. split; [done|]. do 2 right; left. exact Hso.
    - pose proof (TagsStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ _ _ Hst) as Hso. peel Hso.
      eexists. split; [done|]. do 3 right; left. exact Hso.
    - pose proof (FieldStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hst) as Hso. peel Hso.
      eexists. split; [done|]. do 4 right; left. exact Hso.
    - pose proof (AfterStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ _ _ Hst) as Hso. peel Hso.
      eexists. split; [done|]. do 5 right; left. exact Hso.
    - pose proof (DataStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ _ Hst) as Hso. peel Hso.
      eexists. split; [done|]. do 6 right; left. exact Hso.
    - destruct (CaseStepOf_step DD FD _ _ _ _ _ _ _ _ _ _ Hst) as (Lfs0 & Hso & Hcp).
      eexists. split; [done|]. do 7 right; left. split; [exact Hso|]. by exists Lfs0.
    - match goal with Hs : BasicStep _ _ _ _ _ _ (EApp ?fn ?locs ?vs) _ _ _ _ |- _ =>
        destruct (inv_app _ _ _ _ fn locs vs _ _ _ _ Hs)
          as (ts1 & xs1 & e' & quant1 & args1 & res1 & sup1 & e1' & θ1 & Hfl & _ & _ & Hvx & Hxa & Hla & _);
        assert (Hlk : is_Some (locs !! length vs)) by (apply lookup_lt_is_Some; lia); destruct Hlk as [lout Hlk];
        eexists; split; [done|]; do 8 right; exists fn, locs, vs, ts1, xs1, e', lout; split_and!; [done|done|done|reflexivity]
      end.
  Qed.

  Local Ltac unpack := repeat match goal with
    | H : ∃ _, _ |- _ => destruct H
    | H : _ ∧ _ |- _ => destruct H
    end.

  Lemma insert_fresh_eq {V} (m : gmap Loc V) k1 k2 v1 v2 :
    m !! k1 = None → m !! k2 = None → <[k1 := v1]> m = <[k2 := v2]> m → k1 = k2.
  Proof.
    intros H1 H2 Heq. destruct (decide (k1 = k2)) as [|Hne]; [done|exfalso].
    assert (Hx : <[k1 := v1]> m !! k1 = Some v1) by apply lookup_insert.
    rewrite Heq, lookup_insert_ne in Hx by congruence. by rewrite H1 in Hx.
  Qed.

  Lemma insert_fresh_eq_theta (Θ : Theta) R1 R2 τ1 τ2 :
    Θ !! R1 = None → Θ !! R2 = None → <[R1 := τ1]> Θ = <[R2 := τ2]> Θ → R1 = R2.
  Proof.
    intros H1 H2 Heq. destruct (decide (R1 = R2)) as [|Hne]; [done|exfalso].
    assert (Hx : <[R1 := τ1]> Θ !! R1 = Some τ1) by apply lookup_insert.
    rewrite Heq, lookup_insert_ne in Hx by congruence. by rewrite H1 in Hx.
  Qed.

  (** A key the step adds to [M] at a [letloc] redex is the step's own
      fresh pick; a key it adds to [Θ] at a [letregion] redex likewise. *)
  Lemma step_new_atom Θ S M E L ρ le e Θ' S' M' r' Lf c :
    BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) le e) Θ' S' M' r' →
    M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M →
    FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) le e) FD (NAtom Lf).
  Proof.
    intros Hst H0 HM. destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ Hst) as [[|L1 Lf1|R1 Rf1] Hk]; simpl in Hk.
    - destruct Hk as (_ & Hl & _). by destruct (Hl _ _ _ eq_refl).
    - destruct Hk as (_ & ρ1 & le1 & e1 & c1 & Hr & _ & HM1 & Hf). injection Hr as <- <- <- <-.
      rewrite HM in HM1. pose proof (fresh_menv_none (FD := FD) _ _ _ _ _ _ Hf ρ) as H1.
      by assert (MkLoc Lf ρ = MkLoc Lf1 ρ) as [= ->] by (by eapply insert_fresh_eq).
    - destruct Hk as (τ & e1 & ? & _). discriminate.
  Qed.

  Lemma step_new_region Θ S M E R τ e Θ' S' M' r' Rf :
    BasicStep DD FD Θ S M E (ELetRegion R τ e) Θ' S' M' r' →
    Θ !! Rf = None → Θ' = <[Rf := τ]> Θ → FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf).
  Proof.
    intros Hst H0 HΘ. destruct (step_ren_exists DD FD _ _ _ _ _ _ _ _ _ Hst) as [[|L1 Lf1|R1 Rf1] Hk]; simpl in Hk.
    - destruct Hk as (_ & _ & Hr). by destruct (Hr _ _ _ eq_refl).
    - destruct Hk as (_ & ρ1 & le1 & e1 & c1 & ? & _). discriminate.
    - destruct Hk as (τ1 & e1 & Hr & HΘ1 & _ & Hf). injection Hr as <- <- <-. rewrite HΘ in HΘ1.
      pose proof (fresh_theta_none (FD := FD) _ _ _ _ _ _ Hf) as H1.
      by rewrite (insert_fresh_eq_theta Θ Rf Rf1 τ τ H0 H1 HΘ1).
  Qed.

  (** ** Uniqueness: equality, and only permutation at D-Case *)
  Theorem step_meta_unique Θ S M E r Θ' S' M' r' sd1 sd2 :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd1 → StepMeta DD FD Θ S M E r Θ' S' M' r' sd2 →
    sd1 = sd2 ∨ ∃ L1 L2, sd1 = ca_sd L1 ∧ sd2 = ca_sd L2 ∧ L1 ≡ₚ L2.
  Proof.
    intros [_ H1] [_ H2].
    destruct H1 as [H1|[H1|[H1|[H1|[H1|[H1|[H1|[[H1 (L1 & HL1 & HP1)]|H1]]]]]]]];
    destruct H2 as [H2|[H2|[H2|[H2|[H2|[H2|[H2|[[H2 (L2 & HL2 & HP2)]|H2]]]]]]]];
    try (right; exists L1, L2; split_and!; [done|done|by apply (CasePicks_unique M M')]);
    try (left; by eapply DAppStepOf_unique);
    unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
      DAppStepOf in *;
    unpack; subst; simplify_eq; try (left; reflexivity);
    try match goal with
    | Heq : <[?k1 := _]> ?m = <[?k2 := _]> ?m, Ha : ?m !! ?k1 = None, Hb : ?m !! ?k2 = None |- _ =>
        pose proof (insert_fresh_eq m k1 k2 _ _ Ha Hb Heq); simplify_eq; left; reflexivity
    | Heq : <[?k1 := ?t]> ?m = <[?k2 := ?t]> ?m, Ha : ?m !! ?k1 = None, Hb : ?m !! ?k2 = None |- _ =>
        pose proof (insert_fresh_eq_theta m k1 k2 t t Ha Hb Heq); simplify_eq; left; reflexivity
    end.
  Qed.

  (** At D-Case the linked data are [ca_sd L] with [L] the step's picks up
      to permutation; no stronger reading is claimed. *)
  Lemma step_meta_case Θ S M E r Θ' S' M' r' sd :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd → (∃ v pats, r = ECase v pats) →
    ∃ Lfs, sd = ca_sd Lfs ∧ CasePicks M M' Lfs.
  Proof.
    intros [_ H] (v & pats & ->).
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[_ H]|H]]]]]]]]; [| | | | | | |done|];
      unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, DAppStepOf in H;
      unpack; discriminate.
  Qed.

  (** ** The renaming *)
  Theorem step_meta_ren Θ S M E r Θ' S' M' r' sd k :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd → StepRenOf FD Θ S M E r Θ' M' r' k → sd_ren sd = sr_ren k.
  Proof.
    intros [Hst H] Hk.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H _]|H]]]]]]]];
      unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
        DAppStepOf in H; unpack; subst;
      destruct k as [|L1 Lf1|R1 Rf1]; simpl in Hk; unpack; simplify_eq; try reflexivity;
      try (exfalso; match goal with H : ∀ _ _ _, _ ≠ _ |- _ => by eapply H end);
      try match goal with
      | Heq : <[?k1 := _]> ?m = <[?k2 := _]> ?m, Ha : ?m !! ?k1 = None |- _ =>
          let Hf := fresh in
          match goal with Hfr : FreshForTransition _ _ _ _ _ _ (NAtom _) |- _ =>
            pose proof (fresh_menv_none (FD := FD) _ _ _ _ _ _ Hfr) as Hf end;
          pose proof (insert_fresh_eq m k1 k2 _ _ Ha (Hf _) Heq); simplify_eq; reflexivity
      | Heq : <[?k1 := ?t]> ?m = <[?k2 := ?t]> ?m, Ha : ?m !! ?k1 = None |- _ =>
          let Hf := fresh in
          match goal with Hfr : FreshForTransition _ _ _ _ _ _ (NRegion _) |- _ =>
            pose proof (fresh_theta_none (FD := FD) _ _ _ _ _ _ Hfr) as Hf end;
          pose proof (insert_fresh_eq_theta m k1 k2 t t Ha Hf Heq); simplify_eq; reflexivity
      end.
  Qed.

  (** ** The recorded entry *)

  (** [sd_bound] is the contracted [letloc]'s own entry at the one key the
      step adds to [M], on an atom of [sd_atoms]; no other contraction
      records one. *)
  Theorem step_meta_bound Θ S M E r Θ' S' M' r' sd k le :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd → sd_bound sd = Some (k, le) →
    ∃ L e c, r = ELetLoc (MkLoc L (loc_pos k)) le e ∧ M !! k = None ∧ M' = <[k := c]> M ∧ loc_atom k ∈ sd_atoms sd.
  Proof.
    intros [_ H] Hb.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H _]|H]]]]]]]];
      unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
        DAppStepOf in H; unpack; subst; simpl in Hb; simplify_eq; try done;
      eexists _, _, _; (split_and!; [reflexivity|done|done|set_solver]).
  Qed.

  Lemma step_meta_bound_none Θ S M E r Θ' S' M' r' sd :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd → (∀ l le e, r ≠ ELetLoc l le e) → sd_bound sd = None.
  Proof.
    intros [_ H] Hn.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H _]|H]]]]]]]];
      unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
        DAppStepOf in H; unpack; subst; try done; exfalso; by eapply Hn.
  Qed.

  (** ** The fresh names: every member of the lists is fresh at the step *)
  Theorem step_meta_fresh Θ S M E r Θ' S' M' r' sd :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd →
    (∀ a, a ∈ sd_atoms sd → FreshForTransition Θ S M E r FD (NAtom a)) ∧
    (∀ R, R ∈ sd_regions sd → FreshForTransition Θ S M E r FD (NRegion R)).
  Proof.
    intros [Hst H].
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    all: unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
           DAppStepOf in H; unpack; subst; simpl.
    all: try (split; intros ? Ha; by apply elem_of_nil in Ha).
    - (* D-LetRegion *) split; [intros ? Ha; by apply elem_of_nil in Ha|]. intros R0 ->%elem_of_list_singleton.
      by eapply step_new_region.
    - split; [|intros ? Ha; by apply elem_of_nil in Ha]. intros a ->%elem_of_list_singleton. by eapply step_new_atom.
    - split; [|intros ? Ha; by apply elem_of_nil in Ha]. intros a ->%elem_of_list_singleton. by eapply step_new_atom.
    - split; [|intros ? Ha; by apply elem_of_nil in Ha]. intros a ->%elem_of_list_singleton. by eapply step_new_atom.
    - split; [|intros ? Ha; by apply elem_of_nil in Ha]. intros a ->%elem_of_list_singleton. by eapply step_new_atom.
    - (* D-Case: the linked picks are the step's up to permutation *)
      split; [|intros ? Ha; by apply elem_of_nil in Ha]. intros a Ha.
      pose proof (inv_case _ _ _ _ _ _ _ _ _ _ Hst) as Hinv.
      destruct Hinv as (ls0 & i0 & CF0 & K0 & τ0 & τs0 & κ0 & bs0 & eκ0 & n0 & m0 & p0 & d0 & g0 & f0 & τf0 & cj0 & Lfs0 & θ0 &
        _ & _ & _ & _ & _ & _ & Hn & Hbn & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HLn & Hfp & _ & _ & _ & _ & HM' & _).
      assert (HP0 : CasePicks M M' Lfs0).
      { rewrite HM'. eapply case_picks_of; [rewrite length_case_poss; lia|rewrite length_case_starts; lia|exact Hfp]. }
      pose proof (CasePicks_unique M M' Lfs Lfs0 HP HP0) as Hperm. rewrite Hperm in Ha.
      destruct Hfp as [_ Hall]. rewrite Forall_forall in Hall. apply Hall. by apply elem_of_list_fmap_1.
    - (* D-App: the reduct's binders are the step's supply *)
      pose proof (inv_app _ _ _ _ _ _ _ _ _ _ _ Hst) as Hinv.
      destruct Hinv as (ts1 & xs1 & e1 & q1 & a1 & r1 & sup & e1' & θ1 & Hfl & _ & _ & _ & _ & _ & _ & _ & Hpk & Hfr & _ & _ & _ & _ & Hr').
      assert (Hb : expr_binders r' = sup) by (rewrite Hr'; by eapply dapp_reduct_binders).
      destruct Hpk as [_ Hall]. rewrite Forall_forall in Hall. split.
      + intros a Ha. apply elem_of_atoms_of in Ha. rewrite Hb in Ha. by apply Hall.
      + intros R Ha. apply elem_of_regions_of in Ha. rewrite Hb in Ha. by apply Hall.
  Qed.

  (** ** The row, the call output, the written destination, the allocated regions *)

  Definition ll_row (Lf : Atom) (ρ : Pos) (le : LocExpr) : PendRow :=
    match le with
    | LStart R _ => PR_Start Lf R
    | LAdvTags _ _ => PR_Tags Lf ρ
    | LAdvField _ _ _ _ => PR_Field Lf ρ
    | LAfter _ => PR_After Lf ρ
    end.

  Theorem step_meta_row Θ S M E r Θ' S' M' r' sd :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd →
    (∀ k le, sd_bound sd = Some (k, le) →
       sd_row sd = ll_row (loc_atom k) (loc_pos k) le ∧ sd_callOut sd = None ∧ sd_wdest sd = None ∧ sd_QB sd = []) ∧
    (sd_bound sd = None →
       (sd_row sd = PR_Same ∧ sd_callOut sd = None ∧ sd_wdest sd = None ∧
          (sd_QB sd = [] ∨ ∃ R τ e Rf, r = ELetRegion R τ e ∧ Θ' = <[Rf := τ]> Θ ∧ sd_QB sd = [Rf])) ∨
       (∃ K l vs, r = EData K l vs ∧ sd_row sd = PR_Data ∧ sd_wdest sd = Some l ∧ sd_callOut sd = None ∧ sd_QB sd = []) ∨
       (∃ fn locs vs ts xs ef lout, r = EApp fn locs vs ∧ FunctionLookup FD fn ts xs ef ∧ locs !! length vs = Some lout ∧
          sd_callOut sd = Some lout ∧ sd_row sd = PR_App lout (lty_ty (sch_res ts)) ∧ sd_wdest sd = None ∧ sd_QB sd = [])).
  Proof.
    intros [_ H].
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    all: unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
           DAppStepOf in H; unpack; subst; simpl.
    all: split; [intros k0 le0 Hb; simplify_eq; by split_and!|intros Hb; try discriminate Hb].
    - left. split_and!; try done. by left.
    - left. split_and!; try done. right. by eexists _, _, _, _.
    - right; left. by eexists _, _, _.
    - left. split_and!; try done. by left.
    - right; right. by eexists _, _, _, _, _, _, _.
  Qed.

  (** ** The renaming fixes what the renamed-from name is not in *)
  Theorem sd_ren_fix Θ S M E r Θ' S' M' r' sd (Σ : LocSet) (C : CEnv) :
    StepMeta DD FD Θ S M E r Θ' S' M' r' sd →
    (∀ L ρ le e, r = ELetLoc (MkLoc L ρ) le e → NAtom L ∉ locset_names Σ ∧ NAtom L ∉ cenv_names C) →
    (∀ R τ e, r = ELetRegion R τ e → NRegion R ∉ locset_names Σ ∧ NRegion R ∉ cenv_names C) →
    rn_locset (sd_ren sd) Σ = Σ ∧ rn_cenv (sd_ren sd) C = C.
  Proof.
    intros [_ H] Ha Hr.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[[H (Lfs & -> & HP)]|H]]]]]]]].
    all: unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
           DAppStepOf in H; unpack; subst; simpl; try done.
    all: first [ destruct (Hr _ _ _ eq_refl) as [H1 H2]; split; [by apply rg_locset_fix|by apply rg_cenv_fix]
               | destruct (Ha _ _ _ _ eq_refl) as [H1 H2]; split; [by apply am_locset_fix|by apply am_cenv_fix] ].
  Qed.

  (** ** The context's presentation *)
  Lemma step_meta_ctx Θ S M Eout x t1 E' e2 r Θ' S' M' r' sd :
    StepMeta DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ' S' M' r' sd ↔
    StepMeta DD FD Θ S M (ctx_comp (ctx_comp Eout (CLet x t1 CHole e2)) E') r Θ' S' M' r' sd.
  Proof. by rewrite ctx_comp_assoc. Qed.
End meta.
