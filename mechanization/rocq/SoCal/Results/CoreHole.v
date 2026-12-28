(** * lem:preservation-core at the empty context: the nine-case dispatcher

    The empty-context case of lem:preservation-core's induction (Lean
    [core_hole], [Skeleton/Core.lean]): the subject is the redex, the
    actual basic contraction is inverted, and each of its nine forms is
    answered by its own proved case theorem, whose package is taken
    unchanged. Nothing is assumed beyond the core's own hypotheses.

    - [FunWorld]: the source's ⊢fun_Θ FD_i for every declaration at a
      clause-complete body derivation, as a valid, clause-complete
      T-FunctionDef node at [Θ] for every [fd ∈ FD] ([APHyps.ap_fun] reads
      it at the called name).
    - [StepFreshens]: an atom the actual contraction freshens — a member of
      [sd_atoms sd] for linked metadata [sd]. It does not depend on which
      linked [sd]: [step_freshens_all] (every linked [sd] has it, by
      [step_meta_unique], up to permutation at D-Case).
    - [step_added_key_freshens]: the key a [letloc] contraction adds to [M]
      is on an atom it freshens.
    - [core_bound_excl]: core:bound and [bound_not_pending] (the subject's
      binders unique, [ph_sb]) put no location of [N_tgt] on an atom the
      subject binds — the four [letloc] cases' first target condition.
    - [core_callout_excl]: core:callout, T-App's [N_o ⊆ N] and its output
      at [locs !! |vs|], and discharge put no location of [N_tgt] on the
      call's output atom — D-App's [ap_tgt].
    - [core_hole]: the dispatcher. Returns linked metadata [sd] (the case
      theorem's own, linked by [StepMeta]; at D-Case its picks, related to
      any other linked data only up to permutation), the package at
      [E_out], [□], [sd], the input sort (each case's export; D-App's by
      [lem_preservation_ap_sorts]), the output sort ([rpa_out_sort]),
      [MWF Θ'' M''] and clause-completeness ([rpa_cc]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Admission Results.Admission Dynamic
  Results.Dynamic Package StoreWF Results.StoreWF Alloc Resolve Results.Inversion Results.AllocDomain
  Results.PendingOut Results.PairConditions Results.PreservationLV Results.PreservationLR Results.PreservationLS
  Results.PreservationLT Results.PreservationLF Results.PreservationLA Results.PreservationDC Results.PreservationCA
  Results.PreservationAP Results.ApRooted Results.Rooted Results.LSBridge Results.LTBridge Results.LFBridge
  Results.LABridge Results.LRBridge Results.CABridge Results.StepMeta Results.LERestore Results.LEInterface.

(** ** The function world and the freshened atoms *)

Definition FunWorld (DD : Decls) (FD : list FunDecl) (Θ : Theta) : Prop :=
  ∀ fd, fd ∈ FD → ∃ Nb ks,
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks).

Definition StepFreshens (DD : Decls) (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr)
    (Θ' : Theta) (S' : Store) (M' : MEnv) (r' : Expr) (a : Atom) : Prop :=
  ∃ sd, StepMeta DD FD Θ S M E r Θ' S' M' r' sd ∧ a ∈ sd_atoms sd.

Local Ltac unpack := repeat match goal with
  | H : ∃ _, _ |- _ => destruct H
  | H : _ ∧ _ |- _ => destruct H
  end.

(** Which linked data is read does not matter. *)
Lemma step_freshens_all {DD FD Θ S M E r Θ' S' M' r' a sd} :
  StepFreshens DD FD Θ S M E r Θ' S' M' r' a → StepMeta DD FD Θ S M E r Θ' S' M' r' sd → a ∈ sd_atoms sd.
Proof.
  intros (sd1 & Hm1 & Ha) Hm. destruct (step_meta_unique DD FD _ _ _ _ _ _ _ _ _ _ _ Hm1 Hm) as [<-|(L1 & L2 & -> & -> & HP)];
    [done|]. simpl in *. by rewrite <-HP.
Qed.

(** The key a [letloc] contraction adds to [M] is on an atom it freshens. *)
Lemma step_added_key_freshens {DD FD Θ S M E L ρ le e Θ' S' M' r' Lf c} :
  BasicStep DD FD Θ S M E (ELetLoc (MkLoc L ρ) le e) Θ' S' M' r' →
  M !! MkLoc Lf ρ = None → M' = <[MkLoc Lf ρ := c]> M →
  StepFreshens DD FD Θ S M E (ELetLoc (MkLoc L ρ) le e) Θ' S' M' r' Lf.
Proof.
  intros Hst H0 HM. destruct (step_meta_exists DD FD _ _ _ _ _ _ _ _ _ Hst) as [sd Hm].
  exists sd. split; [done|]. destruct Hm as [_ Hd]. subst M'.
  destruct Hd as [Hd|[Hd|[Hd|[Hd|[Hd|[Hd|[Hd|[[Hd _]|Hd]]]]]]]];
    unfold LetValStepOf, LetRegionStepOf, StartStepOf, TagsStepOf, FieldStepOf, AfterStepOf, DataStepOf, CaseStepOf,
      DAppStepOf in Hd; unpack; simplify_eq;
    match goal with
    | Heq : <[?k1 := _]> ?m = <[?k2 := _]> ?m, Hb : ?m !! ?k2 = None |- _ =>
        pose proof (insert_fresh_eq m k1 k2 _ _ H0 Hb Heq); simplify_eq; simpl; set_solver
    end.
Qed.

(** ** The cases' target conditions, from the core's *)

Lemma core_bound_excl {DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt L} :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω e τ Ωo Ntgt Utgt → CoreBound Ntgt e Ωo → L ∈ ab e →
  ∀ x, x ∈ Ntgt → loc_atom x ≠ L.
Proof.
  intros H Hb HL x Hx <-. destruct (ph_rooted_facts H) as (Hcc & _).
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_sb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hsb.
  exact (BNP_exp (DD := DD) (FD := FD) Dstep Θ G Ω e τ Ωo Hv Hcc Hc (sb_ab_NoDup _ _ _ _ Hsb) x (Hb x Hx HL) HL).
Qed.

Lemma core_callout_excl {DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt} :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (EApp fn locs vs) t0 Ωo Ntgt Utgt →
  CoreCallout Ntgt (EApp fn locs vs) Ωo →
  ∀ x, x ∈ Ntgt → loc_atom x ≠ loc_atom (lty_loc t0).
Proof.
  intros H Hco x Hx Heq.
  pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
  pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
  pose proof (ph_dis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (Hdis & _).
  destruct (tinv_app (DD := DD) (FD := FD) Dstep Θ G Ω fn locs vs t0 Ωo Hv Hc) as (ts & xs & ef & ks & _ & Hr & _).
  destruct G as [Γ Σ C], Ω as [A N U], Ωo as [A' N' U']. unfold Rule_App in Hr.
  destruct Hr as (_ & _ & _ & Hlen & _ & _ & Hout & _ & _ & _ & _ & _ & _ & HN' & _).
  assert (Hlast : last locs = Some (lty_loc t0)).
  { rewrite last_lookup, Hlen. by replace (Init.Nat.pred (length vs + 1)) with (length vs) by lia. }
  assert (HxN' : x ∈ N').
  { apply (Hco x Hx). rewrite (app_outs_app _ _ _ _ Hlast), Heq. by apply elem_of_list_singleton. }
  apply HN' in HxN' as [HxN _]. simpl in Hdis. set_solver.
Qed.

(** lem:preservation-ap's contract from the core's: [PresHyps], the
    bootstrap binding, the output-atom exclusion and the function world. *)
Lemma core_ap_hyps {DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt} :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω (EApp fn locs vs) t0 Ωo Ntgt Utgt →
  MDef DD Θ M (loc_root (b_atom b) (b_reg b)) → FunWorld DD FD Θ →
  (∀ x, x ∈ Ntgt → loc_atom x ≠ loc_atom (lty_loc t0)) →
  APHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω fn locs vs t0 Ωo Ntgt Utgt.
Proof.
  intros H Hboot Hfw Htgt. destruct H. split; try assumption. intros fd Hfd _. by apply Hfw.
Qed.

(** ** The dispatcher *)

Theorem core_hole {DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω r τ̂ Ωo Ntgt Utgt Θ'' S'' M'' r''} :
  PresHyps DD FD b Θ S M Eout Dstep Droot D0 Q p G Ω r τ̂ Ωo Ntgt Utgt →
  BasicStep DD FD Θ S M Eout r Θ'' S'' M'' r'' →
  FunWorld DD FD Θ → MDef DD Θ M (loc_root (b_atom b) (b_reg b)) →
  CoreBound Ntgt r Ωo → CoreCallout Ntgt r Ωo →
  (∀ x, x ∈ Ntgt → ¬ StepFreshens DD FD Θ S M Eout r Θ'' S'' M'' r'' (loc_atom x)) →
  ∃ sd Σ'' C'' A'' N'' U'' A''' V D'',
    StepMeta DD FD Θ S M Eout r Θ'' S'' M'' r'' sd ∧
    ReductPackageAt DD FD b Dstep (MkEJ Θ G Ω r τ̂ Ωo) Ntgt Utgt S M Θ'' S'' M'' r'' Eout CHole sd
      Σ'' C'' A'' N'' U'' A''' V D'' ∧
    AOfSort DD Θ'' A'' ∧ AOfSort DD Θ'' A''' ∧ MWF DD Θ'' M'' ∧ ClauseComplete D''.
Proof.
  intros H Hst Hfw Hboot Hb Hco Hfr. pose proof Hst as Hst0.
  (* the package's sorts and clause-completeness, from the input sort *)
  Local Ltac fin Hst Hsd Hpkg HsA HMs :=
    eexists _, _, _, _, _, _, _, _, _; split; [|split; [exact Hpkg|]];
    [split; [exact Hst|]; unfold StepMeta; tauto
    |split_and!; [exact HsA|exact (rpa_out_sort Hpkg HsA)|exact HMs|
       exact (rpa_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg)]].
  inversion Hst0; subst.
  - (* D-Let-Val *)
    destruct (lem_preservation_lv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
      as (_ & _ & _ & _ & _ & Hsd & HsA & _ & HMs & D'' & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-LetRegion *)
    destruct (lem_preservation_lr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
      as (Rf' & A2 & U2 & A3 & D'' & _ & _ & _ & _ & _ & _ & Hsd & _ & _ & _ & _ & HsA & _ & HMs & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-LetLoc-Start *)
    destruct (lem_preservation_ls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst
      (core_bound_excl H Hb ltac:(by left))
      (λ Lf' c' H0 HM x Hx Heq, Hfr x Hx (eq_ind_r _ (step_added_key_freshens Hst H0 HM) Heq)))
      as (Lf' & c' & N2 & A3 & D'' & _ & _ & _ & _ & _ & _ & _ & Hsd & _ & _ & HsA & _ & HMs & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-LetLoc-Advance-Tags *)
    destruct (lem_preservation_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst
      (core_bound_excl H Hb ltac:(by left))
      (λ Lf' c' H0 HM x Hx Heq, Hfr x Hx (eq_ind_r _ (step_added_key_freshens Hst H0 HM) Heq)))
      as (Lf' & c' & L0 & N2 & A2 & A3 & D'' & _ & _ & _ & _ & _ & _ & _ & Hsd & _ & _ & _ & _ & HsA & _ & HMs & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-LetLoc-Advance-Field *)
    destruct (lem_preservation_lf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst
      (core_bound_excl H Hb ltac:(by left))
      (λ Lf' c' H0 HM x Hx Heq, Hfr x Hx (eq_ind_r _ (step_added_key_freshens Hst H0 HM) Heq)))
      as (Lf' & c' & cK & g' & A2 & A3 & D'' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & _ & _ & HsA & _ &
        HMs & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-LetLoc-After *)
    destruct (lem_preservation_la _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst
      (core_bound_excl H Hb ltac:(by left))
      (λ Lf' c' H0 HM x Hx Heq, Hfr x Hx (eq_ind_r _ (step_added_key_freshens Hst H0 HM) Heq)))
      as (Lf' & c'' & c3 & N2 & A2 & A3 & D'' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & _ & _ & _ & _ & HsA & _ &
        HMs & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-DataConstructor *)
    destruct (lem_preservation_dc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
      as (_ & _ & _ & i' & CF' & _ & _ & _ & _ & Hsd & _ & HsA & HMs & _ & _ & _ & _ & _ & _ & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
  - (* D-Case: the linked data carry the theorem's own picks *)
    destruct (lem_preservation_ca _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H Hst)
      as (i' & CF' & K' & τ' & τs' & κ' & bs' & eκ' & n' & m' & d' & g' & f' & cj' & Lfs' & θ' & D'' &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & Hcp & HsA & _ & HMs &
        Hpkg).
    eexists _, _, _, _, _, _, _, _, _; split; [|split; [exact Hpkg|]].
    + split; [exact Hst|]. do 7 right; left. split; [exact Hsd|]. by exists Lfs'.
    + split_and!; [exact HsA|exact (rpa_out_sort Hpkg HsA)|exact HMs|
        exact (rpa_cc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpkg)].
  - (* D-App: lem:preservation-ap's own hypotheses from the core's *)
    pose proof (core_ap_hyps H Hboot Hfw (core_callout_excl H Hco)) as Hap.
    destruct (lem_preservation_ap_sorts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hap Hst)
      as (_ & _ & _ & F & A1 & t5 & B & sd & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hsd & HsA & _ & HMs & Hpkg).
    fin Hst Hsd Hpkg HsA HMs.
Qed.
