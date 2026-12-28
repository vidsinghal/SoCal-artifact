(** * lem:preservation-le, carrying the continuation: weakening Σ and C

    The second half of lem:preservation-le's "Carrying the continuation":
    the renamed continuation, read with the inner package's [Σ₁''] and
    [C₁''] (Lean: [le_carry_weaken], [Results/LECarry.lean]).

    - [le_carry_weaken]: the generic step. lem:weaken-gs and lem:weaken-c
      together ([weaken_all]): [Σ ⊆ Σ₁], [C ⊆ C₁], every added member
      and entry avoiding the subject's binders (lem:weaken-gs's and
      lem:weaken-c's avoidance), every added key's atom off the root's [C]
      and subject, and the T-App value restriction ([TAppNoPred]) as a
      hypothesis. The weakened tree is valid and clause-complete, has the
      same nodes, the same traces and so the same [W], [W_all],
      [FirstRead] and [MustAgree], and the same consumed set.
    - [le_carry]: the application at the actual step and the actual
      T-Let. From the actual step and the T-Let's facts it derives every
      avoidance and key hypothesis: a name added to [Σ] or carried by an
      added entry occurs in [e₁ = E'[r]] (scope discipline keeps it off
      [e₂]'s binders, [le_scope_rev]) or is one the step freshens (fresh
      for the whole [let]); an added key's atom is freshened, so off [e₂]
      and, through lem:env-in-config, off the [let]'s [C].
    - What [le_carry] takes and does not derive, classified; the theorem
      is conditional on all three:
      - the inner package's [Σ₁''] and [C₁''] in de-renamed form
        ([Σ ⊆ Σ₁], [C ⊆ C₁], the locality of what they add, an added key
        on a freshened atom);
      - the step's freshened atoms and regions [fa], [fr] fresh at the
        actual step.
        The inner package ([ReductPackageAt]) states rp:senv, rp:cenv and
        rp:local through its step data ([sd_ren], [sd_atoms],
        [sd_regions], [sd_bound]); reading them in the form above needs
        [sd_ren] related to [StepRenOf]'s action (the identity on [Σ] and
        [C], [le_carry_rename]), the bound key's atom shown in [sd_atoms]
        and the lists' freshness at the step. Each holds rule by rule in
        the bridges; SoCal.Results.LELinked's [le_carry_linked] derives
        them from the inner package linked to the actual step ([StepMeta]).
      - the T-App value restriction on the actual continuation
        ([TAppNoPred]) — lem:preservation-le's value-site argument, not
        discharged here: [le_tapp_nopred] ([SoCal.Results.LEValue]) does.
    Allocation and pending-state reconciliation are not part of this. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Store Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.OutputAtoms Rename Prepare
  Results.Prepare Admission Results.Admission Dynamic Results.Dynamic Traces Results.Traces Package Results.Weaken
  Results.EnvInConfig Results.AllocDomain Results.LEScope Results.LECarry Results.LEKeyRestrict.

(** ** The generic weakening *)

Theorem le_carry_weaken DD FD t Θ Γ Σ C Ω e τ Ω' Σ1 C1 :
  TValid DD FD t → ClauseComplete t → tconcl t = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω e τ Ω') →
  Σ ⊆ Σ1 → (∀ l, l ∈ Σ1 → l ∉ Σ → Avd l (expr_binders e)) →
  C ⊆ C1 → (∀ k le, C1 !! k = Some le → C !! k = None → AvdE k le (expr_binders e)) →
  (∀ k le, C1 !! k = Some le → C !! k = None →
     NAtom (loc_atom k) ∉ cenv_names C ∧ NAtom (loc_atom k) ∉ expr_names e) →
  TAppNoPred DD C1 C t →
  TValid DD FD (wk_tree (MkWk ∅ Σ1 C1 ∅) t) ∧ ClauseComplete (wk_tree (MkWk ∅ Σ1 C1 ∅) t) ∧
  tconcl (wk_tree (MkWk ∅ Σ1 C1 ∅) t) = JExp (MkEJ Θ (MkTyCtx Γ Σ1 C1) Ω e τ Ω') ∧
  (∀ q, W DD (wk_tree (MkWk ∅ Σ1 C1 ∅) t) q ↔ W DD t q) ∧
  (∀ q, W_all DD (wk_tree (MkWk ∅ Σ1 C1 ∅) t) q ↔ W_all DD t q) ∧
  (∀ q, FirstRead DD (wk_tree (MkWk ∅ Σ1 C1 ∅) t) q ↔ FirstRead DD t q) ∧
  (∀ q, MustAgree DD (wk_tree (MkWk ∅ Σ1 C1 ∅) t) q ↔ MustAgree DD t q) ∧
  (∀ p, IsNode (wk_tree (MkWk ∅ Σ1 C1 ∅) t) p ↔ IsNode t p) ∧
  consumed (wk_tree (MkWk ∅ Σ1 C1 ∅) t) = consumed t.
Proof.
  intros Hv Hcc Hc HS HaS HC HaC Hadd Hnp.
  assert (Hr : CRootOK DD C1 t) by (exact (CRootOK_of_fresh DD FD t Θ (MkTyCtx Γ Σ C) Ω e τ Ω' C1 Hv Hc Hadd Hnp)).
  destruct (weaken_all DD FD (MkWk ∅ Σ1 C1 ∅) t Θ Γ Σ C Ω e τ Ω' Hv Hc) as (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  - split_and!; simpl.
    + intros y s Hy. by rewrite lookup_empty in Hy.
    + done.
    + done.
    + intros l Hl. set_solver.
  - simpl. set_solver.
  - done.
  - assert (Hal : ∀ Ω0, wk_al (MkWk ∅ Σ1 C1 ∅) Ω0 = Ω0).
    { intros [A N U]. unfold wk_al. simpl. by rewrite union_empty_r_L. }
    split_and!.
    + done.
    + by apply H3.
    + rewrite H2, !Hal. simpl. rewrite map_union_empty, (subseteq_union_1_L Σ Σ1 HS). by rewrite map_subseteq_union.
    + intros q. split; intros (tr & Ht & Hw); exists tr; (split; [by apply H6|done]).
    + intros q. split; intros Hall tr Ht; apply Hall, H6, Ht.
    + intros q. split; intros (tr & Ht & Hw); exists tr; (split; [by apply H6|done]).
    + done.
    + intros p. apply (H5 p).
    + done.
Qed.

(** ** The application at the actual step *)

(** Scope discipline's other direction at the [let]: a name of [e₁] is no
    binder of [e₂]. *)
Lemma le_scope_rev FD Lb Rb x t1 e1 e2 n :
  SinglyBoundAgainst (ELet x t1 e1 e2) FD Lb Rb → n ∈ expr_names e1 → sort_of n ≠ 2 → n ∉ expr_binders e2.
Proof.
  intros (_ & _ & Hm & _) Hn Hs Hb. destruct (binders_sites e2 n Hb Hs) as (bd & o & Hsite).
  assert (Hout : n ∉ (NVar x :: lty_names t1 ++ expr_names e1) ++ o ++ []).
  { apply (Hm n bd). cbn [sites]. apply elem_of_app. right. apply elem_of_site_out. by exists (n, bd, o). }
  apply Hout. set_solver.
Qed.

(** The renamed-from name occurs nowhere in [e₂]. *)
Lemma step_ren_from_e2 FD Θ S M Eout x t1 E' r e2 Θ'' M'' r'' k Lb Rb :
  StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k →
  SinglyBoundAgainst (ELet x t1 (fill E' r) e2) FD Lb Rb →
  match k with SR_id => True | SR_atom L Lf => NAtom L ∉ expr_names e2 | SR_region R Rf => NRegion R ∉ expr_names e2 end.
Proof.
  intros Hk Hsb. destruct k as [|L Lf|R Rf]; simpl in *; [done| |].
  - destruct Hk as (_ & ρ & le & e0 & c & -> & _).
    by destruct (le_scope FD Lb Rb x t1 _ e2 (NAtom L) Hsb (le_from_binder_atom E' L ρ le e0) ltac:(done)) as (_ & ? & _).
  - destruct Hk as (τ & e0 & -> & _).
    by destruct (le_scope FD Lb Rb x t1 _ e2 (NRegion R) Hsb (le_from_binder_region E' R τ e0) ltac:(done))
      as (_ & ? & _).
Qed.

Section apply.
  Context (DD : Decls) (FD : list FunDecl) (Hwf : WfDecl DD).

  (** A name local to [e₁] or freshened by the step is no binder of [e₂]. *)
  Lemma le_local_not_bound Θ S M Eout x t1 E' r e2 Lb Rb fa fr n :
    SinglyBoundAgainst (ELet x t1 (fill E' r) e2) FD Lb Rb →
    (∀ a, a ∈ fa → FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NAtom a)) →
    (∀ R, R ∈ fr → FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R)) →
    (∀ a, n = NAtom a → AtomLocal (fill E' r) fa a) → (∀ R, n = NRegion R → RegionLocal (fill E' r) fr R) →
    sort_of n ≠ 2 → n ∉ expr_binders e2.
  Proof.
    intros Hsb Hfa Hfr Ha HR Hs Hb.
    assert (Hfresh : ∀ m, FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD m → m ∉ expr_binders e2).
    { intros m [Hf _] Hm. apply Hf. rewrite fill_comp. cbn [fill]. unfold transition_names.
      apply elem_of_app. right. apply elem_of_app. right. apply elem_of_app. left. apply expr_names_fill.
      cbn [expr_names]. apply elem_of_cons. right. apply elem_of_app. right. apply elem_of_app. right.
      by apply expr_binders_names. }
    destruct n as [a|R|y]; simpl in Hs; [| |done].
    - destruct (Ha a eq_refl) as [H|H]; [by apply (le_scope_rev FD Lb Rb x t1 (fill E' r) e2 (NAtom a))|].
      exact (Hfresh (NAtom a) (Hfa a H) Hb).
    - destruct (HR R eq_refl) as [H|H]; [by apply (le_scope_rev FD Lb Rb x t1 (fill E' r) e2 (NRegion R))|].
      exact (Hfresh (NRegion R) (Hfr R H) Hb).
  Qed.

  (** lem:preservation-le's carried continuation: [D₂] renamed by the
      actual step and weakened to the inner package's [Σ₁'' ∪ {l}] and
      [C₁'']. *)
  Theorem le_carry Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo D Lb Rb Σ1 C1 fa fr :
    BasicStep DD FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' S'' M'' r'' →
    TValid DD FD D → ClauseComplete D →
    tconcl D = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo) →
    SinglyBoundAgainst (ELet x t1 (fill E' r) e2) FD Lb Rb →
    Grounded (MkTyCtx Γ Σ C) Ω M (fill Eout (ELet x t1 (fill E' r) e2)) FD →
    (* the step's freshened names *)
    (∀ a, a ∈ fa → FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NAtom a)) →
    (∀ R, R ∈ fr → FreshForTransition Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r FD (NRegion R)) →
    (* the inner package's Σ₁'' and C₁'' (rp:senv, rp:cenv, rp:local) *)
    Σ ⊆ Σ1 → (∀ l, l ∈ Σ1 → l ∉ Σ → LocLocal (fill E' r) fa fr l) →
    C ⊆ C1 →
    (∀ k le, C1 !! k = Some le → C !! k = None →
       loc_atom k ∈ fa ∧ RegionLocal (fill E' r) fr (pos_region (loc_pos k)) ∧
       ∀ n, n ∈ locexpr_names le → (∀ a, n = NAtom a → AtomLocal (fill E' r) fa a) ∧
         (∀ R, n = NRegion R → RegionLocal (fill E' r) fr R)) →
    (* the value restriction on the actual continuation (discharged by [le_tapp_nopred]) *)
    (∀ D2, subtree_at D [1] = Some D2 → TAppNoPred DD C1 C D2) →
    ∃ k mid D1 D2 Ωin O1 Ω1 Ωo2,
      StepRenOf FD Θ S M (ctx_comp Eout (CLet x t1 E' e2)) r Θ'' M'' r'' k ∧
      D = RNode (MkTLabel (RLet mid) (JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ω (ELet x t1 (fill E' r) e2) τ̂ Ωo))) [D1; D2] ∧
      tconcl D1 = JExp (MkEJ Θ (MkTyCtx Γ Σ C) Ωin (fill E' r) t1 O1) ∧
      tconcl D2 = JExp (MkEJ Θ (MkTyCtx (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C) Ω1 e2 τ̂ Ωo2) ∧
      AlCtxEq Ωin Ω ∧ AlCtxEq Ω1 O1 ∧ AlCtxEq Ωo2 Ωo ∧
      let D2w := wk_tree (MkWk ∅ (Σ1 ∪ {[lty_loc t1]}) C1 ∅) (sr_tree k Θ'' D2) in
      TValid DD FD D2w ∧ ClauseComplete D2w ∧
      tconcl D2w = JExp (MkEJ Θ'' (MkTyCtx (<[x := t1]> Γ) (Σ1 ∪ {[lty_loc t1]}) C1) (sr_alctx k Ω1) e2
                           (sr_lty k τ̂) (sr_alctx k Ωo2)) ∧
      (∀ q', W DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W DD D2 q) ∧
      (∀ q', W_all DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ W_all DD D2 q) ∧
      (∀ q', FirstRead DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ FirstRead DD D2 q) ∧
      (∀ q', MustAgree DD D2w q' ↔ ∃ q, q' = sr_pos k q ∧ MustAgree DD D2 q) ∧
      (∀ p, IsNode D2w p ↔ IsNode D2 p).
  Proof.
    intros Hstep Hv Hcc Hc Hsb Hg Hfa Hfr HS HSl HC HCl Hval.
    destruct (le_carry_rename DD FD Hwf Θ S M Eout x t1 E' r e2 Θ'' S'' M'' r'' Γ Σ C Ω τ̂ Ωo D Lb Rb
      Hstep Hv Hcc Hc Hsb Hg)
      as (k & mid & D1 & D2 & Ωin & O1 & Ω1 & Ωo2 & Hk & -> & Hc1 & Hc2 & HΩin & HΩ1 & HΩo2 &
          Hv' & Hcc' & Hc' & HW & HWa & HF & HMA & HN & _).
    exists k, mid, D1, D2, Ωin, O1, Ω1, Ωo2. do 7 (split; [done|]).
    pose proof (step_ren_from_e2 FD Θ S M Eout x t1 E' r e2 Θ'' M'' r'' k Lb Rb Hk Hsb) as Hfrom.
    assert (Hv2 : TValid DD FD D2) by (eapply (TValid_child _ _ 1); [exact Hv|done]).
    assert (Hnp : TAppNoPred DD C1 C (sr_tree k Θ'' D2)).
    { apply (TAppNoPred_sr DD FD k Θ'' D2 Θ _ Ω1 e2 τ̂ Ωo2 C1 C Hv2 Hc2); [by destruct k|]. by apply Hval. }
    (* a name local to e₁ or freshened avoids e₂'s binders *)
    assert (Hloc : ∀ l, LocLocal (fill E' r) fa fr l → Avd l (expr_binders e2)).
    { intros l (Ha & HR) n Hn. apply elem_of_cons in Hn as [->|Hn];
        [|unfold pos_names in Hn; apply elem_of_list_singleton in Hn as ->];
        apply (le_local_not_bound Θ S M Eout x t1 E' r e2 Lb Rb fa fr); try done;
        first [intros a [= <-]; done | intros R [= <-]; done | intros a [=] | intros R [=]]. }
    assert (Hfresh_e2 : ∀ a, a ∈ fa → NAtom a ∉ expr_names e2 ∧ ¬ StaticOcc (MkTyCtx Γ Σ C) Ω (NAtom a)).
    { intros a Ha. destruct (le_target_fresh FD Θ S M Eout x t1 E' e2 r (NAtom a) (MkTyCtx Γ Σ C) Ω (Hfa a Ha)
        ltac:(done) Hg) as (HS0 & Hl & _). split; [|done]. intros H. apply Hl. cbn [expr_names]. set_solver. }
    destruct (le_carry_weaken DD FD (sr_tree k Θ'' D2) Θ'' (<[x := t1]> Γ) (Σ ∪ {[lty_loc t1]}) C (sr_alctx k Ω1) e2
      (sr_lty k τ̂) (sr_alctx k Ωo2) (Σ1 ∪ {[lty_loc t1]}) C1 Hv' Hcc' Hc')
      as (Hvw & Hccw & Hcw & HWw & HWaw & HFw & HMAw & HNw & _).
    - set_solver.
    - intros l Hl Hn. apply Hloc, HSl; set_solver.
    - done.
    - intros kk le H1 H2. destruct (HCl kk le H1 H2) as (Hka & HkR & Hle). split.
      + apply Hloc. split; [by right|done].
      + intros n Hn. destruct (Hle n Hn) as [Ha HR].
        apply (le_local_not_bound Θ S M Eout x t1 E' r e2 Lb Rb fa fr n Hsb Hfa Hfr Ha HR).
        destruct n as [a|R|y]; simpl; try done.
        (* a variable is no name of a location expression *)
        exfalso. revert Hn. destruct le as [R0 τ|l' K|[τ' l']|l' K j [τ' l0]]; cbn [locexpr_names];
          unfold loc_names, lty_names, loc_names, pos_names; set_solver.
    - intros kk le H1 H2. destruct (HCl kk le H1 H2) as (Hka & _ & _).
      destruct (Hfresh_e2 _ Hka) as (He2 & HS0). split; [|done].
      intros HCn. apply HS0. unfold StaticOcc. simpl. by right; right; left.
    - done.
    - split_and!; try done.
      + intros q'. by rewrite HWw, HW.
      + intros q'. by rewrite HWaw, HWa.
      + intros q'. by rewrite HFw, HF.
      + intros q'. by rewrite HMAw, HMA.
      + intros p. by rewrite HNw, HN.
  Qed.
End apply.
