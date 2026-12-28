(** * Steps are equivariant at well-formed configurations (thm:equivariance, item 3)

    At a well-formed configuration, with the variable bijection fixing the
    declared function names (def:name-permutation), the production step
    relation is carried by a name permutation [π] in both directions:
    [⟨Θ;S;M;e⟩ ⟶ ⟨Θ';S';M';e'⟩] iff [⟨πΘ;πS;πM;πe⟩ ⟶ ⟨πΘ';πS';πM';πe'⟩], at
    the declarations [π FD] ([step_pm_iff]). From the permuted
    configuration, every step reaches the image of a step of the original
    ([step_pm_bwd]).

    The basic contraction is carried with its own data ([BasicStep_pm]): the
    same context [E], permuted; the step's own fresh region, atoms or supply,
    permuted, not chosen again; its resolution, tag and traversal witnesses,
    transported ([MRes_pm], [TagAt_pm], [VWF_pm]); its cursors, which carry
    no name, unchanged. Freshness is read against the permuted whole
    [E[r]], the permuted store, map and declarations, and [dom πΘ]
    ([FreshForTransition_pm]).

    What the configuration supplies, and where:
    - the calls of [E[r]] and of every declaration's body are declared
      names, by the configuration's typing and the declarations' [⊢fun]
      ([Typing_calls]); with [FixesFuns] they are fixed, as freshness needs;
    - D-Let-Val substitutes a location, and its body passes [osub]'s test
      [SafeAR] ([cfg_letval_safe], from the configuration's typing of the
      actual redex, [typed_ArFree]);
    - D-Case's reduct passes [SafeAR] at the step's own clause, fresh atoms
      and substitution ([cfg_dcase_safe], from [dcase_reduct_typed_safe] at
      the configuration's typing of the redex).
    So D-Let-Val's and D-Case's reducts are carried exactly: [osub] is then
    [vsub] on both sides, and the permuted reduct is the image of the
    original, not an α-variant. D-App's [freshen], [ls_expr] and [vsub]
    commute outright.

    The converse is the forward theorem at the inverse permutation, at the
    permuted configuration: well formed by item 2 ([CfgWF_pm]), and the
    inverse fixes the permuted declarations' names ([FixesFuns_inv]).

    Runs ([steps_pm_fwd], [steps_pm_bwd], [steps_pm_iff]): each step of a run
    is taken at a well-formed configuration, by [thm_preservation] step by
    step; well-formedness is assumed of the first configuration only. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Names Results.Names Envs Results.Envs
  Resolve Traversal Rename Results.Rename Subst Results.Subst CASubst OpSubst Results.OpSubst Prepare
  Results.ClauseDistinct Typing Results.Typing Deriv Admission StoreWF Dynamic Results.Dynamic Results.Descent Results.SubstVal
  Results.SubstBridge Results.CaseAtoms Results.PreservationLV Results.PreservationCA Results.CfgPreservation
  Perm Results.PermLaws Results.PermTyping Results.PermStore Results.PermCfg Results.PermOps.

(** ** What the configuration supplies at a substitution redex *)

Section supplied.
  Context (DD : Decls) (FD : list FunDecl).

  (** D-Let-Val, from the typing of the redex at the empty variable
      environment: a location is substituted, and the body passes
      [SafeAR]. *)
  Lemma letval_safe Θ Σ C Ω x t1 v e2 t Ω2 :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx ∅ Σ C) Ω (ELet x t1 (EVal v) e2) t Ω2)) →
    (∃ l, v = VLoc l) ∧ SafeAR {[x := v]} e2.
  Proof.
    intros H. destruct (Typing_let_inv DD FD _ _ _ _ _ _ _ _ _ _ _ H) as (Ω1 & H1 & H2).
    destruct v as [y|l].
    { exfalso. destruct (Typing_val_inv' DD FD _ _ _ _ _ _ H1) as [Hr|Hr]; simpl in Hr; [|done].
      destruct Hr as (Hy & _). by rewrite lookup_empty in Hy. }
    assert (Hpart : Σ ∪ {[lty_loc t1]} = Σ ∧ Typing DD FD (JExp (MkEJ Θ (MkTyCtx ∅ Σ C) Ω1 (EVal (VLoc l)) t1 Ω1))).
    { destruct (Typing_val_inv' DD FD _ _ _ _ _ _ H1) as [Hr|Hr]; simpl in Hr; [done|].
      destruct Hr as (Hl & HS & HT & HΩ). split; [apply leibniz_equiv; rewrite Hl; set_solver|].
      apply T_ConcLoc. simpl. split_and!; try done; reflexivity. }
    destruct Hpart as (HΣ & Hv). rewrite HΣ in H2.
    split; [by eexists|]. apply SafeAR_singleton, (typed_ArFree DD FD _ _ _ _ _ _ _ _ _ _ _ H2 Hv).
  Qed.

  Lemma cfg_letval_safe b Θ S M E x t1 v e2 τ :
    CfgWF DD FD b Θ S M (fill E (ELet x t1 (EVal v) e2)) τ → (∃ l, v = VLoc l) ∧ SafeAR {[x := v]} e2.
  Proof.
    intros (_ & _ & t & G & Ω & l & Ω' & HG0 & Hv & Hc & _).
    destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω _ _ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & _ & Hvk & Hck & _).
    destruct G as [Γ Σ C]. simpl in HG0. subst Γ.
    apply (letval_safe Θ Σ C Ω0 x t1 v e2 t0 Ω0').
    apply (proj2 (Typing_iff_tree _)). exists k. split; [exact Hvk|exact Hck].
  Qed.

  (** D-Case, at the step's own clause, fresh atoms and substitution. *)
  Lemma cfg_dcase_safe b Θ S M E ls pats τr K τ τs κ bs eκ n m Lfs θ :
    CfgWF DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τr →
    pats !! κ = Some (PClause K bs eκ) → n = length τs → length bs = n → m = num_factored τs τ →
    (∀ h b, bs !! h = Some b →
       τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) →
    length Lfs = n → FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) → NoDup (binder_atoms bs) →
    vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
    SafeAR θ (rn (case_ren bs Lfs) eκ).
  Proof.
    intros (_ & _ & t & G & Ω & lr & Ω' & Hw) Hκ Hn Hbn Hm Hpos HLn Hfp Hnda Hθ.
    destruct (cfg_ca_hyps DD FD b Θ S M E ls pats τr t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ0 & Ωc & _ & _ & H).
    pose proof (ph_wf H) as Hwf.
    destruct (ph_rooted_facts H) as (Hcc & _).
    pose proof (ph_concl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hc.
    pose proof (ph_valid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hv.
    pose proof (ph_gr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as Hgr.
    pose proof (ph_locs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as HΓ.
    destruct G as [Γ Σ C].
    exact (proj1 (dcase_reduct_typed_safe DD FD Θ S M E Γ Σ C Ω0 ls pats τ0 Ωc Dstep K τ τs κ bs eκ n m Lfs θ
      Hwf Hv Hcc Hc HΓ Hgr (case_atoms_fixed Dstep _ _ _ _ _ _ _ Hv Hcc Hc) Hκ Hn Hbn Hm Hpos HLn Hfp Hnda Hθ)).
  Qed.

  (** D-Case's substituted values are locations. *)
  Lemma case_vals_locs xs Lfs poss θ :
    vec_subst xs (case_vals Lfs poss) = Some θ → ∀ x u, θ !! x = Some u → ∃ l, u = VLoc l.
  Proof.
    unfold vec_subst. case_decide; [|discriminate]. intros [= <-] x u Hxu.
    apply elem_of_list_to_map_2, elem_of_zip_r in Hxu. unfold case_vals in Hxu.
    apply elem_of_lookup_zip_with in Hxu as (i & L & ρ & -> & _ & _). by eexists.
  Qed.

  (** The configuration's typing: its calls and its declarations' calls are
      declared. *)
  Lemma cfg_calls_fixed pm b Θ S M e τ :
    FixesFuns pm FD → CfgWF DD FD b Θ S M e τ → CallsFixed pm e ∧ FunsFixed pm FD.
  Proof.
    intros HF (_ & Hok & t & G & Ω & l & Ω' & _ & Hv & Hc & _). split.
    - apply (calls_fixed_of_typed pm DD FD (MkEJ Θ G Ω e (MkLTy τ l) Ω')); [done|].
      apply (proj2 (Typing_iff_tree _)). by exists t.
    - by apply (funs_fixed_of_typed pm DD FD Θ).
  Qed.
End supplied.

(** What a substitution redex needs, as a predicate on the redex: at
    D-Let-Val, a location value and [SafeAR]; at D-Case, [SafeAR] at every
    clause, fresh atoms and substitution meeting the listed premises of the
    rule (a subset of D-Case's, so at least every selection an actual step
    makes). Vacuous at every other redex. *)
Definition SubstSafe (FD : list FunDecl) (Θ : Theta) (S : Store) (M : MEnv) (E : Ctx) (r : Expr) : Prop :=
  (∀ x t v e2, r = ELet x t (EVal v) e2 → (∃ l, v = VLoc l) ∧ SafeAR {[x := v]} e2) ∧
  (∀ ls pats K τ τs κ bs eκ n m Lfs θ, r = ECase (VLoc ls) pats →
     pats !! κ = Some (PClause K bs eκ) → n = length τs → length bs = n → m = num_factored τs τ →
     (∀ h b, bs !! h = Some b →
        τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) →
     length Lfs = n → FreshPicks Θ S M E r FD (NAtom <$> Lfs) → NoDup (binder_atoms bs) →
     vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
     SafeAR θ (rn (case_ren bs Lfs) eκ)).

(** A well-formed configuration supplies it at its focus. *)
Lemma cfg_subst_safe DD FD b Θ S M E r τ : CfgWF DD FD b Θ S M (fill E r) τ → SubstSafe FD Θ S M E r.
Proof.
  intros Hwf. split.
  - intros x t v e2 ->. exact (cfg_letval_safe DD FD b Θ S M E x t v e2 τ Hwf).
  - intros ls pats K τ0 τs κ bs eκ n m Lfs θ -> Hκ Hn Hbn Hm Hpos HLn Hfp Hnda Hθ.
    exact (cfg_dcase_safe DD FD b Θ S M E ls pats τ K τ0 τs κ bs eκ n m Lfs θ Hwf Hκ Hn Hbn Hm Hpos HLn Hfp Hnda Hθ).
Qed.

Lemma bs_eq DD FD Θ S M E r Θ1 S1 M1 r1 Θ2 S2 M2 r2 :
  BasicStep DD FD Θ S M E r Θ1 S1 M1 r1 → Θ1 = Θ2 → S1 = S2 → M1 = M2 → r1 = r2 →
  BasicStep DD FD Θ S M E r Θ2 S2 M2 r2.
Proof. by intros ? -> -> -> ->. Qed.

(** A permutation keeps a term clause-distinct: it is injective on
    variables and on atoms. *)
Lemma ClND_pm pm e : ClND e → ClND (pm_expr pm e).
Proof.
  induction e as [v|f locs args|K l args|x t e1 e2 IH1 IH2|l le e IH|R τ e IH|v pats IH|K bs e IH] using Expr_ind'
    with (Q := λ p, ClPat p → ClPat (pm_pat pm p)); simpl.
  - constructor.
  - constructor.
  - constructor.
  - inversion 1; subst. constructor; auto.
  - inversion 1; subst. constructor; auto.
  - inversion 1; subst. constructor; auto.
  - rewrite !ClND_case. intros H. apply Forall_forall. intros p' Hp'%elem_of_list_In%in_map_iff.
    destruct Hp' as (p & <- & Hp%elem_of_list_In).
    exact (proj1 (Forall_forall _ _) IH p Hp (proj1 (Forall_forall _ _) H p Hp)).
  - intros (Hv & Ha & He). split_and!.
    + rewrite binder_vars_pm. by apply NoDup_fmap_2; [apply _|].
    + unfold binder_atoms. rewrite binder_atoms_pm. by apply NoDup_fmap_2; [apply _|].
    + by apply IH.
Qed.

(** ** The basic contraction *)

Section bstep.
  Context (pm : NamePerm) (DD : Decls) (FD : list FunDecl).
  Local Notation pm' := (perm_inv pm).
  Local Notation FD' := (pm_funs pm FD).

  (** The contraction, given what it reads: the calls of [E[r]] and of
      the declarations fixed, and [SubstSafe] at the redex. *)
  Theorem BasicStep_pm_gen Θ S M E r Θ' S' M' r' :
    CallsFixed pm (fill E r) → FunsFixed pm FD → SubstSafe FD Θ S M E r →
    BasicStep DD FD Θ S M E r Θ' S' M' r' →
    BasicStep DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E) (pm_expr pm r)
      (pm_theta pm Θ') (pm_store pm S') (pm_menv pm M') (pm_expr pm r').
  Proof.
    intros Hcalls HFF Hss Hs.
    revert Hss Hcalls. destruct Hs; intros Hss Hcalls.
    - (* D-Let-Val: the exact substitution reduct *)
      destruct (proj1 Hss x t v e2 eq_refl) as ([l ->] & Hsafe).
      eapply bs_eq; [apply (D_LetVal DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pv pm x) (pm_lty pm t) (pm_val pm (VLoc l)) (pm_expr pm e2)); by apply ClND_pm|done|done|done|].
      rewrite <-pm_vmap_singleton. apply osub_pm; [done|]. intros z u Hz. apply lookup_singleton_Some in Hz as [_ <-].
      by eexists.
    - (* D-LetRegion: the step's fresh region *)
      eapply bs_eq; [apply (D_LetRegion DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pr pm R) τ (pm_expr pm e) (pr pm Rf))|by rewrite pm_theta_insert|done|done|by rewrite region_rename_pm].
      exact (FreshForTransition_pm pm Θ S M E _ FD (NRegion Rf) Hcalls HFF H).
    - (* D-LetLoc-Start: the step's fresh atom, the zero cursor *)
      eapply bs_eq; [apply (D_Start DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pa pm L) (pr pm R) τ (pm_expr pm e) (pa pm Lf) c)| | | |].
      + by rewrite lookup_pm_theta.
      + done.
      + exact (FreshForTransition_pm pm Θ S M E _ FD (NAtom Lf) Hcalls HFF H1).
      + done.
      + done.
      + by rewrite pm_menv_insert.
      + by rewrite atom_rename_pm.
    - (* D-LetLoc-Advance-Tags: the resolution witness *)
      eapply bs_eq; [apply (D_Tags DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pa pm L) (pm_pos pm ρ) (pa pm L') K (pm_expr pm e) (pa pm Lf) c)| | | |].
      + exact (proj2 (MRes_pm pm DD Θ M (MkLoc L' ρ) c) H).
      + exact (FreshForTransition_pm pm Θ S M E _ FD (NAtom Lf) Hcalls HFF H0).
      + done.
      + done.
      + by rewrite pm_menv_insert.
      + by rewrite atom_rename_pm.
    - (* D-LetLoc-Advance-Field: resolution, projection and traversal *)
      eapply bs_eq; [apply (D_Field DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pa pm L) (pm_pos pm ρ) (pa pm L') K j τ' (pa pm L0) (pm_expr pm e) (pa pm Lf) c cj g)| | | |].
      + exact (proj2 (MRes_pm pm DD Θ M (MkLoc L' ρ) c) H).
      + done.
      + exact (proj2 (VWF_pm pm DD S (pos_child ρ (MkKey K j)) cj τ' g) H1).
      + exact (FreshForTransition_pm pm Θ S M E _ FD (NAtom Lf) Hcalls HFF H2).
      + done.
      + done.
      + by rewrite pm_menv_insert.
      + by rewrite atom_rename_pm.
    - (* D-LetLoc-After: resolution and traversal *)
      eapply bs_eq; [apply (D_After DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pa pm L) (pm_pos pm ρ) τ' (pa pm L') (pm_expr pm e) (pa pm Lf) c c')| | | |].
      + exact (proj2 (MRes_pm pm DD Θ M (MkLoc L' ρ) c) H).
      + by apply VWF_pm.
      + exact (FreshForTransition_pm pm Θ S M E _ FD (NAtom Lf) Hcalls HFF H1).
      + done.
      + done.
      + by rewrite pm_menv_insert.
      + by rewrite atom_rename_pm.
    - (* D-DataConstructor: the destination's resolution, the appended tag event *)
      eapply bs_eq; [apply (D_Data DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        K (pm_loc pm l) (pm_val pm <$> vs) i CF)|done|by rewrite snoc_pm|done|done].
      exact (proj2 (MRes_pm pm DD Θ M l (CMk i CF)) H).
    - (* D-Case: the selected clause, the cursors, the step's fresh atoms, the exact reduct *)
      rename τ into τd.
      pose proof (proj2 Hss ls pats K τd τs κ bs eκ n m Lfs θ eq_refl H2 H4 H5 H6 H15 H16 H17 H18 H19) as Hsafe.
      eapply bs_eq; [apply (D_Case DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        (pm_loc pm ls) (List.map (pm_pat pm) pats) i CF K τd τs κ (pm_binder pm <$> bs) (pm_expr pm eκ) n m p
        d g f τf cj (pa pm <$> Lfs) (pm_vmap pm θ))| | | |].
      + exact (proj2 (MRes_pm pm DD Θ M ls (CMk i CF)) H).
      + exact (proj2 (TagAt_pm pm S (loc_pos ls) i K) H0).
      + done.
      + by rewrite lookup_map_list, H2.
      + intros κ' p' Hp' Hc. rewrite lookup_map_list in Hp'. apply fmap_Some in Hp' as (p0 & Hp0 & ->).
        apply (H3 κ' p0 Hp0). by destruct p0.
      + done.
      + by rewrite length_fmap.
      + done.
      + done.
      + done.
      + done.
      + done.
      + intros jj Hj1 Hj2.
        exact (proj2 (VWF_pm pm DD S (pos_child (loc_pos ls) (MkKey K jj)) (cj jj) (τf jj) (g jj)) (H11 jj Hj1 Hj2)).
      + done.
      + done.
      + intros k Hk1 Hk2. apply VWF_pm. by apply H14.
      + intros h b0 Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b1 & Hb1 & ->).
        destruct (H15 h b1 Hb1) as [Hτ Hp]. split; [exact Hτ|].
        change (loc_pos (lty_loc (pm_binder pm b1).2)) with (pm_pos pm (loc_pos (lty_loc b1.2))).
        change (loc_pos (pm_loc pm ls)) with (pm_pos pm (loc_pos ls)). rewrite Hp. symmetry. apply case_pos_pm.
      + by rewrite length_fmap.
      + rewrite NAtom_fmap_pm. exact (FreshPicks_pm pm Θ S M E _ FD _ Hcalls HFF H17).
      + unfold binder_atoms. rewrite binder_atoms_pm. apply NoDup_fmap_2; [apply _|exact H18].
      + rewrite binder_vars_pm. change (loc_pos (pm_loc pm ls)) with (pm_pos pm (loc_pos ls)).
        rewrite case_poss_pm, case_vals_pm, vec_subst_pm, H19. done.
      + by apply ClND_pm.
      + done.
      + done.
      + change (loc_pos (pm_loc pm ls)) with (pm_pos pm (loc_pos ls)). by rewrite case_poss_pm, pm_menv_case_binds.
      + rewrite <-case_ren_pm, <-(proj1 (rn_pm pm)). apply osub_pm; [exact Hsafe|]. by eapply case_vals_locs.
    - (* D-App: the selected declaration, the supply, the freshened body, the substitution *)
      subst ts.
      eapply bs_eq; [apply (D_App DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E)
        fn (pm_loc pm <$> locs) (pm_val pm <$> vs) (pm_scheme pm (MkScheme quant args res)) (pv pm <$> xs)
        (pm_expr pm e) ((λ q : Atom * Region, (pa pm q.1, pr pm q.2)) <$> quant) (pm_lty pm <$> args)
        (pm_lty pm res) (pm_supply pm sup) (pm_expr pm e1) (pm_vmap pm θ))| | | |].
      + exact (FunctionLookup_pm pm FD fn _ xs e H).
      + done.
      + by apply SchemeForm_pm.
      + by rewrite !length_fmap.
      + by rewrite !length_fmap.
      + by rewrite !length_fmap.
      + intros i k qi qk li lk Hqi Hqk Hli Hlk Heq.
        rewrite list_lookup_fmap in Hqi; rewrite list_lookup_fmap in Hqk;
        rewrite list_lookup_fmap in Hli; rewrite list_lookup_fmap in Hlk.
        apply fmap_Some in Hqi as (qi0 & Hqi & ->), Hqk as (qk0 & Hqk & ->), Hli as (li0 & Hli & ->),
          Hlk as (lk0 & Hlk & ->).
        simpl in Heq. apply (inj _) in Heq. cbn [pm_loc loc_pos]. f_equal. exact (H5 i k qi0 qk0 li0 lk0 Hqi Hqk Hli Hlk Heq).
      + rewrite dapp_sigma_pm. by apply LSWF_pm.
      + exact (FreshPicks_pm pm Θ S M E _ FD sup Hcalls HFF H7).
      + by rewrite freshen_pm, H8.
      + by rewrite vec_subst_pm, H9.
      + by apply ClND_pm.
      + done.
      + done.
      + done.
      + by rewrite (proj1 (vsub_pm pm)), (proj1 (ls_expr_pm pm)), dapp_sigma_pm.
  Qed.

  (** At a well-formed configuration, every hypothesis is supplied. *)
  Theorem BasicStep_pm b Θ S M E r τ Θ' S' M' r' :
    FixesFuns pm FD → CfgWF DD FD b Θ S M (fill E r) τ →
    BasicStep DD FD Θ S M E r Θ' S' M' r' →
    BasicStep DD FD' (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E) (pm_expr pm r)
      (pm_theta pm Θ') (pm_store pm S') (pm_menv pm M') (pm_expr pm r').
  Proof.
    intros HF Hwf Hs. destruct (cfg_calls_fixed DD FD pm b Θ S M (fill E r) τ HF Hwf) as [Hcalls HFF].
    exact (BasicStep_pm_gen Θ S M E r Θ' S' M' r' Hcalls HFF (cfg_subst_safe DD FD b Θ S M E r τ Hwf) Hs).
  Qed.
End bstep.

(** ** Steps *)

Section step.
  Context (pm : NamePerm) (DD : Decls) (FD : list FunDecl).
  Local Notation pm' := (perm_inv pm).
  Local Notation FD' := (pm_funs pm FD).

  Lemma pm_cfg_inv_r c : pm_cfg pm (pm_cfg pm' c) = c.
  Proof. pose proof (pm_cfg_inv pm' c) as H. by rewrite perm_inv_inv in H. Qed.

  #[global] Instance pm_cfg_inj : Inj (=) (=) (pm_cfg pm).
  Proof. intros c1 c2 H. by rewrite <-(pm_cfg_inv pm c1), <-(pm_cfg_inv pm c2), H. Qed.

  (** The forward half, at the step's own data. *)
  Theorem step_pm_fwd b Θ S M e τ c' :
    FixesFuns pm FD → CfgWF DD FD b Θ S M e τ →
    Step DD FD (MkCfg Θ S M e) c' → Step DD FD' (pm_cfg pm (MkCfg Θ S M e)) (pm_cfg pm c').
  Proof.
    intros HF Hwf Hs. inversion Hs as [Θ0 S0 M0 E r Θ' S' M' r' HB Heq1 Heq2]. subst.
    unfold pm_cfg. cbn [cf_theta cf_store cf_menv cf_expr]. rewrite !fill_pm. constructor.
    by eapply BasicStep_pm.
  Qed.

End step.

(** The converse, for an arbitrary step from the permuted configuration:
    the forward half at the inverse permutation, at the permuted
    configuration, which is well formed (item 2). *)
Theorem step_pm_bwd pm DD FD b Θ S M e τ c'' :
  FixesFuns pm FD → CfgWF DD FD b Θ S M e τ →
  Step DD (pm_funs pm FD) (pm_cfg pm (MkCfg Θ S M e)) c'' →
  ∃ c', c'' = pm_cfg pm c' ∧ Step DD FD (MkCfg Θ S M e) c'.
Proof.
  intros HF Hwf Hs. pose proof (proj1 (CfgWF_pm pm DD Θ FD b S M e τ) Hwf) as Hwf'.
  pose proof (step_pm_fwd (perm_inv pm) DD (pm_funs pm FD) (pm_boot pm b) (pm_theta pm Θ) (pm_store pm S)
    (pm_menv pm M) (pm_expr pm e) τ c'' (FixesFuns_inv pm FD HF) Hwf' Hs) as H.
  rewrite pm_funs_inv in H. change (MkCfg (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_expr pm e))
    with (pm_cfg pm (MkCfg Θ S M e)) in H. rewrite pm_cfg_inv in H.
  exists (pm_cfg (perm_inv pm) c''). split; [by rewrite pm_cfg_inv_r|exact H].
Qed.

(** thm:equivariance item 3: at a well-formed configuration, a step iff the
    permuted step. *)
Theorem step_pm_iff pm DD FD b Θ S M e τ c' :
  FixesFuns pm FD → CfgWF DD FD b Θ S M e τ →
  Step DD FD (MkCfg Θ S M e) c' ↔ Step DD (pm_funs pm FD) (pm_cfg pm (MkCfg Θ S M e)) (pm_cfg pm c').
Proof.
  intros HF Hwf. split; [exact (step_pm_fwd pm DD FD b Θ S M e τ c' HF Hwf)|]. intros Hs.
  destruct (step_pm_bwd pm DD FD b Θ S M e τ _ HF Hwf Hs) as (c0 & Heq & Hs0).
  apply (inj (pm_cfg pm)) in Heq. by subst.
Qed.

(** ** Runs *)

Section runs.
  Context (pm : NamePerm) (DD : Decls) (FD : list FunDecl) (b : Boot) (τ : Ty).

  Definition WFAt (c : Cfg) : Prop := CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ.

  (** Each step of the run is taken at a well-formed configuration, by
      preservation. *)
  Theorem steps_pm_fwd c c' :
    FixesFuns pm FD → WFAt c → Steps DD FD c c' → Steps DD (pm_funs pm FD) (pm_cfg pm c) (pm_cfg pm c').
  Proof.
    intros HF Hwf Hs. revert Hwf. induction Hs as [c|c c1 c2 H1 H2 IH]; intros Hwf; [constructor|].
    destruct c as [Θ S M e], c1 as [Θ1 S1 M1 e1].
    eapply rtc_l; [exact (step_pm_fwd pm DD FD b Θ S M e τ _ HF Hwf H1)|]. apply IH.
    exact (proj2 (thm_preservation (DD := DD) (FD := FD) (b := b) _ _ _ _ _ _ _ _ _ Hwf H1)).
  Qed.
End runs.

Theorem steps_pm_bwd pm DD FD b τ c c'' :
  FixesFuns pm FD → WFAt DD FD b τ c →
  Steps DD (pm_funs pm FD) (pm_cfg pm c) c'' → ∃ c', c'' = pm_cfg pm c' ∧ Steps DD FD c c'.
Proof.
  intros HF Hwf Hs. destruct c as [Θ S M e].
  pose proof (proj1 (CfgWF_pm pm DD Θ FD b S M e τ) Hwf) as Hwf'.
  pose proof (steps_pm_fwd (perm_inv pm) DD (pm_funs pm FD) (pm_boot pm b) τ (pm_cfg pm (MkCfg Θ S M e)) c''
    (FixesFuns_inv pm FD HF) Hwf' Hs) as H.
  rewrite pm_funs_inv, pm_cfg_inv in H.
  exists (pm_cfg (perm_inv pm) c''). split; [by rewrite pm_cfg_inv_r|exact H].
Qed.

Theorem steps_pm_iff pm DD FD b τ c c' :
  FixesFuns pm FD → WFAt DD FD b τ c →
  Steps DD FD c c' ↔ Steps DD (pm_funs pm FD) (pm_cfg pm c) (pm_cfg pm c').
Proof.
  intros HF Hwf. split; [exact (steps_pm_fwd pm DD FD b τ c c' HF Hwf)|]. intros Hs.
  destruct (steps_pm_bwd pm DD FD b τ c _ HF Hwf Hs) as (c0 & Heq & Hs0).
  apply (inj (pm_cfg pm)) in Heq. by subst.
Qed.
