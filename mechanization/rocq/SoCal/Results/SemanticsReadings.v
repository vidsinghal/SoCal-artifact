(** * The textual reading of binder opening: a record, at well-formed configurations

    The source settles the question this file was written for: the dynamic
    rules open a binder lexically (def:binder-opening), which is what the
    production relation [Step] does. [BasicStepTx] records the other
    reading, textual renaming, which the Lean mechanization took before
    its rules were aligned with lexical opening. It is not a candidate
    reading of the source, and nothing outside this file and
    [SoCal.Results.FirstMatchSteps] uses it. Two comparisons, both read at
    well-formed configurations.

    ** The renaming readings agree on every run from a well-formed configuration

    The source's [e[L ↦ L_f]] (D-LetLoc-Start, -Advance-Tags,
    -Advance-Field, -After), [e[R ↦ R_f]] (D-LetRegion) and D-Case's
    [e_κ[L'⃗ ↦ L⃗_f]] were once open between a lexical reading (an inner
    binder of the old name shadows it) and a textual one (every occurrence
    is replaced, binders included). The source now writes them as openings,
    lexically. The production relation [Step] ([SoCal.Dynamic]) is that
    reading ([atom_rename], [region_rename], [rn]). The Lean mechanization
    took the textual one ([AtomRen.expr], [RegRen.expr], [Loc.mapAtom] at
    D-Case) until it adopted lexical opening ([Expr.openAtom] and its
    companions).

    [BasicStepTx] is the textual reading of the same rules, for comparison
    only. It is [BasicStep] with every premise unchanged and the three
    renaming reducts replaced by the textual actions [am_expr (repl L L_f)],
    [rg_expr (rrepl R R_f)] and [am_expr (ren_atom (case_ren bs L⃗_f))]. It
    carries production's definedness premises, [ClND] included. The two
    relations differ only on terms where a binder rebinds the opened name.

    - [bstep_tx_of], [bstep_of_tx]: at a redex whose own binders are
      unique ([SinglyBoundAgainst]), the two readings give the same
      contractions with the same reducts: the renamed name is the redex's
      own binder, so no binder of the body rebinds it ([ls_textual],
      [lr_textual], [case_binder_free] with [case_reduct_textual]).
    - [step_tx_iff]: the same for [Step] and [StepTx] from any
      configuration whose expression has unique binders, since the focus of
      [E[r]] inherits them ([SinglyBound_fill_sub]).
    - [steps_tx_iff]: from a well-formed configuration, [Steps] and
      [StepsTx] relate it to exactly the same configurations. Every
      configuration a run reaches is well formed ([thm_preservation]), so
      def:cfgwf's binder discipline holds at each redex.
    - [lem_type_safety_general_tx], [thm_type_safety_tx]: type safety for
      the textual reading, by the agreement. So type safety holds for both
      readings, and the choice between them bears only on terms no run from
      a well-formed configuration reaches.

    The definedness guards and the [osub] representative are the same in
    both relations.

    ** The substitution representative at a typed redex

    D-Let-Val and D-Case substitute with the representative [osub], a
    function chosen among the capture-avoiding results. At a typed redex it
    is exactly the plain substitution [vsub], renaming no binder:
    - [letval_osub_exact]: a D-Let-Val redex typed under the empty variable
      environment binds a location value, and [osub extra {[x := v]} e₂ =
      vsub {[x := v]} e₂] at every [extra] ([typed_ArFree],
      [SafeAR_singleton], [vrep_nil]);
    - [cfg_letval_exact]: so the reduct of every D-Let-Val step from a
      well-formed configuration is [vsub {[x := v]} e₂], [v] a location: the
      focus is typed under the configuration's empty variable environment
      ([descent_node]);
    - [cfg_dcase_exact]: D-Case's counterpart, every D-Case step from a
      well-formed configuration has reduct [vsub θ (rn (case_ren bs L⃗_f) e_κ)]
      ([lem_preservation_ca] at the configuration's instance [cfg_ca_hyps],
      which supplies [SubstBridge.dcase_reduct_typed]'s hypotheses,
      [CaseAtomsFixed] included).
    So at these steps the representative's choice of fresh names is never
    used, and the reduct is the source's substitution exactly, not only up
    to α-equivalence. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Syntax Names Envs Results.Envs Resolve Traversal
  Rename Subst CASubst OpSubst Prepare Typing Deriv Admission StoreWF Dynamic AtomMap Results.AtomMap RegionMap
  Results.RegionMap Results.LSBridge Results.LRBridge Results.CaseReduct Results.PreservationLV
  Results.Progress Results.InitCfg Results.CfgPreservation Results.TypeSafety Results.Typing Results.Dynamic
  Results.Descent Results.SubstVal Results.OpSubst Results.PreservationCA.

Section textual.
  Context (DD : Decls) (FD : list FunDecl).

  Inductive BasicStepTx : Theta → Store → MEnv → Ctx → Expr → Theta → Store → MEnv → Expr → Prop :=
    (** D-Let-Val. *)
    | DT_LetVal Θ S M E x t v e2 :
        ClND e2 →
        BasicStepTx Θ S M E (ELet x t (EVal v) e2)
          Θ S M (osub (footprint FD Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2)
    (** D-LetRegion. *)
    | DT_LetRegion Θ S M E R τ e Rf :
        FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) →
        BasicStepTx Θ S M E (ELetRegion R τ e) (<[Rf := τ]> Θ) S M (rg_expr (rrepl R Rf) e)
    (** D-LetLoc-Start. *)
    | DT_Start Θ S M E L R τ e Lf c :
        Θ !! R = Some τ →
        IsZeroCursor DD τ c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) →
        BasicStepTx Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)
          Θ S (<[MkLoc Lf (MkPos R []) := c]> M) (am_expr (repl L Lf) e)
    (** D-LetLoc-Advance-Tags. *)
    | DT_Tags Θ S M E L ρ L' K e Lf c :
        MRes DD Θ M (MkLoc L' ρ) c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) FD (NAtom Lf) →
        BasicStepTx Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e)
          Θ S (<[MkLoc Lf ρ := tag_next c]> M) (am_expr (repl L Lf) e)
    (** D-LetLoc-Advance-Field. *)
    | DT_Field Θ S M E L ρ L' K j τ' L0 e Lf c cj g :
        MRes DD Θ M (MkLoc L' ρ) c →
        proj c [MkKey K j] = Some cj →
        VWF DD S (pos_child ρ (MkKey K j)) cj τ' g →
        FreshForTransition Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e) FD (NAtom Lf) →
        BasicStepTx Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e)
          Θ S (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M) (am_expr (repl L Lf) e)
    (** D-LetLoc-After. *)
    | DT_After Θ S M E L ρ τ' L' e Lf c c' :
        MRes DD Θ M (MkLoc L' ρ) c →
        VWF DD S ρ c τ' c' →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) FD (NAtom Lf) →
        BasicStepTx Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)
          Θ S (<[MkLoc Lf ρ := c']> M) (am_expr (repl L Lf) e)
    (** D-DataConstructor: one tag event appended, at the destination's
        cell. *)
    | DT_Data Θ S M E K l vs i CF :
        MRes DD Θ M l (CMk i CF) →
        BasicStepTx Θ S M E (EData K l vs) Θ (snoc S (MkAddr (loc_pos l) i) K) M (EVal (VLoc l))
    (** D-Case. [d], [g], [f], [τf], [cj] are the cursor sequences and
        field types, as at VWF-Data; only their values in the index ranges
        matter. *)
    | DT_Case Θ S M E ls pats i CF K τ τs κ bs eκ n m p (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor)
        Lfs θ :
        MRes DD Θ M ls (CMk i CF) →
        TagAt S (loc_pos ls) i K →
        InCtors DD τ K τs →
        pats !! κ = Some (PClause K bs eκ) →
        (∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ) →
        n = length τs → length bs = n →
        m = num_factored τs τ → p = n - m →
        d 0 = CMk i CF →
        (∀ j, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some (τf j)) →
        (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) →
        (∀ j, 1 ≤ j → j ≤ m → VWF DD S (pos_child (loc_pos ls) (MkKey K j)) (cj j) (τf j) (g j)) →
        (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) →
        f 0 = tag_next (d m) →
        (∀ k, 1 ≤ k → k ≤ p → VWF DD S (loc_pos ls) (f (k - 1)) τ (f k)) →
        (∀ h b, bs !! h = Some b →
           τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) →
        length Lfs = n →
        FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) →
        NoDup (binder_atoms bs) →
        vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
        ClND eκ →
        BasicStepTx Θ S M E (ECase (VLoc ls) pats)
          Θ S (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M)
          (osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (am_expr (ren_atom (case_ren bs Lfs)) eκ))
    (** D-App. *)
    | DT_App Θ S M E fn locs vs ts xs e quant args res sup e1 θ :
        FunctionLookup FD fn ts xs e →
        ts = MkScheme quant args res →
        SchemeForm ts →
        length vs = length xs → length xs = length args → length locs = length args + 1 →
        (∀ i k qi qk li lk, quant !! i = Some qi → quant !! k = Some qk → locs !! i = Some li → locs !! k = Some lk →
           qi.2 = qk.2 → loc_pos li = loc_pos lk) →
        LSWF (dapp_sigma ts locs) →
        FreshPicks Θ S M E (EApp fn locs vs) FD sup →
        freshen sup e = Some e1 →
        vec_subst xs vs = Some θ →
        ClND e →
        BasicStepTx Θ S M E (EApp fn locs vs) Θ S M (vsub θ (ls_expr (dapp_sigma ts locs) e1)).


  Inductive StepTx : Cfg → Cfg → Prop :=
    | DT_Ctx Θ S M E r Θ' S' M' r' :
        BasicStepTx Θ S M E r Θ' S' M' r' → StepTx (MkCfg Θ S M (fill E r)) (MkCfg Θ' S' M' (fill E r')).

  Definition StepsTx : Cfg → Cfg → Prop := rtc StepTx.
End textual.

(** ** Agreement at a redex with unique binders *)

Section agree.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma bstep_tx_of Θ S M E r Θ' S' M' r' Lb Rb :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → SinglyBoundAgainst r FD Lb Rb → BasicStepTx DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    intros H. destruct H; intros Hr.
    - by apply DT_LetVal.
    - rewrite (lr_textual R τ e Rf FD Lb Rb Hr). by apply DT_LetRegion.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite Ht. by eapply DT_Start.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite Ht. by eapply DT_Tags.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite Ht. by eapply DT_Field.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite Ht. by eapply DT_After.
    - by eapply DT_Data.
    - rewrite (case_reduct_textual bs Lfs eκ (case_binder_free _ pats κ K bs eκ FD Lb Rb H2 Hr) ltac:(lia)).
      by eapply DT_Case.
    - by eapply DT_App.
  Qed.

  Lemma bstep_of_tx Θ S M E r Θ' S' M' r' Lb Rb :
    BasicStepTx DD FD Θ S M E r Θ' S' M' r' → SinglyBoundAgainst r FD Lb Rb → BasicStep DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    intros H. destruct H; intros Hr.
    - by apply D_LetVal.
    - rewrite <-(lr_textual R τ e Rf FD Lb Rb Hr). by apply D_LetRegion.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite <-Ht. by eapply D_Start.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite <-Ht. by eapply D_Tags.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite <-Ht. by eapply D_Field.
    - pose proof (ls_textual _ _ e Lf FD Lb Rb Hr) as Ht. simpl in Ht. rewrite <-Ht. by eapply D_After.
    - by eapply D_Data.
    - rewrite <-(case_reduct_textual bs Lfs eκ (case_binder_free _ pats κ K bs eκ FD Lb Rb H2 Hr) ltac:(lia)).
      by eapply D_Case.
    - by eapply D_App.
  Qed.

  (** From a configuration whose expression has unique binders, the two
      relations take the same steps. *)
  Theorem step_tx_iff c c' Lb Rb :
    SinglyBoundAgainst (cf_expr c) FD Lb Rb → Step DD FD c c' ↔ StepTx DD FD c c'.
  Proof.
    intros Hsb. split; intros Hs; revert Hsb; destruct Hs as [Θ S M E r Θ' S' M' r' H]; simpl; intros Hsb;
      constructor; [eapply bstep_tx_of|eapply bstep_of_tx]; eauto using SinglyBound_fill_sub.
  Qed.
End agree.

(** ** Agreement along runs from a well-formed configuration *)

Section runs.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot}.

  Lemma cfgwf_singly Θ S M e τ : CfgWF DD FD b Θ S M e τ → SinglyBoundAgainst e FD (b_atom b) (b_reg b).
  Proof. intros (_ & _ & t & G & Ω & l & Ω' & _ & _ & _ & _ & Hsb & _). exact Hsb. Qed.

  Lemma step_cfgwf τ c c' :
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ → Step DD FD c c' →
    CfgWF DD FD b (cf_theta c') (cf_store c') (cf_menv c') (cf_expr c') τ.
  Proof. destruct c, c'. intros H Hs. exact (proj2 (thm_preservation _ _ _ _ _ _ _ _ _ H Hs)). Qed.

  Theorem steps_tx_iff τ c c' :
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ → Steps DD FD c c' ↔ StepsTx DD FD c c'.
  Proof.
    intros H. split; intros Hs.
    - induction Hs as [c|c c1 c2 Hs1 _ IH]; [apply rtc_refl|].
      pose proof (cfgwf_singly _ _ _ _ _ H) as Hsb.
      eapply rtc_l; [exact (proj1 (step_tx_iff c c1 _ _ Hsb) Hs1)|]. apply IH. exact (step_cfgwf τ c c1 H Hs1).
    - induction Hs as [c|c c1 c2 Hs1 _ IH]; [apply rtc_refl|].
      pose proof (cfgwf_singly _ _ _ _ _ H) as Hsb.
      pose proof (proj2 (step_tx_iff c c1 _ _ Hsb) Hs1) as Hs1'.
      eapply rtc_l; [exact Hs1'|]. apply IH. exact (step_cfgwf τ c c1 H Hs1').
  Qed.

  (** lem:type-safety-general at the textual reading. *)
  Theorem lem_type_safety_general_tx Θ0 S0 M0 e0 τ Θk Sk Mk ek :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → StepsTx DD FD (MkCfg Θ0 S0 M0 e0) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ0 Θk ∧ CfgWF DD FD b Θk Sk Mk ek τ ∧
    ((∃ v, ek = EVal v) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ StepTx DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros H Hs. apply (proj2 (steps_tx_iff τ (MkCfg Θ0 S0 M0 e0) _ H)) in Hs.
    destruct (lem_type_safety_general _ _ _ _ _ _ _ _ _ H Hs) as (Hext & Hk & [Hv|(Θ1 & S1 & M1 & e1 & H1 & Hst)]).
    - split_and!; [exact Hext|exact Hk|by left].
    - split_and!; [exact Hext|exact Hk|]. right. exists Θ1, S1, M1, e1. split; [exact H1|].
      exact (proj1 (step_tx_iff (MkCfg Θk Sk Mk ek) _ _ _ (cfgwf_singly _ _ _ _ _ Hk)) Hst).
  Qed.
End runs.

(** thm:type-safety at the textual reading, from the admission witness. *)
Theorem thm_type_safety_tx P b Θ t τ̂ Ω' Θk Sk Mk ek :
  AdmittedWith P b Θ t τ̂ Ω' →
  StepsTx (top_decls P) (top_funs P) (init_cfg P b Θ) (MkCfg Θk Sk Mk ek) →
  ThetaExt Θ Θk ∧ CfgWF (top_decls P) (top_funs P) b Θk Sk Mk ek (lty_ty τ̂) ∧
  ((∃ v, ek = EVal v) ∨
   ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧
     StepTx (top_decls P) (top_funs P) (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
Proof.
  intros Ha Hs. exact (lem_type_safety_general_tx _ _ _ _ _ _ _ _ _ (lem_initial_cfgwf P b Θ t τ̂ Ω' Ha) Hs).
Qed.

(** ** The substitution representative at a typed D-Let-Val redex *)

Section exact.
  Context {DD : Decls} {FD : list FunDecl}.

  Theorem letval_osub_exact Θ Σ C Ω x t1 v e2 t Ω2 extra :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx ∅ Σ C) Ω (ELet x t1 (EVal v) e2) t Ω2)) →
    (∃ l, v = VLoc l) ∧ osub extra {[x := v]} e2 = vsub {[x := v]} e2.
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
    split; [by eexists|].
    unfold osub. rewrite decide_True by (apply SafeAR_singleton, (typed_ArFree DD FD _ _ _ _ _ _ _ _ _ _ _ H2 Hv)).
    apply vrep_nil. intros z u Hz. apply lookup_singleton_Some in Hz as [_ <-]. by eexists.
  Qed.

  Corollary cfg_letval_exact b Θ S M E x t1 v e2 τ Θ' S' M' r' :
    CfgWF DD FD b Θ S M (fill E (ELet x t1 (EVal v) e2)) τ →
    BasicStep DD FD Θ S M E (ELet x t1 (EVal v) e2) Θ' S' M' r' →
    (∃ l, v = VLoc l) ∧ Θ' = Θ ∧ S' = S ∧ M' = M ∧ r' = vsub {[x := v]} e2.
  Proof.
    intros (_ & _ & t & G & Ω & l & Ω' & HG0 & Hv & Hc & _) Hs.
    apply inv_letval in Hs as (-> & -> & -> & ->).
    destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω _ _ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & _ & Hvk & Hck & _).
    destruct G as [Γ Σ C]. simpl in HG0. subst Γ.
    assert (Ht : Typing DD FD (JExp (MkEJ Θ (MkTyCtx ∅ Σ C) Ω0 (ELet x t1 (EVal v) e2) t0 Ω0'))).
    { apply (proj2 (Typing_iff_tree _)). exists k. split; [exact Hvk|exact Hck]. }
    destruct (letval_osub_exact _ _ _ _ _ _ _ _ _ _ (footprint FD Θ S M E (ELet x t1 (EVal v) e2)) Ht) as [Hl He].
    split_and!; [exact Hl|done|done|done|exact He].
  Qed.
End exact.

(** ** The substitution representative at a D-Case step from a well-formed configuration *)

Corollary cfg_dcase_exact {DD : Decls} {FD : list FunDecl} b Θ S M E ls pats τ Θ' S' M' r' :
  CfgWF DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τ →
  BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
  ∃ κ K bs eκ Lfs θ, pats !! κ = Some (PClause K bs eκ) ∧
    r' = osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ) ∧
    r' = vsub θ (rn (case_ren bs Lfs) eκ).
Proof.
  intros (_ & _ & t & G & Ω & lr & Ω' & Hw) Hs.
  destruct (cfg_ca_hyps DD FD b Θ S M E ls pats τ t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ0 & Ωc & _ & _ & Hh).
  destruct (lem_preservation_ca DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 ls pats τ0 Ωc (ac_N Ω') (ac_U Ω')
    Θ' S' M' r' Hh Hs) as (i & CF & K & τ1 & τs & κ & bs & eκ & n & m & d & g & f & cj & Lfs & θ & D'' & Hc).
  exists κ, K, bs, eκ, Lfs, θ.
  repeat match goal with H : _ ∧ _ |- _ => destruct H end.
  split_and!; assumption.
Qed.
