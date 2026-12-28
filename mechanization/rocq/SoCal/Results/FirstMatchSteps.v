(** * The first-match readings: a record, at well-formed configurations

    Two comparison relations, used by nothing else. They record how the
    Lean mechanization resolved repeated names before the source settled
    the question: a rule applies only where the operations its where-block
    names are defined, so a repeated parameter, quantified atom, clause
    variable or annotation atom, or a clause with a repeated binder inside
    the subject, gives no step, in production [Step] ([SoCal.Dynamic]) and
    in the aligned Lean relation alike. Neither comparison relation is a
    candidate reading of the source.

    - [BasicStepFM] ([StepFM], [StepsFM]): [BasicStep] with every premise
      and reduct unchanged except the repeated-name readings, which follow
      the former Lean mechanization:
      - D-Case: no [NoDup (binder_atoms bs)] premise (the former Lean
        D-Case had none; the atom stage [rn (case_ren bs L⃗_f)] answers the first of
        repeated atoms, as Lean's [Atom.renameVec] does), and the variable
        map is [vec_subst_fm] (equal lengths, first match: Lean's
        [vecSubst]);
      - D-App: no [LSWF] premise (the former Lean D-App had none; the scheme's
        shape, the arities and the prefix condition stay, as Lean keeps
        [Shaped], the lengths and [hcons]); the body is freshened by
        [freshen_fm] (the first of a clause's repeated binders wins, as in
        Lean's [freshenPats]); the parameter map is [vec_subst_fm].
      Everything else is [BasicStep]'s: the freshness footprint, the
      supplies ([FreshPicks]), the cursor witnesses, the representative
      [osub], the lexical renamings.
    - [BasicStepTxFM] ([StepTxFM], [StepsTxFM]): the same with the
      textual renamings of [SemanticsReadings.BasicStepTx], so both
      readings at once.

    Not modelled (so neither relation is Lean's relation): Lean's supply
    format (three per-sort lists, unconsumed names allowed) and Lean's
    substitution algorithm [substV] (transcribed separately as
    [FirstMatchOps.lsubst]; [cfg_letval_lean], [cfg_dcase_lean],
    [cfg_dapp_lean] below show it gives the production reduct at every
    D-Let-Val, D-Case and D-App step from a well-formed configuration).

    Correspondence:
    - [bstep_fm_of], [bstep_of_fm]: at a redex whose clauses bind distinct
      names ([ClND]) and declarations whose parameters, quantified atoms
      and bodies' clauses are distinct ([DeclsND]), the two relations take
      the same contractions to the same states;
    - [cfgwf_fm_hyps]: a well-formed configuration provides both, from the
      expression's own typing derivation (T-Pattern at every clause) and
      each declaration's T-FunctionDef ([typing_clnd], [fundef_nodup]); no
      uniqueness is assumed;
    - [step_fm_iff], [steps_fm_iff]: from a well-formed configuration,
      [Step] and [StepFM] take the same steps, and [Steps] and [StepsFM]
      reach the same configurations, each intermediate configuration's
      well-formedness derived by production preservation;
    - [step_txfm_iff], [steps_txfm_iff]: the same for both readings at
      once, through [SemanticsReadings.step_tx_iff];
    - type safety for both comparison relations, transferred from
      [TypeSafety]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Syntax Names Envs Results.Envs Resolve Traversal
  Rename Results.Rename Subst Results.Subst CASubst OpSubst Prepare Typing Results.Typing Deriv Admission StoreWF
  Dynamic Results.Dynamic AtomMap RegionMap Results.Descent Results.SubstVal Results.PreservationLV
  Results.PreservationCA Results.Progress Results.InitCfg Results.CfgPreservation Results.TypeSafety
  Results.SemanticsReadings Results.FirstMatchOps.

Section relations.
  Context (DD : Decls) (FD : list FunDecl).

  Inductive BasicStepFM : Theta → Store → MEnv → Ctx → Expr → Theta → Store → MEnv → Expr → Prop :=
    (** D-Let-Val. *)
    | DF_LetVal Θ S M E x t v e2 :
        BasicStepFM Θ S M E (ELet x t (EVal v) e2)
          Θ S M (osub (footprint FD Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2)
    (** D-LetRegion. *)
    | DF_LetRegion Θ S M E R τ e Rf :
        FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) →
        BasicStepFM Θ S M E (ELetRegion R τ e) (<[Rf := τ]> Θ) S M (region_rename R Rf e)
    (** D-LetLoc-Start. *)
    | DF_Start Θ S M E L R τ e Lf c :
        Θ !! R = Some τ →
        IsZeroCursor DD τ c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) →
        BasicStepFM Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)
          Θ S (<[MkLoc Lf (MkPos R []) := c]> M) (atom_rename L Lf e)
    (** D-LetLoc-Advance-Tags. *)
    | DF_Tags Θ S M E L ρ L' K e Lf c :
        MRes DD Θ M (MkLoc L' ρ) c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) FD (NAtom Lf) →
        BasicStepFM Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e)
          Θ S (<[MkLoc Lf ρ := tag_next c]> M) (atom_rename L Lf e)
    (** D-LetLoc-Advance-Field. *)
    | DF_Field Θ S M E L ρ L' K j τ' L0 e Lf c cj g :
        MRes DD Θ M (MkLoc L' ρ) c →
        proj c [MkKey K j] = Some cj →
        VWF DD S (pos_child ρ (MkKey K j)) cj τ' g →
        FreshForTransition Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e) FD (NAtom Lf) →
        BasicStepFM Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e)
          Θ S (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M) (atom_rename L Lf e)
    (** D-LetLoc-After. *)
    | DF_After Θ S M E L ρ τ' L' e Lf c c' :
        MRes DD Θ M (MkLoc L' ρ) c →
        VWF DD S ρ c τ' c' →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) FD (NAtom Lf) →
        BasicStepFM Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)
          Θ S (<[MkLoc Lf ρ := c']> M) (atom_rename L Lf e)
    (** D-DataConstructor: one tag event appended, at the destination's
        cell. *)
    | DF_Data Θ S M E K l vs i CF :
        MRes DD Θ M l (CMk i CF) →
        BasicStepFM Θ S M E (EData K l vs) Θ (snoc S (MkAddr (loc_pos l) i) K) M (EVal (VLoc l))
    (** D-Case. [d], [g], [f], [τf], [cj] are the cursor sequences and
        field types, as at VWF-Data; only their values in the index ranges
        matter. *)
    | DF_Case Θ S M E ls pats i CF K τ τs κ bs eκ n m p (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor)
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
        vec_subst_fm bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
        BasicStepFM Θ S M E (ECase (VLoc ls) pats)
          Θ S (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M)
          (osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ))
    (** D-App. *)
    | DF_App Θ S M E fn locs vs ts xs e quant args res sup e1 θ :
        FunctionLookup FD fn ts xs e →
        ts = MkScheme quant args res →
        SchemeForm ts →
        length vs = length xs → length xs = length args → length locs = length args + 1 →
        (∀ i k qi qk li lk, quant !! i = Some qi → quant !! k = Some qk → locs !! i = Some li → locs !! k = Some lk →
           qi.2 = qk.2 → loc_pos li = loc_pos lk) →
        FreshPicks Θ S M E (EApp fn locs vs) FD sup →
        freshen_fm sup e = Some e1 →
        vec_subst_fm xs vs = Some θ →
        BasicStepFM Θ S M E (EApp fn locs vs) Θ S M (vsub θ (ls_expr (dapp_sigma ts locs) e1)).


  Inductive BasicStepTxFM : Theta → Store → MEnv → Ctx → Expr → Theta → Store → MEnv → Expr → Prop :=
    (** D-Let-Val. *)
    | DTF_LetVal Θ S M E x t v e2 :
        BasicStepTxFM Θ S M E (ELet x t (EVal v) e2)
          Θ S M (osub (footprint FD Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2)
    (** D-LetRegion. *)
    | DTF_LetRegion Θ S M E R τ e Rf :
        FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) →
        BasicStepTxFM Θ S M E (ELetRegion R τ e) (<[Rf := τ]> Θ) S M (rg_expr (rrepl R Rf) e)
    (** D-LetLoc-Start. *)
    | DTF_Start Θ S M E L R τ e Lf c :
        Θ !! R = Some τ →
        IsZeroCursor DD τ c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) →
        BasicStepTxFM Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)
          Θ S (<[MkLoc Lf (MkPos R []) := c]> M) (am_expr (repl L Lf) e)
    (** D-LetLoc-Advance-Tags. *)
    | DTF_Tags Θ S M E L ρ L' K e Lf c :
        MRes DD Θ M (MkLoc L' ρ) c →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e) FD (NAtom Lf) →
        BasicStepTxFM Θ S M E (ELetLoc (MkLoc L ρ) (LAdvTags (MkLoc L' ρ) K) e)
          Θ S (<[MkLoc Lf ρ := tag_next c]> M) (am_expr (repl L Lf) e)
    (** D-LetLoc-Advance-Field. *)
    | DTF_Field Θ S M E L ρ L' K j τ' L0 e Lf c cj g :
        MRes DD Θ M (MkLoc L' ρ) c →
        proj c [MkKey K j] = Some cj →
        VWF DD S (pos_child ρ (MkKey K j)) cj τ' g →
        FreshForTransition Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e) FD (NAtom Lf) →
        BasicStepTxFM Θ S M E
          (ELetLoc (MkLoc L ρ) (LAdvField (MkLoc L' ρ) K j (MkLTy τ' (MkLoc L0 (pos_child ρ (MkKey K j))))) e)
          Θ S (<[MkLoc Lf ρ := replace c (MkKey K j) g]> M) (am_expr (repl L Lf) e)
    (** D-LetLoc-After. *)
    | DTF_After Θ S M E L ρ τ' L' e Lf c c' :
        MRes DD Θ M (MkLoc L' ρ) c →
        VWF DD S ρ c τ' c' →
        FreshForTransition Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e) FD (NAtom Lf) →
        BasicStepTxFM Θ S M E (ELetLoc (MkLoc L ρ) (LAfter (MkLTy τ' (MkLoc L' ρ))) e)
          Θ S (<[MkLoc Lf ρ := c']> M) (am_expr (repl L Lf) e)
    (** D-DataConstructor: one tag event appended, at the destination's
        cell. *)
    | DTF_Data Θ S M E K l vs i CF :
        MRes DD Θ M l (CMk i CF) →
        BasicStepTxFM Θ S M E (EData K l vs) Θ (snoc S (MkAddr (loc_pos l) i) K) M (EVal (VLoc l))
    (** D-Case. [d], [g], [f], [τf], [cj] are the cursor sequences and
        field types, as at VWF-Data; only their values in the index ranges
        matter. *)
    | DTF_Case Θ S M E ls pats i CF K τ τs κ bs eκ n m p (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor)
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
        vec_subst_fm bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ →
        BasicStepTxFM Θ S M E (ECase (VLoc ls) pats)
          Θ S (list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M)
          (osub (footprint FD Θ S M E (ECase (VLoc ls) pats) ++ (NAtom <$> Lfs)) θ (am_expr (ren_atom (case_ren bs Lfs)) eκ))
    (** D-App. *)
    | DTF_App Θ S M E fn locs vs ts xs e quant args res sup e1 θ :
        FunctionLookup FD fn ts xs e →
        ts = MkScheme quant args res →
        SchemeForm ts →
        length vs = length xs → length xs = length args → length locs = length args + 1 →
        (∀ i k qi qk li lk, quant !! i = Some qi → quant !! k = Some qk → locs !! i = Some li → locs !! k = Some lk →
           qi.2 = qk.2 → loc_pos li = loc_pos lk) →
        FreshPicks Θ S M E (EApp fn locs vs) FD sup →
        freshen_fm sup e = Some e1 →
        vec_subst_fm xs vs = Some θ →
        BasicStepTxFM Θ S M E (EApp fn locs vs) Θ S M (vsub θ (ls_expr (dapp_sigma ts locs) e1)).


  Inductive StepFM : Cfg → Cfg → Prop :=
    | DF_Ctx Θ S M E r Θ' S' M' r' :
        BasicStepFM Θ S M E r Θ' S' M' r' → StepFM (MkCfg Θ S M (fill E r)) (MkCfg Θ' S' M' (fill E r')).
  Definition StepsFM : Cfg → Cfg → Prop := rtc StepFM.

  Inductive StepTxFM : Cfg → Cfg → Prop :=
    | DTF_Ctx Θ S M E r Θ' S' M' r' :
        BasicStepTxFM Θ S M E r Θ' S' M' r' → StepTxFM (MkCfg Θ S M (fill E r)) (MkCfg Θ' S' M' (fill E r')).
  Definition StepsTxFM : Cfg → Cfg → Prop := rtc StepTxFM.
End relations.

(** ** Distinctness at a redex and at the declarations *)

(** Every declaration a call can select: distinct parameters, distinct
    quantified atoms, distinct binders in every clause of its body. *)
Definition DeclsND (FD : list FunDecl) : Prop :=
  ∀ fn ts xs e, FunctionLookup FD fn ts xs e → NoDup xs ∧ NoDup (sch_quant ts).*1 ∧ ClND e.

(** D-App's [LSWF] from the scheme's shape, the arities, the prefix
    condition and distinct quantified atoms. *)
Lemma lswf_of ts quant args res locs :
  ts = MkScheme quant args res → SchemeForm ts → length locs = length args + 1 →
  (∀ i k qi qk li lk, quant !! i = Some qi → quant !! k = Some qk → locs !! i = Some li → locs !! k = Some lk →
     qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  NoDup quant.*1 → LSWF (dapp_sigma ts locs).
Proof.
  intros -> (Hl & _) Hlocs Hpre Hnd. unfold LSWF, dapp_sigma. simpl in *. split_and!.
  - lia.
  - done.
  - exact Hpre.
  - intros i k ri rk ti tk Hi Hk Hti Htk Heq.
    assert (i = k) as <-.
    { apply (NoDup_lookup _ i k ri.1 Hnd); [by rewrite list_lookup_fmap, Hi|by rewrite list_lookup_fmap, Hk, Heq]. }
    rewrite Hti in Htk. by injection Htk as ->.
Qed.

Lemma clnd_clause v pats κ K bs e : ClND (ECase v pats) → pats !! κ = Some (PClause K bs e) →
  NoDup bs.*1 ∧ NoDup (binder_atoms bs) ∧ ClND e.
Proof. inversion 1 as [| | | | | |v' pats' Hp]; subst. intros Hκ. apply (Hp K bs e). by eapply elem_of_list_lookup_2. Qed.

Section agree.
  Context {DD : Decls} {FD : list FunDecl}.

  Lemma bstep_fm_of Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' → DeclsND FD → BasicStepFM DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    intros H Hd. destruct H.
    - by eapply DF_LetVal.
    - by eapply DF_LetRegion.
    - by eapply DF_Start.
    - by eapply DF_Tags.
    - by eapply DF_Field.
    - by eapply DF_After.
    - by eapply DF_Data.
    - eapply DF_Case; try eassumption. by apply vec_subst_fm_of.
    - match goal with Hl : FunctionLookup _ _ _ _ _ |- _ => destruct (Hd _ _ _ _ Hl) as (_ & _ & Hc) end.
      eapply DF_App; try eassumption.
      + by rewrite freshen_fm_agree.
      + by apply vec_subst_fm_of.
  Qed.

  Lemma bstep_of_fm Θ S M E r Θ' S' M' r' :
    BasicStepFM DD FD Θ S M E r Θ' S' M' r' → ClND r → DeclsND FD → BasicStep DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    intros H Hr Hd. destruct H.
    - eapply D_LetVal. exact (proj2 (ClND_let _ _ _ _ Hr)).
    - by eapply D_LetRegion.
    - by eapply D_Start.
    - by eapply D_Tags.
    - by eapply D_Field.
    - by eapply D_After.
    - by eapply D_Data.
    - match goal with Hκ : pats !! _ = Some (PClause _ _ _) |- _ => destruct (clnd_clause _ _ _ _ _ _ Hr Hκ) as (Hv & Ha & Hb) end.
      eapply D_Case; try eassumption. by apply vec_subst_of_fm.
    - match goal with Hl : FunctionLookup _ _ _ _ _ |- _ => destruct (Hd _ _ _ _ Hl) as (Hx & Hq & Hc) end.
      eapply D_App; try eassumption.
      + subst ts. eapply lswf_of; [reflexivity|eassumption|eassumption|eassumption|exact Hq].
      + by rewrite <-freshen_fm_agree.
      + by apply vec_subst_of_fm.
  Qed.

  Lemma bstep_txfm_of_tx Θ S M E r Θ' S' M' r' :
    BasicStepTx DD FD Θ S M E r Θ' S' M' r' → DeclsND FD → BasicStepTxFM DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    intros H Hd. destruct H.
    - by eapply DTF_LetVal.
    - by eapply DTF_LetRegion.
    - by eapply DTF_Start.
    - by eapply DTF_Tags.
    - by eapply DTF_Field.
    - by eapply DTF_After.
    - by eapply DTF_Data.
    - eapply DTF_Case; try eassumption. by apply vec_subst_fm_of.
    - match goal with Hl : FunctionLookup _ _ _ _ _ |- _ => destruct (Hd _ _ _ _ Hl) as (_ & _ & Hc) end.
      eapply DTF_App; try eassumption.
      + by rewrite freshen_fm_agree.
      + by apply vec_subst_fm_of.
  Qed.

  Lemma bstep_tx_of_txfm Θ S M E r Θ' S' M' r' :
    BasicStepTxFM DD FD Θ S M E r Θ' S' M' r' → ClND r → DeclsND FD → BasicStepTx DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    intros H Hr Hd. destruct H.
    - eapply DT_LetVal. exact (proj2 (ClND_let _ _ _ _ Hr)).
    - by eapply DT_LetRegion.
    - by eapply DT_Start.
    - by eapply DT_Tags.
    - by eapply DT_Field.
    - by eapply DT_After.
    - by eapply DT_Data.
    - match goal with Hκ : pats !! _ = Some (PClause _ _ _) |- _ => destruct (clnd_clause _ _ _ _ _ _ Hr Hκ) as (Hv & Ha & Hb) end.
      eapply DT_Case; try eassumption. by apply vec_subst_of_fm.
    - match goal with Hl : FunctionLookup _ _ _ _ _ |- _ => destruct (Hd _ _ _ _ Hl) as (Hx & Hq & Hc) end.
      eapply DT_App; try eassumption.
      + subst ts. eapply lswf_of; [reflexivity|eassumption|eassumption|eassumption|exact Hq].
      + by rewrite <-freshen_fm_agree.
      + by apply vec_subst_of_fm.
  Qed.

  (** At a configuration whose expression has distinct clause binders. *)
  Theorem step_fm_iff_at c c' : ClND (cf_expr c) → DeclsND FD → Step DD FD c c' ↔ StepFM DD FD c c'.
  Proof.
    intros Hc Hd. split; intros Hs; revert Hc; destruct Hs as [Θ S M E r Θ' S' M' r' H]; simpl; intros Hc;
      constructor; [by apply bstep_fm_of|by eapply bstep_of_fm; [|eapply ClND_fill|]].
  Qed.

  Theorem step_txfm_iff_tx_at c c' : ClND (cf_expr c) → DeclsND FD → StepTx DD FD c c' ↔ StepTxFM DD FD c c'.
  Proof.
    intros Hc Hd. split; intros Hs; revert Hc; destruct Hs as [Θ S M E r Θ' S' M' r' H]; simpl; intros Hc;
      constructor; [by apply bstep_txfm_of_tx|by eapply bstep_tx_of_txfm; [|eapply ClND_fill|]].
  Qed.
End agree.

(** ** At well-formed configurations *)

Section runs.
  Context {DD : Decls} {FD : list FunDecl} {b : Boot}.

  (** The distinctness both directions need, derived from the
      configuration's own typing: the expression's derivation (T-Pattern
      at every clause) and each declaration's T-FunctionDef. *)
  Theorem cfgwf_fm_hyps Θ S M e τ : CfgWF DD FD b Θ S M e τ → ClND e ∧ DeclsND FD.
  Proof.
    intros (_ & Hfun & t & G & Ω & l & Ω' & _ & Hv & Hc & _). split.
    - apply (expr_clnd DD FD Θ G Ω e (MkLTy τ l) Ω'). apply (proj2 (Typing_iff_tree _)). exists t. by split.
    - intros fn ts xs e0 (fd & Hin & _ & <- & <- & <- & _). exact (fundef_nodup DD FD Θ fd (Hfun fd Hin)).
  Qed.

  Theorem step_fm_iff τ c c' :
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ → Step DD FD c c' ↔ StepFM DD FD c c'.
  Proof. intros H. destruct (cfgwf_fm_hyps _ _ _ _ _ H) as [Hc Hd]. by apply step_fm_iff_at. Qed.

  (** Both readings at once: [Step] to [StepTx] (B1, [step_tx_iff]), then
      [StepTx] to [StepTxFM]. *)
  Theorem step_txfm_iff τ c c' :
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ → Step DD FD c c' ↔ StepTxFM DD FD c c'.
  Proof.
    intros H. destruct (cfgwf_fm_hyps _ _ _ _ _ H) as [Hc Hd].
    rewrite (step_tx_iff c c' _ _ (cfgwf_singly _ _ _ _ _ H)). by apply step_txfm_iff_tx_at.
  Qed.

  Theorem steps_fm_iff τ c c' :
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ → Steps DD FD c c' ↔ StepsFM DD FD c c'.
  Proof.
    intros H. split; intros Hs.
    - induction Hs as [c|c c1 c2 Hs1 _ IH]; [apply rtc_refl|].
      eapply rtc_l; [exact (proj1 (step_fm_iff τ c c1 H) Hs1)|]. apply IH. exact (step_cfgwf τ c c1 H Hs1).
    - induction Hs as [c|c c1 c2 Hs1 _ IH]; [apply rtc_refl|].
      pose proof (proj2 (step_fm_iff τ c c1 H) Hs1) as Hs1'.
      eapply rtc_l; [exact Hs1'|]. apply IH. exact (step_cfgwf τ c c1 H Hs1').
  Qed.

  Theorem steps_txfm_iff τ c c' :
    CfgWF DD FD b (cf_theta c) (cf_store c) (cf_menv c) (cf_expr c) τ → Steps DD FD c c' ↔ StepsTxFM DD FD c c'.
  Proof.
    intros H. split; intros Hs.
    - induction Hs as [c|c c1 c2 Hs1 _ IH]; [apply rtc_refl|].
      eapply rtc_l; [exact (proj1 (step_txfm_iff τ c c1 H) Hs1)|]. apply IH. exact (step_cfgwf τ c c1 H Hs1).
    - induction Hs as [c|c c1 c2 Hs1 _ IH]; [apply rtc_refl|].
      pose proof (proj2 (step_txfm_iff τ c c1 H) Hs1) as Hs1'.
      eapply rtc_l; [exact Hs1'|]. apply IH. exact (step_cfgwf τ c c1 H Hs1').
  Qed.

  (** lem:type-safety-general at the first-match reading. *)
  Theorem lem_type_safety_general_fm Θ0 S0 M0 e0 τ Θk Sk Mk ek :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → StepsFM DD FD (MkCfg Θ0 S0 M0 e0) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ0 Θk ∧ CfgWF DD FD b Θk Sk Mk ek τ ∧
    ((∃ v, ek = EVal v) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ StepFM DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros H Hs. apply (proj2 (steps_fm_iff τ (MkCfg Θ0 S0 M0 e0) _ H)) in Hs.
    destruct (lem_type_safety_general _ _ _ _ _ _ _ _ _ H Hs) as (Hext & Hk & [Hv|(Θ1 & S1 & M1 & e1 & H1 & Hst)]).
    - split_and!; [exact Hext|exact Hk|by left].
    - split_and!; [exact Hext|exact Hk|]. right. exists Θ1, S1, M1, e1. split; [exact H1|].
      exact (proj1 (step_fm_iff τ (MkCfg Θk Sk Mk ek) _ Hk) Hst).
  Qed.

  (** lem:type-safety-general at both readings at once. *)
  Theorem lem_type_safety_general_txfm Θ0 S0 M0 e0 τ Θk Sk Mk ek :
    CfgWF DD FD b Θ0 S0 M0 e0 τ → StepsTxFM DD FD (MkCfg Θ0 S0 M0 e0) (MkCfg Θk Sk Mk ek) →
    ThetaExt Θ0 Θk ∧ CfgWF DD FD b Θk Sk Mk ek τ ∧
    ((∃ v, ek = EVal v) ∨
     ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧ StepTxFM DD FD (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
  Proof.
    intros H Hs. apply (proj2 (steps_txfm_iff τ (MkCfg Θ0 S0 M0 e0) _ H)) in Hs.
    destruct (lem_type_safety_general _ _ _ _ _ _ _ _ _ H Hs) as (Hext & Hk & [Hv|(Θ1 & S1 & M1 & e1 & H1 & Hst)]).
    - split_and!; [exact Hext|exact Hk|by left].
    - split_and!; [exact Hext|exact Hk|]. right. exists Θ1, S1, M1, e1. split; [exact H1|].
      exact (proj1 (step_txfm_iff τ (MkCfg Θk Sk Mk ek) _ Hk) Hst).
  Qed.
End runs.

(** thm:type-safety at the first-match reading, and at both readings. *)
Theorem thm_type_safety_fm P b Θ t τ̂ Ω' Θk Sk Mk ek :
  AdmittedWith P b Θ t τ̂ Ω' →
  StepsFM (top_decls P) (top_funs P) (init_cfg P b Θ) (MkCfg Θk Sk Mk ek) →
  ThetaExt Θ Θk ∧ CfgWF (top_decls P) (top_funs P) b Θk Sk Mk ek (lty_ty τ̂) ∧
  ((∃ v, ek = EVal v) ∨
   ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧
     StepFM (top_decls P) (top_funs P) (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
Proof.
  intros Ha Hs. exact (lem_type_safety_general_fm _ _ _ _ _ _ _ _ _ (lem_initial_cfgwf P b Θ t τ̂ Ω' Ha) Hs).
Qed.

Theorem thm_type_safety_txfm P b Θ t τ̂ Ω' Θk Sk Mk ek :
  AdmittedWith P b Θ t τ̂ Ω' →
  StepsTxFM (top_decls P) (top_funs P) (init_cfg P b Θ) (MkCfg Θk Sk Mk ek) →
  ThetaExt Θ Θk ∧ CfgWF (top_decls P) (top_funs P) b Θk Sk Mk ek (lty_ty τ̂) ∧
  ((∃ v, ek = EVal v) ∨
   ∃ Θk1 Sk1 Mk1 ek1, ThetaExt Θk Θk1 ∧
     StepTxFM (top_decls P) (top_funs P) (MkCfg Θk Sk Mk ek) (MkCfg Θk1 Sk1 Mk1 ek1)).
Proof.
  intros Ha Hs. exact (lem_type_safety_general_txfm _ _ _ _ _ _ _ _ _ (lem_initial_cfgwf P b Θ t τ̂ Ω' Ha) Hs).
Qed.

(** ** Lean's substitution at steps from well-formed configurations *)

Section lean_subst.
  Context {DD : Decls} {FD : list FunDecl}.

  (** A call typed under the empty variable environment passes location
      values only (T-App's value premises, T-Concrete-Loc). *)
  Lemma app_args_loc Θ Σ C Ω f locs args t Ω' :
    Typing DD FD (JExp (MkEJ Θ (MkTyCtx ∅ Σ C) Ω (EApp f locs args) t Ω')) → ∀ v, v ∈ args → ∃ l, v = VLoc l.
  Proof.
    intros H v Hv. destruct Ω as [A N U], Ω' as [A' N' U'].
    inversion H; subst; try (simpl in *; contradiction).
    lazymatch goal with Hr : context [Rule_App] |- _ => simpl in Hr; destruct Hr as (_ & _ & Hla & Hll & _) end.
    apply elem_of_list_lookup_1 in Hv as [i Hi]. pose proof (lookup_lt_Some _ _ _ Hi) as Hlt.
    destruct (lookup_lt_is_Some_2 (sch_args ts) i) as [a Ha]; [lia|].
    destruct (lookup_lt_is_Some_2 locs i) as [l' Hl']; [lia|].
    lazymatch goal with Hp : ∀ i v a l', args !! i = Some v → _ |- _ => pose proof (Hp i v a l' Hi Ha Hl') as Hvt end.
    destruct (Typing_val_inv' DD FD _ _ _ _ _ _ Hvt) as [Hr|Hr]; destruct v as [y|l]; simpl in Hr; try done.
    - destruct Hr as (Hy & _). by rewrite lookup_empty in Hy.
    - by eexists.
  Qed.

  Lemma cfg_app_args_loc b Θ S M E fn locs vs τ :
    CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τ → ∀ v, v ∈ vs → ∃ l, v = VLoc l.
  Proof.
    intros (_ & _ & t & G & Ω & l & Ω' & HG0 & Hv & Hc & _).
    destruct (descent_node (DD := DD) (FD := FD) E t Θ G Ω _ _ Ω' Hv Hc) as (k & Ω0 & t0 & Ω0' & _ & Hvk & Hck & _).
    destruct G as [Γ Σ C]. simpl in HG0. subst Γ. apply (app_args_loc Θ Σ C Ω0 fn locs vs t0 Ω0').
    apply (proj2 (Typing_iff_tree _)). exists k. by split.
  Qed.

  Lemma vec_subst_eq xs vs θ : vec_subst xs vs = Some θ → θ = list_to_map (zip xs vs).
  Proof. unfold vec_subst. destruct (decide _); [by intros [= <-]|done]. Qed.

  (** D-Let-Val: Lean's [e₂.subst1 x v], transcribed, is the step's reduct. *)
  Theorem cfg_letval_lean b Θ S M E x t1 v e2 τ Θ' S' M' r' :
    CfgWF DD FD b Θ S M (fill E (ELet x t1 (EVal v) e2)) τ →
    BasicStep DD FD Θ S M E (ELet x t1 (EVal v) e2) Θ' S' M' r' →
    r' = lsubst (lvec_subst [x] [v]) e2.
  Proof.
    intros Hw Hs. destruct (cfg_letval_exact b Θ S M E x t1 v e2 τ Θ' S' M' r' Hw Hs) as ([l ->] & _ & _ & _ & ->).
    rewrite lsubst_vec_vsub; [simpl; by rewrite insert_empty|].
    intros w ->%elem_of_list_singleton. by eexists.
  Qed.

  (** D-Case: Lean's substitution stage [substVec (bs.map fst) vals],
      transcribed, at the step's own renamed body: the witnesses are the
      step's scrutinee resolution and tag, its selected clause, its fresh
      atoms and its bindings, and [vals] are the step's field locations. *)
  Theorem cfg_dcase_lean b Θ S M E ls pats τ Θ' S' M' r' :
    CfgWF DD FD b Θ S M (fill E (ECase (VLoc ls) pats)) τ →
    BasicStep DD FD Θ S M E (ECase (VLoc ls) pats) Θ' S' M' r' →
    ∃ i CF K τ0 τs κ bs eκ n m (cj f : nat → cursor) Lfs,
      MRes DD Θ M ls (CMk i CF) ∧ TagAt S (loc_pos ls) i K ∧ InCtors DD τ0 K τs ∧
      pats !! κ = Some (PClause K bs eκ) ∧ n = length τs ∧ length bs = n ∧ m = num_factored τs τ0 ∧
      length Lfs = n ∧ FreshPicks Θ S M E (ECase (VLoc ls) pats) FD (NAtom <$> Lfs) ∧
      Θ' = Θ ∧ S' = S ∧ M' = list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M ∧
      r' = lsubst (lvec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n))) (rn (case_ren bs Lfs) eκ).
  Proof.
    intros (_ & _ & t & G & Ω & lr & Ω' & Hw) Hs.
    destruct (cfg_ca_hyps DD FD b Θ S M E ls pats τ t G Ω lr Ω' Hw) as (Dstep & Ω0 & τ1 & Ωc & _ & _ & Hh).
    destruct (lem_preservation_ca DD FD b Θ S M E Dstep t Dstep ∅ (ctx_addr E) G Ω0 ls pats τ1 Ωc (ac_N Ω') (ac_U Ω')
      Θ' S' M' r' Hh Hs) as (i & CF & K & τ0 & τs & κ & bs & eκ & n & m & d & g & f & cj & Lfs & θ & D'' & Hc).
    repeat match goal with H : _ ∧ _ |- _ => destruct H end.
    exists i, CF, K, τ0, τs, κ, bs, eκ, n, m, cj, f, Lfs.
    split_and!; try assumption.
    match goal with Hθ : vec_subst _ _ = Some θ, Hr : r' = vsub θ _ |- _ => rewrite (vec_subst_eq _ _ _ Hθ) in Hr; rewrite Hr end.
    symmetry. apply lsubst_vec_vsub.
    intros w Hw'. unfold case_vals in Hw'. apply elem_of_lookup_zip_with in Hw' as (h & L & ρ & -> & _ & _). by eexists.
  Qed.

  (** D-App: Lean's last stage [substVec xs vs], transcribed, at the step's
      own freshened and relocated body: [ts], [xs], [e] are the declaration
      the call selects, and [e1] is [e] freshened at the step's supply. *)
  Theorem cfg_dapp_lean b Θ S M E fn locs vs τ Θ' S' M' r' :
    CfgWF DD FD b Θ S M (fill E (EApp fn locs vs)) τ →
    BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
    ∃ ts xs e sup e1,
      FunctionLookup FD fn ts xs e ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ freshen sup e = Some e1 ∧
      Θ' = Θ ∧ S' = S ∧ M' = M ∧
      r' = lsubst (lvec_subst xs vs) (ls_expr (dapp_sigma ts locs) e1) ∧
      r' = vsub (list_to_map (zip xs vs)) (ls_expr (dapp_sigma ts locs) e1).
  Proof.
    intros Hw Hs. pose proof (cfg_app_args_loc b Θ S M E fn locs vs τ Hw) as Hloc.
    apply inv_app in Hs as (ts & xs & e & quant & args & res & sup & e1 & θ & Hl & _ & _ & _ & _ & _ & _ & _ & Hp & Hf &
      Hθ & -> & -> & -> & ->).
    rewrite (vec_subst_eq _ _ _ Hθ). exists ts, xs, e, sup, e1. split_and!; try done. symmetry. by apply lsubst_vec_vsub.
  Qed.
End lean_subst.
