(** * The operational semantics: adequacy and immediate state effects

    - Inversion, one lemma per redex form ([inv_letval], [inv_letregion],
      [inv_start], [inv_tags], [inv_field], [inv_after], [inv_data],
      [inv_case], [inv_app]). Each exposes the rule's complete premises and
      updates; the constructors give the converse.
    - State effects:
      - only D-LetRegion changes [Θ], and it adds a new key
        ([step_theta]);
      - only D-DataConstructor changes the store, by appending one event
        ([step_store]);
      - the location-binding rules add one binding at a key [M] lacks;
        D-Case adds its field bindings, at distinct keys [M] lacks; every
        other rule keeps [M] ([step_menv]).

      Freshness makes these extensions non-overwriting
      ([fresh_menv_none], [fresh_theta_none]).
    - Substitution results:
      - D-Let-Val's and D-Case's results are capture-avoiding
        substitutions ([osub]). Each binder of the result is one of the
        substituted body's own binders, or newly chosen against the
        transition's footprint (and D-Case's new atoms). On [osub]'s
        first branch ([SafeAR]), existing binders other than those named
        by a substituted variable are kept, so binders need not avoid the
        footprint ([letval_result], [case_result]). The reducts are
        α-equivalent to the earlier [csub_avoiding] representative
        ([letval_alpha_old], [case_alpha_old]), but they are a different
        term, and the two step relations differ. D-Case's reduct is
        α-equivalent to [case_inst]'s, and equal to [case_inst_fast]'s on
        [osub]'s first branch ([case_helper]);
      - D-App's result is a capture-avoiding substitution, and is what
        [dapp_prepare] computes ([app_casubst], [app_prepare]).
    - Helpers:
      - [function_lookup_agree]: [Function(f)] implies the first-match
        lookup; the converse needs unique names ([function_lookup_spec]);
      - [start_zero_cursor_step], [start_cursor_zero]: under [⊢data], Start
        binds exactly the computed [zero_cursor];
      - [MRes_at]: an exact binding resolves to itself.
    - [step_inv]: D-Ctx, inverted.

    Configuration well-formedness and its preservation are not claimed. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Layout Results.Layout Syntax Results.Syntax Names Results.Names Envs Resolve Traversal
  Rename Results.Rename Subst Results.Subst CASubst Results.CASubst ValSubst Results.ValSubst OpSubst Results.OpSubst
  Prepare Results.Prepare Typing Dynamic.

Section dyn.
  Context {DD : Decls} {FD : list FunDecl}.

  (** ** Inversion *)

  Lemma inv_letval Θ S M E x t v e2 Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELet x t (EVal v) e2) Θ' S' M' r' →
    Θ' = Θ ∧ S' = S ∧ M' = M ∧ r' = osub (footprint FD Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2.
  Proof. by inversion 1. Qed.

  (** D-Let-Val applies exactly at a clause-distinct continuation. *)
  Lemma letval_step_iff Θ S M E x t v e2 Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELet x t (EVal v) e2) Θ' S' M' r' ↔
    ClND e2 ∧ Θ' = Θ ∧ S' = S ∧ M' = M ∧ r' = osub (footprint FD Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2.
  Proof. split; [by inversion 1|]. intros (H & -> & -> & -> & ->). by constructor. Qed.

  Lemma inv_letregion Θ S M E R τ e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetRegion R τ e) Θ' S' M' r' ↔
    ∃ Rf, FreshForTransition Θ S M E (ELetRegion R τ e) FD (NRegion Rf) ∧
      Θ' = <[Rf := τ]> Θ ∧ S' = S ∧ M' = M ∧ r' = region_rename R Rf e.
  Proof. split; [inversion 1; subst; by eexists|]. intros (Rf & H & -> & -> & -> & ->). by constructor. Qed.

  Lemma inv_start Θ S M E l R τ e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LStart R τ) e) Θ' S' M' r' ↔
    ∃ L Lf c, l = MkLoc L (MkPos R []) ∧ Θ !! R = Some τ ∧ IsZeroCursor DD τ c ∧
      FreshForTransition Θ S M E (ELetLoc l (LStart R τ) e) FD (NAtom Lf) ∧
      Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (MkPos R []) := c]> M ∧ r' = atom_rename L Lf e.
  Proof.
    split; [inversion 1; subst; by eexists _, _, _|]. intros (L & Lf & c & -> & H1 & H2 & H3 & -> & -> & -> & ->).
    by constructor.
  Qed.

  Lemma inv_tags Θ S M E l l' K e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LAdvTags l' K) e) Θ' S' M' r' ↔
    ∃ Lf c, loc_pos l' = loc_pos l ∧ MRes DD Θ M l' c ∧
      FreshForTransition Θ S M E (ELetLoc l (LAdvTags l' K) e) FD (NAtom Lf) ∧
      Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (loc_pos l) := tag_next c]> M ∧ r' = atom_rename (loc_atom l) Lf e.
  Proof.
    split; [inversion 1; subst; by eexists _, _|].
    destruct l as [L ρ], l' as [L' ρ']. intros (Lf & c & Hp & H1 & H2 & -> & -> & -> & ->). simpl in *. subst.
    by constructor.
  Qed.

  Lemma inv_field Θ S M E l l' K j t0 e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LAdvField l' K j t0) e) Θ' S' M' r' ↔
    ∃ Lf c cj g, loc_pos l' = loc_pos l ∧ loc_pos (lty_loc t0) = pos_child (loc_pos l) (MkKey K j) ∧
      MRes DD Θ M l' c ∧ proj c [MkKey K j] = Some cj ∧
      VWF DD S (pos_child (loc_pos l) (MkKey K j)) cj (lty_ty t0) g ∧
      FreshForTransition Θ S M E (ELetLoc l (LAdvField l' K j t0) e) FD (NAtom Lf) ∧
      Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (loc_pos l) := replace c (MkKey K j) g]> M ∧
      r' = atom_rename (loc_atom l) Lf e.
  Proof.
    split; [inversion 1; subst; by eexists _, _, _, _|].
    destruct l as [L ρ], l' as [L' ρ'], t0 as [τ' [L0 ρ0]].
    intros (Lf & c & cj & g & Hp & Hp0 & H1 & H2 & H3 & H4 & -> & -> & -> & ->). simpl in *. subst.
    by econstructor.
  Qed.

  Lemma inv_after Θ S M E l t' e Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ELetLoc l (LAfter t') e) Θ' S' M' r' ↔
    ∃ Lf c c', loc_pos (lty_loc t') = loc_pos l ∧ MRes DD Θ M (lty_loc t') c ∧ VWF DD S (loc_pos l) c (lty_ty t') c' ∧
      FreshForTransition Θ S M E (ELetLoc l (LAfter t') e) FD (NAtom Lf) ∧
      Θ' = Θ ∧ S' = S ∧ M' = <[MkLoc Lf (loc_pos l) := c']> M ∧ r' = atom_rename (loc_atom l) Lf e.
  Proof.
    split; [inversion 1; subst; by eexists _, _, _|].
    destruct l as [L ρ], t' as [τ' [L' ρ']]. intros (Lf & c & c' & Hp & H1 & H2 & H3 & -> & -> & -> & ->).
    simpl in *. subst. by econstructor.
  Qed.

  Lemma inv_data Θ S M E K l vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EData K l vs) Θ' S' M' r' ↔
    ∃ i CF, MRes DD Θ M l (CMk i CF) ∧ Θ' = Θ ∧ S' = snoc S (MkAddr (loc_pos l) i) K ∧ M' = M ∧ r' = EVal (VLoc l).
  Proof. split; [inversion 1; subst; by eexists _, _|]. intros (i & CF & H & -> & -> & -> & ->). by econstructor. Qed.

  (** D-Case: the scrutinee, its tag, the one clause for it, the traversal
      chains and starting cursors, the fresh atoms, the bindings, and the
      instantiated branch. *)
  Lemma inv_case Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ ls i CF K τ τs κ bs eκ n m p (d g f : nat → cursor) (τf : nat → Ty) (cj : nat → cursor) Lfs θ,
      v = VLoc ls ∧ MRes DD Θ M ls (CMk i CF) ∧ TagAt S (loc_pos ls) i K ∧ InCtors DD τ K τs ∧
      pats !! κ = Some (PClause K bs eκ) ∧ (∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ) ∧
      n = length τs ∧ length bs = n ∧ m = num_factored τs τ ∧ p = n - m ∧
      d 0 = CMk i CF ∧
      (∀ j, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some (τf j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → VWF DD S (pos_child (loc_pos ls) (MkKey K j)) (cj j) (τf j) (g j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) ∧
      f 0 = tag_next (d m) ∧
      (∀ k, 1 ≤ k → k ≤ p → VWF DD S (loc_pos ls) (f (k - 1)) τ (f k)) ∧
      (∀ h b, bs !! h = Some b →
         τs !! h = Some (lty_ty b.2) ∧ loc_pos (lty_loc b.2) = case_pos (loc_pos ls) K m (h + 1)) ∧
      length Lfs = n ∧ FreshPicks Θ S M E (ECase v pats) FD (NAtom <$> Lfs) ∧ NoDup (binder_atoms bs) ∧
      vec_subst bs.*1 (case_vals Lfs (case_poss (loc_pos ls) K m n)) = Some θ ∧
      Θ' = Θ ∧ S' = S ∧
      M' = list_to_map (case_binds Lfs (case_poss (loc_pos ls) K m n) (case_starts cj f m n)) ∪ M ∧
      r' = osub (footprint FD Θ S M E (ECase v pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ).
  Proof.
    intros H. remember (ECase v pats) as r eqn:Hr. destruct H; try discriminate Hr. injection Hr as <- <-.
    exists ls, i, CF, K, τ, τs, κ, bs, eκ, n, m, p, d, g, f, τf, cj, Lfs, θ. by split_and!.
  Qed.

  Lemma inv_app Θ S M E fn locs vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
    ∃ ts xs e quant args res sup e1 θ,
      FunctionLookup FD fn ts xs e ∧ ts = MkScheme quant args res ∧ SchemeForm ts ∧
      length vs = length xs ∧ length xs = length args ∧ length locs = length args + 1 ∧
      (∀ i k qi qk li lk, quant !! i = Some qi → quant !! k = Some qk → locs !! i = Some li → locs !! k = Some lk →
         qi.2 = qk.2 → loc_pos li = loc_pos lk) ∧
      LSWF (dapp_sigma ts locs) ∧ FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧
      freshen sup e = Some e1 ∧ vec_subst xs vs = Some θ ∧
      Θ' = Θ ∧ S' = S ∧ M' = M ∧ r' = vsub θ (ls_expr (dapp_sigma ts locs) e1).
  Proof.
    intros H. remember (EApp fn locs vs) as r eqn:Hr. destruct H; try discriminate Hr. injection Hr as <- <- <-.
    exists ts, xs, e, quant, args, res, sup, e1, θ. by split_and!.
  Qed.

  (** The definedness conditions a D-Case step carries: the selected
      clause binds pairwise distinct variables and pairwise distinct
      annotation atoms, and its branch is clause-distinct. *)
  Lemma case_step_guards Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ κ K bs eκ, pats !! κ = Some (PClause K bs eκ) ∧
      (∀ κ' p', pats !! κ' = Some p' → pat_con p' = K → κ' = κ) ∧
      NoDup bs.*1 ∧ NoDup (binder_atoms bs) ∧ ClND eκ.
  Proof.
    intros H. remember (ECase v pats) as r eqn:Hr. destruct H; try discriminate Hr. injection Hr as <- <-.
    exists κ, K, bs, eκ. split_and!; try done.
    match goal with Hθ : vec_subst _ _ = Some _ |- _ => unfold vec_subst in Hθ; revert Hθ end.
    destruct (decide _) as [[_ Hnd]|]; [done|discriminate].
  Qed.

  (** The definedness conditions a D-App step carries: the declaration has
      pairwise distinct parameters and pairwise distinct quantified atoms,
      and a clause-distinct body. *)
  Lemma app_step_guards Θ S M E fn locs vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
    ∃ ts xs e, FunctionLookup FD fn ts xs e ∧ NoDup xs ∧ NoDup (sch_quant ts).*1 ∧ ClND e.
  Proof.
    intros H. remember (EApp fn locs vs) as r eqn:Hr. destruct H; try discriminate Hr. injection Hr as <- <- <-.
    exists ts, xs, e. split_and!; try done.
    - match goal with Hθ : vec_subst _ _ = Some _ |- _ => unfold vec_subst in Hθ; revert Hθ end.
      destruct (decide _) as [[_ Hnd]|]; [done|discriminate].
    - match goal with Hw : LSWF _ |- _ => destruct Hw as (_ & Hnd & _) end. exact Hnd.
  Qed.

  (** No rule contracts a value. *)
  Lemma no_step_val Θ S M E v Θ' S' M' r' : ¬ BasicStep DD FD Θ S M E (EVal v) Θ' S' M' r'.
  Proof. by inversion 1. Qed.

  (** ** Freshness makes extensions non-overwriting *)

  Lemma fresh_menv_none Θ S M E r Lf :
    FreshForTransition Θ S M E r FD (NAtom Lf) → ∀ ρ, M !! MkLoc Lf ρ = None.
  Proof.
    intros [Hf _] ρ. destruct (M !! MkLoc Lf ρ) as [c|] eqn:E'; [|done]. exfalso. apply Hf.
    unfold transition_names. apply elem_of_app. right. apply elem_of_app. left. unfold menv_names.
    apply elem_of_mjoin_fmap. exists (MkLoc Lf ρ). split; [|unfold loc_names; simpl; by left].
    apply elem_of_list_fmap. exists (MkLoc Lf ρ, c). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  Lemma fresh_theta_none Θ S M E r Rf : FreshForTransition Θ S M E r FD (NRegion Rf) → Θ !! Rf = None.
  Proof. intros [_ H]. apply not_elem_of_dom. by apply (H Rf). Qed.

  Lemma case_binds_keys Lfs poss cs :
    length poss = length Lfs → length cs = length Lfs → (case_binds Lfs poss cs).*1 = zip_with MkLoc Lfs poss.
  Proof.
    unfold case_binds. intros H1 H2. rewrite fst_zip; [done|]. rewrite length_zip_with. lia.
  Qed.

  Lemma length_case_poss ρs K m n : length (case_poss ρs K m n) = n.
  Proof. unfold case_poss. by rewrite length_fmap, length_seq. Qed.

  Lemma length_case_starts cj f m n : length (case_starts cj f m n) = n.
  Proof. unfold case_starts. by rewrite length_fmap, length_seq. Qed.

  Lemma NoDup_zip_with_MkLoc Lfs poss : NoDup Lfs → length poss = length Lfs → NoDup (zip_with MkLoc Lfs poss).
  Proof.
    revert poss. induction Lfs as [|L Lfs IH]; intros [|ρ poss] Hnd Hl; simpl in *; [constructor|lia|lia|].
    apply NoDup_cons in Hnd as [HL Hnd]. constructor; [|apply IH; [done|lia]].
    intros Hin. apply HL. apply elem_of_lookup_zip_with in Hin as (k & L' & ρ' & [= -> ->] & HLk & _).
    by eapply elem_of_list_lookup_2.
  Qed.

  (** ** Immediate state effects *)

  Theorem step_theta Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' →
    Θ' = Θ ∨ ∃ R τ e Rf, r = ELetRegion R τ e ∧ Θ' = <[Rf := τ]> Θ ∧ Θ !! Rf = None.
  Proof.
    inversion 1; subst; try by left. right. do 4 eexists. split_and!; [done|done|]. by eapply fresh_theta_none.
  Qed.

  Theorem step_store Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' →
    S' = S ∨ ∃ K l vs i, r = EData K l vs ∧ S' = snoc S (MkAddr (loc_pos l) i) K.
  Proof. inversion 1; subst; try by left. right. by do 4 eexists. Qed.

  Theorem step_menv Θ S M E r Θ' S' M' r' :
    BasicStep DD FD Θ S M E r Θ' S' M' r' →
    M' = M ∨
    (∃ l le e lf c, r = ELetLoc l le e ∧ M' = <[lf := c]> M ∧ M !! lf = None ∧ loc_pos lf = loc_pos l) ∨
    (∃ v pats binds, r = ECase v pats ∧ M' = list_to_map binds ∪ M ∧ NoDup binds.*1 ∧
       ∀ l c, (l, c) ∈ binds → M !! l = None).
  Proof.
    inversion 1; subst; try by left.
    - right; left. do 5 eexists. split_and!; [done|done|by eapply fresh_menv_none|done].
    - right; left. do 5 eexists. split_and!; [done|done|by eapply fresh_menv_none|done].
    - right; left. do 5 eexists. split_and!; [done|done|by eapply fresh_menv_none|done].
    - right; left. do 5 eexists. split_and!; [done|done|by eapply fresh_menv_none|done].
    - right; right. do 3 eexists. split_and!; [done|done| |].
      + match goal with H : FreshPicks _ _ _ _ _ _ _ |- _ => destruct H as [Hnd _] end.
        rewrite case_binds_keys by (rewrite ?length_case_poss, ?length_case_starts; lia).
        apply NoDup_zip_with_MkLoc; [by eapply NoDup_fmap_1|rewrite length_case_poss; lia].
      + intros l c Hlc. match goal with H : FreshPicks _ _ _ _ _ _ _ |- _ => destruct H as [_ Hf] end.
        unfold case_binds in Hlc. apply elem_of_zip_l in Hlc. apply elem_of_lookup_zip_with in Hlc as (k & L & ρ & -> & HL & _).
        rewrite Forall_forall in Hf. eapply fresh_menv_none, Hf. apply elem_of_list_fmap. exists L. split; [done|].
        by eapply elem_of_list_lookup_2.
  Qed.

  (** ** Substitution results *)

  Theorem letval_result Θ S M E x t v e2 r' :
    BasicStep DD FD Θ S M E (ELet x t (EVal v) e2) Θ S M r' →
    CaSubst {[x := v]} e2 r' ∧ alpha [] r' (letval_inst x v e2) ∧
    ∀ n, n ∈ expr_binders r' → n ∈ expr_binders e2 ∨ n ∉ footprint FD Θ S M E (ELet x t (EVal v) e2).
  Proof.
    intros (_ & _ & _ & ->)%inv_letval. split_and!; [apply osub_CaSubst|apply osub_csub_alpha|].
    intros n Hn. destruct (osub_binders_fresh _ _ _ n Hn) as [?|[? _]]; [by left|by right].
  Qed.

  (** The superseded representative
      (CORRESPONDENCE-HISTORY.md#milestone-17.1), [csub_avoiding] at the
      same footprint, is α-equivalent; it is not the reduct. *)
  Corollary letval_alpha_old Θ S M E x t v e2 r' :
    BasicStep DD FD Θ S M E (ELet x t (EVal v) e2) Θ S M r' →
    alpha [] r' (csub_avoiding (footprint FD Θ S M E (ELet x t (EVal v) e2)) {[x := v]} e2).
  Proof. intros (_ & _ & _ & ->)%inv_letval. apply osub_csub_avoiding_alpha. Qed.

  (** The data a D-Case step fixes: the scrutinee's location, the
      selected clause, its binders, the fresh atoms, the field positions,
      the substitution and the reduct. *)
  Definition CaseData Θ S M E v pats (bs : list (Var * LTy)) (Lfs : list Atom) (poss : list Pos)
      (θ : gmap Var Val) (eκ r' : Expr) : Prop :=
    ∃ ls κ K m, v = VLoc ls ∧ pats !! κ = Some (PClause K bs eκ) ∧ length Lfs = length bs ∧
      FreshPicks Θ S M E (ECase v pats) FD (NAtom <$> Lfs) ∧ NoDup (binder_atoms bs) ∧
      poss = case_poss (loc_pos ls) K m (length bs) ∧ vec_subst bs.*1 (case_vals Lfs poss) = Some θ ∧
      r' = osub (footprint FD Θ S M E (ECase v pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ).

  Lemma case_data Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ bs Lfs poss θ eκ, CaseData Θ S M E v pats bs Lfs poss θ eκ r'.
  Proof.
    intros Hs. apply inv_case in Hs.
    destruct Hs as (ls & i & CF & K & τ & τs & κ & bs & eκ & n & m & p & d & g & f & τf & cj & Lfs & θ & Hrest).
    destruct_and! Hrest. subst r'. exists bs, Lfs, (case_poss (loc_pos ls) K m n), θ, eκ, ls, κ, K, m.
    split_and!; try done; try lia. f_equal. lia.
  Qed.

  Theorem case_result Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ bs Lfs poss θ eκ, CaseData Θ S M E v pats bs Lfs poss θ eκ r' ∧ CaSubst θ (rn (case_ren bs Lfs) eκ) r' ∧
      alpha [] r' (csub_avoiding (footprint FD Θ S M E (ECase v pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ)) ∧
      ∀ n, n ∈ expr_binders r' →
        n ∈ expr_binders (rn (case_ren bs Lfs) eκ) ∨ (n ∉ footprint FD Θ S M E (ECase v pats) ∧ n ∉ (NAtom <$> Lfs)).
  Proof.
    intros (bs & Lfs & poss & θ & eκ & Hd)%case_data. exists bs, Lfs, poss, θ, eκ. split; [done|].
    destruct Hd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->).
    split_and!; [apply osub_CaSubst|apply osub_csub_avoiding_alpha|].
    intros n0 Hn0. destruct (osub_binders_fresh _ _ _ n0 Hn0) as [?|[Hx _]]; [by left|right]. set_solver.
  Qed.

  (** A name outside the footprint is fresh for the transition
      (def:fresh-dynamic). *)
  Lemma footprint_fresh Θ S M E r n : n ∉ footprint FD Θ S M E r → FreshForTransition Θ S M E r FD n.
  Proof.
    unfold footprint, FreshForTransition, Fresh. intros Hn. split; [set_solver|].
    intros R -> HR. apply Hn, elem_of_app. right. unfold theta_names.
    apply elem_of_dom in HR as [w Hw]. apply elem_of_list_fmap. exists R. split; [done|].
    apply elem_of_list_fmap. exists (R, w). split; [done|]. by apply elem_of_map_to_list.
  Qed.

  (** The reducts against def:value-subst's notion of a result: D-Let-Val's
      reduct is a result of [e₂[v/x]] whose renamed binders are fresh for the
      transition; D-Case's is a result of the opened branch's substitution
      whose renamed binders are fresh for the transition and avoid the
      rule's earlier picks [L⃗_f]. *)
  Theorem letval_vresult Θ S M E x t v e2 r' :
    BasicStep DD FD Θ S M E (ELet x t (EVal v) e2) Θ S M r' →
    VResult (FreshForTransition Θ S M E (ELet x t (EVal v) e2) FD) {[x := v]} e2 r'.
  Proof.
    intros (_ & _ & _ & ->)%inv_letval. eapply VResult_mono; [|apply osub_result].
    intros n Hn. by apply footprint_fresh.
  Qed.

  Theorem case_vresult Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ bs Lfs poss θ eκ, CaseData Θ S M E v pats bs Lfs poss θ eκ r' ∧
      VResult (λ n, FreshForTransition Θ S M E (ECase v pats) FD n ∧ n ∉ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ) r'.
  Proof.
    intros (bs & Lfs & poss & θ & eκ & Hd)%case_data. exists bs, Lfs, poss, θ, eκ. split; [done|].
    destruct Hd as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->).
    eapply VResult_mono; [|apply osub_result]. intros n Hn.
    split; [apply footprint_fresh|]; set_solver.
  Qed.

  (** The counterpart of [letval_alpha_old]. *)
  Corollary case_alpha_old Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ bs Lfs poss θ eκ, CaseData Θ S M E v pats bs Lfs poss θ eκ r' ∧
      alpha [] r' (csub_avoiding (footprint FD Θ S M E (ECase v pats) ++ (NAtom <$> Lfs)) θ (rn (case_ren bs Lfs) eκ)).
  Proof. intros (bs & Lfs & poss & θ & eκ & Hd & _ & H & _)%case_result. by exists bs, Lfs, poss, θ, eκ. Qed.

  (** Agreement with the helpers, at the step's own data: D-Case's reduct
      is α-equivalent to [case_inst]'s, and equal to [case_inst_fast]'s
      when [osub] takes its first branch. The values are locations, so that
      branch is [vsub]. *)
  Theorem case_helper Θ S M E v pats Θ' S' M' r' :
    BasicStep DD FD Θ S M E (ECase v pats) Θ' S' M' r' →
    ∃ bs Lfs poss θ eκ e1 e2, CaseData Θ S M E v pats bs Lfs poss θ eκ r' ∧
      case_inst bs Lfs poss eκ = Some e1 ∧ alpha [] r' e1 ∧
      case_inst_fast bs Lfs poss eκ = Some e2 ∧
      (SafeAR θ (rn (case_ren bs Lfs) eκ) → r' = e2).
  Proof.
    intros (bs & Lfs & poss & θ & eκ & Hd)%case_data. pose proof Hd as Hd'.
    destruct Hd' as (ls & κ & K & m & _ & _ & Hlen & [Hnd _] & Hnda & Hposs & Hθ & ->).
    assert (Hdec : length Lfs = length bs ∧ length poss = length bs ∧ NoDup (binder_atoms bs) ∧ NoDup Lfs).
    { rewrite Hposs, length_case_poss. split_and!; [lia|lia|done|by eapply NoDup_fmap_1]. }
    exists bs, Lfs, poss, θ, eκ.
    eexists (csub θ (rn (case_ren bs Lfs) eκ)), (vsub θ (rn (case_ren bs Lfs) eκ)). split_and!.
    - done.
    - unfold case_inst. rewrite decide_True by done. by rewrite Hθ.
    - apply osub_csub_alpha.
    - unfold case_inst_fast. rewrite decide_True by done. by rewrite Hθ.
    - intros Hsafe. unfold osub. rewrite decide_True by done. apply vrep_nil.
      intros x u Hxu. unfold vec_subst in Hθ. destruct (decide _); [|discriminate]. injection Hθ as <-.
      apply elem_of_list_to_map_2, elem_of_zip_r in Hxu. unfold case_vals in Hxu.
      apply elem_of_lookup_zip_with in Hxu as (j & L & ρ & -> & _ & _). by eexists.
  Qed.

  (** [Function(f)], a definite description, implies the first-match
      lookup without a uniqueness hypothesis; the converse needs
      [FunNamesUnique] ([function_lookup_spec]). *)
  Lemma function_lookup_agree fn ts xs e :
    FunctionLookup FD fn ts xs e → function_lookup FD fn = Some (ts, xs, e).
  Proof.
    intros (fd & Hin & Hn & <- & <- & <- & Hu). unfold function_lookup.
    destruct (head (filter (λ fd', fd_name fd' = fn) FD)) as [fd'|] eqn:Hh.
    - apply head_filter_Some' in Hh as [Hin' Hn']. by rewrite (Hu fd' Hin' Hn').
    - exfalso. apply head_None in Hh. assert (fd ∈ filter (λ fd', fd_name fd' = fn) FD) as Hf
        by (by apply elem_of_list_filter). by rewrite Hh in Hf; apply not_elem_of_nil in Hf.
  Qed.

  (** D-App's contractum is what [dapp_prepare] computes at the rule's
      supply; [dapp_prepare] alone does not give a step (it checks none of
      the arity, scheme, prefix, [LSWF] or freshness premises). *)
  Theorem app_prepare Θ S M E fn locs vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
    ∃ sup, FreshPicks Θ S M E (EApp fn locs vs) FD sup ∧ dapp_prepare FD fn locs vs sup = Some r'.
  Proof.
    intros Hs. apply inv_app in Hs
      as (ts & xs & e & quant & args & res & sup & e1 & θ & Hfl & _ & _ & _ & _ & _ & _ & _ & Hfp & Hfr & Hθ & _ & _ & _ & ->).
    exists sup. split; [done|]. apply dapp_prepare_spec.
    exists ts, xs, e, e1, θ. split_and!; [by apply function_lookup_agree|done|done|done].
  Qed.

  (** D-App's result is a capture-avoiding substitution of the arguments
      into the freshened, location-substituted body. *)
  Theorem app_casubst Θ S M E fn locs vs Θ' S' M' r' :
    BasicStep DD FD Θ S M E (EApp fn locs vs) Θ' S' M' r' →
    ∃ ts xs e e1 θ, FunctionLookup FD fn ts xs e ∧ vec_subst xs vs = Some θ ∧
      CaSubst θ (ls_expr (dapp_sigma ts locs) e1) r' ∧ alpha [] r' (csub θ (ls_expr (dapp_sigma ts locs) e1)).
  Proof.
    intros Hs. apply inv_app in Hs
      as (ts & xs & e & quant & args & res & sup & e1 & θ & Hfl & _ & _ & _ & _ & _ & _ & _ & Hfp & Hfr & Hθ & _ & _ & _ & ->).
    destruct (dapp_stage3_casubst Θ S M E FD fn locs vs sup ts xs e e1 (vsub θ (ls_expr (dapp_sigma ts locs) e1)))
      as (θ' & Hθ' & H1 & H2); [done|by apply function_lookup_agree|done|by unfold dapp_stage3; rewrite Hθ|].
    assert (θ' = θ) as -> by congruence. by exists ts, xs, e, e1, θ.
  Qed.

  (** Start with the computed zero cursor: under [⊢data], Start steps
      with [zero_cursor DD τ], and every cursor a Start step binds is that
      one. Without [⊢data] the computed value is not used: at cyclic
      declarations no zero cursor exists ([SoCal.Examples.Dynamic]). *)
  Theorem start_zero_cursor_step Θ S M E L R τ e Lf :
    WfDecl DD → Θ !! R = Some τ →
    FreshForTransition Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e) FD (NAtom Lf) →
    BasicStep DD FD Θ S M E (ELetLoc (MkLoc L (MkPos R [])) (LStart R τ) e)
      Θ S (<[MkLoc Lf (MkPos R []) := zero_cursor DD τ]> M) (atom_rename L Lf e).
  Proof. intros Hwf HΘ Hf. constructor; [done|by apply zero_cursor_spec|done]. Qed.

  Theorem start_cursor_zero Θ S M E l R τ e Θ' S' M' r' :
    WfDecl DD → BasicStep DD FD Θ S M E (ELetLoc l (LStart R τ) e) Θ' S' M' r' →
    ∃ Lf, M' = <[MkLoc Lf (MkPos R []) := zero_cursor DD τ]> M.
  Proof.
    intros Hwf (L & Lf & c & _ & _ & Hz & _ & _ & _ & -> & _)%inv_start. exists Lf.
    by rewrite (proj1 (IsZeroCursor_eq_zero_cursor τ c Hwf) Hz).
  Qed.

  (** D-Ctx: every one-step reduction is a basic contraction in the step's
      own context. *)
  Lemma step_inv c c' :
    Step DD FD c c' ↔ ∃ Θ S M E r Θ' S' M' r', c = MkCfg Θ S M (fill E r) ∧ c' = MkCfg Θ' S' M' (fill E r') ∧
      BasicStep DD FD Θ S M E r Θ' S' M' r'.
  Proof.
    split; [inversion 1; subst; by do 9 eexists|]. intros (? & ? & ? & ? & ? & ? & ? & ? & ? & -> & -> & H).
    by constructor.
  Qed.
End dyn.

(** An exact binding resolves to itself, at a position the region's type
    reaches. *)
Lemma MRes_at {DD : Decls} Θ M L ρ c τR τ0 :
  M !! MkLoc L ρ = Some c → Θ !! pos_region ρ = Some τR → TypeAt DD τR (pos_path ρ) τ0 →
  MRes DD Θ M (MkLoc L ρ) c.
Proof.
  destruct ρ as [R π]. intros HM HΘ Ht. exists π, [], τR, τ0, c. rewrite app_nil_r.
  split_and!; [done|done|done|done|constructor|done].
Qed.
