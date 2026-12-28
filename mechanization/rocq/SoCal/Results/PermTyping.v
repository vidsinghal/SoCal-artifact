(** * thm:equivariance, typing item: derivations under a name permutation

    For a name permutation [pm] (def:name-permutation, [SoCal.Perm]):
    - every rule's side conditions, outputs and premises are carried to the
      permuted rule data and judgments ([Rule_*_pm], and the premise
      transfers in [TValid_pm]);
    - a valid derivation tree at [fd⃗] is carried node for node to a valid
      tree at [pm fd⃗] ([TValid_pm]): the same addresses, the same rule at
      each node, each node concluding [pm] of the original node's judgment
      at [pm] of that node's own [Θ], with permuted rule data
      ([pm_tree_shape]);
    - clause-completeness is preserved and reflected
      ([ClauseComplete_pm]);
    - validity of the permuted tree is reflected ([TValid_pm_reflect]), and a
      judgment is derivable iff its image is ([derivable_pm_iff]): the
      converse applies the forward theorem to the inverse permutation and the
      round-trip laws of [SoCal.Results.PermLaws]; no target derivation is
      assumed to be an image.

    What each premise needs of the bijection.
    - Injectivity: freshness ([FreshCtx_pm]), distinctness ([NoDup] of
      binder atoms, binder variables, quantified atoms, parameters), every
      name inequality, non-membership ([l ∉ N']), negated field links and
      sources at an image location, T-App's region-consistency (an equation
      between permuted regions is pulled back), [Θ(R) = None].
    - Surjectivity, through the inverse: every premise quantifying over all
      atoms or locations (the [∀ L_x] premises of T-DataConstructor,
      T-LetLoc-Advance-Tags, T-LetLoc-After and T-App), every set equation of
      [N], [U] and [Σ] ([forall_pm_loc]), and every read of a permuted map at
      a key that need not be an image ([lookup_pm_*']).
    - Neither: lookups at image keys, observations, chains, [Θ]-reads,
      [Function(f)].

    Nothing here asks for [CfgWF], a store invariant or a preservation
    theorem. The judgment's [Γ] is arbitrary. Function names are not renamed,
    and the variable bijection may move a declared function name: the call
    keeps its name, and so does the declaration, so [Function(f)] is the
    same lookup ([FunctionLookup_pm]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Decide Deriv Results.Deriv Chains Typing Results.Typing Admission
  Results.OutputAtoms Results.Coherent Perm Results.PermLaws.

Lemma tconcl_pm pm t : tconcl (pm_tree pm t) = pm_judg pm (tconcl t).
Proof. by destruct t. Qed.

Lemma pm_tree_node pm lab ks : pm_tree pm (RNode lab ks) = RNode (pm_lab pm lab) (pm_tree pm <$> ks).
Proof. done. Qed.

Section helpers.
  Context (pm : NamePerm).

  Lemma ExpPrem_pm Θ PG PA PN PU e t PO PG' PA' PN' PU' PO' c :
    (∀ G, PG G → PG' (pm_tyctx pm G)) → (∀ A, PA A → PA' (pm_aenv pm A)) → (∀ N, PN N → PN' (pm_locset pm N)) →
    (∀ U, PU U → PU' (pm_locset pm U)) → (∀ O, PO O → PO' (pm_alctx pm O)) →
    ExpPrem Θ PG PA PN PU e t PO c →
    ExpPrem (pm_theta pm Θ) PG' PA' PN' PU' (pm_expr pm e) (pm_lty pm t) PO' (pm_judg pm c).
  Proof.
    intros HG HA HN HU HO (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%ExpPrem_inv.
    apply ExpPrem_intro; auto.
  Qed.

  Lemma PatPrem_pm Θ s PG PA PN PU p t PO PG' PA' PN' PU' PO' c :
    (∀ G, PG G → PG' (pm_tyctx pm G)) → (∀ A, PA A → PA' (pm_aenv pm A)) → (∀ N, PN N → PN' (pm_locset pm N)) →
    (∀ U, PU U → PU' (pm_locset pm U)) → (∀ O, PO O → PO' (pm_alctx pm O)) →
    PatPrem Θ s PG PA PN PU p t PO c →
    PatPrem (pm_theta pm Θ) (pm_lty pm s) PG' PA' PN' PU' (pm_pat pm p) (pm_lty pm t) PO' (pm_judg pm c).
  Proof.
    intros HG HA HN HU HO (G & A & N & U & O & -> & H1 & H2 & H3 & H4 & H5)%PatPrem_inv.
    apply PatPrem_intro; auto.
  Qed.

  Lemma AEnvEq_pm A : ∀ A', AEnvEq A A' → AEnvEq (pm_aenv pm A) (pm_aenv pm A').
  Proof. intros ?. apply pm_aenv_proper. Qed.
  Lemma AlCtxEq_pm Ω : ∀ Ω', AlCtxEq Ω Ω' → AlCtxEq (pm_alctx pm Ω) (pm_alctx pm Ω').
  Proof. intros ?. apply pm_alctx_proper. Qed.

  Lemma pm_in X l : l ∈ X → pm_loc pm l ∈ pm_locset pm X.
  Proof. by rewrite pm_locset_bij. Qed.

  Lemma pm_loc_ne l1 l2 : l1 ≠ l2 → pm_loc pm l1 ≠ pm_loc pm l2.
  Proof. intros H E. apply H. by apply (inj (pm_loc pm)). Qed.

  Lemma pm_loc_MkLoc_iff y a ρ : pm_loc pm y = MkLoc (pa pm a) (pm_pos pm ρ) ↔ y = MkLoc a ρ.
  Proof.
    change (MkLoc (pa pm a) (pm_pos pm ρ)) with (pm_loc pm (MkLoc a ρ)). split; [apply (inj _)|by intros ->].
  Qed.

  Lemma fmap_pa_elem a (Ls : list Atom) : a ∈ pa pm <$> Ls ↔ pa_inv pm a ∈ Ls.
  Proof.
    rewrite elem_of_list_fmap. split.
    - intros (b & -> & Hb). by rewrite pa_inv_l.
    - intros H. exists (pa_inv pm a). by rewrite pa_inv_r.
  Qed.

  Lemma lookup_cons_fmap_pa a (Ls : list Atom) i : (pa pm a :: (pa pm <$> Ls)) !! i = pa pm <$> (a :: Ls) !! i.
  Proof. rewrite <-fmap_cons. apply list_lookup_fmap. Qed.

  (** A located membership at an image position, pulled back. *)
  Lemma MkLoc_pm_in a ρ X : MkLoc a (pm_pos pm ρ) ∈ pm_locset pm X → MkLoc (pa_inv pm a) ρ ∈ X.
  Proof. apply (MkLoc_pm_locset pm). Qed.

  Lemma FunctionLookup_pm FD f ts xs ef :
    FunctionLookup FD f ts xs ef → FunctionLookup (pm_funs pm FD) f (pm_scheme pm ts) (pv pm <$> xs) (pm_expr pm ef).
  Proof.
    intros (fd & Hin & Hn & Hs & Hx & He & Hu). exists (pm_fd pm fd). split_and!.
    - unfold pm_funs. by apply elem_of_list_fmap_1.
    - done.
    - simpl. by rewrite Hs.
    - simpl. by rewrite Hx.
    - simpl. by rewrite He.
    - intros fd' Hfd' Hn'. unfold pm_funs in Hfd'. apply elem_of_list_fmap in Hfd' as (fd0 & -> & Hfd0).
      f_equal. by apply Hu.
  Qed.

  Lemma SchemeForm_pm ts : SchemeForm ts → SchemeForm (pm_scheme pm ts).
  Proof.
    intros (Hlen & Hargs & q & Hq & Hres). unfold SchemeForm, pm_scheme. cbn [sch_quant sch_args sch_res].
    rewrite !length_fmap. split_and!.
    - done.
    - intros i a Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha & ->).
      destruct (Hargs i a0 Ha) as (q0 & Hq0 & Hl). exists (pa pm q0.1, pr pm q0.2).
      rewrite list_lookup_fmap, Hq0. split; [done|]. change (lty_loc (pm_lty pm a0)) with (pm_loc pm (lty_loc a0)).
      by rewrite Hl.
    - exists (pa pm q.1, pr pm q.2). rewrite list_lookup_fmap, Hq. split; [done|].
      change (lty_loc (pm_lty pm (sch_res ts))) with (pm_loc pm (lty_loc (sch_res ts))). by rewrite Hres.
  Qed.

  (** Runtime location values of a term: their images. *)
  Local Lemma mjoin_fmap_locs {A} (h h' : A → list Loc) (k : A → A) (l : list A) :
    (∀ x, h' (k x) = pm_loc pm <$> h x) → mjoin (h' <$> (k <$> l)) = pm_loc pm <$> mjoin (h <$> l).
  Proof.
    intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons. simpl. by rewrite fmap_app, IH, H.
  Qed.

  Lemma val_locvals_pm v : val_locvals (pm_val pm v) = pm_loc pm <$> val_locvals v.
  Proof. by destruct v. Qed.

  Lemma expr_locvals_pm e : expr_locvals (pm_expr pm e) = pm_loc pm <$> expr_locvals e.
  Proof.
    induction e using Expr_ind' with (Q := λ p, pat_locvals (pm_pat pm p) = pm_loc pm <$> pat_locvals p);
      simpl; try done.
    - apply val_locvals_pm.
    - apply mjoin_fmap_locs. apply val_locvals_pm.
    - apply mjoin_fmap_locs. apply val_locvals_pm.
    - by rewrite fmap_app, IHe1, IHe2.
    - rewrite fmap_app, val_locvals_pm. f_equal. induction H as [|p pats Hp _ IHp]; [done|]. simpl.
      by rewrite fmap_app, Hp, IHp.
  Qed.
End helpers.

(** ** The rules *)

Section rules.
  Context (pm : NamePerm) (DD : Decls) (FD : list FunDecl).
  Local Notation FD' := (pm_funs pm FD).

  Lemma Rule_Var_pm j : Rule_Var DD j → Rule_Var DD (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] Ω e t Ω']. destruct e as [[x|l]| | | | | |]; simpl; try done.
    intros (Hx & HS & HT & HΩ). split_and!.
    - by rewrite lookup_pm_tenv, Hx.
    - by apply pm_in.
    - by apply TyAt_pm.
    - by apply pm_alctx_proper.
  Qed.

  Lemma Rule_ConcLoc_pm j : Rule_ConcLoc DD j → Rule_ConcLoc DD (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] Ω e t Ω']. destruct e as [[x|l]| | | | | |]; simpl; try done.
    intros (Hl & HS & HT & HΩ). split_and!.
    - change (lty_loc (pm_lty pm t)) with (pm_loc pm (lty_loc t)). by rewrite Hl.
    - by apply pm_in.
    - by apply TyAt_pm.
    - by apply pm_alctx_proper.
  Qed.

  Lemma Rule_App_pm ts xs ef j :
    Rule_App DD FD ts xs ef j → Rule_App DD FD' (pm_scheme pm ts) (pv pm <$> xs) (pm_expr pm ef) (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. destruct e as [|fn locs args| | | | |]; simpl; try done.
    intros (Hlk & Hsf & Hla & Hll & Hreg & Hty & Hlast & HT & HN & HFL & HO & Hpath & HA & HN' & HU').
    split_and!.
    - by apply FunctionLookup_pm.
    - by apply SchemeForm_pm.
    - unfold pm_scheme. simpl. by rewrite !length_fmap.
    - by rewrite !length_fmap.
    - intros i k qi qk li lk Hqi Hqk Hli Hlk' Hq. unfold pm_scheme in Hqi, Hqk. simpl in Hqi, Hqk.
      rewrite list_lookup_fmap in Hqi. rewrite list_lookup_fmap in Hqk.
      rewrite list_lookup_fmap in Hli. rewrite list_lookup_fmap in Hlk'.
      apply fmap_Some in Hqi as (qi0 & Hqi & ->). apply fmap_Some in Hqk as (qk0 & Hqk & ->).
      apply fmap_Some in Hli as (li0 & Hli & ->). apply fmap_Some in Hlk' as (lk0 & Hlk' & ->). simpl in Hq.
      apply (inj (pr pm)) in Hq. change (pm_pos pm (loc_pos li0) = pm_pos pm (loc_pos lk0)). f_equal.
      exact (Hreg i k qi0 qk0 li0 lk0 Hqi Hqk Hli Hlk' Hq).
    - done.
    - by rewrite list_lookup_fmap, length_fmap, Hlast.
    - by apply TyAt_pm.
    - by apply pm_in.
    - intros H. apply HFL. by apply (InFieldLinks_pm pm C (lty_loc t)).
    - exact (proj2 (ObsAt_pm pm DD Θ A _ (OLoc (lty_loc t))) HO).
    - intros πc Hp Hne. destruct (Hpath πc Hp Hne) as (H1 & H2 & H3). split_and!.
      + intros H. apply H1.
        apply (InFieldLinks_pm pm C (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc))). exact H.
      + intros H. apply H2.
        apply (InSources_pm pm C (MkLoc (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) πc))). exact H.
      + intros Lx HLx. apply (MkLoc_pm_in pm Lx (pos_extend (loc_pos (lty_loc t)) πc)) in HLx.
        rewrite <-(pa_inv_r pm Lx), (H3 _ HLx). done.
    - by apply pm_aenv_proper.
    - apply (forall_pm_loc pm). intros y. rewrite !pm_locset_bij, HN'. split.
      + intros [Hy Hn]. split; [done|]. intros (π'' & Hp & Heq). apply Hn. exists π''. split; [done|].
        by apply (pm_loc_MkLoc_iff pm y (loc_atom (lty_loc t)) (pos_extend (loc_pos (lty_loc t)) π'')).
      + intros [Hy Hn]. split; [done|]. intros (π'' & Hp & ->). apply Hn. by exists π''.
    - by rewrite HU', pm_locset_union, pm_locset_singleton.
  Qed.

  Lemma Rule_Data_pm τs Ls Ls' j :
    Rule_Data DD τs Ls Ls' j → Rule_Data DD τs (pa pm <$> Ls) (pa pm <$> Ls') (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t [A' N' U']]. destruct e as [| |K l args| | | |]; simpl; try done.
    rewrite !length_fmap.
    intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20).
    split_and!.
    - change (lty_loc (pm_lty pm t)) with (pm_loc pm (lty_loc t)). by rewrite H1.
    - done.
    - by apply TyAt_pm.
    - done.
    - done.
    - done.
    - intros jj Hj1 Hj2. destruct (H7 jj Hj1 Hj2) as (aj & aj1 & τj & Ha & Ha1 & Hτ & HC).
      exists (pa pm aj), (pa pm aj1), τj. rewrite !lookup_cons_fmap_pa, Ha, Ha1. split_and!; [done|done|done|].
      change (MkLoc (pa pm aj) (pm_pos pm (loc_pos l))) with (pm_loc pm (MkLoc aj (loc_pos l))). by rewrite lookup_pm_cenv, HC.
    - intros Hp. destruct (H8 Hp) as (a0 & am & Ha0 & Ham & HC). exists (pa pm a0), (pa pm am).
      rewrite list_lookup_fmap, Ha0, lookup_cons_fmap_pa, Ham. split_and!; [done|done|].
      change (MkLoc (pa pm a0) (pm_pos pm (loc_pos l))) with (pm_loc pm (MkLoc a0 (loc_pos l))). by rewrite lookup_pm_cenv, HC.
    - intros k Hk1 Hk2. destruct (H9 k Hk1 Hk2) as (ak & ak1 & Hak & Hak1 & HC). exists (pa pm ak), (pa pm ak1).
      rewrite !list_lookup_fmap, Hak, Hak1. split_and!; [done|done|].
      change (MkLoc (pa pm ak) (pm_pos pm (loc_pos l))) with (pm_loc pm (MkLoc ak (loc_pos l))). by rewrite lookup_pm_cenv, HC.
    - by apply pm_in.
    - intros H. apply H11. by apply (InFieldLinks_pm pm C l).
    - intros jj a Hj1 Hj2 Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha & ->).
      apply (pm_in pm N (MkLoc a0 (loc_pos l))). eauto.
    - intros π' Lx Hp Hne HLx. apply (MkLoc_pm_in pm Lx (pos_extend (loc_pos l) π')) in HLx.
      destruct (H13 π' (pa_inv pm Lx) Hp Hne HLx) as [HL Hr]. split; [|done].
      by rewrite <-(pa_inv_r pm Lx), HL.
    - intros Hp. destruct (H14 Hp) as (a & Ha & HO). exists (pa pm a). rewrite list_lookup_fmap, Ha. split; [done|].
      exact (proj2 (ObsAt_pm pm DD Θ A (loc_pos l) (OLoc (MkLoc a (loc_pos l)))) HO).
    - intros Hp. destruct (H15 Hp) as (a & Ha & HO & HN). exists (pa pm a). rewrite lookup_cons_fmap_pa, Ha.
      split_and!; [done| |].
      + exact (proj2 (ObsAt_pm pm DD Θ A (loc_pos l) (OLoc (MkLoc a (loc_pos l)))) HO).
      + by apply (pm_in pm N (MkLoc a (loc_pos l))).
    - intros jj Hj1 Hj2. apply (pm_in pm U (MkLoc (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj]))). eauto.
    - intros tt a Ha. rewrite list_lookup_fmap in Ha. apply fmap_Some in Ha as (a0 & Ha & ->).
      apply (pm_in pm U (MkLoc a0 (loc_pos l))). eauto.
    - exact (a_desc_pm pm DD Θ A _ _ _ _ H18).
    - apply (forall_pm_loc pm). intros y. rewrite !pm_locset_bij, H19. split.
      + intros (Hy & Hne & Hall & Hnex). split_and!.
        * done.
        * by apply pm_loc_ne.
        * intros a Ha Heq. apply fmap_pa_elem in Ha. apply (Hall (pa_inv pm a) Ha).
          apply (pm_loc_MkLoc_iff pm). by rewrite pa_inv_r.
        * intros (K' & j' & π' & Hp & HK & Heq). apply Hnex. exists K', j', π'. split_and!; [done|done|].
          by apply (pm_loc_MkLoc_iff pm y (loc_atom l) (pos_extend (loc_pos l) (MkKey K' j' :: π'))).
      + intros (Hy & Hne & Hall & Hnex). split_and!.
        * done.
        * intros Heq. apply Hne. by rewrite Heq.
        * intros a Ha Heq. apply (Hall (pa pm a)); [by apply elem_of_list_fmap_1|by rewrite Heq].
        * intros (K' & j' & π' & Hp & HK & ->). apply Hnex. by exists K', j', π'.
    - apply (forall_pm_loc pm). intros y. rewrite !pm_locset_bij, H20. split.
      + intros [(Hy & Hj & Hall)|Heq].
        * left. split_and!.
          -- done.
          -- intros jj Hj1 Hj2 Heq. apply (Hj jj Hj1 Hj2).
             by apply (pm_loc_MkLoc_iff pm y (loc_atom l) (pos_extend (loc_pos l) [MkKey K jj])).
          -- intros a Ha Heq. apply fmap_pa_elem in Ha. apply (Hall _ Ha).
             apply (pm_loc_MkLoc_iff pm). by rewrite pa_inv_r.
        * right. by rewrite Heq.
      + intros [(Hy & Hj & Hall)|Heq].
        * left. split_and!.
          -- done.
          -- intros jj Hj1 Hj2 Heq. apply (Hj jj Hj1 Hj2). by rewrite Heq.
          -- intros a Ha Heq. apply (Hall (pa pm a)); [by apply elem_of_list_fmap_1|by rewrite Heq].
        * right. by apply (inj (pm_loc pm)).
  Qed.

  Lemma Rule_Let_pm j : Rule_Let j → Rule_Let (pm_ej pm j).
  Proof. destruct j as [Θ G Ω e t Ω']. by destruct e. Qed.

  Lemma binder_tys_pm (bs : list (Var * LTy)) :
    (λ b : Var * LTy, lty_ty b.2) <$> (pm_binder pm <$> bs) = (λ b : Var * LTy, lty_ty b.2) <$> bs.
  Proof. rewrite <-list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma binder_atoms_pm (bs : list (Var * LTy)) :
    (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> (pm_binder pm <$> bs) =
      pa pm <$> ((λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs).
  Proof. rewrite <-!list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma binder_vars_pm (bs : list (Var * LTy)) : fst <$> (pm_binder pm <$> bs) = pv pm <$> (fst <$> bs).
  Proof. rewrite <-!list_fmap_compose. by apply list_fmap_ext. Qed.

  Lemma Rule_Pattern_pm j : Rule_Pattern DD j → Rule_Pattern DD (pm_pj pm j).
  Proof.
    destruct j as [Θ s G Ω [K bs e] t Ω']. simpl. rewrite binder_tys_pm, binder_atoms_pm, binder_vars_pm.
    intros (HC & HF & HND1 & HND2 & Hne & Hpos). split_and!.
    - done.
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      apply (FreshCtx_pm pm (NAtom (loc_atom (lty_loc b0.2)))). exact (HF i b0 Hb).
    - apply NoDup_fmap; [apply _|done].
    - apply NoDup_fmap; [apply _|done].
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      apply pm_loc_ne. by apply (Hne i).
    - intros i b Hb. rewrite list_lookup_fmap in Hb. apply fmap_Some in Hb as (b0 & Hb & ->).
      change (loc_pos (lty_loc (pm_binder pm b0).2)) with (pm_pos pm (loc_pos (lty_loc b0.2))).
      rewrite (Hpos i b0 Hb). by destruct (decide _).
  Qed.

  Lemma pat_con_pm pats : pat_con <$> List.map (pm_pat pm) pats = pat_con <$> pats.
  Proof. induction pats as [|[K bs e] pats IH]; [done|]. cbn [List.map]. by rewrite !fmap_cons, IH. Qed.

  Lemma Rule_Case_pm s j : Rule_Case DD s j → Rule_Case DD (pm_lty pm s) (pm_ej pm j).
  Proof. destruct j as [Θ G Ω e t Ω']. destruct e; try done. unfold Rule_Case. simpl. by rewrite pat_con_pm. Qed.

  Lemma Rule_Start_pm j : Rule_Start DD j → Rule_Start DD (pm_ej pm j).
  Proof.
    destruct j as [Θ G Ω e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & HO & HΘ & HF & HN & Hne). split_and!.
    - change (pm_pos pm (loc_pos l) = pm_pos pm (MkPos R [])). by rewrite Hpos.
    - exact (proj2 (ObsAt_pm pm DD Θ (ac_A Ω) (MkPos R []) OPhi) HO).
    - by rewrite lookup_pm_theta.
    - exact (proj2 (FreshCtx_pm pm (NAtom (loc_atom l)) G Ω) HF).
    - by apply pm_locset_nin.
    - by apply pm_loc_ne.
  Qed.

  Lemma Rule_Tags_pm τs L0 j : Rule_Tags DD τs L0 j → Rule_Tags DD τs (pa pm L0) (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & HO & HN & (τρ & HT & HI & Hlen & HFC) & HCR & Hall & HF & HN' & Hne). split_and!.
    - change (pm_pos pm (loc_pos l0) = pm_pos pm (loc_pos l)). by rewrite Hpos.
    - exact (proj2 (ObsAt_pm pm DD Θ A (loc_pos l) (OLoc l0)) HO).
    - by apply pm_in.
    - exists τρ. split_and!; [by apply TyAt_pm|done|done|].
      exact (FieldChain_pm pm DD C (MkLoc L0 (loc_pos l)) _ _ _ HFC).
    - exact (ChainRoot_pm pm C _ (MkLoc L0 (loc_pos l)) HCR).
    - intros κ π' Lx HP HLx. apply (MkLoc_pm_in pm Lx (pos_extend (loc_pos l) (κ :: π'))) in HLx.
      rewrite PathsAt_pm in HP. destruct (Hall κ π' (pa_inv pm Lx) HP HLx) as [HL HK].
      split; [|done]. by rewrite <-(pa_inv_r pm Lx), HL.
    - exact (proj2 (FreshCtx_pm pm (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U)) HF).
    - by apply pm_locset_nin.
    - by apply pm_loc_ne.
  Qed.

  Lemma Rule_Field_pm j : Rule_Field DD j → Rule_Field DD (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & Hpos0 & HO & HN & HS & HU & HTF & HFC & HF & HN' & Hne). split_and!.
    - change (pm_pos pm (loc_pos l0) = pm_pos pm (loc_pos l)). by rewrite Hpos.
    - change (pm_pos pm (loc_pos (lty_loc t0)) = pm_pos pm (pos_extend (loc_pos l) [MkKey K j])). by rewrite Hpos0.
    - exact (proj2 (ObsAt_pm pm DD Θ A (loc_pos l) (OLoc l0)) HO).
    - by apply pm_in.
    - by apply pm_in.
    - by apply pm_in.
    - done.
    - exact (FieldChain_pm pm DD C (MkLoc (loc_atom (lty_loc t0)) (loc_pos l)) _ _ _ HFC).
    - exact (proj2 (FreshCtx_pm pm (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U)) HF).
    - by apply pm_locset_nin.
    - by apply pm_loc_ne.
  Qed.

  Lemma Rule_After_pm j : Rule_After DD j → Rule_After DD (pm_ej pm j).
  Proof.
    destruct j as [Θ [Γ Σ C] [A N U] e t Ω']. destruct e as [| | | |l le e0| |]; try done. destruct le; try done. simpl.
    intros (Hpos & HO & HS & HT & HU & HNn & Hex & Hall & HF & HN' & Hne). split_and!.
    - change (pm_pos pm (loc_pos (lty_loc t0)) = pm_pos pm (loc_pos l)). by rewrite Hpos.
    - exact (proj2 (ObsAt_pm pm DD Θ A (loc_pos l) (OLoc (lty_loc t0))) HO).
    - by apply pm_in.
    - by apply TyAt_pm.
    - by apply pm_in.
    - by apply pm_locset_nin.
    - intros Hp. destruct (Hex Hp) as [Lx HLx]. exists (pa pm Lx). by apply (pm_in pm N (MkLoc Lx (loc_pos l))).
    - intros πc Lx HP Hne' HLx. apply (MkLoc_pm_in pm Lx (pos_extend (loc_pos l) πc)) in HLx.
      rewrite PathsAt_pm in HP. exact (Hall πc (pa_inv pm Lx) HP Hne' HLx).
    - exact (proj2 (FreshCtx_pm pm (NAtom (loc_atom l)) (MkTyCtx Γ Σ C) (MkAlCtx A N U)) HF).
    - by apply pm_locset_nin.
    - by apply pm_loc_ne.
  Qed.

  Lemma Rule_LetRegion_pm A2 U2 j :
    Rule_LetRegion A2 U2 j → Rule_LetRegion (pm_aenv pm A2) (pm_locset pm U2) (pm_ej pm j).
  Proof.
    destruct j as [Θ G Ω e t [A' N' U']]. destruct e; try done. simpl.
    intros (HΘ & HF & HR & HN & HU2 & HA & HU'). split_and!.
    - by rewrite lookup_pm_theta.
    - exact (proj2 (FreshCtx_pm pm (NRegion R) G Ω) HF).
    - intros Heq. apply HR. by apply (inj (pr pm)).
    - intros x Hx Heq. apply elem_of_pm_locset in Hx. apply (HN _ Hx).
      change (pr_inv pm (pos_region (loc_pos x)) = R). rewrite Heq. apply pr_inv_l.
    - intros x Hx Hreg. apply elem_of_pm_locset in Hx. apply (HU2 _ Hx).
      change (pr_inv pm (pos_region (loc_pos x)) = R). rewrite Hreg. apply pr_inv_l.
    - rewrite <-a_remove_pm. by apply pm_aenv_proper.
    - rewrite HU'. apply pm_locset_filter. intros l. simpl. split; intros H E; apply H; [by rewrite E|by apply (inj (pr pm))].
  Qed.

  Lemma Rule_FunDef_pm Nb j : Rule_FunDef DD Nb j → Rule_FunDef DD (pm_locset pm Nb) (pm_fj pm j).
  Proof.
    destruct j as [Θ fd]. simpl. intros (Hsf & Hlen & HNDq & HNDx & (τR & HR) & HNb). split_and!.
    - by apply SchemeForm_pm.
    - unfold pm_scheme. simpl. by rewrite !length_fmap.
    - unfold pm_scheme. cbn [sch_quant].
      assert (Hq : ∀ l : list (Atom * Region),
        fst <$> ((λ q : Atom * Region, (pa pm q.1, pr pm q.2)) <$> l) = pa pm <$> (fst <$> l)).
      { intros l. induction l as [|x l IH]; [done|]. by rewrite !fmap_cons, IH. }
      rewrite Hq. apply NoDup_fmap; [apply _|done].
    - apply NoDup_fmap; [apply _|done].
    - exists τR. change (pos_region (loc_pos (lty_loc (sch_res (pm_scheme pm (fd_scheme fd))))))
        with (pr pm (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd)))))). by rewrite lookup_pm_theta.
    - intros x Hx. apply elem_of_pm_locset in Hx. intros (q & Hq & Heq). apply (HNb _ Hx). exists q.
      split; [by apply (PathsReg_pm pm DD Θ)|]. rewrite Heq. unfold pm_loc, pm_pos. simpl. by rewrite pa_inv_l, pr_inv_l.
  Qed.

  Lemma Rule_Program_pm R L j : Rule_Program DD FD R L j → Rule_Program DD FD' (pr pm R) (pa pm L) (pm_prj pm j).
  Proof.
    destruct j as [Θ P t [A' N' U']]. simpl. intros (Hd & Hf & Hwf & Hnu & Hfv & Hmv & (τR & HR) & HN' & HU').
    split_and!.
    - done.
    - by rewrite Hf.
    - done.
    - unfold FunNamesUnique, pm_funs. rewrite <-list_fmap_compose. done.
    - unfold pm_funs. apply Forall_fmap. eapply Forall_impl; [exact Hfv|]. intros fd Hfd. simpl.
      by rewrite expr_locvals_pm, Hfd.
    - by rewrite expr_locvals_pm, Hmv.
    - exists τR. by rewrite lookup_pm_theta.
    - intros x Hx. apply elem_of_pm_locset in Hx. intros (q & Hq & Heq). apply (HN' _ Hx). exists q.
      split; [by apply (PathsReg_pm pm DD Θ)|]. rewrite Heq. unfold pm_loc, pm_pos. simpl. by rewrite pa_inv_l, pr_inv_l.
    - intros x Hx. apply elem_of_pm_locset in Hx. apply HU' in Hx. done.
  Qed.

  Lemma ProgCtx_pm Θ R L G : ProgCtx Θ R L G → ProgCtx (pm_theta pm Θ) (pr pm R) (pa pm L) (pm_tyctx pm G).
  Proof.
    intros (τR & HR & ->). exists τR. rewrite lookup_pm_theta. split; [done|].
    unfold pm_tyctx. simpl. by rewrite pm_tenv_empty, pm_locset_empty, pm_cenv_singleton.
  Qed.
End rules.

(** ** Validity of the permuted derivation *)

Section valid.
  Context (pm : NamePerm) (DD : Decls) (FD : list FunDecl).
  Local Notation FD' := (pm_funs pm FD).

  Ltac prem H := rewrite tconcl_pm; refine (ExpPrem_pm pm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H);
    try (intros ? <-; reflexivity); try apply AEnvEq_pm; try apply AlCtxEq_pm.

  (** A seeded-set equation, permuted: [x ∈ N_c ↔ Φ(x)] at the image. *)
  Lemma seed_pm (Nc : LocSet) (P : Loc → Prop) (Q : Loc → Prop) :
    (∀ x, x ∈ Nc ↔ P x) → (∀ y, P y ↔ Q (pm_loc pm y)) → ∀ x, x ∈ pm_locset pm Nc ↔ Q x.
  Proof. intros HN HPQ. apply (forall_pm_loc pm). intros y. by rewrite pm_locset_bij, HN, HPQ. Qed.

  Theorem TValid_pm t : TValid DD FD t → TValid DD FD' (pm_tree pm t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv.
    assert (IHk : ∀ k, k ∈ ks → TValid DD FD k → TValid DD FD' (pm_tree pm k))
      by (rewrite Forall_forall in IH; eauto).
    rewrite pm_tree_node.
    destruct (TValid_shape _ _ Hv) as [(j & ->)|[(j & ->)|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]]]]]]]]].
    - (* T-Var *)
      apply adequacy_Var in Hv as [Hr ->]. apply adequacy_Var. split; [by apply Rule_Var_pm|done].
    - (* T-Concrete-Loc *)
      apply adequacy_ConcLoc in Hv as [Hr ->]. apply adequacy_ConcLoc. split; [by apply Rule_ConcLoc_pm|done].
    - (* T-App *)
      destruct Hs as (ts & xs & ef & Θ & G & Ω & fn & locs & args & t & Ω' & ->).
      apply adequacy_App in Hv as (Hr & Hlen & Hks). apply adequacy_App. split_and!.
      + exact (Rule_App_pm pm DD FD ts xs ef _ Hr).
      + by rewrite !length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hvi as (v0 & Hvi & ->). apply fmap_Some in Hk as (k0 & Hk & ->).
        destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & a & l' & Ha & Hl' & Hp). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done].
        * exists (pm_lty pm a), (pm_loc pm l'). split_and!.
          -- unfold pm_scheme. simpl. by rewrite list_lookup_fmap, Ha.
          -- by rewrite list_lookup_fmap, Hl'.
          -- prem Hp.
    - (* T-DataConstructor *)
      destruct Hs as (τs & Ls & Ls' & Θ & G & Ω & K & l & args & t & Ω' & ->).
      apply adequacy_Data in Hv as (Hr & Hlen & Hks). apply adequacy_Data. split_and!.
      + exact (Rule_Data_pm pm DD τs Ls Ls' _ Hr).
      + by rewrite !length_fmap.
      + intros i v k Hvi Hk. rewrite list_lookup_fmap in Hvi. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hvi as (v0 & Hvi & ->). apply fmap_Some in Hk as (k0 & Hk & ->).
        destruct (Hks i v0 k0 Hvi Hk) as (Hv0 & H1 & H2). split_and!.
        * apply IHk; [by eapply elem_of_list_lookup_2|done].
        * intros Hi. destruct (H1 Hi) as (τj & Hτ & Hp). exists τj. split; [done|]. prem Hp.
        * intros Hi. destruct (H2 Hi) as (a & Ha & Hp). exists (pa pm a).
          split; [rewrite list_lookup_fmap; cbn; by rewrite Ha|]. prem Hp.
    - (* T-Let *)
      destruct Hs as (mid & Θ & Γ & Σ & C & Ω & x & t1 & e1 & e2 & t & Ω' & ->).
      apply adequacy_Let in Hv as (k0 & k1 & -> & Hv0 & Hv1 & H0 & H1). apply adequacy_Let.
      exists (pm_tree pm k0), (pm_tree pm k1). split_and!.
      + done.
      + apply IHk; [by left|done].
      + apply IHk; [by right; left|done].
      + prem H0.
      + prem H1. intros ? <-. unfold pm_tyctx. cbn [tc_G tc_S tc_C].
        by rewrite pm_tenv_insert, pm_locset_union, pm_locset_singleton.
    - (* T-Pattern *)
      destruct Hs as (Θ & s & Γ & Σ & C & Ω & K & bs & e & t & Ω' & ->).
      apply adequacy_Pattern in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Pattern. split.
      + exact (Rule_Pattern_pm pm DD _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        prem Hp. intros ? <-. unfold pm_tyctx. cbn [tc_G tc_S tc_C]. by rewrite pm_bind_vars, pm_bind_locs.
    - (* T-Case *)
      destruct Hs as (s & Θ & G & Ω & v & pats & t & Ω' & ->).
      apply adequacy_Case in Hv as (Hr & Hlen & (k0 & Hk0 & Hv0 & H0) & Hks). apply adequacy_Case. split_and!.
      + exact (Rule_Case_pm pm DD s _ Hr).
      + by rewrite length_fmap, length_map.
      + exists (pm_tree pm k0). rewrite list_lookup_fmap, Hk0. split_and!; [done| |].
        * apply IHk; [by eapply elem_of_list_lookup_2|done].
        * prem H0.
      + intros i p k Hp Hk. rewrite list_lookup_map_std in Hp. rewrite list_lookup_fmap in Hk.
        apply fmap_Some in Hp as (p0 & Hp & ->). apply fmap_Some in Hk as (k1 & Hk & ->).
        destruct (Hks i p0 k1 Hp Hk) as (Hv1 & H1). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done].
        * rewrite tconcl_pm. refine (PatPrem_pm pm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1);
            try (intros ? <-; reflexivity); try apply AEnvEq_pm; try apply AlCtxEq_pm.
    - (* T-LetLoc-Start *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & R & τ & e & t & Ω' & ->).
      apply adequacy_Start in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Start. split.
      + exact (Rule_Start_pm pm DD _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        prem Hp.
        * intros ? <-. unfold pm_tyctx. cbn [tc_G tc_S tc_C]. by rewrite pm_cenv_insert.
        * intros Ac HA. exact (a_start_pm pm DD Θ A R _ _ HA).
        * intros Nc HN. apply (seed_pm Nc _ _ HN). intros y. rewrite pm_locset_bij. cbn [pm_le].
          setoid_rewrite (PathsReg_pm pm DD Θ R). split.
          -- intros [Hy|(q & Hq & ->)]; [by left|right]. by exists q.
          -- intros [Hy|(q & Hq & Heq)]; [by left|right]. exists q. split; [done|].
             by apply (pm_loc_MkLoc_iff pm y (loc_atom l) (MkPos R q)).
    - (* T-LetLoc-Advance-Tags *)
      destruct Hs as (τs & L0 & Θ & Γ & Σ & C & A & N & U & l & l' & K & e & t & Ω' & ->).
      apply adequacy_Tags in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Tags. split.
      + exact (Rule_Tags_pm pm DD τs L0 _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        prem Hp.
        * intros ? <-. unfold pm_tyctx. cbn [tc_G tc_S tc_C]. by rewrite pm_cenv_insert.
        * intros Ac HA. exact (a_desc_pm pm DD Θ A _ _ _ _ HA).
        * intros Nc HN. apply (seed_pm Nc _ _ HN). intros y. rewrite pm_locset_bij.
          setoid_rewrite (DescAt_pm pm DD Θ (loc_pos l)). setoid_rewrite (PathsAt_pm pm DD Θ (loc_pos l)).
          split.
          -- intros [[Hy|(q & Hq & ->)] Hn]; split.
             ++ by left.
             ++ intros (κ & π' & HP & HK & Heq). apply Hn. exists κ, π'. split_and!; [done|done|].
                by apply (pm_loc_MkLoc_iff pm y L0 (pos_extend (loc_pos l) (κ :: π'))).
             ++ right. by exists q.
             ++ intros (κ & π' & HP & HK & Heq). apply Hn. exists κ, π'. split_and!; [done|done|].
                by apply (pm_loc_MkLoc_iff pm _ L0 (pos_extend (loc_pos l) (κ :: π'))).
          -- intros [[Hy|(q & Hq & Heq)] Hn]; split.
             ++ by left.
             ++ intros (κ & π' & HP & HK & ->). apply Hn. by exists κ, π'.
             ++ right. exists q. split; [done|].
                by apply (pm_loc_MkLoc_iff pm y (loc_atom l) (MkPos (pos_region (loc_pos l)) q)).
             ++ intros (κ & π' & HP & HK & ->). apply Hn. by exists κ, π'.
    - (* T-LetLoc-Advance-Field *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & l' & K & jj & t0 & e & t & Ω' & ->).
      apply adequacy_Field in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_Field. split.
      + exact (Rule_Field_pm pm DD _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        prem Hp.
        * intros ? <-. unfold pm_tyctx. cbn [tc_G tc_S tc_C]. by rewrite pm_cenv_insert.
        * intros Ac HA. exact (a_point_pm pm DD Θ A _ _ _ _ HA).
        * intros ? <-. by rewrite pm_locset_union, pm_locset_singleton.
    - (* T-LetLoc-After *)
      destruct Hs as (Θ & Γ & Σ & C & A & N & U & l & t' & e & t & Ω' & ->).
      apply adequacy_After in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_After. split.
      + exact (Rule_After_pm pm DD _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        prem Hp.
        * intros ? <-. unfold pm_tyctx. cbn [tc_G tc_S tc_C]. by rewrite pm_cenv_insert.
        * intros Ac HA. exact (a_desc_pm pm DD Θ A _ _ _ _ HA).
        * intros Nc HN. apply (seed_pm Nc _ _ HN). intros y. rewrite pm_locset_bij.
          setoid_rewrite (DescAt_pm pm DD Θ (loc_pos l)). split.
          -- intros [Hy|(q & Hq & ->)]; [by left|right]. by exists q.
          -- intros [Hy|(q & Hq & Heq)]; [by left|right]. exists q. split; [done|].
             by apply (pm_loc_MkLoc_iff pm y (loc_atom l) (MkPos (pos_region (loc_pos l)) q)).
    - (* T-LetRegion: the body at the permuted extended Θ *)
      destruct Hs as (A2 & U2 & Θ & G & A & N & U & R & τa & e & t & Ω' & ->).
      apply adequacy_LetRegion in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_LetRegion. split.
      + exact (Rule_LetRegion_pm pm A2 U2 _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        rewrite <-pm_theta_insert. prem Hp.
        * intros Ac HA. exact (a_insert_pm pm A R _ HA).
        * intros [Ao No Uo] (H1 & H2 & H3). simpl in *. subst. split_and!; [|done|done].
          by apply pm_aenv_proper.
    - (* T-FunctionDef *)
      destruct Hs as (Nb & Θ & fd & ->).
      apply adequacy_FunDef in Hv as (Hr & k & -> & Hv0 & Hp). apply adequacy_FunDef. split.
      + exact (Rule_FunDef_pm pm DD Nb _ Hr).
      + exists (pm_tree pm k). split_and!; [done|apply IHk; [by left|done]|].
        rewrite tconcl_pm. change (fd_body (pm_fd pm fd)) with (pm_expr pm (fd_body fd)).
        change (sch_res (fd_scheme (pm_fd pm fd))) with (pm_lty pm (sch_res (fd_scheme fd))).
        refine (ExpPrem_pm pm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp).
        * intros ? <-. by rewrite pm_fun_ctx.
        * intros A HA. exact (StartedOnly_pm pm DD Θ _ _ _ HA).
        * intros N HN. exact (SeedSet_pm pm DD Θ _ _ _ HN).
        * intros ? <-. apply (pm_locset_empty pm).
        * intros [Ao No Uo] (H1 & H2 & H3). simpl in *. subst. split_and!.
          -- exact (StartedOnly_pm pm DD Θ _ _ _ H1).
          -- done.
          -- apply (pm_locset_singleton pm).
    - (* T-Program *)
      destruct Hs as (R & L & Θ & P & t & Ω' & ->).
      apply adequacy_Program in Hv as (Hr & Hlen & Hfs & (k & Hk & Hvk & Hp)). apply adequacy_Program. split_and!.
      + exact (Rule_Program_pm pm DD FD R L _ Hr).
      + simpl. unfold pm_funs. by rewrite !length_fmap.
      + intros i fd k' Hfd Hk'. simpl in Hfd. unfold pm_funs in Hfd. rewrite list_lookup_fmap in Hfd. rewrite list_lookup_fmap in Hk'.
        apply fmap_Some in Hfd as (fd0 & Hfd & ->). apply fmap_Some in Hk' as (k0 & Hk0 & ->).
        destruct (Hfs i fd0 k0 Hfd Hk0) as (Hv0 & Hc). split.
        * apply IHk; [by eapply elem_of_list_lookup_2|done].
        * by rewrite tconcl_pm, Hc.
      + exists (pm_tree pm k). simpl. unfold pm_funs. rewrite length_fmap, list_lookup_fmap, Hk. split_and!; [done| |].
        * apply IHk; [by eapply elem_of_list_lookup_2|done].
        * rewrite tconcl_pm. change (top_main (pm_top pm P)) with (pm_expr pm (top_main P)).
          refine (ExpPrem_pm pm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp).
          -- intros G HG. exact (ProgCtx_pm pm Θ R L G HG).
          -- intros A HA. exact (StartedOnly_pm pm DD Θ _ _ _ HA).
          -- intros N HN. exact (SeedSet_pm pm DD Θ _ _ _ HN).
          -- intros ? <-. apply (pm_locset_empty pm).
          -- apply AlCtxEq_pm.
  Qed.
End valid.

(** ** What the permutation keeps: shape, rules, node-local [Θ] *)

Section shape.
  Context (pm : NamePerm).

  Lemma label_at_pm t p : label_at (pm_tree pm t) p = pm_lab pm <$> label_at t p.
  Proof. apply label_at_tmap. Qed.

  Lemma subtree_at_pm t p : subtree_at (pm_tree pm t) p = pm_tree pm <$> subtree_at t p.
  Proof. apply subtree_at_tmap. Qed.

  Lemma IsNode_pm t p : IsNode (pm_tree pm t) p ↔ IsNode t p.
  Proof. apply IsNode_tmap. Qed.

  Lemma rule_name_pm r : rule_name (pm_rule pm r) = rule_name r.
  Proof. by destruct r. Qed.

  Lemma judg_theta_pm J : judg_theta (pm_judg pm J) = pm_theta pm (judg_theta J).
  Proof. by destruct J. Qed.

  Lemma pm_tree_kids t : rkids (pm_tree pm t) = pm_tree pm <$> rkids t.
  Proof. by destruct t. Qed.

  Lemma child_role_pm lab i : child_role (pm_lab pm lab) i = child_role lab i.
  Proof.
    destruct lab as [r J]. unfold child_role. destruct r; simpl; try done. destruct J; simpl; try done.
    unfold pm_funs. by rewrite length_fmap.
  Qed.

  Lemma role_at_pm t p : role_at (pm_tree pm t) p = role_at t p.
  Proof.
    unfold role_at. destruct p as [|i p]; [done|]. destruct (last (i :: p)) as [j|]; [|done].
    rewrite label_at_pm. destruct (label_at t _); simpl; [|done]. by rewrite child_role_pm.
  Qed.

  Lemma case_clauses_pm lab : case_clauses (pm_lab pm lab) = case_clauses lab.
  Proof.
    destruct lab as [r J]. unfold case_clauses. destruct r; simpl; try done.
    destruct J as [[Θ G Ω e t Ω']| | |]; simpl; try done. destruct e; simpl; try done. by rewrite length_map.
  Qed.

  Theorem ClauseComplete_pm t : ClauseComplete (pm_tree pm t) ↔ ClauseComplete t.
  Proof.
    unfold ClauseComplete. split.
    - intros H p lab n Hl Hn. apply (H p (pm_lab pm lab) n); [by rewrite label_at_pm, Hl|by rewrite case_clauses_pm].
    - intros H p lab n Hl Hn. rewrite label_at_pm in Hl. apply fmap_Some in Hl as (lab0 & Hl & ->).
      rewrite case_clauses_pm in Hn. by apply (H p lab0 n).
  Qed.

  (** Node for node: at every address of the original there is the same
      address in the permuted tree, with the same rule, the permuted rule
      data, the permuted judgment, read at the permuted [Θ] of that node; and
      the same number of children, in the same order. *)
  Theorem pm_tree_shape t p lab :
    label_at t p = Some lab →
    label_at (pm_tree pm t) p = Some (pm_lab pm lab) ∧
    rule_name (lrule (pm_lab pm lab)) = rule_name (lrule lab) ∧
    lrule (pm_lab pm lab) = pm_rule pm (lrule lab) ∧
    lconcl (pm_lab pm lab) = pm_judg pm (lconcl lab) ∧
    judg_theta (lconcl (pm_lab pm lab)) = pm_theta pm (judg_theta (lconcl lab)).
  Proof.
    intros Hl. rewrite label_at_pm, Hl. split_and!; [done|apply rule_name_pm|done|done|apply judg_theta_pm].
  Qed.

  Lemma pm_tree_children t p s :
    subtree_at t p = Some s → ∃ s', subtree_at (pm_tree pm t) p = Some s' ∧ s' = pm_tree pm s ∧
      length (rkids s') = length (rkids s).
  Proof.
    intros Hs. exists (pm_tree pm s). rewrite subtree_at_pm, Hs. split_and!; [done|done|].
    by rewrite pm_tree_kids, length_fmap.
  Qed.
End shape.

(** ** The typing item, both directions *)

Section equivariance.
  Context (pm : NamePerm) (DD : Decls).
  Local Notation pm' := (perm_inv pm).

  (** Validity is reflected: if the permuted tree is valid in the permuted
      function world, the original is valid. The inverse permutation is
      applied to the permuted tree, and the round trip returns an equivalent
      tree. *)
  Theorem TValid_pm_reflect FD t : TValid DD (pm_funs pm FD) (pm_tree pm t) → TValid DD FD t.
  Proof.
    intros Hv. apply (TValid_pm pm') in Hv. rewrite pm_funs_inv in Hv.
    exact (TValid_proper (pm_tree pm' (pm_tree pm t)) t (pm_tree_inv pm t) Hv).
  Qed.

  Theorem TValid_pm_iff FD t : TValid DD (pm_funs pm FD) (pm_tree pm t) ↔ TValid DD FD t.
  Proof. split; [apply TValid_pm_reflect|apply TValid_pm]. Qed.

  (** Derivations, forward: the permuted tree derives the permuted
      judgment, and is clause-complete exactly when the original is. *)
  Theorem Derives_pm FD t J :
    Derives DD FD t J → Derives DD (pm_funs pm FD) (pm_tree pm t) (pm_judg pm J) ∧
      (ClauseComplete (pm_tree pm t) ↔ ClauseComplete t).
  Proof.
    intros [Hv <-]. split; [split; [by apply TValid_pm|apply tconcl_pm]|apply ClauseComplete_pm].
  Qed.

  (** The root's clause count depends only on the rule and the subject,
      which judgment equivalence keeps. *)
  Lemma case_clauses_LabelEq l1 l2 : LabelEq l1 l2 → case_clauses l1 = case_clauses l2.
  Proof.
    destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. unfold case_clauses. simpl.
    destruct r1, r2; simpl in Hr; try done; try discriminate.
    destruct J1 as [j1| | |], J2 as [j2| | |]; simpl in HJ; try done.
    destruct HJ as (_ & _ & _ & He & _). by rewrite He.
  Qed.

  Lemma ClauseComplete_rel t u : rtree_rel LabelEq t u → ClauseComplete t ↔ ClauseComplete u.
  Proof.
    intros Hrel. unfold ClauseComplete. split.
    - intros H p lab n Hl Hn. unfold label_at in Hl. apply fmap_Some in Hl as (s & Hs & ->).
      destruct (rtree_rel_subtree_r _ _ _ _ _ Hrel Hs) as (s0 & Hs0 & Hrel0).
      apply (H p (rlabel s0) n); [unfold label_at; by rewrite Hs0|].
      rewrite (case_clauses_LabelEq _ _ (rtree_rel_label _ _ _ Hrel0)). done.
    - intros H p lab n Hl Hn. unfold label_at in Hl. apply fmap_Some in Hl as (s & Hs & ->).
      destruct (rtree_rel_subtree _ _ _ _ _ Hrel Hs) as (s0 & Hs0 & Hrel0).
      apply (H p (rlabel s0) n); [unfold label_at; by rewrite Hs0|].
      rewrite <-(case_clauses_LabelEq _ _ (rtree_rel_label _ _ _ Hrel0)). done.
  Qed.

  (** Derivations, backward: any derivation of [pm J] in the permuted world,
      whatever its shape, is carried by the inverse permutation to a
      derivation of [J] with the same children, clause-complete exactly when
      the given one is. The root's conclusion, [pm⁻¹ (pm J)], is equivalent
      to [J] and is replaced by [J] itself ([Derives_proper]). *)
  Theorem Derives_pm_converse FD t' J :
    Derives DD (pm_funs pm FD) t' (pm_judg pm J) →
    ∃ t, Derives DD FD t J ∧ rtree_rel LabelEq t (pm_tree pm' t') ∧ (ClauseComplete t ↔ ClauseComplete t').
  Proof.
    intros [Hv Hc]. pose proof (TValid_pm pm' DD _ t' Hv) as Hv'. rewrite pm_funs_inv in Hv'.
    assert (HJ : JudgEq (tconcl (pm_tree pm' t')) J) by (rewrite tconcl_pm, Hc; apply pm_judg_inv).
    pose proof (Derives_proper (DD := DD) (FD := FD) (pm_tree pm' t') _ J (conj Hv' eq_refl) HJ) as HD.
    assert (Hrel : rtree_rel LabelEq (RNode (MkTLabel (lrule (rlabel (pm_tree pm' t'))) J) (rkids (pm_tree pm' t')))
      (pm_tree pm' t')).
    { destruct (pm_tree pm' t') as [[r J0] ks]. apply rtree_rel_node. split.
      - split; [simpl; reflexivity|]. simpl. symmetry. exact HJ.
      - apply Forall_Forall2_diag, Forall_forall. intros k _. apply rtree_rel_refl. intros l. reflexivity. }
    eexists. split_and!; [exact HD|exact Hrel|]. rewrite (ClauseComplete_rel _ _ Hrel). apply ClauseComplete_pm.
  Qed.

  (** thm:equivariance, typing item: for every judgment (expression, clause,
      function, program), at its own [Θ], with any [Γ]: [J] is derivable at
      [fd⃗] iff [pm J] is derivable at [pm fd⃗]. *)
  Theorem derivable_pm_iff FD J : (∃ t, Derives DD FD t J) ↔ (∃ t, Derives DD (pm_funs pm FD) t (pm_judg pm J)).
  Proof.
    split.
    - intros (t & Ht). exists (pm_tree pm t). by apply Derives_pm.
    - intros (t' & Ht'). destruct (Derives_pm_converse FD t' J Ht') as (t & Ht & _). by exists t.
  Qed.

  Theorem Typing_pm_iff FD J : Typing DD FD J ↔ Typing DD (pm_funs pm FD) (pm_judg pm J).
  Proof. rewrite !Typing_iff_tree. apply derivable_pm_iff. Qed.

  (** The same with clause-completeness. *)
  Theorem derivable_cc_pm_iff FD J :
    (∃ t, Derives DD FD t J ∧ ClauseComplete t) ↔
    (∃ t, Derives DD (pm_funs pm FD) t (pm_judg pm J) ∧ ClauseComplete t).
  Proof.
    split.
    - intros (t & Ht & Hc). exists (pm_tree pm t). destruct (Derives_pm FD t J Ht) as [H1 H2]. split; [done|by apply H2].
    - intros (t' & Ht' & Hc). destruct (Derives_pm_converse FD t' J Ht') as (t & Ht & _ & H). exists t.
      split; [done|by apply H].
  Qed.
End equivariance.

(** ** thm:equivariance, typing item, as one statement

    Both directions of derivability, for every judgment form and any [Γ];
    the permuted derivation node for node (same addresses, same rule,
    permuted rule data and judgment, permuted node-local [Θ]); validity
    reflected; clause-completeness preserved and reflected. *)
Theorem thm_equivariance_typing (pm : NamePerm) (DD : Decls) (FD : list FunDecl) :
  (∀ J, (∃ t, Derives DD FD t J) ↔ (∃ t, Derives DD (pm_funs pm FD) t (pm_judg pm J))) ∧
  (∀ J, Typing DD FD J ↔ Typing DD (pm_funs pm FD) (pm_judg pm J)) ∧
  (∀ t, TValid DD (pm_funs pm FD) (pm_tree pm t) ↔ TValid DD FD t) ∧
  (∀ t J, Derives DD FD t J → Derives DD (pm_funs pm FD) (pm_tree pm t) (pm_judg pm J)) ∧
  (∀ t p, IsNode (pm_tree pm t) p ↔ IsNode t p) ∧
  (∀ t p lab, label_at t p = Some lab →
     label_at (pm_tree pm t) p = Some (pm_lab pm lab) ∧
     rule_name (lrule (pm_lab pm lab)) = rule_name (lrule lab) ∧
     judg_theta (lconcl (pm_lab pm lab)) = pm_theta pm (judg_theta (lconcl lab))) ∧
  (∀ t p, role_at (pm_tree pm t) p = role_at t p) ∧
  (∀ t, ClauseComplete (pm_tree pm t) ↔ ClauseComplete t) ∧
  (∀ J, (∃ t, Derives DD FD t J ∧ ClauseComplete t) ↔
        (∃ t, Derives DD (pm_funs pm FD) t (pm_judg pm J) ∧ ClauseComplete t)).
Proof.
  split_and!.
  - apply derivable_pm_iff.
  - apply Typing_pm_iff.
  - apply TValid_pm_iff.
  - intros t J H. by apply Derives_pm.
  - apply IsNode_pm.
  - intros t p lab Hl. destruct (pm_tree_shape pm t p lab Hl) as (H1 & H2 & _ & _ & H5). done.
  - apply role_at_pm.
  - apply ClauseComplete_pm.
  - apply derivable_cc_pm_iff.
Qed.

(** ** Function names

    The action keeps a call's function position. Occurrence lists count a
    call's name as a name occurrence (def:fresh-core), so the occurrences of
    the permuted term are the permuted occurrences exactly when the variable
    bijection fixes every name the term calls. That is the role of the
    source's condition [FixesFuns]: it is needed wherever a statement tests
    a variable against those occurrence lists, which the typing transport
    above does not. The dynamic freshness conditions of the step item do.
    The admission condition [SinglyBound] does not: it reads the same lists
    ([Isolated] reads [expr_names] and [fundecl_names]), but tests only atoms
    and regions against them, whose entries the action carries exactly
    ([SoCal.Results.PermCfg], [SinglyBoundAgainst_pm_fwd]). *)
Section fun_names.
  Context (pm : NamePerm).

  Local Lemma mjoin_fmap_names {A} (h h' : A → list Name) (k : A → A) (l : list A) :
    (∀ x, h' (k x) = pm_name pm <$> h x) → mjoin (h' <$> (k <$> l)) = pm_name pm <$> mjoin (h <$> l).
  Proof.
    intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons. simpl. by rewrite fmap_app, IH, H.
  Qed.

  Lemma val_names_pm v : val_names (pm_val pm v) = pm_name pm <$> val_names v.
  Proof. by destruct v. Qed.

  Lemma expr_names_pm e :
    (∀ f, f ∈ expr_calls e → pv pm f = f) → expr_names (pm_expr pm e) = pm_name pm <$> expr_names e.
  Proof.
    induction e using Expr_ind' with
      (Q := λ p, (∀ f, f ∈ pat_calls p → pv pm f = f) → pat_names (pm_pat pm p) = pm_name pm <$> pat_names p);
      simpl; intros Hc.
    - apply val_names_pm.
    - rewrite (mjoin_fmap_names loc_names loc_names (pm_loc pm)) by done.
      rewrite (mjoin_fmap_names val_names val_names (pm_val pm)) by apply val_names_pm.
      rewrite ?fmap_cons, ?fmap_app. simpl. rewrite (Hc f); [|by left]. by rewrite ?fmap_app.
    - rewrite (mjoin_fmap_names val_names val_names (pm_val pm)) by apply val_names_pm.
      by rewrite ?fmap_app.
    - rewrite !fmap_app, IHe1, IHe2; [done| |]; intros f Hf; apply Hc; set_solver.
    - rewrite !fmap_app, IHe, locexpr_names_pm; [done|]. intros f Hf. by apply Hc.
    - rewrite IHe; [done|]. intros f Hf. by apply Hc.
    - rewrite fmap_app, val_names_pm. f_equal. revert Hc. induction H as [|p pats Hp _ IHp]; intros Hc; [done|].
      cbn [List.map]. simpl. rewrite fmap_app, Hp, IHp; [done| |]; intros f Hf; apply Hc; simpl; set_solver.
    - rewrite fmap_app, IHe; [|done]. f_equal. apply mjoin_fmap_names. intros [x t]. done.
  Qed.

  (** Without the condition the occurrence lists differ: a call to [f] with
      [pv f ≠ f] keeps the name [f], while the permuted occurrence is
      [pv f]. *)
  Lemma expr_names_call_pm f locs args :
    pv pm f ≠ f → expr_names (pm_expr pm (EApp f locs args)) ≠ pm_name pm <$> expr_names (EApp f locs args).
  Proof. intros Hf. simpl. intros [= Heq _]. by apply Hf. Qed.
End fun_names.
