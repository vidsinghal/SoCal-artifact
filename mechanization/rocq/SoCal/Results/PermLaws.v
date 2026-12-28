(** * Laws of the name-permutation action (def:name-permutation)

    For a permutation [pm] with inverse [perm_inv pm]:
    - injectivity of each bijection and of the actions built from them;
    - exact lookup laws for every name-keyed map, at an image key and at an
      arbitrary target key (read through the inverse), and membership laws
      for location sets;
    - the round trips [pm⁻¹ (pm x) = x], the identity and the composition
      laws: by Leibniz equality for syntax, finite maps and finite sets
      (canonical [gmap]/[gset]), and pointwise ([FamEq], [AEnvEq],
      [AlCtxEq], [JudgEq], [RuleEq], [LabelEq], tree equivalence) wherever an
      allocation family, a function, is inside. No function is compared by
      equality;
    - the operations the typing rules read: map insertion and deletion,
      [bind_vars], [bind_locs], set union, singleton, filter, observation,
      undefinedness of an observation, the five allocation operations, the
      region-typing reads, name occurrences and freshness, field links,
      sources, field chains and chain roots. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Results.Syntax
  Names Results.Names Envs Results.Envs Decide Deriv Results.Deriv Chains Typing Results.Typing Admission
  Results.OutputAtoms Results.Coherent Perm.

(** ** Injectivity *)

#[global] Instance pv_inj pm : Inj (=) (=) (pv pm).
Proof. intros x y H. by rewrite <-(pv_inv_l pm x), H, pv_inv_l. Qed.
#[global] Instance pa_inj pm : Inj (=) (=) (pa pm).
Proof. intros x y H. by rewrite <-(pa_inv_l pm x), H, pa_inv_l. Qed.
#[global] Instance pr_inj pm : Inj (=) (=) (pr pm).
Proof. intros x y H. by rewrite <-(pr_inv_l pm x), H, pr_inv_l. Qed.

Lemma perm_inv_inv pm : perm_inv (perm_inv pm) = pm.
Proof. by destruct pm. Qed.

(** The three bijections are surjective: every target name is the image of
    its inverse image. *)
Lemma pv_surj pm y : ∃ x, pv pm x = y.
Proof. exists (pv_inv pm y). apply pv_inv_r. Qed.
Lemma pa_surj pm y : ∃ x, pa pm x = y.
Proof. exists (pa_inv pm y). apply pa_inv_r. Qed.
Lemma pr_surj pm y : ∃ x, pr pm x = y.
Proof. exists (pr_inv pm y). apply pr_inv_r. Qed.

(** [perm_of_bij] is the given bijections. *)
Lemma perm_of_bij_spec fv fa fr Hv Hvs Ha Has Hr Hrs :
  let pm := perm_of_bij fv fa fr Hv Hvs Ha Has Hr Hrs in pv pm = fv ∧ pa pm = fa ∧ pr pm = fr.
Proof. done. Qed.

(** ** Finite maps under an injective key map with an inverse *)

Section kmap_inv.
  Context `{Countable K} (f g : K → K) (Hgf : ∀ k, g (f k) = k) (Hfg : ∀ k, f (g k) = k).

  Local Instance kinj : Inj (=) (=) f.
  Proof. intros x y Hxy. by rewrite <-(Hgf x), Hxy, Hgf. Qed.

  Lemma lookup_kmap_inv {A} (m : gmap K A) k : (kmap f m : gmap K A) !! k = m !! g k.
  Proof. rewrite <-(Hfg k) at 1. apply lookup_kmap, kinj. Qed.
End kmap_inv.

Lemma kmap_compose `{Countable K} {A} (f g : K → K) `{!Inj (=) (=) f, !Inj (=) (=) g} (m : gmap K A) :
  (kmap (f ∘ g) m : gmap K A) = kmap f (kmap g m : gmap K A).
Proof.
  apply map_eq. intros k. apply option_eq. intros x. rewrite (lookup_kmap_Some (f ∘ g)).
  setoid_rewrite (lookup_kmap_Some f). setoid_rewrite (lookup_kmap_Some g). naive_solver.
Qed.

Lemma kmap_id `{Countable K} {A} (m : gmap K A) : (kmap id m : gmap K A) = m.
Proof. apply map_eq. intros k. change k with (id k) at 1. by rewrite (lookup_kmap id). Qed.

Lemma kmap_ext `{Countable K} {A} (f g : K → K) `{!Inj (=) (=) f, !Inj (=) (=) g} (m : gmap K A) :
  (∀ k, f k = g k) → (kmap f m : gmap K A) = kmap g m.
Proof.
  intros Hfg. apply map_eq. intros k. apply option_eq. intros x. rewrite (lookup_kmap_Some f), (lookup_kmap_Some g).
  split; intros (i & -> & Hi); exists i; by rewrite Hfg.
Qed.

Lemma kmap_list_to_map `{Countable K} {A} (f : K → K) `{!Inj (=) (=) f} (l : list (K * A)) :
  (kmap f (list_to_map l : gmap K A) : gmap K A) = list_to_map (prod_map f id <$> l).
Proof.
  induction l as [|[k x] l IH]; simpl; [apply kmap_empty|]. rewrite kmap_insert, IH; try apply _; done.
Qed.

Section laws.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  (** ** Positions, locations, located types *)

  Lemma pm_pos_inv ρ : pm_pos pm' (pm_pos pm ρ) = ρ.
  Proof. destruct ρ. unfold pm_pos. simpl. by rewrite pr_inv_l. Qed.
  Lemma pm_pos_inv_r ρ : pm_pos pm (pm_pos pm' ρ) = ρ.
  Proof. destruct ρ. unfold pm_pos. simpl. by rewrite pr_inv_r. Qed.
  Lemma pm_loc_inv l : pm_loc pm' (pm_loc pm l) = l.
  Proof. destruct l. unfold pm_loc. simpl. by rewrite pa_inv_l, pm_pos_inv. Qed.
  Lemma pm_loc_inv_r l : pm_loc pm (pm_loc pm' l) = l.
  Proof. destruct l. unfold pm_loc. simpl. by rewrite pa_inv_r, pm_pos_inv_r. Qed.

  #[global] Instance pm_pos_inj : Inj (=) (=) (pm_pos pm).
  Proof. intros a b H. by rewrite <-(pm_pos_inv a), H, pm_pos_inv. Qed.
  #[global] Instance pm_loc_inj : Inj (=) (=) (pm_loc pm).
  Proof. intros a b H. by rewrite <-(pm_loc_inv a), H, pm_loc_inv. Qed.

  Lemma pm_loc_eq_iff l l' : pm_loc pm l = l' ↔ l = pm_loc pm' l'.
  Proof. split; [intros <-; by rewrite pm_loc_inv|intros ->; by rewrite pm_loc_inv_r]. Qed.

  Lemma pm_loc_MkLoc a ρ : pm_loc pm (MkLoc a ρ) = MkLoc (pa pm a) (pm_pos pm ρ).
  Proof. done. Qed.

  Lemma pm_pos_extend ρ q : pm_pos pm (pos_extend ρ q) = pos_extend (pm_pos pm ρ) q.
  Proof. done. Qed.

  (** Every location is an image (surjectivity), so a statement for all
      locations is one for all images. *)
  Lemma forall_pm_loc (P : Loc → Prop) : (∀ y, P (pm_loc pm y)) → ∀ x, P x.
  Proof. intros H x. rewrite <-(pm_loc_inv_r x). apply H. Qed.

  Lemma pm_lty_inv t : pm_lty pm' (pm_lty pm t) = t.
  Proof. destruct t. unfold pm_lty. simpl. by rewrite pm_loc_inv. Qed.
  #[global] Instance pm_lty_inj : Inj (=) (=) (pm_lty pm).
  Proof. intros a b H. by rewrite <-(pm_lty_inv a), H, pm_lty_inv. Qed.

  Lemma pm_le_inv le : pm_le pm' (pm_le pm le) = le.
  Proof. destruct le; simpl; by rewrite ?pr_inv_l, ?pm_loc_inv, ?pm_lty_inv. Qed.
  Lemma pm_val_inv v : pm_val pm' (pm_val pm v) = v.
  Proof. destruct v; simpl; by rewrite ?pv_inv_l, ?pm_loc_inv. Qed.
  Lemma pm_binder_inv b : pm_binder pm' (pm_binder pm b) = b.
  Proof. destruct b. unfold pm_binder. simpl. by rewrite pv_inv_l, pm_lty_inv. Qed.
  Lemma pm_name_inv n : pm_name pm' (pm_name pm n) = n.
  Proof. destruct n; simpl; by rewrite ?pv_inv_l, ?pa_inv_l, ?pr_inv_l. Qed.
  Lemma pm_name_inv_r n : pm_name pm (pm_name pm' n) = n.
  Proof. destruct n; simpl; by rewrite ?pv_inv_r, ?pa_inv_r, ?pr_inv_r. Qed.
  Lemma pm_obs_inv o : pm_obs pm' (pm_obs pm o) = o.
  Proof. destruct o; simpl; by rewrite ?pm_loc_inv. Qed.
  #[global] Instance pm_obs_inj : Inj (=) (=) (pm_obs pm).
  Proof. intros a b H. by rewrite <-(pm_obs_inv a), H, pm_obs_inv. Qed.
  #[global] Instance pm_name_inj : Inj (=) (=) (pm_name pm).
  Proof. intros a b H. by rewrite <-(pm_name_inv a), H, pm_name_inv. Qed.

  Local Lemma fmap_inv {A} (h h' : A → A) (Hh : ∀ x, h' (h x) = x) (l : list A) : h' <$> (h <$> l) = l.
  Proof. induction l as [|x l IH]; [done|]. by rewrite !fmap_cons, Hh, IH. Qed.

  Lemma pm_expr_inv e : pm_expr pm' (pm_expr pm e) = e
  with pm_pat_inv p : pm_pat pm' (pm_pat pm p) = p.
  Proof.
    - destruct e as [v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]; simpl.
      + by rewrite pm_val_inv.
      + by rewrite (fmap_inv _ _ pm_loc_inv), (fmap_inv _ _ pm_val_inv).
      + by rewrite pm_loc_inv, (fmap_inv _ _ pm_val_inv).
      + by rewrite pv_inv_l, pm_lty_inv, !pm_expr_inv.
      + by rewrite pm_loc_inv, pm_le_inv, pm_expr_inv.
      + by rewrite pr_inv_l, pm_expr_inv.
      + rewrite pm_val_inv. f_equal. induction pats as [|p pats IH]; [done|]. simpl. by rewrite pm_pat_inv, IH.
    - destruct p as [K bs e0]. simpl. by rewrite (fmap_inv _ _ pm_binder_inv), pm_expr_inv.
  Qed.

  Lemma pm_scheme_inv ts : pm_scheme pm' (pm_scheme pm ts) = ts.
  Proof.
    destruct ts as [q args res]. unfold pm_scheme. simpl. rewrite (fmap_inv _ _ pm_lty_inv), pm_lty_inv. f_equal.
    apply fmap_inv. intros [a R]. simpl. by rewrite pa_inv_l, pr_inv_l.
  Qed.
  Lemma pm_fd_inv fd : pm_fd pm' (pm_fd pm fd) = fd.
  Proof.
    destruct fd. unfold pm_fd. simpl. by rewrite pm_scheme_inv, (fmap_inv _ _ (pv_inv_l pm)), pm_expr_inv.
  Qed.
  Lemma pm_funs_inv FD : pm_funs pm' (pm_funs pm FD) = FD.
  Proof. apply fmap_inv, pm_fd_inv. Qed.
  Lemma pm_top_inv P : pm_top pm' (pm_top pm P) = P.
  Proof. destruct P. unfold pm_top. simpl. by rewrite pm_funs_inv, pm_expr_inv. Qed.
  Lemma pm_boot_inv b : pm_boot pm' (pm_boot pm b) = b.
  Proof. destruct b. unfold pm_boot. simpl. by rewrite pr_inv_l, pa_inv_l. Qed.
  Lemma pm_supply_inv sup : pm_supply pm' (pm_supply pm sup) = sup.
  Proof. apply fmap_inv, pm_name_inv. Qed.
  Lemma pm_store_inv S : pm_store pm' (pm_store pm S) = S.
  Proof. apply fmap_inv. intros [[ρ i] K]. unfold pm_event, pm_addr. simpl. by rewrite pm_pos_inv. Qed.

  #[global] Instance pm_fd_inj : Inj (=) (=) (pm_fd pm).
  Proof. intros a b H. by rewrite <-(pm_fd_inv a), H, pm_fd_inv. Qed.
  #[global] Instance pm_expr_inj : Inj (=) (=) (pm_expr pm).
  Proof. intros a b H. by rewrite <-(pm_expr_inv a), H, pm_expr_inv. Qed.

  (** ** Families, states, observations *)

  Lemma pm_fam_inv F : FamEq (pm_fam pm' (pm_fam pm F)) F.
  Proof. intros q. unfold pm_fam. destruct (F q); simpl; by rewrite ?pa_inv_l. Qed.

  (** Undefinedness is kept: a family is undefined at a path exactly where
      its image is. *)
  Lemma pm_fam_None F q : pm_fam pm F q = None ↔ F q = None.
  Proof. unfold pm_fam. by rewrite fmap_None. Qed.
  Lemma pm_fam_Some F q L : pm_fam pm F q = Some L ↔ F q = Some (pa pm' L).
  Proof.
    unfold pm_fam. rewrite fmap_Some. split.
    - intros (L0 & -> & ->). simpl. by rewrite pa_inv_l.
    - intros H. exists (pa_inv pm L). simpl. by rewrite pa_inv_r.
  Qed.

  Lemma pm_fam_proper F G : FamEq F G → FamEq (pm_fam pm F) (pm_fam pm G).
  Proof. intros H q. unfold pm_fam. by rewrite H. Qed.

  Lemma pm_state_inv s : AStateEq (pm_state pm' (pm_state pm s)) s.
  Proof. destruct s; simpl; [done|apply pm_fam_inv]. Qed.

  Lemma pm_state_proper s1 s2 : AStateEq s1 s2 → AStateEq (pm_state pm s1) (pm_state pm s2).
  Proof. destruct s1, s2; simpl; try done. apply pm_fam_proper. Qed.

  (** ** Lookup laws: at an image key, and at any key through the inverse *)

  Lemma lookup_pm_theta Θ R : pm_theta pm Θ !! pr pm R = Θ !! R.
  Proof. apply lookup_kmap, _. Qed.
  Lemma lookup_pm_theta' Θ R : pm_theta pm Θ !! R = Θ !! pr_inv pm R.
  Proof. apply (lookup_kmap_inv _ _ (pr_inv_l pm) (pr_inv_r pm)). Qed.

  Lemma lookup_pm_tenv Γ x : pm_tenv pm Γ !! pv pm x = pm_lty pm <$> Γ !! x.
  Proof. unfold pm_tenv. rewrite lookup_kmap, lookup_fmap; try apply _; done. Qed.
  Lemma lookup_pm_tenv' Γ x : pm_tenv pm Γ !! x = pm_lty pm <$> Γ !! pv_inv pm x.
  Proof. unfold pm_tenv. rewrite (lookup_kmap_inv _ _ (pv_inv_l pm) (pv_inv_r pm)). apply lookup_fmap. Qed.

  Lemma lookup_pm_cenv C l : pm_cenv pm C !! pm_loc pm l = pm_le pm <$> C !! l.
  Proof. unfold pm_cenv. rewrite lookup_kmap, lookup_fmap; try apply _; done. Qed.
  Lemma lookup_pm_cenv' C l : pm_cenv pm C !! l = pm_le pm <$> C !! pm_loc pm' l.
  Proof. unfold pm_cenv. rewrite (lookup_kmap_inv _ _ pm_loc_inv pm_loc_inv_r). apply lookup_fmap. Qed.

  Lemma lookup_pm_aenv A R : pm_aenv pm A !! pr pm R = pm_state pm <$> A !! R.
  Proof. unfold pm_aenv. rewrite lookup_kmap, lookup_fmap; try apply _; done. Qed.
  Lemma lookup_pm_aenv' A R : pm_aenv pm A !! R = pm_state pm <$> A !! pr_inv pm R.
  Proof. unfold pm_aenv. rewrite (lookup_kmap_inv _ _ (pr_inv_l pm) (pr_inv_r pm)). apply lookup_fmap. Qed.

  Lemma lookup_pm_menv M l : pm_menv pm M !! pm_loc pm l = M !! l.
  Proof. apply lookup_kmap, _. Qed.
  Lemma lookup_pm_menv' M l : pm_menv pm M !! l = M !! pm_loc pm' l.
  Proof. apply (lookup_kmap_inv _ _ pm_loc_inv pm_loc_inv_r). Qed.

  Lemma elem_of_pm_locset X x : x ∈ pm_locset pm X ↔ pm_loc pm' x ∈ X.
  Proof.
    unfold pm_locset. rewrite elem_of_map. split.
    - intros (y & -> & Hy). by rewrite pm_loc_inv.
    - intros H. exists (pm_loc pm' x). by rewrite pm_loc_inv_r.
  Qed.
  Lemma pm_locset_bij X l : pm_loc pm l ∈ pm_locset pm X ↔ l ∈ X.
  Proof. by rewrite elem_of_pm_locset, pm_loc_inv. Qed.
  Lemma pm_locset_nin l X : l ∉ X → pm_loc pm l ∉ pm_locset pm X.
  Proof. by rewrite pm_locset_bij. Qed.
  Lemma MkLoc_pm_locset a ρ X : MkLoc a (pm_pos pm ρ) ∈ pm_locset pm X ↔ MkLoc (pa_inv pm a) ρ ∈ X.
  Proof. rewrite elem_of_pm_locset. unfold pm_loc. simpl. by rewrite pm_pos_inv. Qed.

  (** ** Map and set operations *)

  Lemma pm_theta_insert Θ R τ : pm_theta pm (<[R := τ]> Θ) = <[pr pm R := τ]> (pm_theta pm Θ).
  Proof. apply kmap_insert, _. Qed.
  Lemma pm_tenv_insert Γ x t : pm_tenv pm (<[x := t]> Γ) = <[pv pm x := pm_lty pm t]> (pm_tenv pm Γ).
  Proof. unfold pm_tenv. rewrite fmap_insert, kmap_insert; try apply _; done. Qed.
  Lemma pm_cenv_insert C l le : pm_cenv pm (<[l := le]> C) = <[pm_loc pm l := pm_le pm le]> (pm_cenv pm C).
  Proof. unfold pm_cenv. rewrite fmap_insert, kmap_insert; try apply _; done. Qed.
  Lemma pm_aenv_insert A R s : pm_aenv pm (<[R := s]> A) = <[pr pm R := pm_state pm s]> (pm_aenv pm A).
  Proof. unfold pm_aenv. rewrite fmap_insert, kmap_insert; try apply _; done. Qed.
  Lemma pm_aenv_delete A R : pm_aenv pm (delete R A) = delete (pr pm R) (pm_aenv pm A).
  Proof. unfold pm_aenv. rewrite fmap_delete, kmap_delete; try apply _; done. Qed.
  Lemma pm_aenv_singleton R s : pm_aenv pm {[R := s]} = {[pr pm R := pm_state pm s]}.
  Proof. unfold pm_aenv. rewrite map_fmap_singleton, kmap_singleton; try apply _; done. Qed.
  Lemma pm_cenv_singleton l le : pm_cenv pm {[l := le]} = {[pm_loc pm l := pm_le pm le]}.
  Proof. unfold pm_cenv. rewrite map_fmap_singleton, kmap_singleton; try apply _; done. Qed.
  Lemma pm_tenv_empty : pm_tenv pm ∅ = ∅.
  Proof. unfold pm_tenv. rewrite fmap_empty, kmap_empty; try apply _; done. Qed.
  Lemma pm_locset_empty : pm_locset pm ∅ = ∅.
  Proof. apply set_eq. intros x. rewrite elem_of_pm_locset. set_solver. Qed.
  Lemma pm_cenv_empty : pm_cenv pm ∅ = ∅.
  Proof. unfold pm_cenv. rewrite fmap_empty, kmap_empty; try apply _; done. Qed.

  Lemma pm_locset_union X Y : pm_locset pm (X ∪ Y) = pm_locset pm X ∪ pm_locset pm Y.
  Proof. apply set_map_union_L. Qed.
  Lemma pm_locset_singleton l : pm_locset pm {[l]} = {[pm_loc pm l]}.
  Proof. apply set_map_singleton_L. Qed.
  Lemma pm_locset_filter (P Q : Loc → Prop) `{∀ x, Decision (P x), ∀ x, Decision (Q x)} X :
    (∀ l, Q (pm_loc pm l) ↔ P l) → pm_locset pm (filter P X) = filter Q (pm_locset pm X).
  Proof.
    intros HP. apply set_eq. intros x. rewrite elem_of_filter, !elem_of_pm_locset, elem_of_filter.
    rewrite <-(HP (pm_loc pm' x)), pm_loc_inv_r. done.
  Qed.
  Lemma pm_locset_list_to_set (ls : list Loc) : pm_locset pm (list_to_set ls) = list_to_set (pm_loc pm <$> ls).
  Proof.
    apply set_eq. intros x. rewrite elem_of_pm_locset, !elem_of_list_to_set, elem_of_list_fmap. split.
    - intros H. exists (pm_loc pm' x). by rewrite pm_loc_inv_r.
    - intros (y & -> & Hy). by rewrite pm_loc_inv.
  Qed.

  Lemma pm_bind_vars Γ bs : pm_tenv pm (bind_vars Γ bs) = bind_vars (pm_tenv pm Γ) (pm_binder pm <$> bs).
  Proof.
    unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ; simpl; [done|].
    rewrite IH, pm_tenv_insert. done.
  Qed.

  Lemma pm_bind_locs Σ bs : pm_locset pm (bind_locs Σ bs) = bind_locs (pm_locset pm Σ) (pm_binder pm <$> bs).
  Proof.
    unfold bind_locs. rewrite pm_locset_union, pm_locset_list_to_set. f_equal. f_equal.
    rewrite <-!list_fmap_compose. apply list_fmap_ext. done.
  Qed.

  (** A declaration's parameter environment and argument set. *)
  Lemma pm_tenv_list_to_map (xs : list Var) (ts : list LTy) :
    pm_tenv pm (list_to_map (zip xs ts)) = list_to_map (zip (pv pm <$> xs) (pm_lty pm <$> ts)).
  Proof.
    unfold pm_tenv. revert ts. induction xs as [|x xs IH]; intros [|t ts]; simpl;
      rewrite ?fmap_empty, ?kmap_empty; try done.
    rewrite fmap_insert, kmap_insert, IH; try apply _; done.
  Qed.

  Lemma pm_fun_ctx fd : fun_ctx (pm_fd pm fd) = pm_tyctx pm (fun_ctx fd).
  Proof.
    unfold fun_ctx, pm_tyctx. simpl. rewrite pm_tenv_list_to_map, pm_locset_list_to_set, ?pm_cenv_empty.
    f_equal. f_equal. rewrite <-!list_fmap_compose. by apply list_fmap_ext.
  Qed.

  (** ** Allocation environments: equivalence, the region-typing reads,
      observations and the five operations *)

  Lemma pm_aenv_proper A1 A2 : AEnvEq A1 A2 → AEnvEq (pm_aenv pm A1) (pm_aenv pm A2).
  Proof.
    intros H R. rewrite !lookup_pm_aenv'. specialize (H (pr_inv pm R)).
    destruct (A1 !! _) as [s1|], (A2 !! _) as [s2|]; simpl in *; try done. by apply pm_state_proper.
  Qed.

  Lemma pm_alctx_proper Ω1 Ω2 : AlCtxEq Ω1 Ω2 → AlCtxEq (pm_alctx pm Ω1) (pm_alctx pm Ω2).
  Proof.
    destruct Ω1 as [A1 N1 U1], Ω2 as [A2 N2 U2]. intros (HA & HN & HU). simpl in *. subst.
    refine (conj _ (conj eq_refl eq_refl)). by apply pm_aenv_proper.
  Qed.

  Section reads.
    Context (DD : Decls) (Θ : Theta).
    Local Notation Θ' := (pm_theta pm Θ).

    Lemma TyAt_pm ρ τ : TyAt DD Θ' (pm_pos pm ρ) τ ↔ TyAt DD Θ ρ τ.
    Proof. unfold TyAt. simpl. by rewrite lookup_pm_theta. Qed.
    Lemma PathsAt_pm ρ q : PathsAt DD Θ' (pm_pos pm ρ) q ↔ PathsAt DD Θ ρ q.
    Proof. unfold PathsAt. by setoid_rewrite TyAt_pm. Qed.
    Lemma DescAt_pm ρ q : DescAt DD Θ' (pm_pos pm ρ) q ↔ DescAt DD Θ ρ q.
    Proof. unfold DescAt. simpl. by rewrite lookup_pm_theta. Qed.
    Lemma PathsReg_pm R q : PathsReg DD Θ' (pr pm R) q ↔ PathsReg DD Θ R q.
    Proof. unfold PathsReg. by rewrite lookup_pm_theta. Qed.

    Lemma pm_fam_const τ L : FamEq (pm_fam pm (fam_const DD τ L)) (fam_const DD τ (pa pm L)).
    Proof. intros q. unfold pm_fam, fam_const. by destruct (decide _). Qed.
    Lemma pm_fam_point F q L : FamEq (pm_fam pm (fam_point F q L)) (fam_point (pm_fam pm F) q (pa pm L)).
    Proof. intros q'. unfold pm_fam, fam_point. by destruct (decide _). Qed.
    Lemma pm_fam_desc τR q L F : FamEq (pm_fam pm (fam_desc DD τR q L F)) (fam_desc DD τR q (pa pm L) (pm_fam pm F)).
    Proof. intros q'. unfold pm_fam, fam_desc. by destruct (decide _). Qed.

    (** Observation, computed: exactly the image, defined exactly where the
        original is. *)
    Lemma observe_pm A R q : observe DD Θ' (pm_aenv pm A) (pr pm R) q = pm_obs pm <$> observe DD Θ A R q.
    Proof.
      unfold observe. rewrite lookup_pm_theta. destruct (Θ !! R) as [τR|]; simpl; [|done].
      destruct (decide (PathOf DD τR q)); [|done]. rewrite lookup_pm_aenv.
      destruct (A !! R) as [[|F]|]; simpl; try done. unfold pm_fam. by destruct (F q).
    Qed.

    Lemma Observe_pm A R q o : Observe DD Θ' (pm_aenv pm A) (pr pm R) q (pm_obs pm o) ↔ Observe DD Θ A R q o.
    Proof.
      rewrite <-!observe_spec, observe_pm. destruct (observe DD Θ A R q) as [o'|]; simpl; [|done].
      split; [|by intros [= ->]]. intros [= Ho]. f_equal. by apply (inj (pm_obs pm)) in Ho.
    Qed.

    Lemma ObsAt_pm A ρ o : ObsAt DD Θ' (pm_aenv pm A) (pm_pos pm ρ) (pm_obs pm o) ↔ ObsAt DD Θ A ρ o.
    Proof. apply Observe_pm. Qed.

    Lemma a_start_pm A R L A1 :
      opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) →
      opt_rel AEnvEq (a_start DD Θ' (pm_aenv pm A) (pr pm R) (pa pm L)) (Some (pm_aenv pm A1)).
    Proof.
      destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_start_Some in E as (τR & HR & ->).
      assert (E' : a_start DD Θ' (pm_aenv pm A) (pr pm R) (pa pm L) =
        Some (<[pr pm R := Started (fam_const DD τR (pa pm L))]> (pm_aenv pm A)))
        by (apply a_start_Some; exists τR; by rewrite lookup_pm_theta).
      rewrite E'. simpl. rewrite <-(pm_aenv_proper _ _ Heq), pm_aenv_insert. simpl.
      apply AEnvEq_insert; [reflexivity|]. simpl. symmetry. apply pm_fam_const.
    Qed.

    Lemma a_point_pm A R q L A1 :
      opt_rel AEnvEq (a_point DD Θ A R q L) (Some A1) →
      opt_rel AEnvEq (a_point DD Θ' (pm_aenv pm A) (pr pm R) q (pa pm L)) (Some (pm_aenv pm A1)).
    Proof.
      destruct (a_point DD Θ A R q L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_point_Some in E as (τR & F & HR & Hp & HA & ->).
      assert (E' : a_point DD Θ' (pm_aenv pm A) (pr pm R) q (pa pm L) =
        Some (<[pr pm R := Started (fam_point (pm_fam pm F) q (pa pm L))]> (pm_aenv pm A))).
      { apply a_point_Some. exists τR, (pm_fam pm F). rewrite lookup_pm_theta, lookup_pm_aenv, HA. done. }
      rewrite E'. simpl. rewrite <-(pm_aenv_proper _ _ Heq), pm_aenv_insert. simpl.
      apply AEnvEq_insert; [reflexivity|]. simpl. symmetry. apply pm_fam_point.
    Qed.

    Lemma a_desc_pm A R q L A1 :
      opt_rel AEnvEq (a_desc DD Θ A R q L) (Some A1) →
      opt_rel AEnvEq (a_desc DD Θ' (pm_aenv pm A) (pr pm R) q (pa pm L)) (Some (pm_aenv pm A1)).
    Proof.
      destruct (a_desc DD Θ A R q L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_desc_Some in E as (τR & F & HR & Hp & HA & ->).
      assert (E' : a_desc DD Θ' (pm_aenv pm A) (pr pm R) q (pa pm L) =
        Some (<[pr pm R := Started (fam_desc DD τR q (pa pm L) (pm_fam pm F))]> (pm_aenv pm A))).
      { apply a_desc_Some. exists τR, (pm_fam pm F). rewrite lookup_pm_theta, lookup_pm_aenv, HA. done. }
      rewrite E'. simpl. rewrite <-(pm_aenv_proper _ _ Heq), pm_aenv_insert. simpl.
      apply AEnvEq_insert; [reflexivity|]. simpl. symmetry. apply pm_fam_desc.
    Qed.

    Lemma StartedOnly_pm R L A : StartedOnly DD Θ R L A → StartedOnly DD Θ' (pr pm R) (pa pm L) (pm_aenv pm A).
    Proof.
      intros (τR & HR & HA). exists τR. rewrite lookup_pm_theta. split; [done|].
      rewrite (pm_aenv_proper _ _ HA), pm_aenv_singleton. simpl.
      intros R'. destruct (decide (R' = pr pm R)) as [->|Hne]; [rewrite !lookup_singleton; apply pm_fam_const|].
      by rewrite !lookup_singleton_ne.
    Qed.

    Lemma SeedSet_pm R L X : SeedSet DD Θ R L X → SeedSet DD Θ' (pr pm R) (pa pm L) (pm_locset pm X).
    Proof.
      intros HX. unfold SeedSet. apply forall_pm_loc. intros y. rewrite pm_locset_bij, (HX y). split.
      - intros (q & Hq & ->). exists q. by rewrite PathsReg_pm.
      - intros (q & Hq & Hy). exists q. rewrite PathsReg_pm in Hq. split; [done|].
        apply (inj (pm_loc pm)). by rewrite Hy.
    Qed.
  End reads.

  Lemma a_insert_pm A R A1 :
    opt_rel AEnvEq (a_insert A R) (Some A1) → opt_rel AEnvEq (a_insert (pm_aenv pm A) (pr pm R)) (Some (pm_aenv pm A1)).
  Proof.
    destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl. intros Heq.
    apply a_insert_Some in E as [HN ->].
    assert (E' : a_insert (pm_aenv pm A) (pr pm R) = Some (<[pr pm R := Unstarted]> (pm_aenv pm A)))
      by (apply a_insert_Some; by rewrite lookup_pm_aenv, HN).
    rewrite E'. simpl. rewrite <-(pm_aenv_proper _ _ Heq), pm_aenv_insert. reflexivity.
  Qed.

  Lemma a_remove_pm A R : pm_aenv pm (a_remove A R) = a_remove (pm_aenv pm A) (pr pm R).
  Proof. apply pm_aenv_delete. Qed.

  (** ** Names and freshness *)

  Lemma elem_of_pm_names n (ns : list Name) : n ∈ pm_name pm <$> ns ↔ pm_name pm' n ∈ ns.
  Proof.
    rewrite elem_of_list_fmap. split.
    - intros (m & -> & Hm). by rewrite pm_name_inv.
    - intros H. exists (pm_name pm' n). by rewrite pm_name_inv_r.
  Qed.

  Lemma loc_names_pm l : loc_names (pm_loc pm l) = pm_name pm <$> loc_names l.
  Proof. done. Qed.
  Lemma lty_names_pm t : lty_names (pm_lty pm t) = pm_name pm <$> lty_names t.
  Proof. done. Qed.
  Lemma locexpr_names_pm le : locexpr_names (pm_le pm le) = pm_name pm <$> locexpr_names le.
  Proof. by destruct le. Qed.

  Lemma tenv_names_pm Γ n : n ∈ tenv_names (pm_tenv pm Γ) ↔ pm_name pm' n ∈ tenv_names Γ.
  Proof.
    rewrite !elem_of_tenv_names. split.
    - intros (x & t & Hx & Hn). rewrite lookup_pm_tenv' in Hx.
      destruct (Γ !! pv_inv pm x) as [t0|] eqn:Hx0; simpl in Hx; [|done]. injection Hx as <-.
      exists (pv_inv pm x), t0. split; [done|].
      destruct Hn as [->|Hn]; [by left|right]. rewrite lty_names_pm in Hn. by apply elem_of_pm_names in Hn.
    - intros (x & t & Hx & Hn). exists (pv pm x), (pm_lty pm t). rewrite lookup_pm_tenv, Hx. split; [done|].
      destruct Hn as [Hn|Hn].
      + left. rewrite <-(pm_name_inv_r n), Hn. done.
      + right. rewrite lty_names_pm. by apply elem_of_pm_names.
  Qed.

  Lemma locset_names_pm X n : n ∈ locset_names (pm_locset pm X) ↔ pm_name pm' n ∈ locset_names X.
  Proof.
    rewrite !elem_of_locset_names. split.
    - intros (l & Hl & Hn). apply elem_of_pm_locset in Hl. exists (pm_loc pm' l). split; [done|].
      change (loc_names (pm_loc pm' l)) with (pm_name pm' <$> loc_names l). by apply elem_of_list_fmap_1.
    - intros (l & Hl & Hn). exists (pm_loc pm l). split; [by apply pm_locset_bij|].
      rewrite loc_names_pm. by apply elem_of_pm_names.
  Qed.

  Lemma cenv_names_pm C n : n ∈ cenv_names (pm_cenv pm C) ↔ pm_name pm' n ∈ cenv_names C.
  Proof.
    rewrite !elem_of_cenv_names. split.
    - intros (l & le & Hl & Hn). rewrite lookup_pm_cenv' in Hl.
      destruct (C !! pm_loc pm' l) as [le0|] eqn:Hl0; simpl in Hl; [|done]. injection Hl as <-.
      exists (pm_loc pm' l), le0. split; [done|]. rewrite locexpr_names_pm in Hn.
      destruct Hn as [Hn|Hn]; [left|right; by apply elem_of_pm_names in Hn].
      change (loc_names (pm_loc pm' l)) with (pm_name pm' <$> loc_names l). by apply elem_of_list_fmap_1.
    - intros (l & le & Hl & Hn). exists (pm_loc pm l), (pm_le pm le). rewrite lookup_pm_cenv, Hl. split; [done|].
      rewrite loc_names_pm, locexpr_names_pm. destruct Hn; [left|right]; by apply elem_of_pm_names.
  Qed.

  Lemma AEnvOcc_pm A n : AEnvOcc (pm_aenv pm A) n ↔ AEnvOcc A (pm_name pm' n).
  Proof.
    split.
    - intros (R & s & HR & Hn). rewrite lookup_pm_aenv' in HR.
      destruct (A !! pr_inv pm R) as [s0|] eqn:HR0; simpl in HR; [|done].
      injection HR as <-. exists (pr_inv pm R), s0. split; [done|]. destruct Hn as [->|Hn]; [by left|right].
      destruct s0 as [|F]; simpl in *; [done|]. destruct Hn as (q & L & HF & ->). unfold pm_fam in HF.
      destruct (F q) as [L0|] eqn:HF0; simpl in HF; [|done]. injection HF as <-. exists q, L0. simpl.
      by rewrite pa_inv_l.
    - intros (R & s & HR & Hn). exists (pr pm R), (pm_state pm s). rewrite lookup_pm_aenv, HR. split; [done|].
      destruct Hn as [Hn|Hn]; [left; rewrite <-(pm_name_inv_r n), Hn; done|right].
      destruct s as [|F]; simpl in *; [done|]. destruct Hn as (q & L & HF & Hn). exists q, (pa pm L).
      unfold pm_fam. rewrite HF. split; [done|]. by rewrite <-(pm_name_inv_r n), Hn.
  Qed.

  (** Freshness, both ways: injectivity carries it forward, and the
      inverse (surjectivity) carries it back. *)
  Lemma FreshCtx_pm a G Ω : FreshCtx (pm_name pm a) (pm_tyctx pm G) (pm_alctx pm Ω) ↔ FreshCtx a G Ω.
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U]. unfold FreshCtx, Fresh, AFresh. simpl.
    rewrite tenv_names_pm, locset_names_pm, cenv_names_pm, AEnvOcc_pm, !locset_names_pm, !pm_name_inv. done.
  Qed.

  (** ** Field links, sources, chains *)

  Lemma InFieldLinks_pm C l : InFieldLinks (pm_cenv pm C) (pm_loc pm l) ↔ InFieldLinks C l.
  Proof.
    unfold InFieldLinks. rewrite lookup_pm_cenv. split.
    - intros (l' & K & j & t & H). destruct (C !! l) as [[]|]; simpl in H; try discriminate. eauto.
    - intros (l' & K & j & t & ->). exists (pm_loc pm l'), K, j, (pm_lty pm t). done.
  Qed.

  Lemma le_source_pm le : le_source (pm_le pm le) = pm_loc pm <$> le_source le.
  Proof. by destruct le. Qed.

  Lemma InSources_pm C l : InSources (pm_cenv pm C) (pm_loc pm l) ↔ InSources C l.
  Proof.
    split.
    - intros (l1 & le & H & Hs). rewrite lookup_pm_cenv' in H.
      destruct (C !! pm_loc pm' l1) as [le0|] eqn:Hl; simpl in H; [|done].
      injection H as <-. exists (pm_loc pm' l1), le0. split; [done|]. rewrite le_source_pm in Hs.
      destruct (le_source le0) as [s0|]; simpl in Hs; [|done].
      assert (s0 = l) as -> by (apply (inj (pm_loc pm)); congruence). done.
    - intros (l1 & le & H & Hs). exists (pm_loc pm l1), (pm_le pm le). by rewrite lookup_pm_cenv, H, le_source_pm, Hs.
  Qed.

  Lemma FieldChain_pm DD C l0 K j l' :
    FieldChain DD C l0 K j l' → FieldChain DD (pm_cenv pm C) (pm_loc pm l0) K j (pm_loc pm l').
  Proof.
    intros (Hj & Hpos & Ls & Hlen & H0 & Hlast & Hlinks). split; [done|]. split; [simpl; by rewrite Hpos|].
    exists (pa pm <$> Ls). split_and!.
    - by rewrite length_fmap.
    - by rewrite list_lookup_fmap, H0.
    - by rewrite list_lookup_fmap, Hlast.
    - intros k Hk1 Hk2. destruct (Hlinks k Hk1 Hk2) as (ak & ak1 & τk & Hak & Hak1 & Htof & HC).
      exists (pa pm ak), (pa pm ak1), τk. rewrite !list_lookup_fmap, Hak, Hak1. split_and!; [done|done|done|].
      change (MkLoc (pa pm ak) (loc_pos (pm_loc pm l0))) with (pm_loc pm (MkLoc ak (loc_pos l0))).
      rewrite lookup_pm_cenv, HC. done.
  Qed.

  Lemma ChainRoot_pm C l r : ChainRoot C l r → ChainRoot (pm_cenv pm C) (pm_loc pm l) (pm_loc pm r).
  Proof.
    induction 1 as [l Hl|l l' K k t r HC Hpos _ IH].
    - constructor. by rewrite InFieldLinks_pm.
    - eapply (CR_step _ _ (pm_loc pm l') K k (pm_lty pm t)); [by rewrite lookup_pm_cenv, HC| |done].
      simpl. by rewrite Hpos.
  Qed.

End laws.

Section roundtrip.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  (** ** Contexts, judgments, rule data, labels and trees: round trips *)

  Lemma pm_theta_inv Θ : pm_theta pm' (pm_theta pm Θ) = Θ.
  Proof. apply map_eq. intros R. rewrite lookup_pm_theta'. simpl. apply lookup_pm_theta. Qed.
  Lemma pm_tenv_inv Γ : pm_tenv pm' (pm_tenv pm Γ) = Γ.
  Proof.
    apply map_eq. intros x. rewrite lookup_pm_tenv'. simpl. rewrite lookup_pm_tenv.
    destruct (Γ !! x); simpl; by rewrite ?pm_lty_inv.
  Qed.
  Lemma pm_cenv_inv C : pm_cenv pm' (pm_cenv pm C) = C.
  Proof.
    apply map_eq. intros l. rewrite lookup_pm_cenv', perm_inv_inv, lookup_pm_cenv.
    destruct (C !! l); simpl; by rewrite ?pm_le_inv.
  Qed.
  Lemma pm_menv_inv M : pm_menv pm' (pm_menv pm M) = M.
  Proof. apply map_eq. intros l. by rewrite lookup_pm_menv', perm_inv_inv, lookup_pm_menv. Qed.
  Lemma pm_locset_inv X : pm_locset pm' (pm_locset pm X) = X.
  Proof. apply set_eq. intros x. rewrite elem_of_pm_locset, perm_inv_inv. apply pm_locset_bij. Qed.
  Lemma pm_aenv_inv A : AEnvEq (pm_aenv pm' (pm_aenv pm A)) A.
  Proof.
    intros R. rewrite lookup_pm_aenv'. simpl. rewrite lookup_pm_aenv.
    destruct (A !! R) as [s|]; simpl; [apply pm_state_inv|done].
  Qed.

  Lemma pm_tyctx_inv G : pm_tyctx pm' (pm_tyctx pm G) = G.
  Proof. destruct G. unfold pm_tyctx. simpl. by rewrite pm_tenv_inv, pm_locset_inv, pm_cenv_inv. Qed.
  Lemma pm_alctx_inv Ω : AlCtxEq (pm_alctx pm' (pm_alctx pm Ω)) Ω.
  Proof. destruct Ω. split_and!; simpl; [apply pm_aenv_inv|apply pm_locset_inv|apply pm_locset_inv]. Qed.

  Lemma pm_judg_inv J : JudgEq (pm_judg pm' (pm_judg pm J)) J.
  Proof.
    destruct J as [[Θ G Ω e t Ω']|[Θ s G Ω p t Ω']|[Θ fd]|[Θ P t Ω']]; simpl; unfold pm_ej, pm_pj, pm_fj, pm_prj; simpl.
    - unfold EJEq. simpl. split_and!; [apply pm_theta_inv|apply pm_tyctx_inv|apply pm_alctx_inv|apply pm_expr_inv|
        apply pm_lty_inv|apply pm_alctx_inv].
    - unfold PJEq. simpl. split_and!; [apply pm_theta_inv|apply pm_lty_inv|apply pm_tyctx_inv|apply pm_alctx_inv|
        apply pm_pat_inv|apply pm_lty_inv|apply pm_alctx_inv].
    - by rewrite pm_theta_inv, pm_fd_inv.
    - unfold PrJEq. simpl. split_and!; [apply pm_theta_inv|apply pm_top_inv|apply pm_lty_inv|apply pm_alctx_inv].
  Qed.

  Lemma pm_rule_inv r : RuleEq (pm_rule pm' (pm_rule pm r)) r.
  Proof.
    destruct r; simpl; try done.
    - by rewrite pm_scheme_inv, (fmap_inv _ _ (pv_inv_l pm)), pm_expr_inv.
    - by rewrite !(fmap_inv _ _ (pa_inv_l pm)).
    - apply pm_alctx_inv.
    - by rewrite pm_lty_inv.
    - by rewrite pa_inv_l.
    - split; [apply pm_aenv_inv|apply pm_locset_inv].
    - by rewrite pm_locset_inv.
    - by rewrite pr_inv_l, pa_inv_l.
  Qed.

  Lemma pm_lab_inv lab : LabelEq (pm_lab pm' (pm_lab pm lab)) lab.
  Proof. split; [apply pm_rule_inv|apply pm_judg_inv]. Qed.

  (** The inverse undoes the tree action node for node: the same shape,
      equivalent labels everywhere. *)
  Lemma pm_tree_inv t : rtree_rel LabelEq (pm_tree pm' (pm_tree pm t)) t.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. unfold pm_tree. simpl. apply rtree_rel_node. split.
    - apply pm_lab_inv.
    - induction ks as [|k ks IHks]; simpl; constructor.
      + by apply Forall_inv in IH.
      + apply IHks. by apply Forall_inv_tail in IH.
  Qed.
End roundtrip.

(** ** Identity and composition *)

Section id_comp.
  Lemma pm_loc_id l : pm_loc perm_id l = l.
  Proof. by destruct l as [a [R q]]. Qed.
  Lemma pm_lty_id t : pm_lty perm_id t = t.
  Proof. destruct t. unfold pm_lty. by rewrite pm_loc_id. Qed.
  Lemma pm_le_id le : pm_le perm_id le = le.
  Proof. destruct le; simpl; by rewrite ?pm_loc_id, ?pm_lty_id. Qed.
  Lemma pm_val_id v : pm_val perm_id v = v.
  Proof. destruct v; simpl; by rewrite ?pm_loc_id. Qed.
  Lemma pm_binder_id b : pm_binder perm_id b = b.
  Proof. destruct b. unfold pm_binder. simpl. by rewrite pm_lty_id. Qed.

  Local Lemma fmap_id' {A} (h : A → A) (Hh : ∀ x, h x = x) (l : list A) : h <$> l = l.
  Proof. induction l as [|x l IH]; [done|]. by rewrite !fmap_cons, Hh, IH. Qed.

  Lemma pm_expr_id e : pm_expr perm_id e = e
  with pm_pat_id p : pm_pat perm_id p = p.
  Proof.
    - destruct e as [v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]; simpl.
      + by rewrite pm_val_id.
      + by rewrite (fmap_id' _ pm_loc_id), (fmap_id' _ pm_val_id).
      + by rewrite pm_loc_id, (fmap_id' _ pm_val_id).
      + by rewrite pm_lty_id, !pm_expr_id.
      + by rewrite pm_loc_id, pm_le_id, pm_expr_id.
      + by rewrite pm_expr_id.
      + rewrite pm_val_id. f_equal. induction pats as [|p pats IH]; [done|]. simpl. by rewrite pm_pat_id, IH.
    - destruct p as [K bs e0]. simpl. by rewrite (fmap_id' _ pm_binder_id), pm_expr_id.
  Qed.

  Lemma pm_fd_id fd : pm_fd perm_id fd = fd.
  Proof.
    destruct fd as [f [q args res] xs e]. unfold pm_fd, pm_scheme. simpl.
    rewrite (fmap_id' _ pm_lty_id), pm_lty_id, pm_expr_id, (fmap_id' (id : Var → Var)) by done.
    f_equal. f_equal. apply fmap_id'. by intros [].
  Qed.

  Lemma pm_theta_id Θ : pm_theta perm_id Θ = Θ.
  Proof. apply kmap_id. Qed.
  Lemma pm_tenv_id Γ : pm_tenv perm_id Γ = Γ.
  Proof. unfold pm_tenv. rewrite kmap_id. rewrite <-(map_fmap_id Γ) at 2. apply map_fmap_ext. intros. apply pm_lty_id. Qed.
  Lemma pm_cenv_id C : pm_cenv perm_id C = C.
  Proof.
    apply map_eq. intros l. rewrite <-(pm_loc_id l) at 1. rewrite lookup_pm_cenv.
    destruct (C !! l); simpl; by rewrite ?pm_le_id.
  Qed.
  Lemma pm_locset_id X : pm_locset perm_id X = X.
  Proof. apply set_eq. intros x. rewrite <-(pm_loc_id x) at 1. apply pm_locset_bij. Qed.
  Lemma pm_aenv_id A : AEnvEq (pm_aenv perm_id A) A.
  Proof.
    intros R. change R with (pr perm_id R) at 1. rewrite lookup_pm_aenv. destruct (A !! R) as [[|F]|]; simpl; try done.
    intros q. unfold pm_fam. by destruct (F q).
  Qed.

  Lemma pm_menv_id M : pm_menv perm_id M = M.
  Proof. apply map_eq. intros l. rewrite lookup_pm_menv'. simpl. by rewrite pm_loc_id. Qed.
  Lemma pm_store_id S : pm_store perm_id S = S.
  Proof.
    unfold pm_store. apply fmap_id'. intros [[[R qs] i] K]. done.
  Qed.
  Lemma pm_supply_id sup : pm_supply perm_id sup = sup.
  Proof. apply fmap_id'. by intros []. Qed.
  Lemma pm_boot_id b : pm_boot perm_id b = b.
  Proof. by destruct b. Qed.
  Lemma pm_fam_id F : FamEq (pm_fam perm_id F) F.
  Proof. intros q. unfold pm_fam. by destruct (F q). Qed.

  Context (p q : NamePerm).
  Local Notation pq := (perm_comp p q).

  Lemma pm_loc_comp l : pm_loc pq l = pm_loc p (pm_loc q l).
  Proof. done. Qed.
  Lemma pm_lty_comp t : pm_lty pq t = pm_lty p (pm_lty q t).
  Proof. done. Qed.
  Lemma pm_le_comp le : pm_le pq le = pm_le p (pm_le q le).
  Proof. by destruct le. Qed.
  Lemma pm_val_comp v : pm_val pq v = pm_val p (pm_val q v).
  Proof. by destruct v. Qed.

  Local Lemma fmap_comp_ext {A} (h h1 h2 : A → A) (Hh : ∀ x, h x = h1 (h2 x)) (l : list A) :
    h <$> l = h1 <$> (h2 <$> l).
  Proof. induction l as [|x l IH]; [done|]. by rewrite !fmap_cons, Hh, IH. Qed.

  Lemma pm_expr_comp e : pm_expr pq e = pm_expr p (pm_expr q e)
  with pm_pat_comp pt : pm_pat pq pt = pm_pat p (pm_pat q pt).
  Proof.
    - destruct e as [v|f locs args|K l args|x t e1 e2|l le e0|R τ e0|v pats]; simpl.
      + by rewrite pm_val_comp.
      + by rewrite (fmap_comp_ext _ _ _ pm_loc_comp), (fmap_comp_ext _ _ _ pm_val_comp).
      + by rewrite (fmap_comp_ext _ _ _ pm_val_comp).
      + by rewrite !pm_expr_comp.
      + by rewrite pm_le_comp, pm_expr_comp.
      + by rewrite pm_expr_comp.
      + rewrite pm_val_comp. f_equal. induction pats as [|pt pats IH]; [done|]. simpl. by rewrite pm_pat_comp, IH.
    - destruct pt as [K bs e0]. simpl. rewrite pm_expr_comp, (fmap_comp_ext (pm_binder pq) (pm_binder p) (pm_binder q)); [done|].
      by intros [].
  Qed.

  Lemma pm_fd_comp fd : pm_fd pq fd = pm_fd p (pm_fd q fd).
  Proof.
    destruct fd. unfold pm_fd, pm_scheme. simpl. rewrite pm_expr_comp, (fmap_comp_ext _ _ _ pm_lty_comp).
    rewrite (fmap_comp_ext (pv pq) (pv p) (pv q)) by done. f_equal. f_equal. by apply fmap_comp_ext.
  Qed.

  Lemma pm_theta_comp Θ : pm_theta pq Θ = pm_theta p (pm_theta q Θ).
  Proof. apply map_eq. intros R. by rewrite !lookup_pm_theta'. Qed.
  Lemma pm_tenv_comp Γ : pm_tenv pq Γ = pm_tenv p (pm_tenv q Γ).
  Proof.
    apply map_eq. intros x. rewrite !lookup_pm_tenv'. simpl. by destruct (Γ !! _).
  Qed.
  Lemma pm_cenv_comp C : pm_cenv pq C = pm_cenv p (pm_cenv q C).
  Proof.
    apply map_eq. intros l. rewrite !lookup_pm_cenv'. simpl. destruct (C !! _); simpl; by rewrite ?pm_le_comp.
  Qed.
  Lemma pm_locset_comp X : pm_locset pq X = pm_locset p (pm_locset q X).
  Proof. unfold pm_locset. apply set_eq. intros x. rewrite !elem_of_map. split.
    - intros (y & -> & Hy). exists (pm_loc q y). split; [done|]. apply elem_of_map. by exists y.
    - intros (y & -> & (z & -> & Hz)%elem_of_map). by exists z.
  Qed.
  Lemma pm_aenv_comp A : AEnvEq (pm_aenv pq A) (pm_aenv p (pm_aenv q A)).
  Proof.
    intros R. rewrite !lookup_pm_aenv'. simpl. destruct (A !! _) as [[|F]|]; simpl; try done.
    intros q'. unfold pm_fam. by destruct (F q').
  Qed.
  Lemma pm_menv_comp M : pm_menv pq M = pm_menv p (pm_menv q M).
  Proof. apply map_eq. intros l. by rewrite !lookup_pm_menv'. Qed.
  Lemma pm_store_comp S : pm_store pq S = pm_store p (pm_store q S).
  Proof. unfold pm_store. by apply fmap_comp_ext. Qed.
  Lemma pm_supply_comp sup : pm_supply pq sup = pm_supply p (pm_supply q sup).
  Proof. unfold pm_supply. apply fmap_comp_ext. by intros []. Qed.
  Lemma pm_boot_comp b : pm_boot pq b = pm_boot p (pm_boot q b).
  Proof. done. Qed.
  Lemma pm_fam_comp F : FamEq (pm_fam pq F) (pm_fam p (pm_fam q F)).
  Proof. intros q'. unfold pm_fam. by destruct (F q'). Qed.
End id_comp.
