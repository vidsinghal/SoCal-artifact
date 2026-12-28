(** * The step's operations under a name permutation (thm:equivariance, item 3)

    The laws the step item reads, each against the production definition
    ([SoCal.Dynamic], [SoCal.Prepare], [SoCal.Rename], [SoCal.Subst],
    [SoCal.OpSubst]).

    Exact, with no hypothesis:
    - evaluation contexts and filling ([fill_pm]);
    - lexical renaming [rn] at the permuted renaming context ([rn_pm]): it
      compares names for equality only, and a bijection keeps equalities and
      sorts; so [atom_rename], [region_rename] and D-Case's
      [rn (case_ren bs L⃗_f)] ([atom_rename_pm], [region_rename_pm],
      [case_ren_pm]);
    - Freshen at the permuted supply ([freshen_pm]): it takes the supply in
      the body's own order and tests sorts only;
    - location substitution ([ls_expr_pm], [dapp_sigma_pm], [LSWF_pm]): the
      production [ls_expr] is textual, looking roots up by equality, so it
      commutes outright;
    - the plain value substitution [vsub] ([vsub_pm]) and [vec_subst]
      ([vec_subst_pm]);
    - D-Case's positions, values and bindings ([case_pos_pm], [case_vals_pm],
      [case_binds_pm]); the store's append ([snoc_pm]).

    Conditional: the representative [osub] ([osub_pm]). Its two branches
    pick fresh variables by [fresh], which reads name order, so [osub] does
    not commute with a permutation in general (at an open redex: Lean
    [Findings.EquivarianceOrder]). The branch test [SafeAR] is itself
    equivariant ([SafeAR_pm]). When it passes and every substituted value is
    a location, [osub] is [vsub] ([vrep_nil]) and no fresh name is used, so
    [osub] commutes, at any two footprints. The step item obtains both
    conditions from the configuration's typing of the actual redex.

    Freshness. A transition's names ([transition_names]) list a call's and
    a declaration's function name as a term-variable entry, which the action
    keeps in place. So a fresh variable stays fresh after permutation when
    the called and declared names are fixed ([FreshForTransition_pm],
    [FreshPicks_pm], hypotheses [CallsFixed], [FunsFixed]). A typed term
    calls declared functions only ([Typing_calls]); so fixing the declared
    names fixes the calls. No variable other than a function name is
    required to be fixed.

    Names against Lean. Rocq's [FixesFuns] (declared names fixed) is Lean's
    hypothesis [hN]; Lean's [FixesFuns] (each declared name and its body's
    calls fixed) is Rocq's [FunsFixed]. So Lean's [fixesFuns_of] is
    [funs_fixed_of_typed], Lean's [fixesCalls_of_typed] is
    [calls_fixed_of_typed], and Lean's [fixesFuns_symm] is [FixesFuns_inv]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Syntax Names Results.Names Envs Results.Envs
  Resolve Traversal Rename Results.Rename Subst Results.Subst CASubst OpSubst Results.OpSubst Prepare Typing
  Results.Typing Deriv Admission StoreWF Dynamic Perm Results.PermLaws Results.PermTyping Results.PermStore
  Results.PermCfg.

(** The action on contexts and configurations. *)
Fixpoint pm_ctx (pm : NamePerm) (E : Ctx) : Ctx :=
  match E with CHole => CHole | CLet x t E' e2 => CLet (pv pm x) (pm_lty pm t) (pm_ctx pm E') (pm_expr pm e2) end.

Definition pm_cfg (pm : NamePerm) (c : Cfg) : Cfg :=
  MkCfg (pm_theta pm (cf_theta c)) (pm_store pm (cf_store c)) (pm_menv pm (cf_menv c)) (pm_expr pm (cf_expr c)).

(** On renaming contexts, value substitutions and location substitutions. *)
Definition pm_ren (pm : NamePerm) (Γ : Ren) : Ren := (λ ab : Name * Name, (pm_name pm ab.1, pm_name pm ab.2)) <$> Γ.
Definition pm_vmap (pm : NamePerm) (θ : gmap Var Val) : gmap Var Val := kmap (pv pm) (pm_val pm <$> θ).
Definition pm_ls (pm : NamePerm) (σ : LocSubst) : LocSubst :=
  MkLS ((λ q : Atom * Region, (pa pm q.1, pr pm q.2)) <$> ls_roots σ) (pm_loc pm <$> ls_targets σ).

(** The function names a term calls, and those of the declarations, are
    fixed. *)
Definition CallsFixed (pm : NamePerm) (e : Expr) : Prop := ∀ f, f ∈ expr_calls e → pv pm f = f.
Definition FunsFixed (pm : NamePerm) (FD : list FunDecl) : Prop :=
  ∀ fd, fd ∈ FD → pv pm (fd_name fd) = fd_name fd ∧ CallsFixed pm (fd_body fd).

Lemma lookup_map_list {A B} (f : A → B) (l : list A) i : List.map f l !! i = f <$> l !! i.
Proof. revert i. induction l as [|x l IH]; intros [|i]; simpl; auto. Qed.

Lemma map_list_fmap {A B} (f : A → B) (l : list A) : List.map f l = f <$> l.
Proof. induction l as [|x l IH]; simpl; [done|]. by rewrite IH. Qed.

Section ops.
  Context (pm : NamePerm).
  Local Notation pm' := (perm_inv pm).

  (** ** Contexts *)

  Lemma fill_pm E r : pm_expr pm (fill E r) = fill (pm_ctx pm E) (pm_expr pm r).
  Proof. induction E as [|x t E IH e2]; simpl; [done|]. by rewrite IH. Qed.

  Lemma pm_ctx_inv E : pm_ctx pm' (pm_ctx pm E) = E.
  Proof.
    induction E as [|x t E IH e2]; simpl; [done|]. by rewrite pv_inv_l, pm_lty_inv, IH, pm_expr_inv.
  Qed.

  Lemma pm_cfg_inv c : pm_cfg pm' (pm_cfg pm c) = c.
  Proof. destruct c. unfold pm_cfg. simpl. by rewrite pm_theta_inv, pm_store_inv, pm_menv_inv, pm_expr_inv. Qed.

  (** ** Lexical renaming *)

  Lemma ren_lookup_pm Γ n : ren_lookup (pm_ren pm Γ) (pm_name pm n) = pm_name pm (ren_lookup Γ n).
  Proof.
    induction Γ as [|[a b] Γ IH]; simpl; [done|].
    destruct (decide (pm_name pm a = pm_name pm n)) as [H|H], (decide (a = n)) as [H'|H']; try done.
    - by apply (inj _) in H.
    - by subst.
  Qed.

  Lemma as_atom_pm n L : as_atom (pm_name pm n) (pa pm L) = pa pm (as_atom n L).
  Proof. by destruct n. Qed.
  Lemma as_region_pm n R : as_region (pm_name pm n) (pr pm R) = pr pm (as_region n R).
  Proof. by destruct n. Qed.
  Lemma as_var_pm n x : as_var (pm_name pm n) (pv pm x) = pv pm (as_var n x).
  Proof. by destruct n. Qed.

  Lemma ren_atom_pm Γ L : ren_atom (pm_ren pm Γ) (pa pm L) = pa pm (ren_atom Γ L).
  Proof.
    unfold ren_atom. change (NAtom (pa pm L)) with (pm_name pm (NAtom L)). by rewrite ren_lookup_pm, as_atom_pm.
  Qed.
  Lemma ren_region_pm Γ R : ren_region (pm_ren pm Γ) (pr pm R) = pr pm (ren_region Γ R).
  Proof.
    unfold ren_region. change (NRegion (pr pm R)) with (pm_name pm (NRegion R)). by rewrite ren_lookup_pm, as_region_pm.
  Qed.
  Lemma ren_var_pm Γ x : ren_var (pm_ren pm Γ) (pv pm x) = pv pm (ren_var Γ x).
  Proof.
    unfold ren_var. change (NVar (pv pm x)) with (pm_name pm (NVar x)). by rewrite ren_lookup_pm, as_var_pm.
  Qed.
  Lemma ren_pos_pm Γ ρ : ren_pos (pm_ren pm Γ) (pm_pos pm ρ) = pm_pos pm (ren_pos Γ ρ).
  Proof. unfold ren_pos, pm_pos. simpl. by rewrite ren_region_pm. Qed.
  Lemma ren_loc_pm Γ l : ren_loc (pm_ren pm Γ) (pm_loc pm l) = pm_loc pm (ren_loc Γ l).
  Proof. unfold ren_loc, pm_loc. simpl. by rewrite ren_atom_pm, ren_pos_pm. Qed.
  Lemma ren_lty_pm Γ t : ren_lty (pm_ren pm Γ) (pm_lty pm t) = pm_lty pm (ren_lty Γ t).
  Proof. unfold ren_lty, pm_lty. simpl. by rewrite ren_loc_pm. Qed.
  Lemma ren_le_pm Γ le : ren_le (pm_ren pm Γ) (pm_le pm le) = pm_le pm (ren_le Γ le).
  Proof. destruct le; simpl; by rewrite ?ren_region_pm, ?ren_loc_pm, ?ren_lty_pm. Qed.
  Lemma ren_val_pm Γ v : ren_val (pm_ren pm Γ) (pm_val pm v) = pm_val pm (ren_val Γ v).
  Proof. destruct v; simpl; by rewrite ?ren_var_pm, ?ren_loc_pm. Qed.

  Lemma shadow_pm ns Γ : shadow (pm_name pm <$> ns) (pm_ren pm Γ) = pm_ren pm (shadow ns Γ).
  Proof.
    unfold shadow, pm_ren. induction Γ as [|[a b] Γ IH]; [done|]. rewrite fmap_cons, !filter_cons. cbn [fst snd].
    assert (Hiff : pm_name pm a ∉ pm_name pm <$> ns ↔ a ∉ ns).
    { split; intros H1 H2; apply H1; [by apply elem_of_list_fmap_1|by eapply elem_of_list_fmap_inj; [apply _|]]. }
    destruct (decide (a ∉ ns)) as [H|H].
    - rewrite decide_True by (by apply Hiff). rewrite fmap_cons. by rewrite IH.
    - rewrite decide_False by (by rewrite Hiff). exact IH.
  Qed.

  Lemma binder_names_pm bs : binder_names (pm_binder pm <$> bs) = pm_name pm <$> binder_names bs.
  Proof. unfold binder_names. apply mjoin_fmap_exact. by intros [x t]. Qed.

  Lemma rn_binder_pm Γ b : rn_binder (pm_ren pm Γ) (pm_binder pm b) = pm_binder pm (rn_binder Γ b).
  Proof. destruct b as [x [τ [a ρ]]]. unfold rn_binder, pm_binder, pm_lty, pm_loc. simpl. by rewrite ren_pos_pm. Qed.

  Lemma rn_pm :
    (∀ e Γ, pm_expr pm (rn Γ e) = rn (pm_ren pm Γ) (pm_expr pm e)) ∧
    (∀ p Γ, pm_pat pm (rn_pat Γ p) = rn_pat (pm_ren pm Γ) (pm_pat pm p)).
  Proof.
    apply (Expr_mutind (λ e, ∀ Γ, pm_expr pm (rn Γ e) = rn (pm_ren pm Γ) (pm_expr pm e))
                       (λ p, ∀ Γ, pm_pat pm (rn_pat Γ p) = rn_pat (pm_ren pm Γ) (pm_pat pm p))).
    - intros v Γ. simpl. by rewrite ren_val_pm.
    - intros f locs args Γ. simpl. rewrite <-!list_fmap_compose. f_equal; apply list_fmap_ext; intros i x _; simpl.
      + by rewrite ren_loc_pm.
      + by rewrite ren_val_pm.
    - intros K l args Γ. simpl. rewrite <-!list_fmap_compose, ren_loc_pm. f_equal. apply list_fmap_ext.
      intros i x _. simpl. by rewrite ren_val_pm.
    - intros x t e1 e2 IH1 IH2 Γ. simpl. rewrite ren_lty_pm, IH1, IH2. f_equal. f_equal.
      by rewrite <-(shadow_pm [NVar x]).
    - intros l le e IH Γ. simpl. rewrite ren_le_pm, IH. f_equal.
      + unfold pm_loc. simpl. by rewrite ren_pos_pm.
      + f_equal. by rewrite <-(shadow_pm [NAtom (loc_atom l)]).
    - intros R τ e IH Γ. simpl. rewrite IH. f_equal. f_equal. by rewrite <-(shadow_pm [NRegion R]).
    - intros v pats IH Γ. simpl. rewrite ren_val_pm. f_equal. rewrite !map_map. apply map_ext_in.
      intros p Hp. rewrite Forall_forall in IH. apply IH. by apply elem_of_list_In.
    - intros K bs e IH Γ. simpl. rewrite IH, <-!list_fmap_compose. f_equal.
      + apply list_fmap_ext. intros i b _. simpl. by rewrite rn_binder_pm.
      + f_equal. by rewrite <-shadow_pm, binder_names_pm.
  Qed.

  Lemma atom_rename_pm La Lf e : pm_expr pm (atom_rename La Lf e) = atom_rename (pa pm La) (pa pm Lf) (pm_expr pm e).
  Proof. unfold atom_rename. by rewrite (proj1 rn_pm). Qed.

  Lemma region_rename_pm R Rf e :
    pm_expr pm (region_rename R Rf e) = region_rename (pr pm R) (pr pm Rf) (pm_expr pm e).
  Proof. unfold region_rename. by rewrite (proj1 rn_pm). Qed.

  Lemma pm_ren_zip (l1 l2 : list Name) : pm_ren pm (zip l1 l2) = zip (pm_name pm <$> l1) (pm_name pm <$> l2).
  Proof. revert l2. induction l1 as [|a l1 IH]; intros [|b l2]; simpl; try done. by rewrite IH. Qed.

  Lemma case_ren_pm bs Lfs : pm_ren pm (case_ren bs Lfs) = case_ren (pm_binder pm <$> bs) (pa pm <$> Lfs).
  Proof.
    unfold case_ren, binder_atoms. rewrite pm_ren_zip, <-!list_fmap_compose.
    f_equal; apply list_fmap_ext; by intros.
  Qed.

  (** ** Freshen *)

  Definition pm_es (p : Expr * list Name) : Expr * list Name := (pm_expr pm p.1, pm_supply pm p.2).

  Lemma take_pm n sup :
    take (pm_name pm n) (pm_supply pm sup) = (λ p : Name * list Name, (pm_name pm p.1, pm_supply pm p.2)) <$> take n sup.
  Proof. destruct sup as [|s sup]; simpl; [done|]. rewrite !sort_of_pm. by case_decide. Qed.

  Lemma fr_binders_pm Γ bs sup :
    fr_binders (pm_ren pm Γ) (pm_binder pm <$> bs) (pm_supply pm sup) =
    (λ q : list (Var * LTy) * Ren * list Name, (pm_binder pm <$> q.1.1, pm_ren pm q.1.2, pm_supply pm q.2))
      <$> fr_binders Γ bs sup.
  Proof.
    revert sup. induction bs as [|[x t] bs IH]; intros sup; simpl; [done|].
    change (NVar (pv pm x)) with (pm_name pm (NVar x)). rewrite take_pm.
    destruct (take (NVar x) sup) as [[nx sup1]|]; simpl; [|done].
    change (NAtom (pa pm (loc_atom (lty_loc t)))) with (pm_name pm (NAtom (loc_atom (lty_loc t)))). rewrite take_pm.
    destruct (take (NAtom (loc_atom (lty_loc t))) sup1) as [[na sup2]|]; simpl; [|done].
    rewrite IH. destruct (fr_binders Γ bs sup2) as [[[bs'' P] sup3]|]; simpl; [|done].
    repeat f_equal; try (unfold pm_ren; by rewrite fmap_app).
    all: unfold pm_binder, pm_lty, pm_loc; simpl; by rewrite ?as_var_pm, ?as_atom_pm, ?ren_pos_pm.
  Qed.

  Lemma fr_pm :
    (∀ e Γ sup, fr (pm_ren pm Γ) (pm_expr pm e) (pm_supply pm sup) = pm_es <$> fr Γ e sup) ∧
    (∀ p Γ sup, fr_pat (pm_ren pm Γ) (pm_pat pm p) (pm_supply pm sup) =
                (λ q : Pat * list Name, (pm_pat pm q.1, pm_supply pm q.2)) <$> fr_pat Γ p sup).
  Proof.
    apply (Expr_mutind (λ e, ∀ Γ sup, fr (pm_ren pm Γ) (pm_expr pm e) (pm_supply pm sup) = pm_es <$> fr Γ e sup)
                       (λ p, ∀ Γ sup, fr_pat (pm_ren pm Γ) (pm_pat pm p) (pm_supply pm sup) =
                             (λ q : Pat * list Name, (pm_pat pm q.1, pm_supply pm q.2)) <$> fr_pat Γ p sup)).
    - intros v Γ sup. simpl. by rewrite ren_val_pm.
    - intros f locs args Γ sup. simpl. unfold pm_es. simpl. rewrite <-!list_fmap_compose. do 3 f_equal.
      + apply list_fmap_ext; intros i x _; simpl. by rewrite ren_loc_pm.
      + apply list_fmap_ext; intros i x _; simpl. by rewrite ren_val_pm.
    - intros K l args Γ sup. simpl. unfold pm_es. simpl. rewrite <-!list_fmap_compose, ren_loc_pm. do 3 f_equal.
      apply list_fmap_ext; intros i x _; simpl. by rewrite ren_val_pm.
    - intros x t e1 e2 IH1 IH2 Γ sup. simpl. change (NVar (pv pm x)) with (pm_name pm (NVar x)). rewrite take_pm.
      destruct (take (NVar x) sup) as [[nx sup1]|]; simpl; [|done].
      rewrite IH1. destruct (fr Γ e1 sup1) as [[e1' sup2]|]; simpl; [|done].
      assert (HE : (NVar (pv pm x), pm_name pm nx) :: pm_ren pm Γ = pm_ren pm ((NVar x, nx) :: Γ)) by done.
      rewrite HE, IH2. destruct (fr ((NVar x, nx) :: Γ) e2 sup2) as [[e2' sup3]|]; simpl; [|done].
      unfold pm_es. simpl. by rewrite as_var_pm, ren_lty_pm.
    - intros l le e IH Γ sup. simpl. change (NAtom (pa pm (loc_atom l))) with (pm_name pm (NAtom (loc_atom l))).
      rewrite take_pm. destruct (take (NAtom (loc_atom l)) sup) as [[na sup1]|]; simpl; [|done].
      assert (HE : (NAtom (pa pm (loc_atom l)), pm_name pm na) :: pm_ren pm Γ =
                   pm_ren pm ((NAtom (loc_atom l), na) :: Γ)) by done.
      rewrite HE, IH. destruct (fr ((NAtom (loc_atom l), na) :: Γ) e sup1) as [[e0' sup2]|]; simpl; [|done].
      unfold pm_es, pm_loc. simpl. by rewrite as_atom_pm, ren_pos_pm, ren_le_pm.
    - intros R τ e IH Γ sup. simpl. change (NRegion (pr pm R)) with (pm_name pm (NRegion R)).
      rewrite take_pm. destruct (take (NRegion R) sup) as [[nr sup1]|]; simpl; [|done].
      assert (HE : (NRegion (pr pm R), pm_name pm nr) :: pm_ren pm Γ = pm_ren pm ((NRegion R, nr) :: Γ)) by done.
      rewrite HE, IH. destruct (fr ((NRegion R, nr) :: Γ) e sup1) as [[e0' sup2]|]; simpl; [|done].
      unfold pm_es. simpl. by rewrite as_region_pm.
    - intros v pats IH Γ sup. simpl.
      assert (Hgo : ∀ s,
        (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat (pm_ren pm Γ) p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) (List.map (pm_pat pm) pats) (pm_supply pm s) =
        (λ q : list Pat * list Name, (List.map (pm_pat pm) q.1, pm_supply pm q.2)) <$>
        (fix go (ps : list Pat) (s : list Name) : option (list Pat * list Name) :=
           match ps with
           | [] => Some ([], s)
           | p :: ps' => '(p', s1) ← fr_pat Γ p s; '(ps'', s2) ← go ps' s1; Some (p' :: ps'', s2)
           end) pats s).
      { induction pats as [|p pats IHp]; intros s; simpl; [done|]. apply Forall_cons in IH as [Hp IH].
        rewrite Hp. destruct (fr_pat Γ p s) as [[p' s1]|]; simpl; [|done].
        rewrite (IHp IH s1). destruct (_ pats s1) as [[ps'' s2]|]; done. }
      rewrite Hgo. destruct (_ pats sup) as [[pats' sup']|]; simpl; [|done]. unfold pm_es. simpl.
      by rewrite ren_val_pm.
    - intros K bs e IH Γ sup. simpl. rewrite fr_binders_pm.
      destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|]; simpl; [|done].
      assert (HP : pm_ren pm P ++ pm_ren pm Γ = pm_ren pm (P ++ Γ)) by (unfold pm_ren; by rewrite fmap_app).
      rewrite HP, IH. destruct (fr (P ++ Γ) e sup1) as [[e0' sup2]|]; done.
  Qed.

  Lemma freshen_pm sup e : freshen (pm_supply pm sup) (pm_expr pm e) = pm_expr pm <$> freshen sup e.
  Proof.
    unfold freshen. change (fr [] (pm_expr pm e) (pm_supply pm sup)) with (fr (pm_ren pm []) (pm_expr pm e) (pm_supply pm sup)).
    rewrite (proj1 fr_pm). destruct (fr [] e sup) as [[e' [|n s]]|]; reflexivity.
  Qed.

  (** ** Value substitution *)

  Lemma lookup_pm_vmap θ x : pm_vmap pm θ !! pv pm x = pm_val pm <$> θ !! x.
  Proof. unfold pm_vmap. by rewrite lookup_kmap, lookup_fmap by apply _. Qed.

  Lemma lookup_pm_vmap' θ x : pm_vmap pm θ !! x = pm_val pm <$> θ !! pv_inv pm x.
  Proof. rewrite <-(pv_inv_r pm x) at 1. apply lookup_pm_vmap. Qed.

  Lemma pm_vmap_delete θ x : pm_vmap pm (delete x θ) = delete (pv pm x) (pm_vmap pm θ).
  Proof. unfold pm_vmap. by rewrite fmap_delete, kmap_delete by apply _. Qed.

  Lemma pm_vmap_foldr_delete θ xs : pm_vmap pm (foldr delete θ xs) = foldr delete (pm_vmap pm θ) (pv pm <$> xs).
  Proof. induction xs as [|x xs IH]; simpl; [done|]. by rewrite pm_vmap_delete, IH. Qed.

  Lemma pm_vmap_singleton x v : pm_vmap pm {[x := v]} = {[pv pm x := pm_val pm v]}.
  Proof. unfold pm_vmap. by rewrite map_fmap_singleton, kmap_singleton by apply _. Qed.

  Lemma sv_pm θ v : pm_val pm (sv θ v) = sv (pm_vmap pm θ) (pm_val pm v).
  Proof. destruct v as [x|l]; simpl; [|done]. rewrite lookup_pm_vmap. by destruct (θ !! x). Qed.

  Lemma vsub_pm :
    (∀ e θ, pm_expr pm (vsub θ e) = vsub (pm_vmap pm θ) (pm_expr pm e)) ∧
    (∀ p θ, pm_pat pm (vsub_pat θ p) = vsub_pat (pm_vmap pm θ) (pm_pat pm p)).
  Proof.
    apply (Expr_mutind (λ e, ∀ θ, pm_expr pm (vsub θ e) = vsub (pm_vmap pm θ) (pm_expr pm e))
                       (λ p, ∀ θ, pm_pat pm (vsub_pat θ p) = vsub_pat (pm_vmap pm θ) (pm_pat pm p))).
    - intros v θ. simpl. by rewrite sv_pm.
    - intros f locs args θ. simpl. rewrite <-!list_fmap_compose. f_equal. apply list_fmap_ext.
      intros i x _. simpl. by rewrite sv_pm.
    - intros K l args θ. simpl. rewrite <-!list_fmap_compose. f_equal. apply list_fmap_ext.
      intros i x _. simpl. by rewrite sv_pm.
    - intros x t e1 e2 IH1 IH2 θ. simpl. by rewrite IH1, IH2, pm_vmap_delete.
    - intros l le e IH θ. simpl. by rewrite IH.
    - intros R τ e IH θ. simpl. by rewrite IH.
    - intros v pats IH θ. simpl. rewrite sv_pm. f_equal. rewrite !map_map. apply map_ext_in.
      intros p Hp. rewrite Forall_forall in IH. apply IH. by apply elem_of_list_In.
    - intros K bs e IH θ. simpl. rewrite IH, pm_vmap_foldr_delete. f_equal. f_equal. f_equal.
      by rewrite binder_vars_pm.
  Qed.

  Lemma zip_fmap_both {A B} (f : A → A) (g : B → B) (l1 : list A) (l2 : list B) :
    zip (f <$> l1) (g <$> l2) = prod_map f g <$> zip l1 l2.
  Proof. revert l2. induction l1 as [|a l1 IH]; intros [|b l2]; simpl; try done. by rewrite IH. Qed.

  Lemma vec_subst_pm xs vs : vec_subst (pv pm <$> xs) (pm_val pm <$> vs) = pm_vmap pm <$> vec_subst xs vs.
  Proof.
    unfold vec_subst. rewrite !length_fmap.
    destruct (decide (length xs = length vs ∧ NoDup xs)) as [[Hl Hnd]|Hn].
    - rewrite decide_True by (split; [done|by apply NoDup_fmap_2; [apply _|]]). simpl. f_equal.
      unfold pm_vmap. rewrite <-list_to_map_fmap, kmap_list_to_map by apply _.
      f_equal. rewrite zip_fmap_both, <-list_fmap_compose. apply list_fmap_ext. by intros i [x v] _.
    - rewrite decide_False; [done|]. intros [Hl Hnd]. apply Hn. split; [done|]. by eapply NoDup_fmap_1.
  Qed.

  (** ** The representative [osub] *)

  Lemma val_names_pm' v : val_names (pm_val pm v) = pm_name pm <$> val_names v.
  Proof. apply val_names_pm. Qed.

  Lemma elem_of_sub_names_pm θ n : pm_name pm n ∈ sub_names (pm_vmap pm θ) ↔ n ∈ sub_names θ.
  Proof.
    rewrite !elem_of_sub_names. split.
    - intros (x & u & Hxu & Hn). rewrite lookup_pm_vmap' in Hxu. apply fmap_Some in Hxu as (u0 & Hu0 & ->).
      rewrite val_names_pm, elem_of_list_fmap_inj in Hn by apply _. by exists (pv_inv pm x), u0.
    - intros (x & u & Hxu & Hn). exists (pv pm x), (pm_val pm u). rewrite lookup_pm_vmap, Hxu. split; [done|].
      rewrite val_names_pm. by apply elem_of_list_fmap_1.
  Qed.

  Lemma is_var_name_pm n : is_var_name (pm_name pm n) = is_var_name n.
  Proof. by destruct n. Qed.

  Lemma SafeAR_pm θ e : SafeAR (pm_vmap pm θ) (pm_expr pm e) ↔ SafeAR θ e.
  Proof.
    unfold SafeAR. rewrite (proj1 (expr_binders_pm pm)), Forall_fmap. apply Forall_iff. intros n. simpl.
    by rewrite elem_of_sub_names_pm, is_var_name_pm.
  Qed.

  Lemma vmap_locs_pm θ :
    (∀ x u, θ !! x = Some u → ∃ l, u = VLoc l) → ∀ x u, pm_vmap pm θ !! x = Some u → ∃ l, u = VLoc l.
  Proof.
    intros H x u Hxu. rewrite lookup_pm_vmap' in Hxu. apply fmap_Some in Hxu as (u0 & Hu0 & ->).
    destruct (H _ _ Hu0) as [l ->]. by exists (pm_loc pm l).
  Qed.

  (** At [SafeAR] with location values the representative is the plain
      substitution on both sides, whatever the two footprints. *)
  Theorem osub_pm extra extra' θ e :
    SafeAR θ e → (∀ x u, θ !! x = Some u → ∃ l, u = VLoc l) →
    osub extra' (pm_vmap pm θ) (pm_expr pm e) = pm_expr pm (osub extra θ e).
  Proof.
    intros Hs Hl. unfold osub. rewrite (decide_True _ _ Hs), decide_True by (by apply SafeAR_pm).
    rewrite (vrep_nil extra' (pm_vmap pm θ)) by (by apply vmap_locs_pm).
    rewrite (vrep_nil extra θ) by done. by rewrite (proj1 vsub_pm).
  Qed.

  (** ** Location substitution *)

  Lemma dapp_sigma_pm ts locs : dapp_sigma (pm_scheme pm ts) (pm_loc pm <$> locs) = pm_ls pm (dapp_sigma ts locs).
  Proof. done. Qed.

  Definition pm_lspair (p : (Atom * Region) * Loc) : (Atom * Region) * Loc :=
    ((pa pm p.1.1, pr pm p.1.2), pm_loc pm p.2).

  Lemma ls_pairs_pm σ : ls_pairs (pm_ls pm σ) = pm_lspair <$> ls_pairs σ.
  Proof.
    unfold ls_pairs, pm_ls. simpl. rewrite zip_fmap_both. apply list_fmap_ext. by intros i [[a R] l] _.
  Qed.

  Lemma ls_pos_pm σ R : ls_pos (pm_ls pm σ) (pr pm R) = pm_pos pm <$> ls_pos σ R.
  Proof.
    unfold ls_pos. rewrite ls_pairs_pm. induction (ls_pairs σ) as [|[[a R'] l] ps IH]; simpl; [done|].
    rewrite !filter_cons. simpl.
    destruct (decide (pr pm R' = pr pm R)) as [H|H], (decide (R' = R)) as [H'|H']; try done.
    - by apply (inj _) in H.
    - by subst.
  Qed.

  Lemma ls_atom_pm σ R L : ls_atom (pm_ls pm σ) (pr pm R) (pa pm L) = pa pm (ls_atom σ R L).
  Proof.
    unfold ls_atom. rewrite ls_pairs_pm. induction (ls_pairs σ) as [|[[a R'] l] ps IH]; simpl; [done|].
    rewrite !filter_cons. simpl.
    destruct (decide ((pa pm a, pr pm R') = (pa pm L, pr pm R))) as [H|H], (decide ((a, R') = (L, R))) as [H'|H'];
      try done.
    - exfalso. apply H'. injection H as H1 H2. apply (inj _) in H1, H2. by subst.
    - exfalso. apply H. by injection H' as -> ->.
  Qed.

  Lemma ls_loc_pm σ l : ls_loc (pm_ls pm σ) (pm_loc pm l) = pm_loc pm (ls_loc σ l).
  Proof.
    unfold ls_loc. destruct l as [a [R q]]. simpl. change (pos_region (pm_pos pm (MkPos R q))) with (pr pm R).
    rewrite ls_pos_pm. destruct (ls_pos σ R) as [ρ'|]; simpl; [|done].
    rewrite ls_atom_pm. unfold pm_loc. simpl. by rewrite pm_pos_extend.
  Qed.

  Lemma ls_lty_pm σ t : ls_lty (pm_ls pm σ) (pm_lty pm t) = pm_lty pm (ls_lty σ t).
  Proof. unfold ls_lty, pm_lty. simpl. by rewrite ls_loc_pm. Qed.
  Lemma ls_le_pm σ le : ls_le (pm_ls pm σ) (pm_le pm le) = pm_le pm (ls_le σ le).
  Proof. destruct le; simpl; by rewrite ?ls_loc_pm, ?ls_lty_pm. Qed.
  Lemma ls_val_pm σ v : ls_val (pm_ls pm σ) (pm_val pm v) = pm_val pm (ls_val σ v).
  Proof. destruct v; simpl; by rewrite ?ls_loc_pm. Qed.

  Lemma ls_expr_pm :
    (∀ e σ, pm_expr pm (ls_expr σ e) = ls_expr (pm_ls pm σ) (pm_expr pm e)) ∧
    (∀ p σ, pm_pat pm (ls_pat σ p) = ls_pat (pm_ls pm σ) (pm_pat pm p)).
  Proof.
    apply (Expr_mutind (λ e, ∀ σ, pm_expr pm (ls_expr σ e) = ls_expr (pm_ls pm σ) (pm_expr pm e))
                       (λ p, ∀ σ, pm_pat pm (ls_pat σ p) = ls_pat (pm_ls pm σ) (pm_pat pm p))).
    - intros v σ. simpl. by rewrite ls_val_pm.
    - intros f locs args σ. simpl. rewrite <-!list_fmap_compose. f_equal; apply list_fmap_ext; intros i x _; simpl.
      + by rewrite ls_loc_pm.
      + by rewrite ls_val_pm.
    - intros K l args σ. simpl. rewrite <-!list_fmap_compose, ls_loc_pm. f_equal. apply list_fmap_ext.
      intros i x _. simpl. by rewrite ls_val_pm.
    - intros x t e1 e2 IH1 IH2 σ. simpl. by rewrite ls_lty_pm, IH1, IH2.
    - intros l le e IH σ. simpl. by rewrite ls_loc_pm, ls_le_pm, IH.
    - intros R τ e IH σ. simpl. by rewrite IH.
    - intros v pats IH σ. simpl. rewrite ls_val_pm. f_equal. rewrite !map_map. apply map_ext_in.
      intros p Hp. rewrite Forall_forall in IH. apply IH. by apply elem_of_list_In.
    - intros K bs e IH σ. simpl. rewrite IH, <-!list_fmap_compose. f_equal. apply list_fmap_ext.
      intros i [x t] _. unfold pm_binder. simpl. by rewrite ls_lty_pm.
  Qed.

  Lemma LSWF_pm σ : LSWF σ → LSWF (pm_ls pm σ).
  Proof.
    intros (Hlen & Hnd & Hpos & Hat). unfold LSWF, pm_ls. cbn [ls_roots ls_targets]. rewrite !length_fmap.
    split_and!; [done| | |].
    - assert (Hf : ((λ q : Atom * Region, (pa pm q.1, pr pm q.2)) <$> ls_roots σ).*1 = pa pm <$> (ls_roots σ).*1).
      { rewrite <-!list_fmap_compose. by apply list_fmap_ext. }
      rewrite Hf. apply NoDup_fmap_2; [apply _|done].
    - intros i k ri rk ti tk Hri Hrk Hti Htk Heq. rewrite list_lookup_fmap in Hri; rewrite list_lookup_fmap in Hrk;
      rewrite list_lookup_fmap in Hti; rewrite list_lookup_fmap in Htk.
      apply fmap_Some in Hri as (ri0 & Hri & ->), Hrk as (rk0 & Hrk & ->), Hti as (ti0 & Hti & ->), Htk as (tk0 & Htk & ->).
      simpl in Heq. apply (inj _) in Heq.
      assert (Hp : loc_pos ti0 = loc_pos tk0) by exact (Hpos i k ri0 rk0 ti0 tk0 Hri Hrk Hti Htk Heq). unfold pm_loc. simpl. by rewrite Hp.
    - intros i k ri rk ti tk Hri Hrk Hti Htk Heq. rewrite list_lookup_fmap in Hri; rewrite list_lookup_fmap in Hrk;
      rewrite list_lookup_fmap in Hti; rewrite list_lookup_fmap in Htk.
      apply fmap_Some in Hri as (ri0 & Hri & ->), Hrk as (rk0 & Hrk & ->), Hti as (ti0 & Hti & ->), Htk as (tk0 & Htk & ->).
      simpl in Heq. apply (inj _) in Heq.
      assert (Hp : loc_atom ti0 = loc_atom tk0) by exact (Hat i k ri0 rk0 ti0 tk0 Hri Hrk Hti Htk Heq). unfold pm_loc. simpl. by rewrite Hp.
  Qed.

  (** ** D-Case's positions, values and bindings *)

  Lemma pos_child_pm ρ κ : pos_child (pm_pos pm ρ) κ = pm_pos pm (pos_child ρ κ).
  Proof. unfold pos_child. by rewrite pm_pos_extend. Qed.

  Lemma case_pos_pm ρs K m h : case_pos (pm_pos pm ρs) K m h = pm_pos pm (case_pos ρs K m h).
  Proof. unfold case_pos. case_decide; [apply pos_child_pm|done]. Qed.

  Lemma case_poss_pm ρs K m n : case_poss (pm_pos pm ρs) K m n = pm_pos pm <$> case_poss ρs K m n.
  Proof. unfold case_poss. rewrite <-list_fmap_compose. apply list_fmap_ext. intros i h _. apply case_pos_pm. Qed.

  Lemma case_vals_pm Lfs poss : case_vals (pa pm <$> Lfs) (pm_pos pm <$> poss) = pm_val pm <$> case_vals Lfs poss.
  Proof. revert poss. induction Lfs as [|L Lfs IH]; intros [|ρ poss]; simpl; try done. by rewrite IH. Qed.

  Lemma case_binds_pm Lfs poss cs :
    case_binds (pa pm <$> Lfs) (pm_pos pm <$> poss) cs = prod_map (pm_loc pm) id <$> case_binds Lfs poss cs.
  Proof.
    unfold case_binds. revert poss cs. induction Lfs as [|L Lfs IH]; intros [|ρ poss] [|c cs]; simpl; try done.
    by rewrite IH.
  Qed.

  Lemma pm_menv_case_binds Lfs poss cs M :
    pm_menv pm (list_to_map (case_binds Lfs poss cs) ∪ M) =
    list_to_map (case_binds (pa pm <$> Lfs) (pm_pos pm <$> poss) cs) ∪ pm_menv pm M.
  Proof. unfold pm_menv. rewrite kmap_union, kmap_list_to_map, case_binds_pm by apply _. done. Qed.

  Lemma pm_menv_insert M l c : pm_menv pm (<[l := c]> M) = <[pm_loc pm l := c]> (pm_menv pm M).
  Proof. unfold pm_menv. by rewrite kmap_insert by apply _. Qed.

  Lemma snoc_pm S a K : pm_store pm (snoc S a K) = snoc (pm_store pm S) (pm_addr pm a) K.
  Proof. unfold snoc, pm_store. by rewrite fmap_app. Qed.

  (** ** Freshness for the transition *)

  Lemma fundecls_names_pm FD : FunsFixed pm FD → fundecls_names (pm_funs pm FD) = pm_name pm <$> fundecls_names FD.
  Proof.
    intros H. unfold fundecls_names, pm_funs. induction FD as [|fd FD IH]; [done|]. rewrite !fmap_cons. simpl.
    rewrite fmap_app, IH by (intros fd' Hfd'; apply H; by right).
    destruct (H fd ltac:(by left)) as [Hn Hc]. f_equal; [by rewrite Hn|]. f_equal.
    rewrite !fmap_app, scheme_names_pm, expr_names_pm by exact Hc. f_equal. f_equal.
    rewrite <-!list_fmap_compose. by apply list_fmap_ext.
  Qed.

  Lemma elem_of_transition_names_pm S M e FD n :
    CallsFixed pm e → FunsFixed pm FD →
    n ∈ transition_names (pm_store pm S) (pm_menv pm M) (pm_expr pm e) (pm_funs pm FD) ↔
    pm_name pm' n ∈ transition_names S M e FD.
  Proof.
    intros He HF. unfold transition_names. rewrite !elem_of_app, store_names_pm, elem_of_menv_names_pm,
      expr_names_pm, fundecls_names_pm by done.
    rewrite !elem_of_pm_names. done.
  Qed.

  Lemma FreshForTransition_pm Θ S M E r FD a :
    CallsFixed pm (fill E r) → FunsFixed pm FD →
    FreshForTransition Θ S M E r FD a →
    FreshForTransition (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E) (pm_expr pm r) (pm_funs pm FD)
      (pm_name pm a).
  Proof.
    intros He HF [Hf Hd]. split.
    - unfold Fresh. rewrite <-fill_pm, elem_of_transition_names_pm by done. by rewrite pm_name_inv.
    - intros R HR. destruct a; try discriminate. injection HR as <-. rewrite not_elem_of_dom, lookup_pm_theta.
      apply not_elem_of_dom. by apply Hd.
  Qed.

  Lemma FreshPicks_pm Θ S M E r FD picks :
    CallsFixed pm (fill E r) → FunsFixed pm FD →
    FreshPicks Θ S M E r FD picks →
    FreshPicks (pm_theta pm Θ) (pm_store pm S) (pm_menv pm M) (pm_ctx pm E) (pm_expr pm r) (pm_funs pm FD)
      (pm_name pm <$> picks).
  Proof.
    intros He HF [Hnd Hf]. split; [apply NoDup_fmap_2; [apply _|done]|].
    apply Forall_fmap. eapply Forall_impl; [exact Hf|]. intros a Ha. by apply FreshForTransition_pm.
  Qed.

  Lemma NAtom_fmap_pm (Ls : list Atom) : NAtom <$> (pa pm <$> Ls) = pm_name pm <$> (NAtom <$> Ls).
  Proof. rewrite <-!list_fmap_compose. done. Qed.
End ops.

(** ** A typed term calls declared functions only *)

Section calls.
  Context (DD : Decls) (FD : list FunDecl).

  Definition CallsDecl (e : Expr) : Prop := ∀ f, f ∈ expr_calls e → ∃ fd, fd ∈ FD ∧ fd_name fd = f.

  Definition JCallsDecl (J : Judg) : Prop :=
    match J with
    | JExp j => CallsDecl (ej_e j)
    | JPat j => ∀ f, f ∈ pat_calls (pj_pat j) → ∃ fd, fd ∈ FD ∧ fd_name fd = f
    | JFun j => CallsDecl (fd_body (fj_fd j))
    | JProg j => CallsDecl (top_main (prj_top j))
    end.

  (** T-App's [Function(f)]: every call of a typed term, and of a typed
      clause, names a declaration; T-Case types every clause. *)
  Theorem Typing_calls J : Typing DD FD J → JCallsDecl J.
  Proof.
    induction 1 as [j Hr|j Hr|Θ G Ω f locs args t Ω' ts xs ef Hr _ _|Θ G Ω K l args t Ω' τs Ls Ls' _ _ _ _ _
      |Θ Γ Σ C Ω x t1 e1 e2 t Ω1 Ω2 _ IH1 _ IH2|Θ s Γ Σ C Ω K bs e t Ω' _ _ IH|Θ G Ω v pats t Ω' s _ _ _ _ IH
      |Θ Γ Σ C A N U l R τ e t Ω' A1 N1 _ _ _ _ IH|Θ Γ Σ C A N U l l' K e t Ω' τs L0 A1 N1 _ _ _ _ IH
      |Θ Γ Σ C A N U l l' K jj t0 e t Ω' A1 _ _ _ IH|Θ Γ Σ C A N U l t' e t Ω' A1 N1 _ _ _ _ IH
      |Θ G A N U R τa e t A' N' U' A1 A2 U2 _ _ _ IH|Θ fd Nb A0 N0 _ _ _ _ IH|Θ P t Ω' R L τR A0 N0 _ _ _ _ _ _ _ IH];
      simpl in *; unfold CallsDecl in *; simpl.
    - destruct j as [? [] ? e ? ?]. simpl in *.
      destruct e as [[]| | | | | |]; simpl in *; try contradiction; intros ? Hf; by apply elem_of_nil in Hf.
    - destruct j as [? [] ? e ? ?]. simpl in *.
      destruct e as [[]| | | | | |]; simpl in *; try contradiction; intros ? Hf; by apply elem_of_nil in Hf.
    - destruct G as [Γ Σ C], Ω as [A N U], Ω' as [A' N' U']. simpl in Hr. destruct Hr as ((fd & Hfd & Hn & _) & _).
      intros f' Hf'. apply elem_of_list_singleton in Hf' as ->. by exists fd.
    - set_solver.
    - intros f Hf. apply elem_of_app in Hf as [Hf|Hf]; [by apply IH1|by apply IH2].
    - exact IH.
    - intros f Hf. apply elem_of_list_join in Hf as (cs & Hf & Hcs). rewrite map_list_fmap in Hcs.
      apply elem_of_list_fmap in Hcs as (p & -> & Hp). apply elem_of_list_lookup in Hp as (i & Hi).
      exact (IH i p Hi f Hf).
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
    - exact IH.
  Qed.
End calls.

Section fixes.
  Context (pm : NamePerm) (DD : Decls) (FD : list FunDecl).

  (** Fixing the declared function names fixes every name a typed term
      calls (Lean's [fixesCalls_of_typed]; [funs_fixed_of_typed] below is
      Lean's [fixesFuns_of]). *)
  Lemma calls_fixed_of_decl e : FixesFuns pm FD → CallsDecl FD e → CallsFixed pm e.
  Proof. intros HF Hc f Hf. destruct (Hc f Hf) as (fd & Hfd & <-). by apply HF. Qed.

  Lemma calls_fixed_of_typed j : FixesFuns pm FD → Typing DD FD (JExp j) → CallsFixed pm (ej_e j).
  Proof. intros HF H. apply calls_fixed_of_decl; [done|]. exact (Typing_calls DD FD _ H). Qed.

  Lemma funs_fixed_of_typed Θ :
    FixesFuns pm FD → (∀ fd, fd ∈ FD → Typing DD FD (JFun (MkFJ Θ fd))) → FunsFixed pm FD.
  Proof.
    intros HF Hok fd Hfd. split; [by apply HF|]. apply calls_fixed_of_decl; [done|].
    exact (Typing_calls DD FD _ (Hok fd Hfd)).
  Qed.

  (** The inverse permutation fixes the permuted declarations' names. *)
  Lemma FixesFuns_inv : FixesFuns pm FD → FixesFuns (perm_inv pm) (pm_funs pm FD).
  Proof.
    intros HF fd Hfd. unfold pm_funs in Hfd. apply elem_of_list_fmap in Hfd as (fd0 & -> & Hfd0).
    simpl. rewrite <-(HF fd0 Hfd0) at 1. apply pv_inv_l.
  Qed.
End fixes.
