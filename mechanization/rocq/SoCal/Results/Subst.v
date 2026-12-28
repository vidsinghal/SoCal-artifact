(** * Substitutions: facts

    Location substitution (def:locsubst), at a well-formed [σ]:
    - [ls_pos_spec], [ls_atom_spec]: the target position of a domain
      region and the atom map are read off any of the relevant roots;
      item 1 and item 2 make the choice immaterial.
    - [ls_loc_domain], [ls_loc_root], [ls_loc_other]: the action
      equations. The atom is rewritten relative to its region, the target
      position is prepended, and the residual path is kept; locations at
      no domain region are fixed.
    - [ls_posact_loc], [ls_posact_extend], [ls_posact_other]: the
      positional action depends on item 1 alone, carries a residual path,
      and fixes unmoved regions (the relocation conditions).
    - [ls_expr_fv_calls], [ls_expr_binders]: term variables,
      calls and (when [σ] is applicable) binders are unchanged.

    Term-variable substitution:
    - [vsub_FreeIn_d], [vsub_FreeIn_b] (unconditional) and
      [vsub_FreeIn_a] (when no binder captures a substituted value's
      names): a name is free in [vsub θ e] exactly when it is free in [e]
      and not substituted, or is a name of a value substituted for a free
      variable of [e];
    - [vsub_binders_calls]: binders and calls are unchanged;
    - [vec_subst_lookup]: [x⃗ ↦ v⃗] sends each [x_i] to [v_i]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Results.Rename Subst.

(** ** Lists *)

Lemma lookup_zip_pair {A B} (l1 : list A) (l2 : list B) i p :
  zip l1 l2 !! i = Some p ↔ l1 !! i = Some p.1 ∧ l2 !! i = Some p.2.
Proof.
  revert l2 i. induction l1 as [|a l1 IH]; intros [|b l2] [|i]; simpl; try (split; [done|by intros []]).
  - split; [by intros [= <-]|]. destruct p. by intros [[= ->] [= ->]].
  - apply IH.
Qed.

Lemma head_filter_Some {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) p :
  head (filter P l) = Some p → p ∈ l ∧ P p.
Proof.
  induction l as [|a l IH]; simpl; [done|]. rewrite filter_cons. destruct (decide (P a)); simpl.
  - intros [= ->]. split; [left|done].
  - intros Hh. destruct (IH Hh). split; [by right|done].
Qed.

Lemma head_filter_None {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) :
  head (filter P l) = None → ∀ p, p ∈ l → ¬ P p.
Proof.
  induction l as [|a l IH]; simpl; [set_solver|]. rewrite filter_cons. destruct (decide (P a)); simpl; [done|].
  intros Hh p [->|Hp]%elem_of_cons; [done|]. by apply IH.
Qed.

(** ** Location substitution *)

Section ls.
  Context (σ : LocSubst) (Hwf : LSWF σ).

  Lemma ls_pairs_elem p : p ∈ ls_pairs σ → ∃ i, ls_roots σ !! i = Some p.1 ∧ ls_targets σ !! i = Some p.2.
  Proof. intros [i Hi]%elem_of_list_lookup_1. exists i. by apply lookup_zip_pair. Qed.

  Lemma ls_pairs_intro i r t : ls_roots σ !! i = Some r → ls_targets σ !! i = Some t → (r, t) ∈ ls_pairs σ.
  Proof. intros Hr Ht. apply elem_of_list_lookup_2 with i. by apply lookup_zip_pair. Qed.

  (** Item 1: the target position of a domain region, from any root. *)
  Theorem ls_pos_spec i L R t : ls_roots σ !! i = Some (L, R) → ls_targets σ !! i = Some t → ls_pos σ R = Some (loc_pos t).
  Proof.
    destruct Hwf as (_ & _ & Hpre & _). intros Hr Ht. unfold ls_pos.
    destruct (head (filter _ (ls_pairs σ))) as [p|] eqn:E; simpl.
    - apply head_filter_Some in E as [Hp HR]. destruct (ls_pairs_elem p Hp) as (k & Hk & Htk).
      f_equal. apply (Hpre k i p.1 (L, R) p.2 t); done.
    - exfalso. apply (head_filter_None _ _ E (L, R, t)); [by eapply ls_pairs_intro|done].
  Qed.

  Theorem ls_pos_None R : (∀ q, q ∈ ls_roots σ → q.2 ≠ R) → ls_pos σ R = None.
  Proof.
    intros H. unfold ls_pos. destruct (head (filter _ (ls_pairs σ))) as [p|] eqn:E; [|done].
    apply head_filter_Some in E as [Hp HR]. destruct (ls_pairs_elem p Hp) as (k & Hk & _).
    exfalso. apply (H p.1); [by eapply elem_of_list_lookup_2|done].
  Qed.

  Lemma ls_pos_Some R ρ : ls_pos σ R = Some ρ → ∃ i L t, ls_roots σ !! i = Some (L, R) ∧ ls_targets σ !! i = Some t ∧ ρ = loc_pos t.
  Proof.
    unfold ls_pos. destruct (head (filter _ (ls_pairs σ))) as [p|] eqn:E; simpl; [|done]. intros [= <-].
    apply head_filter_Some in E as [Hp HR]. destruct (ls_pairs_elem p Hp) as (k & Hk & Htk).
    destruct p as [[L R'] t]. simpl in *. subst R'. by exists k, L, t.
  Qed.

  (** Item 2: the atom map at a distinguished atom. *)
  Theorem ls_atom_spec i L R t : ls_roots σ !! i = Some (L, R) → ls_targets σ !! i = Some t → ls_atom σ R L = loc_atom t.
  Proof.
    destruct Hwf as (_ & _ & _ & Hat). intros Hr Ht. unfold ls_atom.
    destruct (head (filter _ (ls_pairs σ))) as [p|] eqn:E.
    - apply head_filter_Some in E as [Hp HR]. destruct (ls_pairs_elem p Hp) as (k & Hk & Htk).
      apply (Hat k i p.1 (L, R) p.2 t); try done. by rewrite HR.
    - exfalso. apply (head_filter_None _ _ E (L, R, t)); [by eapply ls_pairs_intro|done].
  Qed.

  Theorem ls_atom_other L R : (∀ i, ls_roots σ !! i ≠ Some (L, R)) → ls_atom σ R L = L.
  Proof.
    intros H. unfold ls_atom. destruct (head (filter _ (ls_pairs σ))) as [p|] eqn:E; [|done].
    apply head_filter_Some in E as [Hp HR]. destruct (ls_pairs_elem p Hp) as (k & Hk & _).
    exfalso. apply (H k). by rewrite Hk, HR.
  Qed.

  (** The action at a domain region: the atom by [a_R], the target
      position prepended, the residual path kept. *)
  Theorem ls_loc_domain i L0 R t L π :
    ls_roots σ !! i = Some (L0, R) → ls_targets σ !! i = Some t →
    ls_loc σ (MkLoc L (MkPos R π)) = MkLoc (ls_atom σ R L) (pos_extend (loc_pos t) π).
  Proof. intros Hr Ht. unfold ls_loc. simpl. by rewrite (ls_pos_spec i L0 R t Hr Ht). Qed.

  Corollary ls_loc_root i L R t π :
    ls_roots σ !! i = Some (L, R) → ls_targets σ !! i = Some t →
    ls_loc σ (MkLoc L (MkPos R π)) = MkLoc (loc_atom t) (pos_extend (loc_pos t) π).
  Proof. intros Hr Ht. rewrite (ls_loc_domain i L R t L π Hr Ht). by rewrite (ls_atom_spec i L R t Hr Ht). Qed.

  (** At a domain region, an atom that is not distinguished there keeps
      its atom and moves. *)
  Corollary ls_loc_fixed_atom i L0 R t L π :
    ls_roots σ !! i = Some (L0, R) → ls_targets σ !! i = Some t → (∀ k, ls_roots σ !! k ≠ Some (L, R)) →
    ls_loc σ (MkLoc L (MkPos R π)) = MkLoc L (pos_extend (loc_pos t) π).
  Proof. intros Hr Ht Hn. rewrite (ls_loc_domain i L0 R t L π Hr Ht). by rewrite ls_atom_other. Qed.

  Theorem ls_loc_other l : (∀ q, q ∈ ls_roots σ → q.2 ≠ pos_region (loc_pos l)) → ls_loc σ l = l.
  Proof. intros H. unfold ls_loc. by rewrite ls_pos_None. Qed.

  (** The positional action and the relocation conditions. *)
  Definition ls_posact (ρ : Pos) : Pos :=
    match ls_pos σ (pos_region ρ) with Some ρ' => pos_extend ρ' (pos_path ρ) | None => ρ end.

  Lemma ls_posact_loc l : loc_pos (ls_loc σ l) = ls_posact (loc_pos l).
  Proof. unfold ls_loc, ls_posact. by destruct (ls_pos σ _). Qed.

  Lemma ls_posact_extend ρ π : ls_posact (pos_extend ρ π) = pos_extend (ls_posact ρ) π.
  Proof.
    unfold ls_posact, pos_extend. simpl. destruct (ls_pos σ (pos_region ρ)); simpl; [|done].
    by rewrite app_assoc.
  Qed.

  Lemma ls_posact_other ρ : (∀ q, q ∈ ls_roots σ → q.2 ≠ pos_region ρ) → ls_posact ρ = ρ.
  Proof. intros H. unfold ls_posact. by rewrite ls_pos_None. Qed.

  (** A location whose atom is not distinguished and whose region is not a
      domain region is fixed; an atom that is not distinguished is kept. *)
  Lemma ls_loc_atom_kept l :
    (∀ k, ls_roots σ !! k ≠ Some (loc_atom l, pos_region (loc_pos l))) → loc_atom (ls_loc σ l) = loc_atom l.
  Proof. intros H. unfold ls_loc. destruct (ls_pos σ _); simpl; [by apply ls_atom_other|done]. Qed.
End ls.

(** ** What location substitution leaves alone *)

Lemma ls_val_fv σ v : val_fv (ls_val σ v) = val_fv v.
Proof. by destruct v. Qed.

Lemma mjoin_fv_ls σ vs : mjoin (val_fv <$> (ls_val σ <$> vs)) = mjoin (val_fv <$> vs).
Proof. induction vs as [|v vs IH]; [done|]. simpl. rewrite ls_val_fv. f_equal. done. Qed.

Theorem ls_expr_fv_calls σ :
  (∀ e, expr_fv (ls_expr σ e) = expr_fv e ∧ expr_calls (ls_expr σ e) = expr_calls e) ∧
  (∀ p, pat_fv (ls_pat σ p) = pat_fv p ∧ pat_calls (ls_pat σ p) = pat_calls p).
Proof.
  apply (Expr_mutind (λ e, expr_fv (ls_expr σ e) = expr_fv e ∧ expr_calls (ls_expr σ e) = expr_calls e)
    (λ p, pat_fv (ls_pat σ p) = pat_fv p ∧ pat_calls (ls_pat σ p) = pat_calls p)); simpl.
  - intros v. by rewrite ls_val_fv.
  - intros f locs args. by rewrite mjoin_fv_ls.
  - intros K l args. by rewrite mjoin_fv_ls.
  - intros x t e1 e2 [-> ->] [-> ->]. done.
  - intros l le e [-> ->]. done.
  - intros R τ e [-> ->]. done.
  - intros v pats IH. rewrite ls_val_fv.
    assert (H : mjoin (List.map pat_fv (List.map (ls_pat σ) pats)) = mjoin (List.map pat_fv pats) ∧
                mjoin (List.map pat_calls (List.map (ls_pat σ) pats)) = mjoin (List.map pat_calls pats)).
    { induction IH as [|p ps [H1 H2] _ [IH1 IH2]]; [done|]. simpl. rewrite H1, H2, IH1, IH2. done. }
    destruct H as [-> ->]. done.
  - intros K bs e [H1 H2]. rewrite H1, H2. split; [|done].
    assert (Hb : ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs).*1 = bs.*1)
      by (rewrite <-list_fmap_compose; by apply list_fmap_ext).
    rewrite Hb. done.
Qed.

(** An applicable [σ] keeps every binder. *)
Theorem ls_expr_binders σ :
  (∀ e, LSApplicable σ e → expr_binders (ls_expr σ e) = expr_binders e) ∧
  (∀ p, (∀ n, n ∈ pat_binders_names p → n ∉ ls_names σ) → pat_binders_names (ls_pat σ p) = pat_binders_names p).
Proof.
  assert (Hkeep : ∀ l, NAtom (loc_atom l) ∉ ls_names σ → loc_atom (ls_loc σ l) = loc_atom l).
  { intros l Hn. apply ls_loc_atom_kept. intros k Hk. apply Hn. unfold ls_names. apply elem_of_app. left.
    apply elem_of_mjoin_fmap. exists (loc_atom l, pos_region (loc_pos l)). split; [by eapply elem_of_list_lookup_2|].
    simpl. set_solver. }
  apply (Expr_mutind (λ e, LSApplicable σ e → expr_binders (ls_expr σ e) = expr_binders e)
    (λ p, (∀ n, n ∈ pat_binders_names p → n ∉ ls_names σ) → pat_binders_names (ls_pat σ p) = pat_binders_names p));
    unfold LSApplicable; simpl.
  - done.
  - done.
  - done.
  - intros x t e1 e2 IH1 IH2 H. rewrite IH1, IH2; [done| |]; intros n Hn; apply H; set_solver.
  - intros l le e IH H. rewrite IH, Hkeep; [done| |]; [apply H; set_solver|intros n Hn; apply H; set_solver].
  - intros R τ e IH H. rewrite IH; [done|]. intros n Hn; apply H; set_solver.
  - intros v pats IH H. induction IH as [|p ps IHp _ IHps]; simpl in *; [done|].
    rewrite IHp, IHps; [done| |]; intros n Hn; apply H; set_solver.
  - intros K bs e IH H. fold (bnames bs). fold (bnames ((λ b : Var * LTy, (b.1, ls_lty σ b.2)) <$> bs)).
    fold (bnames bs) in H.
    rewrite IH by (intros n Hn; apply H; set_solver). f_equal.
    assert (Hbs : ∀ b, b ∈ bs → NAtom (loc_atom (lty_loc b.2)) ∉ ls_names σ).
    { intros b Hb. apply H. apply elem_of_app. left. unfold bnames. apply elem_of_mjoin_fmap. exists b. set_solver. }
    clear H IH. induction bs as [|b bs IHbs]; [done|]. rewrite fmap_cons, !bnames_cons. simpl.
    rewrite IHbs by (intros; apply Hbs; set_solver). rewrite Hkeep; [done|]. apply Hbs. set_solver.
Qed.

(** ** Term-variable substitution *)

Lemma vsub_binders_calls :
  (∀ e θ, expr_binders (vsub θ e) = expr_binders e ∧ expr_calls (vsub θ e) = expr_calls e) ∧
  (∀ p θ, pat_binders_names (vsub_pat θ p) = pat_binders_names p ∧ pat_calls (vsub_pat θ p) = pat_calls p).
Proof.
  apply (Expr_mutind (λ e, ∀ θ, expr_binders (vsub θ e) = expr_binders e ∧ expr_calls (vsub θ e) = expr_calls e)
    (λ p, ∀ θ, pat_binders_names (vsub_pat θ p) = pat_binders_names p ∧ pat_calls (vsub_pat θ p) = pat_calls p));
    simpl; try done.
  - intros x t e1 e2 IH1 IH2 θ. destruct (IH1 θ) as [-> ->], (IH2 (delete x θ)) as [-> ->]. done.
  - intros l le e IH θ. by destruct (IH θ) as [-> ->].
  - intros R τ e IH θ. by destruct (IH θ) as [-> ->].
  - intros v pats IH θ. induction IH as [|p ps IHp _ IHps]; simpl; [done|].
    destruct (IHp θ) as [-> ->], IHps as [-> ->]. done.
  - intros K bs e IH θ. by destruct (IH (foldr delete θ bs.*1)) as [-> ->].
Qed.

Lemma lookup_foldr_delete (θ : gmap Var Val) xs x : (foldr delete θ xs) !! x = if decide (x ∈ xs) then None else θ !! x.
Proof.
  induction xs as [|y xs IH]; simpl; [destruct (decide (x ∈ [])); [set_solver|done]|].
  destruct (decide (y = x)) as [->|Hne]; [rewrite lookup_delete, decide_True by set_solver; done|].
  rewrite lookup_delete_ne by done. rewrite IH. destruct (decide (x ∈ xs)), (decide (x ∈ y :: xs)); set_solver.
Qed.

Lemma sv_names_d θ w n :
  n ∈ val_names (sv θ w) → n ∈ val_names w ∨ ∃ x v, θ !! x = Some v ∧ NVar x ∈ val_names w ∧ n ∈ val_names v.
Proof.
  destruct w as [y|l]; simpl; [|by left]. destruct (θ !! y) as [v|] eqn:E; simpl; [|by left].
  intros Hn. right. exists y, v. split_and!; [done|set_solver|done].
Qed.

Lemma sv_names_a θ w x v n : θ !! x = Some v → NVar x ∈ val_names w → n ∈ val_names v → n ∈ val_names (sv θ w).
Proof.
  destruct w as [y|l]; simpl.
  - intros Hx [= ->]%elem_of_list_singleton Hn. by rewrite Hx.
  - intros _ Hl. exfalso. unfold loc_names, pos_names in Hl. set_solver.
Qed.

Lemma sv_names_b θ w n : n ∈ val_names w → (∀ x, n = NVar x → θ !! x = None) → n ∈ val_names (sv θ w).
Proof.
  destruct w as [y|l]; simpl; [|done]. intros ->%elem_of_list_singleton Hn. rewrite (Hn y eq_refl). simpl. set_solver.
Qed.

Lemma loc_names_no_var l x : NVar x ∉ loc_names l.
Proof. unfold loc_names, pos_names. set_solver. Qed.

Lemma lty_names_no_var t x : NVar x ∉ lty_names t.
Proof. apply loc_names_no_var. Qed.

Lemma locs_names_no_var ls x : NVar x ∉ mjoin (loc_names <$> ls).
Proof. rewrite elem_of_mjoin_fmap. intros (l & _ & H). by apply loc_names_no_var in H. Qed.

Lemma locexpr_names_no_var le x : NVar x ∉ locexpr_names le.
Proof. destruct le; simpl; unfold lty_names, loc_names, pos_names; set_solver. Qed.

(** Every name of the result is a name of [e] that was not substituted
    away, or a name of a value substituted for a free variable of [e]. *)
Theorem vsub_FreeIn_d :
  (∀ e θ n, FreeIn n (vsub θ e) → FreeIn n e ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v) ∧
  (∀ p θ n, FreeInPat n (vsub_pat θ p) → FreeInPat n p ∨ ∃ x v, θ !! x = Some v ∧ FreeInPat (NVar x) p ∧ n ∈ val_names v).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θ n, FreeIn n (vsub θ e) → FreeIn n e ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v)
    (λ p, ∀ θ n, FreeInPat n (vsub_pat θ p) → FreeInPat n p ∨ ∃ x v, θ !! x = Some v ∧ FreeInPat (NVar x) p ∧ n ∈ val_names v)).
  - intros w θ n H. simpl in *. destruct (sv_names_d θ w n H) as [?|(x & v & ? & ? & ?)]; [by left|right; eauto].
  - intros f locs args θ n [H|H]; simpl in *; [by left; left|].
    rewrite elem_of_mjoin_fmap in H. destruct H as (w' & (w & -> & Hw)%elem_of_list_fmap & Hn).
    destruct (sv_names_d θ w n Hn) as [Hn'|(x & v & Hx & Hxw & Hv)].
    + left. right. apply elem_of_mjoin_fmap. eauto.
    + right. exists x, v. split_and!; [done| |done]. right. apply elem_of_mjoin_fmap. eauto.
  - intros K l args θ n [H|H]; simpl in *; [by left; left|].
    rewrite elem_of_mjoin_fmap in H. destruct H as (w' & (w & -> & Hw)%elem_of_list_fmap & Hn).
    destruct (sv_names_d θ w n Hn) as [Hn'|(x & v & Hx & Hxw & Hv)].
    + left. right. apply elem_of_mjoin_fmap. eauto.
    + right. exists x, v. split_and!; [done| |done]. right. apply elem_of_mjoin_fmap. eauto.
  - intros x t e1 e2 IH1 IH2 θ n H. simpl in *. destruct H as [H|[H|[H Hne]]].
    + by left; left.
    + destruct (IH1 θ n H) as [?|(y & v & ? & ? & ?)]; [by left; right; left|right; exists y, v; split_and!; auto].
    + destruct (IH2 (delete x θ) n H) as [?|(y & v & Hy & ? & ?)]; [by left; right; right|].
      right. exists y, v. apply lookup_delete_Some in Hy as [Hyx Hy]. split_and!; [done| |done].
      right; right. split; [done|congruence].
  - intros l le e IH θ n H. simpl in *. destruct H as [H|[H|[H Hne]]]; [by left; left|by left; right; left|].
    destruct (IH θ n H) as [?|(y & v & ? & ? & ?)]; [by left; right; right|].
    right. exists y, v. split_and!; [done| |done]. right; right. split; [done|congruence].
  - intros R τ e IH θ n [H Hne]. simpl in *. destruct (IH θ n H) as [?|(y & v & ? & ? & ?)]; [by left|].
    right. exists y, v. split_and!; [done|done|congruence|done].
  - intros w pats IH θ n H. simpl in *. destruct H as [H|H].
    + destruct (sv_names_d θ w n H) as [?|(x & v & ? & ? & ?)]; [by left; left|right; exists x, v; split_and!; auto].
    + induction IH as [|p ps IHp _ IHps]; simpl in *; [done|]. destruct H as [H|H].
      * destruct (IHp θ n H) as [?|(x & v & ? & ? & ?)]; [left; right; by left|right; exists x, v; split_and!; auto].
      * destruct (IHps H) as [[?|?]|(x & v & ? & [?|?] & ?)]; [by left; left|left; right; by right| |].
        -- right. exists x, v. split_and!; [done|by left|done].
        -- right. exists x, v. split_and!; [done|right; by right|done].
  - intros K bs e IH θ n H. simpl in *. destruct H as [H|[H Hnb]]; [by left; left|].
    destruct (IH _ n H) as [?|(y & v & Hy & ? & ?)]; [left; by right|].
    rewrite lookup_foldr_delete in Hy. destruct (decide (y ∈ bs.*1)) as [|Hyn]; [done|].
    right. exists y, v. split_and!; [done| |done]. right. split; [done|]. intros b Hb.
    split; [intros [= ->]; apply Hyn; apply elem_of_list_fmap; by exists b|done].
Qed.

(** Capture-avoidance: when no binder of [e] names a substituted value's
    names, a value substituted for a free variable has all its names free
    in the result. *)
Theorem vsub_FreeIn_a :
  (∀ e θ x v n, NoCapture θ e → θ !! x = Some v → FreeIn (NVar x) e → n ∈ val_names v → FreeIn n (vsub θ e)) ∧
  (∀ p θ x v n, (∀ m, m ∈ pat_binders_names p → ∀ y w, θ !! y = Some w → m ∉ val_names w) →
     θ !! x = Some v → FreeInPat (NVar x) p → n ∈ val_names v → FreeInPat n (vsub_pat θ p)).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θ x v n, NoCapture θ e → θ !! x = Some v → FreeIn (NVar x) e → n ∈ val_names v → FreeIn n (vsub θ e))
    (λ p, ∀ θ x v n, (∀ m, m ∈ pat_binders_names p → ∀ y w, θ !! y = Some w → m ∉ val_names w) →
       θ !! x = Some v → FreeInPat (NVar x) p → n ∈ val_names v → FreeInPat n (vsub_pat θ p)));
    unfold NoCapture; simpl.
  - intros w θ x v n _ Hx Hw Hn. by eapply sv_names_a.
  - intros f locs args θ x v n _ Hx [Hl|Hw] Hn; [by apply locs_names_no_var in Hl|].
    right. rewrite elem_of_mjoin_fmap in Hw |- *. destruct Hw as (w & Hw & Hxw).
    exists (sv θ w). split; [apply elem_of_list_fmap; eauto|by eapply sv_names_a].
  - intros K l args θ x v n _ Hx [Hl|Hw] Hn; [by apply loc_names_no_var in Hl|].
    right. rewrite elem_of_mjoin_fmap in Hw |- *. destruct Hw as (w & Hw & Hxw).
    exists (sv θ w). split; [apply elem_of_list_fmap; eauto|by eapply sv_names_a].
  - intros y t e1 e2 IH1 IH2 θ x v n Hc Hx Hf Hn. destruct Hf as [Hf|[Hf|[Hf Hne]]].
    + by apply lty_names_no_var in Hf.
    + right; left. apply (IH1 θ x v n); try done. intros m Hm. apply Hc. set_solver.
    + right; right. split.
      * apply (IH2 (delete y θ) x v n); try done.
        -- intros m Hm z w Hz. apply lookup_delete_Some in Hz as [_ Hz]. exact (Hc m ltac:(set_solver) z w Hz).
        -- rewrite lookup_delete_ne; [done|congruence].
      * intros ->. apply (Hc (NVar y) ltac:(set_solver) x v Hx Hn).
  - intros l le e IH θ x v n Hc Hx Hf Hn. destruct Hf as [Hf|[Hf|[Hf Hne]]]; [done|by apply locexpr_names_no_var in Hf|].
    right; right. split; [apply (IH θ x v n); try done; intros m Hm; apply Hc; set_solver|].
    intros ->. apply (Hc (NAtom (loc_atom l)) ltac:(set_solver) x v Hx Hn).
  - intros R τ e IH θ x v n Hc Hx [Hf Hne] Hn. split; [apply (IH θ x v n); try done; intros m Hm; apply Hc; set_solver|].
    intros ->. apply (Hc (NRegion R) ltac:(set_solver) x v Hx Hn).
  - intros w pats IH θ x v n Hc Hx Hf Hn. destruct Hf as [Hf|Hf]; [left; by eapply sv_names_a|right].
    assert (Hc' : ∀ p, p ∈ pats → ∀ m, m ∈ pat_binders_names p → ∀ y w, θ !! y = Some w → m ∉ val_names w).
    { intros p Hp m Hm. apply Hc. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
      apply elem_of_list_In, in_map_iff. exists p. split; [done|by apply elem_of_list_In]. }
    clear Hc. induction IH as [|p ps IHp _ IHps]; simpl in *; [done|]. destruct Hf as [Hf|Hf].
    + left. apply (IHp θ x v n); try done. apply Hc'. by left.
    + right. apply IHps; first [exact Hf | intros p' Hp'; apply Hc'; by right].
  - intros K bs e IH θ x v n Hc Hx Hf Hn. destruct Hf as [(b & Hb & Hf)|[Hf Hnb]]; [done|].
    right. split.
    + apply (IH _ x v n); try done.
      * intros m Hm y w Hy. rewrite lookup_foldr_delete in Hy. destruct (decide _); [done|].
        exact (Hc m ltac:(apply elem_of_app; by right) y w Hy).
      * rewrite lookup_foldr_delete. destruct (decide (x ∈ bs.*1)) as [Hin|]; [|done].
        exfalso. apply elem_of_list_fmap in Hin as (b & -> & Hb). by destruct (Hnb b Hb) as [? _].
    + intros b Hb. split; intros ->.
      * refine (Hc (NVar b.1) _ x v Hx Hn). apply elem_of_app; left; apply elem_of_mjoin_fmap; exists b; set_solver.
      * refine (Hc (NAtom (loc_atom (lty_loc b.2))) _ x v Hx Hn).
        apply elem_of_app; left; apply elem_of_mjoin_fmap; exists b; set_solver.
Qed.

(** A free occurrence that is not substituted stays free. *)
Theorem vsub_FreeIn_b :
  (∀ e θ n, FreeIn n e → (∀ x, n = NVar x → θ !! x = None) → FreeIn n (vsub θ e)) ∧
  (∀ p θ n, FreeInPat n p → (∀ x, n = NVar x → θ !! x = None) → FreeInPat n (vsub_pat θ p)).
Proof.
  apply (Expr_mutind (λ e, ∀ θ n, FreeIn n e → (∀ x, n = NVar x → θ !! x = None) → FreeIn n (vsub θ e))
    (λ p, ∀ θ n, FreeInPat n p → (∀ x, n = NVar x → θ !! x = None) → FreeInPat n (vsub_pat θ p))); simpl.
  - intros w θ n Hf Hn. by apply sv_names_b.
  - intros f locs args θ n [Hl|Hw] Hn; [by left|right]. rewrite elem_of_mjoin_fmap in Hw |- *.
    destruct Hw as (w & Hw & Hnw). exists (sv θ w). split; [apply elem_of_list_fmap; eauto|by apply sv_names_b].
  - intros K l args θ n [Hl|Hw] Hn; [by left|right]. rewrite elem_of_mjoin_fmap in Hw |- *.
    destruct Hw as (w & Hw & Hnw). exists (sv θ w). split; [apply elem_of_list_fmap; eauto|by apply sv_names_b].
  - intros x t e1 e2 IH1 IH2 θ n Hf Hn. destruct Hf as [Hf|[Hf|[Hf Hne]]]; [by left|right; left; by apply IH1|].
    right; right. split; [|done]. apply IH2; [done|]. intros y ->. rewrite lookup_delete_ne by congruence. by apply Hn.
  - intros l le e IH θ n Hf Hn. destruct Hf as [Hf|[Hf|[Hf Hne]]]; [by left|by right; left|].
    right; right. split; [by apply IH|done].
  - intros R τ e IH θ n [Hf Hne] Hn. split; [by apply IH|done].
  - intros w pats IH θ n Hf Hn. destruct Hf as [Hf|Hf]; [left; by apply sv_names_b|right].
    induction IH as [|p ps IHp _ IHps]; simpl in *; [done|]. destruct Hf as [Hf|Hf]; [left; by apply IHp|right; by apply IHps].
  - intros K bs e IH θ n Hf Hn. destruct Hf as [Hb|[Hf Hnb]]; [left; done|right].
    split; [|done]. apply IH; [done|]. intros y ->. rewrite lookup_foldr_delete.
    destruct (decide (y ∈ bs.*1)) as [|Hy]; [done|]. by apply Hn.
Qed.

(** [x⃗ ↦ v⃗] sends each [x_i] to [v_i] and fixes every other variable. *)
Lemma vec_subst_lookup xs vs θ :
  vec_subst xs vs = Some θ → length xs = length vs ∧ NoDup xs ∧
  (∀ i x v, xs !! i = Some x → vs !! i = Some v → θ !! x = Some v) ∧ (∀ x, x ∉ xs → θ !! x = None).
Proof.
  unfold vec_subst. destruct (decide _) as [[Hl Hnd]|]; [|done]. intros [= <-]. split_and!; [done|done| |].
  - intros i x v Hx Hv. apply elem_of_list_to_map_1; [rewrite fst_zip by lia; done|].
    apply elem_of_list_lookup_2 with i. by apply lookup_zip_pair.
  - intros x Hx. apply not_elem_of_list_to_map_1. rewrite fst_zip by lia. done.
Qed.

Lemma vec_subst_Some xs vs : length xs = length vs → NoDup xs → is_Some (vec_subst xs vs).
Proof. intros Hl Hnd. unfold vec_subst. rewrite decide_True by done. by eexists. Qed.
