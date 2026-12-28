(** * The region action at a bijection: every component commutes

    Throughout, [σ] is a bijection on regions with inverse [σ']
    (std++'s [Cancel (=) σ σ'] and [Inj (=) (=) σ]). This is the proof
    device of lem:subst-reg ([rswp R R_f] is one); [SoCal.Results.SubstReg]
    moves the result to [rrepl R R_f] by agreement on the derivation.

    The region typing environment is not mapped here. Every law that reads
    one takes two, [Θ] and [Θ₂], and asks only that [Θ₂] give the renamed
    region what [Θ] gives the original one ([Θ₂ !! σ R = Θ !! R]), at the
    one region the law reads. This is the pointwise form the source's
    generalized induction needs: a renamed node's environment agrees with
    the original's renamed one at every region the node reads, not
    everywhere.

    The laws:
    - positions and locations: inverse, injectivity, [pos_extend];
    - sets: membership both ways, union, singleton, list sets, filters by
      region, [bind_vars], [bind_locs];
    - constraint and allocation environments (key images): lookup both
      ways, insertion, deletion, [AEnvEq];
    - [Θ]-reads: [TyAt], [Observe], [PathsAt], [DescAt], [PathsReg],
      [StartedOnly]-free; the five operations;
    - names: occurrence lists, [AEnvOcc], [FreshCtx] for atoms and regions;
    - chains: [InFieldLinks], [InSources], [FieldChain], [ChainRoot]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Deriv Results.Deriv Chains Typing Results.Typing Coherent Results.Coherent
  KeyImage Results.KeyImage RegionMap Results.RegionMap Results.OutputAtoms.

Definition rg_name (h : Region → Region) (n : Name) : Name := match n with NRegion R => NRegion (h R) | _ => n end.
Definition rg_obs (h : Region → Region) (o : Obs) : Obs := match o with OPhi => OPhi | OLoc l => OLoc (rg_loc h l) end.

Section bij.
  Context {σ σ' : Region → Region} `{!Cancel (=) σ σ', !Inj (=) (=) σ}.

  Lemma rg_fg a : σ (σ' a) = a.
  Proof. apply (cancel σ σ'). Qed.
  Lemma rg_gf a : σ' (σ a) = a.
  Proof. apply (inj σ). apply rg_fg. Qed.

  (** ** Positions and locations *)

  Lemma rg_pos_fg ρ : rg_pos σ (rg_pos σ' ρ) = ρ.
  Proof. destruct ρ. unfold rg_pos. simpl. by rewrite rg_fg. Qed.
  Lemma rg_pos_gf ρ : rg_pos σ' (rg_pos σ ρ) = ρ.
  Proof. destruct ρ. unfold rg_pos. simpl. by rewrite rg_gf. Qed.
  Lemma rg_loc_fg l : rg_loc σ (rg_loc σ' l) = l.
  Proof. destruct l. unfold rg_loc. simpl. by rewrite rg_pos_fg. Qed.
  Lemma rg_loc_gf l : rg_loc σ' (rg_loc σ l) = l.
  Proof. destruct l. unfold rg_loc. simpl. by rewrite rg_pos_gf. Qed.

  Lemma rg_pos_inj ρ1 ρ2 : rg_pos σ ρ1 = rg_pos σ ρ2 → ρ1 = ρ2.
  Proof. intros H. by rewrite <-(rg_pos_gf ρ1), <-(rg_pos_gf ρ2), H. Qed.
  Lemma rg_loc_inj l1 l2 : rg_loc σ l1 = rg_loc σ l2 → l1 = l2.
  Proof. intros H. by rewrite <-(rg_loc_gf l1), <-(rg_loc_gf l2), H. Qed.

  Local Instance rg_loc_cancel : Cancel (=) (rg_loc σ) (rg_loc σ').
  Proof. intros l. apply rg_loc_fg. Qed.
  Local Instance rg_loc_inj' : Inj (=) (=) (rg_loc σ).
  Proof. intros l1 l2. apply rg_loc_inj. Qed.

  Lemma rg_pos_extend ρ π : rg_pos σ (pos_extend ρ π) = pos_extend (rg_pos σ ρ) π.
  Proof. done. Qed.

  Lemma rg_loc_MkLoc_iff y a R π : rg_loc σ y = MkLoc a (MkPos (σ R) π) ↔ y = MkLoc a (MkPos R π).
  Proof. split; [|by intros ->]. intros H. apply rg_loc_inj. by rewrite H. Qed.

  Lemma rg_loc_eq_iff y z : rg_loc σ y = rg_loc σ z ↔ y = z.
  Proof. split; [apply rg_loc_inj|by intros ->]. Qed.

  Lemma forall_rg_loc (P : Loc → Prop) : (∀ y, P (rg_loc σ y)) → ∀ x, P x.
  Proof. intros H x. rewrite <-(rg_loc_fg x). apply H. Qed.

  (** ** Sets *)

  Lemma rg_locset_iff X x : x ∈ rg_locset σ X ↔ rg_loc σ' x ∈ X.
  Proof.
    unfold rg_locset. rewrite elem_of_map. split.
    - intros (y & -> & Hy). by rewrite rg_loc_gf.
    - intros H. exists (rg_loc σ' x). by rewrite rg_loc_fg.
  Qed.

  Lemma rg_locset_bij X l : rg_loc σ l ∈ rg_locset σ X ↔ l ∈ X.
  Proof. by rewrite rg_locset_iff, rg_loc_gf. Qed.

  Lemma rg_locset_nin l X : l ∉ X → rg_loc σ l ∉ rg_locset σ X.
  Proof. by rewrite rg_locset_bij. Qed.

  Lemma rg_locset_union X Y : rg_locset σ (X ∪ Y) = rg_locset σ X ∪ rg_locset σ Y.
  Proof. apply set_map_union_L. Qed.

  Lemma rg_locset_singleton l : rg_locset σ {[l]} = {[rg_loc σ l]}.
  Proof. apply set_map_singleton_L. Qed.

  Lemma rg_locset_empty : rg_locset σ ∅ = ∅.
  Proof. apply set_map_empty. Qed.

  Lemma rg_locset_filter (P P' : Loc → Prop) `{∀ x, Decision (P x), ∀ x, Decision (P' x)} X :
    (∀ l, P' (rg_loc σ l) ↔ P l) → rg_locset σ (filter P X) = filter P' (rg_locset σ X).
  Proof.
    intros HP. apply set_eq. intros x. rewrite elem_of_filter, !rg_locset_iff, elem_of_filter.
    rewrite <-(HP (rg_loc σ' x)), rg_loc_fg. done.
  Qed.

  Lemma rg_locset_list_to_set (ls : list Loc) : rg_locset σ (list_to_set ls) = list_to_set (rg_loc σ <$> ls).
  Proof.
    apply set_eq. intros x. rewrite rg_locset_iff, !elem_of_list_to_set, elem_of_list_fmap. split.
    - intros H. exists (rg_loc σ' x). by rewrite rg_loc_fg.
    - intros (y & -> & Hy). by rewrite rg_loc_gf.
  Qed.

  Lemma rg_tenv_insert Γ x t : rg_tenv σ (<[x := t]> Γ) = <[x := rg_lty σ t]> (rg_tenv σ Γ).
  Proof. apply fmap_insert. Qed.

  Lemma lookup_rg_tenv Γ x : rg_tenv σ Γ !! x = rg_lty σ <$> Γ !! x.
  Proof. apply lookup_fmap. Qed.

  Lemma rg_bind_vars Γ bs : rg_tenv σ (bind_vars Γ bs) = bind_vars (rg_tenv σ Γ) (rg_binder σ <$> bs).
  Proof.
    unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ; simpl; [done|].
    rewrite IH, rg_tenv_insert. done.
  Qed.

  Lemma rg_bind_locs Σ bs : rg_locset σ (bind_locs Σ bs) = bind_locs (rg_locset σ Σ) (rg_binder σ <$> bs).
  Proof.
    unfold bind_locs. rewrite rg_locset_union, rg_locset_list_to_set. f_equal. f_equal.
    rewrite <-!list_fmap_compose. apply list_fmap_ext. done.
  Qed.

  (** ** Key images *)

  Lemma rg_cenv_bij C k : rg_cenv σ C !! rg_loc σ k = rg_le σ <$> C !! k.
  Proof. unfold rg_cenv. apply kimg_bij. Qed.

  Lemma rg_cenv_bij' C k : rg_cenv σ C !! k = rg_le σ <$> C !! rg_loc σ' k.
  Proof. unfold rg_cenv. apply kimg_bij'. Qed.

  Lemma rg_cenv_insert C k v : rg_cenv σ (<[k := v]> C) = <[rg_loc σ k := rg_le σ v]> (rg_cenv σ C).
  Proof. unfold rg_cenv. apply kimg_insert. Qed.

  Lemma rg_aenv_bij A R : rg_aenv σ A !! σ R = A !! R.
  Proof. unfold rg_aenv. rewrite kimg_bij. apply option_fmap_id. Qed.

  Lemma rg_aenv_bij' A R : rg_aenv σ A !! R = A !! σ' R.
  Proof. unfold rg_aenv. rewrite kimg_bij'. apply option_fmap_id. Qed.

  Lemma rg_aenv_insert A R s : rg_aenv σ (<[R := s]> A) = <[σ R := s]> (rg_aenv σ A).
  Proof. unfold rg_aenv. apply kimg_insert. Qed.

  Lemma rg_aenv_delete A R : rg_aenv σ (delete R A) = delete (σ R) (rg_aenv σ A).
  Proof. unfold rg_aenv. apply kimg_delete. Qed.

  Lemma rg_aenv_proper A1 A2 : AEnvEq A1 A2 → AEnvEq (rg_aenv σ A1) (rg_aenv σ A2).
  Proof. intros H R. rewrite !rg_aenv_bij'. apply H. Qed.

  Lemma rg_alctx_proper Ω1 Ω2 : AlCtxEq Ω1 Ω2 → AlCtxEq (rg_alctx σ Ω1) (rg_alctx σ Ω2).
  Proof.
    destruct Ω1 as [A1 N1 U1], Ω2 as [A2 N2 U2]. intros (HA & HN & HU). simpl in *. subst.
    refine (conj _ (conj eq_refl eq_refl)). by apply rg_aenv_proper.
  Qed.

  (** ** Reads of the region typing environment *)

  Section theta.
    Context (DD : Decls) (Θ Θ2 : Theta).

    Lemma TyAt_rg ρ τ : Θ2 !! σ (pos_region ρ) = Θ !! pos_region ρ → TyAt DD Θ ρ τ → TyAt DD Θ2 (rg_pos σ ρ) τ.
    Proof. intros HΘ (τR & HR & Ht). exists τR. simpl. by rewrite HΘ. Qed.

    Lemma Observe_rg A R π o :
      Θ2 !! σ R = Θ !! R → Observe DD Θ A R π o → Observe DD Θ2 (rg_aenv σ A) (σ R) π (rg_obs σ o).
    Proof.
      intros HΘ (τR & HR & Hp & [(HA & ->)|(F & L & HA & HF & ->)]); exists τR; rewrite HΘ; split_and!; try done.
      - left. by rewrite rg_aenv_bij, HA.
      - right. exists F, L. by rewrite rg_aenv_bij, HA.
    Qed.

    Lemma ObsAt_rg A ρ o :
      Θ2 !! σ (pos_region ρ) = Θ !! pos_region ρ → ObsAt DD Θ A ρ o → ObsAt DD Θ2 (rg_aenv σ A) (rg_pos σ ρ) (rg_obs σ o).
    Proof. apply Observe_rg. Qed.

    Lemma PathsAt_rg ρ πc :
      Θ2 !! σ (pos_region ρ) = Θ !! pos_region ρ → PathsAt DD Θ ρ πc ↔ PathsAt DD Θ2 (rg_pos σ ρ) πc.
    Proof.
      intros HΘ. split; intros (τ & (τR & HR & Ht) & Hp); exists τ; split; [|done| |done]; exists τR; simpl in *;
        [by rewrite HΘ|by rewrite <-HΘ].
    Qed.

    Lemma DescAt_rg ρ q :
      Θ2 !! σ (pos_region ρ) = Θ !! pos_region ρ → DescAt DD Θ ρ q ↔ DescAt DD Θ2 (rg_pos σ ρ) q.
    Proof. intros HΘ. unfold DescAt. simpl. by rewrite HΘ. Qed.

    Lemma PathsReg_rg R π : Θ2 !! σ R = Θ !! R → PathsReg DD Θ R π ↔ PathsReg DD Θ2 (σ R) π.
    Proof. intros HΘ. unfold PathsReg. by rewrite HΘ. Qed.

    Lemma a_start_rg A R L A1 : Θ2 !! σ R = Θ !! R →
      opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → opt_rel AEnvEq (a_start DD Θ2 (rg_aenv σ A) (σ R) L) (Some (rg_aenv σ A1)).
    Proof.
      intros HΘ. destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_start_Some in E as (τR & HR & ->).
      assert (E' : a_start DD Θ2 (rg_aenv σ A) (σ R) L = Some (<[σ R := Started (fam_const DD τR L)]> (rg_aenv σ A)))
        by (apply a_start_Some; exists τR; by rewrite HΘ).
      rewrite E'. simpl. rewrite <-(rg_aenv_proper _ _ Heq). rewrite rg_aenv_insert. reflexivity.
    Qed.

    Lemma a_point_rg A R π L A1 : Θ2 !! σ R = Θ !! R →
      opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → opt_rel AEnvEq (a_point DD Θ2 (rg_aenv σ A) (σ R) π L) (Some (rg_aenv σ A1)).
    Proof.
      intros HΘ. destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_point_Some in E as (τR & F & HR & Hp & HA & ->).
      assert (E' : a_point DD Θ2 (rg_aenv σ A) (σ R) π L = Some (<[σ R := Started (fam_point F π L)]> (rg_aenv σ A))).
      { apply a_point_Some. exists τR, F. rewrite HΘ, rg_aenv_bij. by split_and!. }
      rewrite E'. simpl. rewrite <-(rg_aenv_proper _ _ Heq). rewrite rg_aenv_insert. reflexivity.
    Qed.

    Lemma a_desc_rg A R π L A1 : Θ2 !! σ R = Θ !! R →
      opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → opt_rel AEnvEq (a_desc DD Θ2 (rg_aenv σ A) (σ R) π L) (Some (rg_aenv σ A1)).
    Proof.
      intros HΘ. destruct (a_desc DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_desc_Some in E as (τR & F & HR & Hp & HA & ->).
      assert (E' : a_desc DD Θ2 (rg_aenv σ A) (σ R) π L = Some (<[σ R := Started (fam_desc DD τR π L F)]> (rg_aenv σ A))).
      { apply a_desc_Some. exists τR, F. rewrite HΘ, rg_aenv_bij. by split_and!. }
      rewrite E'. simpl. rewrite <-(rg_aenv_proper _ _ Heq). rewrite rg_aenv_insert. reflexivity.
    Qed.
  End theta.

  Lemma a_insert_rg A R A1 :
    opt_rel AEnvEq (a_insert A R) (Some A1) → opt_rel AEnvEq (a_insert (rg_aenv σ A) (σ R)) (Some (rg_aenv σ A1)).
  Proof.
    destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl. intros Heq.
    apply a_insert_Some in E as [HN ->].
    assert (E' : a_insert (rg_aenv σ A) (σ R) = Some (<[σ R := Unstarted]> (rg_aenv σ A)))
      by (apply a_insert_Some; by rewrite rg_aenv_bij, HN).
    rewrite E'. simpl. rewrite <-(rg_aenv_proper _ _ Heq). rewrite rg_aenv_insert. reflexivity.
  Qed.

  Lemma a_remove_rg A R : rg_aenv σ (a_remove A R) = a_remove (rg_aenv σ A) (σ R).
  Proof. apply rg_aenv_delete. Qed.

  (** ** Names *)

  Lemma rg_name_fg n : rg_name σ (rg_name σ' n) = n.
  Proof. destruct n; simpl; by rewrite ?rg_fg. Qed.
  Lemma rg_name_gf n : rg_name σ' (rg_name σ n) = n.
  Proof. destruct n; simpl; by rewrite ?rg_gf. Qed.

  Lemma elem_of_rg_names n (ns : list Name) : n ∈ rg_name σ <$> ns ↔ rg_name σ' n ∈ ns.
  Proof.
    rewrite elem_of_list_fmap. split.
    - intros (m & -> & Hm). by rewrite rg_name_gf.
    - intros H. exists (rg_name σ' n). by rewrite rg_name_fg.
  Qed.

  Lemma loc_names_rg l : loc_names (rg_loc σ l) = rg_name σ <$> loc_names l.
  Proof. done. Qed.
  Lemma lty_names_rg t : lty_names (rg_lty σ t) = rg_name σ <$> lty_names t.
  Proof. done. Qed.
  Lemma locexpr_names_rg le : locexpr_names (rg_le σ le) = rg_name σ <$> locexpr_names le.
  Proof. by destruct le. Qed.
  Lemma val_names_rg v : val_names (rg_val σ v) = rg_name σ <$> val_names v.
  Proof. by destruct v. Qed.

  Local Lemma join_cons {A} (x : list A) (l : list (list A)) : mjoin (x :: l) = x ++ mjoin l.
  Proof. done. Qed.

  Local Lemma mjoin_fmap_names {A} (h : A → list Name) (h' : A → list Name) (k : A → A) (l : list A) :
    (∀ x, h' (k x) = rg_name σ <$> h x) → mjoin (h' <$> (k <$> l)) = rg_name σ <$> mjoin (h <$> l).
  Proof.
    intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons, !join_cons, fmap_app, IH, H. done.
  Qed.

  Lemma expr_names_rg e : expr_names (rg_expr σ e) = rg_name σ <$> expr_names e.
  Proof.
    induction e using Expr_ind' with (Q := λ p, pat_names (rg_pat σ p) = rg_name σ <$> pat_names p); simpl;
      change (list_fmap Name Name (rg_name σ)) with (fmap (M := list) (rg_name σ)).
    - apply val_names_rg.
    - rewrite fmap_app. f_equal. f_equal.
      + apply mjoin_fmap_names. intros. apply loc_names_rg.
      + apply mjoin_fmap_names. intros. apply val_names_rg.
    - do 2 f_equal. apply mjoin_fmap_names. intros. apply val_names_rg.
    - do 3 f_equal. by rewrite fmap_app, IHe1, IHe2.
    - do 2 f_equal. by rewrite fmap_app, locexpr_names_rg, IHe.
    - by rewrite IHe.
    - rewrite fmap_app, val_names_rg. f_equal. induction H as [|p pats Hp _ IHp]; [done|]. cbn [map].
      rewrite !join_cons, fmap_app, Hp, IHp. done.
    - rewrite fmap_app, IHe. f_equal. apply mjoin_fmap_names. intros [x t]. done.
  Qed.

  Lemma pat_names_rg p : pat_names (rg_pat σ p) = rg_name σ <$> pat_names p.
  Proof.
    destruct p as [K bs e]. simpl. change (list_fmap Name Name (rg_name σ)) with (fmap (M := list) (rg_name σ)).
    rewrite fmap_app, expr_names_rg. f_equal. apply mjoin_fmap_names. intros [x t]. done.
  Qed.

  Lemma tenv_names_rg Γ n : n ∈ tenv_names (rg_tenv σ Γ) ↔ rg_name σ' n ∈ tenv_names Γ.
  Proof.
    rewrite !elem_of_tenv_names. split.
    - intros (x & t & Hx & Hn). rewrite lookup_rg_tenv in Hx.
      destruct (Γ !! x) as [t0|] eqn:Hx0; simpl in Hx; [|done]. injection Hx as <-. exists x, t0. split; [done|].
      destruct Hn as [->|Hn]; [by left|right]. rewrite lty_names_rg in Hn. by apply elem_of_rg_names in Hn.
    - intros (x & t & Hx & Hn). exists x, (rg_lty σ t). rewrite lookup_rg_tenv, Hx. split; [done|].
      destruct Hn as [Hn|Hn].
      + left. rewrite <-(rg_name_fg n), Hn. done.
      + right. rewrite lty_names_rg. by apply elem_of_rg_names.
  Qed.

  Lemma locset_names_rg X n : n ∈ locset_names (rg_locset σ X) ↔ rg_name σ' n ∈ locset_names X.
  Proof.
    rewrite !elem_of_locset_names. split.
    - intros (l & Hl & Hn). apply rg_locset_iff in Hl. exists (rg_loc σ' l). split; [done|].
      rewrite <-(rg_loc_fg l), loc_names_rg in Hn. by apply elem_of_rg_names in Hn.
    - intros (l & Hl & Hn). exists (rg_loc σ l). split; [by apply rg_locset_bij|].
      rewrite loc_names_rg. by apply elem_of_rg_names.
  Qed.

  Lemma cenv_names_rg C n : n ∈ cenv_names (rg_cenv σ C) ↔ rg_name σ' n ∈ cenv_names C.
  Proof.
    rewrite !elem_of_cenv_names. split.
    - intros (l & le & Hl & Hn). rewrite rg_cenv_bij' in Hl.
      destruct (C !! rg_loc σ' l) as [le0|] eqn:Hl0; simpl in Hl; [|done]. injection Hl as <-.
      exists (rg_loc σ' l), le0. split; [done|]. rewrite locexpr_names_rg in Hn.
      destruct Hn as [Hn|Hn]; [left|right; by apply elem_of_rg_names in Hn].
      rewrite <-(rg_loc_fg l), loc_names_rg in Hn. by apply elem_of_rg_names in Hn.
    - intros (l & le & Hl & Hn). exists (rg_loc σ l), (rg_le σ le). rewrite rg_cenv_bij, Hl. split; [done|].
      rewrite loc_names_rg, locexpr_names_rg. destruct Hn; [left|right]; by apply elem_of_rg_names.
  Qed.

  Lemma AEnvOcc_rg A n : AEnvOcc (rg_aenv σ A) n ↔ AEnvOcc A (rg_name σ' n).
  Proof.
    split.
    - intros (R & s & HR & Hn). rewrite rg_aenv_bij' in HR. exists (σ' R), s. split; [done|].
      destruct Hn as [->|Hn]; [by left|right]. destruct s as [|F]; simpl in *; [done|].
      destruct Hn as (π & L & HF & ->). by exists π, L.
    - intros (R & s & HR & Hn). exists (σ R), s. rewrite rg_aenv_bij. split; [done|].
      destruct Hn as [Hn|Hn]; [left; rewrite <-(rg_name_fg n), Hn; done|right].
      destruct s as [|F]; simpl in *; [done|]. destruct Hn as (π & L & HF & Hn). exists π, L. split; [done|].
      by rewrite <-(rg_name_fg n), Hn.
  Qed.

  Lemma FreshCtx_rg a G Ω : FreshCtx a G Ω → FreshCtx (rg_name σ a) (rg_tyctx σ G) (rg_alctx σ Ω).
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U]. intros (H1 & H2 & H3 & H4 & H5 & H6). unfold FreshCtx, Fresh in *. simpl in *.
    split_and!.
    - rewrite tenv_names_rg, rg_name_gf. done.
    - rewrite locset_names_rg, rg_name_gf. done.
    - rewrite cenv_names_rg, rg_name_gf. done.
    - unfold AFresh. rewrite AEnvOcc_rg, rg_name_gf. done.
    - rewrite locset_names_rg, rg_name_gf. done.
    - rewrite locset_names_rg, rg_name_gf. done.
  Qed.

  (** ** Chains *)

  Lemma InFieldLinks_rg C l : InFieldLinks C l → InFieldLinks (rg_cenv σ C) (rg_loc σ l).
  Proof. intros (l' & K & j & t & H). exists (rg_loc σ l'), K, j, (rg_lty σ t). by rewrite rg_cenv_bij, H. Qed.

  Lemma InFieldLinks_rg_inv C l : InFieldLinks (rg_cenv σ C) (rg_loc σ l) → InFieldLinks C l.
  Proof.
    intros (l' & K & j & t & H). rewrite rg_cenv_bij in H. destruct (C !! l) as [le|] eqn:Hl; simpl in H; [|done].
    injection H as H. destruct le as [| | |l1 K1 j1 t1]; simpl in H; try discriminate. by exists l1, K1, j1, t1.
  Qed.

  Lemma le_source_rg le : le_source (rg_le σ le) = rg_loc σ <$> le_source le.
  Proof. by destruct le. Qed.

  Lemma InSources_rg_inv C l : InSources (rg_cenv σ C) (rg_loc σ l) → InSources C l.
  Proof.
    intros (l1 & le & H & Hs). rewrite rg_cenv_bij' in H. destruct (C !! rg_loc σ' l1) as [le0|] eqn:Hl; simpl in H; [|done].
    injection H as <-. exists (rg_loc σ' l1), le0. split; [done|]. rewrite le_source_rg in Hs.
    destruct (le_source le0) as [s0|]; simpl in Hs; [|done]. assert (s0 = l) as -> by (apply rg_loc_inj; congruence). done.
  Qed.

  Lemma FieldChain_rg DD C l0 K j l' :
    FieldChain DD C l0 K j l' → FieldChain DD (rg_cenv σ C) (rg_loc σ l0) K j (rg_loc σ l').
  Proof.
    intros (Hj & Hpos & Ls & Hlen & H0 & Hlast & Hlinks). split_and!; [done|simpl; by rewrite Hpos|].
    exists Ls. split_and!; [done|done|done|].
    intros k Hk1 Hk2. destruct (Hlinks k Hk1 Hk2) as (ak & ak1 & τk & Hak & Hak1 & Htof & HC).
    exists ak, ak1, τk. split_and!; [done|done|done|].
    change (MkLoc ak (loc_pos (rg_loc σ l0))) with (rg_loc σ (MkLoc ak (loc_pos l0))).
    rewrite rg_cenv_bij, HC. done.
  Qed.

  Lemma ChainRoot_rg C l r : ChainRoot C l r → ChainRoot (rg_cenv σ C) (rg_loc σ l) (rg_loc σ r).
  Proof.
    induction 1 as [l Hl|l l' K k t r Hc Hpos Hr IH].
    - apply CR_base. intros H. by apply Hl, InFieldLinks_rg_inv.
    - apply (CR_step _ _ (rg_loc σ l') K k (rg_lty σ t)); [by rewrite rg_cenv_bij, Hc|simpl; by rewrite Hpos|exact IH].
  Qed.
End bij.
