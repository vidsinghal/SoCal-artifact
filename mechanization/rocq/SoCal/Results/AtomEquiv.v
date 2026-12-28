(** * The atom action at a bijection: every component commutes

    Throughout, [f] is a bijection on atoms with inverse [g]. This is the
    proof device for lem:rename-atom ([swp L L_f] is one, its own inverse):
    at a bijection every membership, non-membership, lookup, occurrence and
    freshness statement transports exactly, with no side condition.
    [SoCal.Results.RenameAtom] then moves the result to the source's
    replacement [repl L L_f] by agreement on the derivation's support.

    The laws:
    - sets: membership both ways, union, singleton, position-only filters;
    - type environments: insertion, [bind_vars], [bind_locs];
    - constraint environments: lookup both ways (no collision: [f] is
      injective), insertion;
    - allocation environments: [AEnvEq], insertion, deletion, observation,
      and the five operations ([a_start], [a_point], [a_desc], [a_insert],
      [a_remove]);
    - names: every occurrence list is the image under [am_name f], and
      membership transports; occurrence in allocation environments;
      freshness ([FreshCtx]);
    - chains: [InFieldLinks], [InSources], [FieldChain], [ChainRoot]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Results.Syntax Names
  Results.Names Envs Results.Envs Deriv Results.Deriv Chains Typing Results.Typing Rename Admission Coherent
  Results.Coherent AtomMap Results.AtomMap Results.OutputAtoms.

(** The action on names: atoms renamed, regions and variables fixed. *)
Definition am_name (f : Atom → Atom) (n : Name) : Name := match n with NAtom L => NAtom (f L) | _ => n end.

Definition am_obs (f : Atom → Atom) (o : Obs) : Obs := match o with OPhi => OPhi | OLoc l => OLoc (am_loc f l) end.

(** [g] is [f]'s two-sided inverse, stated with std++'s classes: [f ∘ g]
    is the identity ([Cancel]) and [f] is injective ([Inj]), so [g ∘ f] is
    the identity too ([am_gf]). *)
Global Instance swp_cancel L Lf : Cancel (=) (swp L Lf) (swp L Lf).
Proof. intros a. apply swp_invol. Qed.

Global Instance swp_inj L Lf : Inj (=) (=) (swp L Lf).
Proof. intros a b H. by rewrite <-(swp_invol L Lf a), H, swp_invol. Qed.

Section bij.
  Context {f g : Atom → Atom} `{!Cancel (=) f g, !Inj (=) (=) f}.

  Lemma am_fg a : f (g a) = a.
  Proof. apply (cancel f g). Qed.
  Lemma am_gf a : g (f a) = a.
  Proof. apply (inj f). apply am_fg. Qed.

  Local Lemma Hfg a : f (g a) = a.
  Proof. apply am_fg. Qed.
  Local Lemma Hgf a : g (f a) = a.
  Proof. apply am_gf. Qed.

  (** ** Locations *)

  Lemma am_loc_fg l : am_loc f (am_loc g l) = l.
  Proof. destruct l. unfold am_loc. simpl. by rewrite Hfg. Qed.

  Lemma am_loc_gf l : am_loc g (am_loc f l) = l.
  Proof. destruct l. unfold am_loc. simpl. by rewrite Hgf. Qed.

  Lemma am_loc_inj l1 l2 : am_loc f l1 = am_loc f l2 → l1 = l2.
  Proof. intros H. by rewrite <-(am_loc_gf l1), <-(am_loc_gf l2), H. Qed.

  Lemma f_inj a b : f a = f b → a = b.
  Proof. intros H. by rewrite <-(Hgf a), <-(Hgf b), H. Qed.

  Lemma am_loc_eq_iff l a ρ : am_loc f l = MkLoc a ρ ↔ l = MkLoc (g a) ρ.
  Proof.
    destruct l as [b ρ']. unfold am_loc. simpl. split.
    - intros [= <- <-]. by rewrite Hgf.
    - intros [= -> ->]. by rewrite Hfg.
  Qed.

  Lemma am_loc_MkLoc a ρ : am_loc f (MkLoc a ρ) = MkLoc (f a) ρ.
  Proof. done. Qed.

  (** ** Sets *)

  Lemma am_locset_iff X x : x ∈ am_locset f X ↔ am_loc g x ∈ X.
  Proof.
    rewrite elem_of_am_locset. split.
    - intros (y & -> & Hy). by rewrite am_loc_gf.
    - intros H. exists (am_loc g x). by rewrite am_loc_fg.
  Qed.

  Lemma am_locset_bij X l : am_loc f l ∈ am_locset f X ↔ l ∈ X.
  Proof. by rewrite am_locset_iff, am_loc_gf. Qed.

  Lemma am_locset_union X Y : am_locset f (X ∪ Y) = am_locset f X ∪ am_locset f Y.
  Proof. apply set_map_union_L. Qed.

  Lemma am_locset_singleton l : am_locset f {[l]} = {[am_loc f l]}.
  Proof. apply set_map_singleton_L. Qed.

  Lemma am_locset_filter (P : Loc → Prop) `{∀ x, Decision (P x)} X :
    (∀ l, P (am_loc f l) ↔ P l) → am_locset f (filter P X) = filter P (am_locset f X).
  Proof.
    intros HP. apply set_eq. intros x. rewrite elem_of_filter, !am_locset_iff, elem_of_filter.
    rewrite <-(HP (am_loc g x)), am_loc_fg. done.
  Qed.

  Lemma am_locset_list_to_set (ls : list Loc) : am_locset f (list_to_set ls) = list_to_set (am_loc f <$> ls).
  Proof.
    apply set_eq. intros x. rewrite am_locset_iff, !elem_of_list_to_set, elem_of_list_fmap. split.
    - intros H. exists (am_loc g x). by rewrite am_loc_fg.
    - intros (y & -> & Hy). by rewrite am_loc_gf.
  Qed.

  (** ** Type environments *)

  Lemma am_tenv_insert Γ x t : am_tenv f (<[x := t]> Γ) = <[x := am_lty f t]> (am_tenv f Γ).
  Proof. apply fmap_insert. Qed.

  Lemma am_bind_vars Γ bs : am_tenv f (bind_vars Γ bs) = bind_vars (am_tenv f Γ) (am_binder f <$> bs).
  Proof.
    unfold bind_vars. revert Γ. induction bs as [|b bs IH]; intros Γ; simpl; [done|].
    rewrite IH, am_tenv_insert. done.
  Qed.

  Lemma am_bind_locs Σ bs : am_locset f (bind_locs Σ bs) = bind_locs (am_locset f Σ) (am_binder f <$> bs).
  Proof.
    unfold bind_locs. rewrite am_locset_union, am_locset_list_to_set. f_equal. f_equal.
    rewrite <-!list_fmap_compose. apply list_fmap_ext. done.
  Qed.

  (** ** Constraint environments *)

  Lemma am_cenv_bij C k : am_cenv f C !! am_loc f k = am_le f <$> C !! k.
  Proof. apply am_cenv_inj. intros k2 _ Heq. by apply am_loc_inj. Qed.

  Lemma am_cenv_bij' C k : am_cenv f C !! k = am_le f <$> C !! am_loc g k.
  Proof. rewrite <-am_cenv_bij. by rewrite am_loc_fg. Qed.

  Lemma am_cenv_insert C k v : am_cenv f (<[k := v]> C) = <[am_loc f k := am_le f v]> (am_cenv f C).
  Proof.
    apply map_eq. intros x. rewrite am_cenv_bij'. destruct (decide (x = am_loc f k)) as [->|Hne].
    - rewrite am_loc_gf, !lookup_insert. done.
    - rewrite (lookup_insert_ne (am_cenv f C)) by done. rewrite lookup_insert_ne; [by rewrite am_cenv_bij'|].
      intros Heq. apply Hne. by rewrite Heq, am_loc_fg.
  Qed.

  (** ** Allocation environments *)

  Lemma am_aenv_proper A1 A2 : AEnvEq A1 A2 → AEnvEq (am_aenv f A1) (am_aenv f A2).
  Proof.
    intros H R. rewrite !lookup_am_aenv. specialize (H R).
    destruct (A1 !! R) as [[|F1]|], (A2 !! R) as [[|F2]|]; simpl in *; try done.
    intros π. unfold am_fam. by rewrite H.
  Qed.

  Lemma am_aenv_insert A R s : am_aenv f (<[R := s]> A) = <[R := am_state f s]> (am_aenv f A).
  Proof. apply fmap_insert. Qed.

  Lemma am_aenv_delete A R : am_aenv f (delete R A) = delete R (am_aenv f A).
  Proof. apply fmap_delete. Qed.

  Section ops.
    Context (DD : Decls) (Θ : Theta).

    Lemma Observe_am A R π o : Observe DD Θ A R π o → Observe DD Θ (am_aenv f A) R π (am_obs f o).
    Proof.
      intros (τR & HR & Hp & [(HA & ->)|(F & L & HA & HF & ->)]); exists τR; split_and!; try done.
      - left. rewrite lookup_am_aenv, HA. done.
      - right. exists (am_fam f F), (f L). rewrite lookup_am_aenv, HA. split_and!; [done| |done].
        unfold am_fam. by rewrite HF.
    Qed.

    Lemma ObsAt_am A ρ o : ObsAt DD Θ A ρ o → ObsAt DD Θ (am_aenv f A) ρ (am_obs f o).
    Proof. apply Observe_am. Qed.

    Lemma am_fam_const τ L : FamEq (am_fam f (fam_const DD τ L)) (fam_const DD τ (f L)).
    Proof. intros π. unfold am_fam, fam_const. by destruct (decide _). Qed.

    Lemma am_fam_point F π L : FamEq (am_fam f (fam_point F π L)) (fam_point (am_fam f F) π (f L)).
    Proof. intros π'. unfold am_fam, fam_point. by destruct (decide _). Qed.

    Lemma am_fam_desc τR π L F : FamEq (am_fam f (fam_desc DD τR π L F)) (fam_desc DD τR π (f L) (am_fam f F)).
    Proof. intros π'. unfold am_fam, fam_desc. by destruct (decide _). Qed.

    Lemma a_start_am A R L A1 :
      opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → opt_rel AEnvEq (a_start DD Θ (am_aenv f A) R (f L)) (Some (am_aenv f A1)).
    Proof.
      destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_start_Some in E as (τR & HR & ->).
      assert (E' : a_start DD Θ (am_aenv f A) R (f L) = Some (<[R := Started (fam_const DD τR (f L))]> (am_aenv f A)))
        by (apply a_start_Some; by exists τR).
      rewrite E'. simpl. rewrite <-(am_aenv_proper _ _ Heq). rewrite am_aenv_insert. simpl.
      apply AEnvEq_insert; [reflexivity|]. simpl. symmetry. apply am_fam_const.
    Qed.

    Lemma a_point_am A R π L A1 :
      opt_rel AEnvEq (a_point DD Θ A R π L) (Some A1) → opt_rel AEnvEq (a_point DD Θ (am_aenv f A) R π (f L)) (Some (am_aenv f A1)).
    Proof.
      destruct (a_point DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_point_Some in E as (τR & F & HR & Hp & HA & ->).
      assert (E' : a_point DD Θ (am_aenv f A) R π (f L) = Some (<[R := Started (fam_point (am_fam f F) π (f L))]> (am_aenv f A))).
      { apply a_point_Some. exists τR, (am_fam f F). split_and!; [done|done| |done]. by rewrite lookup_am_aenv, HA. }
      rewrite E'. simpl. rewrite <-(am_aenv_proper _ _ Heq). rewrite am_aenv_insert. simpl.
      apply AEnvEq_insert; [reflexivity|]. simpl. symmetry. apply am_fam_point.
    Qed.

    Lemma a_desc_am A R π L A1 :
      opt_rel AEnvEq (a_desc DD Θ A R π L) (Some A1) → opt_rel AEnvEq (a_desc DD Θ (am_aenv f A) R π (f L)) (Some (am_aenv f A1)).
    Proof.
      destruct (a_desc DD Θ A R π L) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_desc_Some in E as (τR & F & HR & Hp & HA & ->).
      assert (E' : a_desc DD Θ (am_aenv f A) R π (f L) = Some (<[R := Started (fam_desc DD τR π (f L) (am_fam f F))]> (am_aenv f A))).
      { apply a_desc_Some. exists τR, (am_fam f F). split_and!; [done|done| |done]. by rewrite lookup_am_aenv, HA. }
      rewrite E'. simpl. rewrite <-(am_aenv_proper _ _ Heq). rewrite am_aenv_insert. simpl.
      apply AEnvEq_insert; [reflexivity|]. simpl. symmetry. apply am_fam_desc.
    Qed.

    Lemma a_insert_am A R A1 :
      opt_rel AEnvEq (a_insert A R) (Some A1) → opt_rel AEnvEq (a_insert (am_aenv f A) R) (Some (am_aenv f A1)).
    Proof.
      destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl. intros Heq.
      apply a_insert_Some in E as [HN ->].
      assert (E' : a_insert (am_aenv f A) R = Some (<[R := Unstarted]> (am_aenv f A)))
        by (apply a_insert_Some; by rewrite lookup_am_aenv, HN).
      rewrite E'. simpl. rewrite <-(am_aenv_proper _ _ Heq). rewrite am_aenv_insert. reflexivity.
    Qed.

    Lemma a_remove_am A R : am_aenv f (a_remove A R) = a_remove (am_aenv f A) R.
    Proof. apply am_aenv_delete. Qed.
  End ops.

  (** ** Names *)

  Lemma am_name_fg n : am_name f (am_name g n) = n.
  Proof. destruct n; simpl; by rewrite ?Hfg. Qed.

  Lemma am_name_gf n : am_name g (am_name f n) = n.
  Proof. destruct n; simpl; by rewrite ?Hgf. Qed.

  Lemma elem_of_am_names n (ns : list Name) : n ∈ am_name f <$> ns ↔ am_name g n ∈ ns.
  Proof.
    rewrite elem_of_list_fmap. split.
    - intros (m & -> & Hm). by rewrite am_name_gf.
    - intros H. exists (am_name g n). by rewrite am_name_fg.
  Qed.

  Lemma loc_names_am l : loc_names (am_loc f l) = am_name f <$> loc_names l.
  Proof. done. Qed.

  Lemma lty_names_am t : lty_names (am_lty f t) = am_name f <$> lty_names t.
  Proof. done. Qed.

  Lemma locexpr_names_am le : locexpr_names (am_le f le) = am_name f <$> locexpr_names le.
  Proof. by destruct le. Qed.

  Lemma val_names_am v : val_names (am_val f v) = am_name f <$> val_names v.
  Proof. by destruct v. Qed.

  Local Lemma join_cons {A} (x : list A) (l : list (list A)) : mjoin (x :: l) = x ++ mjoin l.
  Proof. done. Qed.

  Local Lemma mjoin_fmap_names {A} (h : A → list Name) (h' : A → list Name) (k : A → A) (l : list A) :
    (∀ x, h' (k x) = am_name f <$> h x) → mjoin (h' <$> (k <$> l)) = am_name f <$> mjoin (h <$> l).
  Proof.
    intros H. induction l as [|x l IH]; [done|]. rewrite !fmap_cons, !join_cons, fmap_app, IH, H. done.
  Qed.

  Lemma expr_names_am e : expr_names (am_expr f e) = am_name f <$> expr_names e.
  Proof.
    induction e using Expr_ind' with (Q := λ p, pat_names (am_pat f p) = am_name f <$> pat_names p); simpl;
      change (list_fmap Name Name (am_name f)) with (fmap (M := list) (am_name f)).
    - apply val_names_am.
    - rewrite fmap_app. f_equal. f_equal.
      + apply mjoin_fmap_names. intros. apply loc_names_am.
      + apply mjoin_fmap_names. intros. apply val_names_am.
    - do 2 f_equal. apply mjoin_fmap_names. intros. apply val_names_am.
    - do 3 f_equal. by rewrite fmap_app, IHe1, IHe2.
    - do 2 f_equal. by rewrite fmap_app, locexpr_names_am, IHe.
    - by rewrite IHe.
    - rewrite fmap_app, val_names_am. f_equal. induction H as [|p pats Hp _ IHp]; [done|]. cbn [map].
      rewrite !join_cons, fmap_app, Hp, IHp. done.
    - rewrite fmap_app, IHe. f_equal. apply mjoin_fmap_names. intros [x t]. done.
  Qed.

  Lemma pat_names_am p : pat_names (am_pat f p) = am_name f <$> pat_names p.
  Proof.
    destruct p as [K bs e]. simpl. change (list_fmap Name Name (am_name f)) with (fmap (M := list) (am_name f)).
    rewrite fmap_app, expr_names_am. f_equal. apply mjoin_fmap_names. intros [x t]. done.
  Qed.

  Lemma tenv_names_am Γ n : n ∈ tenv_names (am_tenv f Γ) ↔ am_name g n ∈ tenv_names Γ.
  Proof.
    rewrite !elem_of_tenv_names. split.
    - intros (x & t & Hx & Hn). rewrite lookup_am_tenv in Hx.
      destruct (Γ !! x) as [t0|] eqn:Hx0; simpl in Hx; [|done]. injection Hx as <-. exists x, t0. split; [done|].
      destruct Hn as [->|Hn]; [by left|right]. rewrite lty_names_am in Hn. by apply elem_of_am_names in Hn.
    - intros (x & t & Hx & Hn). exists x, (am_lty f t). rewrite lookup_am_tenv, Hx. split; [done|].
      destruct Hn as [Hn|Hn].
      + left. rewrite <-(am_name_fg n), Hn. done.
      + right. rewrite lty_names_am. by apply elem_of_am_names.
  Qed.

  Lemma locset_names_am X n : n ∈ locset_names (am_locset f X) ↔ am_name g n ∈ locset_names X.
  Proof.
    rewrite !elem_of_locset_names. split.
    - intros (l & Hl & Hn). apply am_locset_iff in Hl. exists (am_loc g l). split; [done|].
      rewrite <-(am_loc_fg l), loc_names_am in Hn. by apply elem_of_am_names in Hn.
    - intros (l & Hl & Hn). exists (am_loc f l). split; [by apply am_locset_bij|].
      rewrite loc_names_am. by apply elem_of_am_names.
  Qed.

  Lemma cenv_names_am C n : n ∈ cenv_names (am_cenv f C) ↔ am_name g n ∈ cenv_names C.
  Proof.
    rewrite !elem_of_cenv_names. split.
    - intros (l & le & Hl & Hn). rewrite am_cenv_bij' in Hl.
      destruct (C !! am_loc g l) as [le0|] eqn:Hl0; simpl in Hl; [|done]. injection Hl as <-.
      exists (am_loc g l), le0. split; [done|]. rewrite locexpr_names_am in Hn.
      destruct Hn as [Hn|Hn]; [left|right; by apply elem_of_am_names in Hn].
      rewrite <-(am_loc_fg l), loc_names_am in Hn. by apply elem_of_am_names in Hn.
    - intros (l & le & Hl & Hn). exists (am_loc f l), (am_le f le). rewrite am_cenv_bij, Hl. split; [done|].
      rewrite loc_names_am, locexpr_names_am. destruct Hn; [left|right]; by apply elem_of_am_names.
  Qed.

  Lemma AEnvOcc_am A n : AEnvOcc (am_aenv f A) n ↔ AEnvOcc A (am_name g n).
  Proof.
    split.
    - intros (R & s & HR & Hn). rewrite lookup_am_aenv in HR. destruct (A !! R) as [s0|] eqn:HR0; simpl in HR; [|done].
      injection HR as <-. exists R, s0. split; [done|]. destruct Hn as [->|Hn]; [by left|right].
      destruct s0 as [|F]; simpl in *; [done|]. destruct Hn as (π & L & HF & ->). unfold am_fam in HF.
      destruct (F π) as [L0|] eqn:HF0; simpl in HF; [|done]. injection HF as <-. exists π, L0. simpl. by rewrite Hgf.
    - intros (R & s & HR & Hn). exists R, (am_state f s). rewrite lookup_am_aenv, HR. split; [done|].
      destruct Hn as [Hn|Hn]; [left; rewrite <-(am_name_fg n), Hn; done|right].
      destruct s as [|F]; simpl in *; [done|]. destruct Hn as (π & L & HF & Hn). exists π, (f L).
      unfold am_fam. rewrite HF. split; [done|]. by rewrite <-(am_name_fg n), Hn.
  Qed.

  Lemma Fresh_am a (ns : list Name) : Fresh a ns → Fresh (am_name f a) (am_name f <$> ns).
  Proof. unfold Fresh. intros H Hin. apply elem_of_am_names in Hin. rewrite am_name_gf in Hin. done. Qed.

  Lemma FreshCtx_am a G Ω : FreshCtx a G Ω → FreshCtx (am_name f a) (am_tyctx f G) (am_alctx f Ω).
  Proof.
    destruct G as [Γ Σ C], Ω as [A N U]. intros (H1 & H2 & H3 & H4 & H5 & H6). unfold FreshCtx, Fresh in *. simpl in *.
    split_and!.
    - rewrite tenv_names_am, am_name_gf. done.
    - rewrite locset_names_am, am_name_gf. done.
    - rewrite cenv_names_am, am_name_gf. done.
    - unfold AFresh. rewrite AEnvOcc_am, am_name_gf. done.
    - rewrite locset_names_am, am_name_gf. done.
    - rewrite locset_names_am, am_name_gf. done.
  Qed.

  (** ** Chains *)

  Lemma InFieldLinks_am C l : InFieldLinks C l → InFieldLinks (am_cenv f C) (am_loc f l).
  Proof. intros (l' & K & j & t & H). exists (am_loc f l'), K, j, (am_lty f t). by rewrite am_cenv_bij, H. Qed.

  Lemma InFieldLinks_am_inv C l : InFieldLinks (am_cenv f C) (am_loc f l) → InFieldLinks C l.
  Proof.
    intros (l' & K & j & t & H). rewrite am_cenv_bij in H. destruct (C !! l) as [le|] eqn:Hl; simpl in H; [|done].
    injection H as H. destruct le as [| | |l1 K1 j1 t1]; simpl in H; try discriminate. by exists l1, K1, j1, t1.
  Qed.

  Lemma InFieldLinks_am_iff C l : InFieldLinks (am_cenv f C) l ↔ InFieldLinks C (am_loc g l).
  Proof.
    split.
    - intros H. apply InFieldLinks_am_inv. by rewrite am_loc_fg.
    - intros H. rewrite <-(am_loc_fg l). by apply InFieldLinks_am.
  Qed.

  Lemma le_source_am le : le_source (am_le f le) = am_loc f <$> le_source le.
  Proof. by destruct le. Qed.

  Lemma InSources_am C l : InSources C l → InSources (am_cenv f C) (am_loc f l).
  Proof.
    intros (l1 & le & H & Hs). exists (am_loc f l1), (am_le f le). rewrite am_cenv_bij, H, le_source_am, Hs. done.
  Qed.

  Lemma InSources_am_inv C l : InSources (am_cenv f C) (am_loc f l) → InSources C l.
  Proof.
    intros (l1 & le & H & Hs). rewrite am_cenv_bij' in H. destruct (C !! am_loc g l1) as [le0|] eqn:Hl; simpl in H; [|done].
    injection H as <-. exists (am_loc g l1), le0. split; [done|]. rewrite le_source_am in Hs.
    destruct (le_source le0) as [s0|]; simpl in Hs; [|done]. assert (s0 = l) as -> by (apply am_loc_inj; congruence). done.
  Qed.

  Lemma FieldChain_am DD C l0 K j l' :
    FieldChain DD C l0 K j l' → FieldChain DD (am_cenv f C) (am_loc f l0) K j (am_loc f l').
  Proof.
    intros (Hj & Hpos & Ls & Hlen & H0 & Hlast & Hlinks). split_and!; [done|done|].
    exists (f <$> Ls). split_and!.
    - by rewrite length_fmap.
    - by rewrite list_lookup_fmap, H0.
    - by rewrite list_lookup_fmap, Hlast.
    - intros k Hk1 Hk2. destruct (Hlinks k Hk1 Hk2) as (ak & ak1 & τk & Hak & Hak1 & Htof & HC).
      exists (f ak), (f ak1), τk. rewrite !list_lookup_fmap, Hak, Hak1. split_and!; [done|done|done|].
      change (MkLoc (f ak) (loc_pos (am_loc f l0))) with (am_loc f (MkLoc ak (loc_pos l0))).
      rewrite am_cenv_bij, HC. done.
  Qed.

  Lemma ChainRoot_am C l r : ChainRoot C l r → ChainRoot (am_cenv f C) (am_loc f l) (am_loc f r).
  Proof.
    induction 1 as [l Hl|l l' K k t r Hc Hpos Hr IH].
    - apply CR_base. intros H. by apply Hl, InFieldLinks_am_inv.
    - apply (CR_step _ _ (am_loc f l') K k (am_lty f t)); [by rewrite am_cenv_bij, Hc|exact Hpos|exact IH].
  Qed.
End bij.
