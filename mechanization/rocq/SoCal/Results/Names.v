(** * Freshness: existence, what all-occurrence freshness covers, and
    occurrence in allocation environments *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Syntax Decide
  Envs Results.Envs FinEnvs Results.FinEnvs Names.

Definition atoms_of (occs : list Name) : list Atom := omap (λ n, match n with NAtom L => Some L | _ => None end) occs.
Definition regions_of (occs : list Name) : list Region := omap (λ n, match n with NRegion R => Some R | _ => None end) occs.
Definition vars_of (occs : list Name) : list Var := omap (λ n, match n with NVar x => Some x | _ => None end) occs.

Lemma elem_of_atoms_of occs L : L ∈ atoms_of occs ↔ NAtom L ∈ occs.
Proof.
  unfold atoms_of. rewrite elem_of_list_omap. split.
  - intros ([] & Hin & Heq); simplify_eq; done.
  - intros Hin. by exists (NAtom L).
Qed.

Lemma elem_of_regions_of occs R : R ∈ regions_of occs ↔ NRegion R ∈ occs.
Proof.
  unfold regions_of. rewrite elem_of_list_omap. split.
  - intros ([] & Hin & Heq); simplify_eq; done.
  - intros Hin. by exists (NRegion R).
Qed.

Lemma elem_of_vars_of occs x : x ∈ vars_of occs ↔ NVar x ∈ occs.
Proof.
  unfold vars_of. rewrite elem_of_list_omap. split.
  - intros ([] & Hin & Heq); simplify_eq; done.
  - intros Hin. by exists (NVar x).
Qed.

(** ** Existence of fresh names *)

(** For any finite collection of occurrences there is a fresh atom, a fresh
    region and a fresh variable; each is computed by std++'s [fresh]. *)
Lemma fresh_atom_exists (occs : list Name) : Fresh (NAtom (fresh (list_to_set (atoms_of occs) : gset Atom))) occs.
Proof.
  intros Hin. apply elem_of_atoms_of in Hin.
  apply (is_fresh (list_to_set (atoms_of occs) : gset Atom)). by apply elem_of_list_to_set.
Qed.

Lemma fresh_region_exists (occs : list Name) :
  Fresh (NRegion (fresh (list_to_set (regions_of occs) : gset Region))) occs.
Proof.
  intros Hin. apply elem_of_regions_of in Hin.
  apply (is_fresh (list_to_set (regions_of occs) : gset Region)). by apply elem_of_list_to_set.
Qed.

Lemma fresh_var_exists (occs : list Name) : Fresh (NVar (fresh (list_to_set (vars_of occs) : gset Var))) occs.
Proof.
  intros Hin. apply elem_of_vars_of in Hin.
  apply (is_fresh (list_to_set (vars_of occs) : gset Var)). by apply elem_of_list_to_set.
Qed.

(** Freshness for several objects is freshness for each. *)
Lemma Fresh_app a o1 o2 : Fresh a (o1 ++ o2) ↔ Fresh a o1 ∧ Fresh a o2.
Proof. unfold Fresh. rewrite elem_of_app. tauto. Qed.

(** ** Binders, free variables and calls are occurrences *)

Lemma elem_of_mjoin_map {A B} (f : A → list B) (l : list A) y :
  y ∈ mjoin (List.map f l) ↔ ∃ x, x ∈ l ∧ y ∈ f x.
Proof.
  rewrite elem_of_list_join. split.
  - intros (ys & Hy & (x & <- & Hx)%elem_of_list_In%in_map_iff). exists x. split; [by apply elem_of_list_In|done].
  - intros (x & Hx & Hy). exists (f x). split; [done|]. apply elem_of_list_In, in_map_iff.
    exists x. split; [done|by apply elem_of_list_In].
Qed.

(** Every binding occurrence is an occurrence, so freshness for an
    expression is freshness for its binders too. *)
Lemma expr_binders_names e n : n ∈ expr_binders e → n ∈ expr_names e.
Proof.
  revert n. induction e using Expr_ind' with
    (Q := λ p, ∀ n, n ∈ pat_binders_names p → n ∈ pat_names p); cbn [expr_names pat_names expr_binders pat_binders_names expr_fv pat_fv expr_calls pat_calls]; intros n Hn.
  - by apply not_elem_of_nil in Hn.
  - by apply not_elem_of_nil in Hn.
  - by apply not_elem_of_nil in Hn.
  - apply elem_of_cons in Hn as [->|Hn]; [left|right]. rewrite !elem_of_app.
    apply elem_of_app in Hn as [Hn|Hn]; [right; left; auto|right; right; auto].
  - apply elem_of_cons in Hn as [->|Hn]; rewrite !elem_of_app; [left; left|right; right; auto].
  - apply elem_of_cons in Hn as [->|Hn]; [left|right; auto].
  - rewrite elem_of_app. right. apply elem_of_mjoin_map in Hn as (p & Hp & Hn).
    apply elem_of_mjoin_map. exists p. split; [done|]. rewrite Forall_forall in H. by apply H.
  - rewrite elem_of_app. apply elem_of_app in Hn as [Hn|Hn]; [left|right; auto].
    apply elem_of_list_join in Hn as (ys & Hy & (b & -> & Hb)%elem_of_list_fmap).
    apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split.
    + apply elem_of_cons in Hy as [->|Hy]; [left|]. apply elem_of_list_singleton in Hy as ->.
      right. left.
    + apply elem_of_list_fmap. by exists b.
Qed.

(** Every free term-variable occurrence is an occurrence of its name. *)
Lemma expr_fv_names e x : x ∈ expr_fv e → NVar x ∈ expr_names e.
Proof.
  revert x. induction e using Expr_ind' with
    (Q := λ p, ∀ x, x ∈ pat_fv p → NVar x ∈ pat_names p); cbn [expr_names pat_names expr_binders pat_binders_names expr_fv pat_fv expr_calls pat_calls]; intros y Hy.
  - destruct v; simpl in *; [by apply elem_of_list_singleton in Hy as ->; left|by apply not_elem_of_nil in Hy].
  - right. rewrite elem_of_app. right.
    apply elem_of_list_join in Hy as (ys & Hys & (v & -> & Hv)%elem_of_list_fmap).
    apply elem_of_list_join. exists (val_names v). split; [|apply elem_of_list_fmap; by exists v].
    destruct v; simpl in *; [apply elem_of_list_singleton in Hys as ->; left|by apply not_elem_of_nil in Hys].
  - rewrite elem_of_app. right.
    apply elem_of_list_join in Hy as (ys & Hys & (v & -> & Hv)%elem_of_list_fmap).
    apply elem_of_list_join. exists (val_names v). split; [|apply elem_of_list_fmap; by exists v].
    destruct v; simpl in *; [apply elem_of_list_singleton in Hys as ->; left|by apply not_elem_of_nil in Hys].
  - right. rewrite !elem_of_app. apply elem_of_app in Hy as [Hy|Hy]; [right; left; auto|].
    apply elem_of_list_filter in Hy as [_ Hy]. right; right; auto.
  - rewrite !elem_of_app. right; right; auto.
  - right. auto.
  - rewrite elem_of_app. apply elem_of_app in Hy as [Hy|Hy].
    + left. destruct v; simpl in *; [apply elem_of_list_singleton in Hy as ->; left|by apply not_elem_of_nil in Hy].
    + right. apply elem_of_mjoin_map in Hy as (p & Hp & Hy). apply elem_of_mjoin_map.
      exists p. split; [done|]. rewrite Forall_forall in H. by apply H.
  - apply elem_of_list_filter in Hy as [_ Hy]. rewrite elem_of_app. right. auto.
Qed.

(** Every called function name is an occurrence of that name. *)
Lemma expr_calls_names e f : f ∈ expr_calls e → NVar f ∈ expr_names e.
Proof.
  revert f. induction e using Expr_ind' with
    (Q := λ p, ∀ f, f ∈ pat_calls p → NVar f ∈ pat_names p); cbn [expr_names pat_names expr_binders pat_binders_names expr_fv pat_fv expr_calls pat_calls]; intros g Hg;
    try by apply not_elem_of_nil in Hg.
  - apply elem_of_list_singleton in Hg as ->. left.
  - right. rewrite !elem_of_app. apply elem_of_app in Hg as [Hg|Hg]; [right; left; auto|right; right; auto].
  - rewrite !elem_of_app. right; right; auto.
  - right. auto.
  - rewrite elem_of_app. right. apply elem_of_mjoin_map in Hg as (p & Hp & Hg).
    apply elem_of_mjoin_map. exists p. split; [done|]. rewrite Forall_forall in H. by apply H.
  - rewrite elem_of_app. right. auto.
Qed.

(** Hence a name fresh for an expression is fresh for its binders, its free
    variables and the functions it calls. *)
Corollary Fresh_expr_binders a e : Fresh a (expr_names e) → Fresh a (expr_binders e).
Proof. intros Hf Hin. apply Hf. by apply expr_binders_names. Qed.

(** ** Occurrence in allocation environments

    The author-approved reading: a name is fresh when it occurs nowhere in
    the object, keys and values included, also in an infinite family; this
    does not make a fresh name exist. Below: congruence, agreement with the
    finite occurrence lists, the effect of each operation, and fresh-name
    existence under an explicit finiteness condition. *)

(** *** Congruence *)

Lemma FamOcc_proper f g a : FamEq f g → FamOcc f a ↔ FamOcc g a.
Proof. intros H. unfold FamOcc. split; intros (π & L & Hf & ->); exists π, L; [rewrite <-H|rewrite H]; done. Qed.

Lemma AStateOcc_proper s1 s2 a : AStateEq s1 s2 → AStateOcc s1 a ↔ AStateOcc s2 a.
Proof. destruct s1, s2; simpl; try done. apply FamOcc_proper. Qed.

Lemma AEnvOcc_proper_1 A1 A2 a : AEnvEq A1 A2 → AEnvOcc A1 a → AEnvOcc A2 a.
Proof.
  intros Heq (R & s & Ha & Ho). specialize (Heq R). rewrite Ha in Heq.
  destruct (A2 !! R) as [s'|] eqn:Ha2; [|done]. exists R, s'. split; [done|].
  destruct Ho as [->|Ho]; [by left|right]. by rewrite <-(AStateOcc_proper s s').
Qed.

Lemma AEnvOcc_proper A1 A2 a : AEnvEq A1 A2 → AEnvOcc A1 a ↔ AEnvOcc A2 a.
Proof. intros H. split; apply AEnvOcc_proper_1; [done|by symmetry]. Qed.

Lemma AFresh_proper A1 A2 a : AEnvEq A1 A2 → AFresh a A1 ↔ AFresh a A2.
Proof. intros H. unfold AFresh. by rewrite (AEnvOcc_proper A1 A2). Qed.

(** *** Agreement with the finite occurrence lists *)

Lemma FamOcc_fin F a : FamOcc (fam_of_fin F) a ↔ a ∈ NAtom <$> (map_to_list F).*2.
Proof.
  unfold FamOcc, fam_of_fin. rewrite elem_of_list_fmap. split.
  - intros (π & L & HL & ->). exists L. split; [done|]. apply elem_of_list_fmap.
    exists (π, L). split; [done|]. by apply elem_of_map_to_list.
  - intros (L & -> & ([π L'] & -> & Hin)%elem_of_list_fmap). apply elem_of_map_to_list in Hin. eauto.
Qed.

Lemma AStateOcc_fin s a : AStateOcc (state_of_fin s) a ↔ a ∈ astate_names s.
Proof. destruct s as [|F]; simpl; [split; [done|intros ?%not_elem_of_nil; done]|apply FamOcc_fin]. Qed.

Lemma AEnvOcc_fin A a : AEnvOcc (aenv_of_fin A) a ↔ a ∈ aenv_names A.
Proof.
  unfold AEnvOcc, aenv_names. rewrite elem_of_list_join. split.
  - intros (R & s & Ha & Ho). rewrite aenv_of_fin_lookup in Ha.
    destruct (A !! R) as [s0|] eqn:Ha0; [|done]. injection Ha as <-.
    exists (NRegion R :: astate_names s0). split.
    + destruct Ho as [->|Ho]; [left|right]. by apply AStateOcc_fin.
    + apply elem_of_list_fmap. exists (R, s0). split; [done|]. by apply elem_of_map_to_list.
  - intros (ns & Hn & ([R s0] & -> & Hin)%elem_of_list_fmap). apply elem_of_map_to_list in Hin.
    exists R, (state_of_fin s0). split; [by rewrite aenv_of_fin_lookup, Hin|].
    apply elem_of_cons in Hn as [->|Hn]; [by left|right]. by apply AStateOcc_fin.
Qed.

(** Freshness for a finite environment is unchanged: the list-based
    [Fresh] of its occurrence list. *)
Corollary AFresh_fin A a : AFresh a (aenv_of_fin A) ↔ Fresh a (aenv_names A).
Proof. unfold AFresh, Fresh. by rewrite AEnvOcc_fin. Qed.

(** *** Families under the operations *)

Section ops.
  Context {DD : Decls} {Θ : Theta}.

  (** A family holds only atoms. *)
  Lemma FamOcc_atom f a : FamOcc f a → ∃ L, a = NAtom L.
  Proof. intros (π & L & _ & ->). eauto. Qed.

  (** The constant family holds one atom, however many paths it has: the
      empty path is always a path. *)
  Lemma FamOcc_const τ L a : FamOcc (fam_const DD τ L) a ↔ a = NAtom L.
  Proof.
    split.
    - intros (π & L' & (-> & _)%fam_const_Some & ->). done.
    - intros ->. exists [], L. split; [|done]. apply fam_const_Some. split; [done|constructor].
  Qed.

  Lemma FamOcc_point f π L a :
    FamOcc (fam_point f π L) a ↔ a = NAtom L ∨ ∃ π' L', π' ≠ π ∧ f π' = Some L' ∧ a = NAtom L'.
  Proof.
    split.
    - intros (π' & L' & Hf & ->). destruct (decide (π' = π)) as [->|Hne].
      + rewrite fam_point_at in Hf. injection Hf as ->. by left.
      + rewrite fam_point_ne in Hf by done. right. eauto.
    - intros [->|(π' & L' & Hne & Hf & ->)].
      + exists π, L. by rewrite fam_point_at.
      + exists π', L'. by rewrite fam_point_ne.
  Qed.

  Lemma FamOcc_desc τR π L f a :
    FamOcc (fam_desc DD τR π L f) a ↔
    ((∃ π', Desc DD τR π π') ∧ a = NAtom L) ∨ ∃ π' L', ¬ Desc DD τR π π' ∧ f π' = Some L' ∧ a = NAtom L'.
  Proof.
    split.
    - intros (π' & L' & Hf & ->). destruct (decide (Desc DD τR π π')) as [Hd|Hd].
      + rewrite fam_desc_in in Hf by done. injection Hf as ->. left. eauto.
      + rewrite fam_desc_out in Hf by done. right. eauto.
    - intros [[[π' Hd] ->]|(π' & L' & Hd & Hf & ->)].
      + exists π', L. by rewrite fam_desc_in.
      + exists π', L'. by rewrite fam_desc_out.
  Qed.

  (** Updating a family adds at most the written atom. *)
  Lemma FamOcc_point_elim f π L a : FamOcc (fam_point f π L) a → a = NAtom L ∨ FamOcc f a.
  Proof. intros [->|(π' & L' & _ & Hf & ->)]%FamOcc_point; [by left|right; by exists π', L']. Qed.

  Lemma FamOcc_desc_elim τR π L f a : FamOcc (fam_desc DD τR π L f) a → a = NAtom L ∨ FamOcc f a.
  Proof. intros [[_ ->]|(π' & L' & _ & Hf & ->)]%FamOcc_desc; [by left|right; by exists π', L']. Qed.

  (** *** Environments under the operations *)

  Lemma AEnvOcc_insert A R s a :
    AEnvOcc (<[R := s]> A) a ↔ a = NRegion R ∨ AStateOcc s a ∨ AEnvOcc (delete R A) a.
  Proof.
    split.
    - intros (R' & s' & Ha & Ho). destruct (decide (R' = R)) as [->|Hne].
      + rewrite lookup_insert in Ha. injection Ha as <-. destruct Ho as [->|Ho]; [by left|by right; left].
      + rewrite lookup_insert_ne in Ha by done. right; right. exists R', s'.
        by rewrite lookup_delete_ne.
    - intros [->|[Ho|(R' & s' & Ha & Ho)]].
      + exists R, s. by rewrite lookup_insert; auto.
      + exists R, s. rewrite lookup_insert. auto.
      + destruct (decide (R' = R)) as [->|Hne]; [by rewrite lookup_delete in Ha|].
        rewrite lookup_delete_ne in Ha by done. exists R', s'. by rewrite lookup_insert_ne.
  Qed.

  Lemma AEnvOcc_delete A R a :
    AEnvOcc (delete R A) a ↔ ∃ R' s, R' ≠ R ∧ A !! R' = Some s ∧ (a = NRegion R' ∨ AStateOcc s a).
  Proof.
    split.
    - intros (R' & s & Ha & Ho). destruct (decide (R' = R)) as [->|Hne]; [by rewrite lookup_delete in Ha|].
      rewrite lookup_delete_ne in Ha by done. eauto.
    - intros (R' & s & Hne & Ha & Ho). exists R', s. by rewrite lookup_delete_ne.
  Qed.

  Lemma AEnvOcc_delete_sub A R a : AEnvOcc (delete R A) a → AEnvOcc A a.
  Proof. intros (R' & s & _ & Ha & Ho)%AEnvOcc_delete. by exists R', s. Qed.

  (** Regions occur only as keys. *)
  Lemma AEnvOcc_region A R : AEnvOcc A (NRegion R) ↔ is_Some (A !! R).
  Proof.
    split.
    - intros (R' & s & Ha & [[= ->]|Ho]); [by eexists|].
      destruct s as [|f]; [done|]. by destruct (FamOcc_atom f _ Ho).
    - intros [s Ha]. exists R, s. auto.
  Qed.

  Lemma AEnvOcc_var A x : ¬ AEnvOcc A (NVar x).
  Proof.
    intros (R & s & _ & [?|Ho]); [done|]. destruct s as [|f]; [done|].
    by destruct (FamOcc_atom f _ Ho).
  Qed.

  (** 1. Insertion adds the region and nothing else. *)
  Lemma a_insert_occ A R A' a : a_insert A R = Some A' → AEnvOcc A' a ↔ a = NRegion R ∨ AEnvOcc A a.
  Proof.
    intros [Hn ->]%a_insert_Some. rewrite AEnvOcc_insert. simpl.
    assert (delete R A = A) as -> by by apply delete_notin. tauto.
  Qed.

  (** 2. Removal removes the region and its family's atoms, unless they
      occur elsewhere. *)
  Lemma a_remove_occ A R a : AEnvOcc (a_remove A R) a → AEnvOcc A a.
  Proof. apply AEnvOcc_delete_sub. Qed.

  Lemma a_remove_region_fresh A R : AFresh (NRegion R) (a_remove A R).
  Proof. unfold AFresh, a_remove. rewrite AEnvOcc_region, lookup_delete. by intros []. Qed.

  (** 3. Start writes the region and the started atom over the region's
      previous state. *)
  Lemma a_start_occ A R L A' a :
    a_start DD Θ A R L = Some A' →
    AEnvOcc A' a ↔ a = NRegion R ∨ a = NAtom L ∨ AEnvOcc (delete R A) a.
  Proof. intros (τR & _ & ->)%a_start_Some. rewrite AEnvOcc_insert. simpl. by rewrite FamOcc_const. Qed.

  (** 4. A point update adds the written atom, and nothing else. *)
  Lemma a_point_occ_intro A R π L A' : a_point DD Θ A R π L = Some A' → AEnvOcc A' (NAtom L).
  Proof.
    intros (τR & f & _ & _ & _ & ->)%a_point_Some. apply AEnvOcc_insert. right; left. simpl.
    apply FamOcc_point. by left.
  Qed.

  Lemma a_point_occ_elim A R π L A' a :
    a_point DD Θ A R π L = Some A' → AEnvOcc A' a → a = NAtom L ∨ AEnvOcc A a.
  Proof.
    intros (τR & f & _ & _ & Ha & ->)%a_point_Some [->|[Ho|Ho]]%AEnvOcc_insert.
    - right. apply AEnvOcc_region. by eexists.
    - simpl in Ho. apply FamOcc_point_elim in Ho as [->|Ho]; [by left|right]. exists R, (Started f). auto.
    - right. by eapply AEnvOcc_delete_sub.
  Qed.

  (** 5. So does a descendant-set update; the override is never empty, as
      it contains the path written at. *)
  Lemma a_desc_occ_intro A R π L A' : a_desc DD Θ A R π L = Some A' → AEnvOcc A' (NAtom L).
  Proof.
    intros (τR & f & _ & Hp & _ & ->)%a_desc_Some. apply AEnvOcc_insert. right; left. simpl.
    apply FamOcc_desc. left. split; [|done]. destruct (PathOf_TypeAt _ _ Hp) as [τ Ht].
    exists π. by eapply Desc_self.
  Qed.

  Lemma a_desc_occ_elim A R π L A' a :
    a_desc DD Θ A R π L = Some A' → AEnvOcc A' a → a = NAtom L ∨ AEnvOcc A a.
  Proof.
    intros (τR & f & _ & _ & Ha & ->)%a_desc_Some [->|[Ho|Ho]]%AEnvOcc_insert.
    - right. apply AEnvOcc_region. by eexists.
    - simpl in Ho. apply FamOcc_desc_elim in Ho as [->|Ho]; [by left|right]. exists R, (Started f). auto.
    - right. by eapply AEnvOcc_delete_sub.
  Qed.

  (** Freshness through the operations. *)
  Lemma AFresh_insert A R A' a : a_insert A R = Some A' → a ≠ NRegion R → AFresh a A → AFresh a A'.
  Proof. intros H Hne Hf Ho. apply (a_insert_occ _ _ _ _ H) in Ho as [?|?]; done. Qed.

  Lemma AFresh_remove A R a : AFresh a A → AFresh a (a_remove A R).
  Proof. intros Hf Ho. by apply Hf, (a_remove_occ _ R). Qed.

  Lemma AFresh_start A R L A' a :
    a_start DD Θ A R L = Some A' → a ≠ NRegion R → a ≠ NAtom L → AFresh a A → AFresh a A'.
  Proof.
    intros H Hr Hl Hf Ho. apply (a_start_occ _ _ _ _ _ H) in Ho as [?|[?|Ho]]; try done.
    by apply Hf, (AEnvOcc_delete_sub _ R).
  Qed.

  Lemma AFresh_point A R π L A' a :
    a_point DD Θ A R π L = Some A' → a ≠ NAtom L → AFresh a A → AFresh a A'.
  Proof. intros H Hl Hf Ho. by destruct (a_point_occ_elim _ _ _ _ _ _ H Ho). Qed.

  Lemma AFresh_desc A R π L A' a :
    a_desc DD Θ A R π L = Some A' → a ≠ NAtom L → AFresh a A → AFresh a A'.
  Proof. intros H Hl Hf Ho. by destruct (a_desc_occ_elim _ _ _ _ _ _ H Ho). Qed.
End ops.

(** *** Existence of fresh names, under a stated condition *)

(** A fresh region always exists: regions occur only as keys, and an
    environment has finitely many. A fresh variable trivially does. *)
Lemma fresh_region_exists_aenv A : AFresh (NRegion (fresh (dom A))) A.
Proof.
  unfold AFresh. rewrite AEnvOcc_region. intros Hs. apply (is_fresh (dom A)). by apply elem_of_dom.
Qed.

Lemma fresh_var_aenv A x : AFresh (NVar x) A.
Proof. apply AEnvOcc_var. Qed.

(** A fresh atom exists when only finitely many atoms occur. The condition
    is about the atoms, not the regions or the paths: finitely many region
    entries do not suffice (an infinite family can hold every atom), and
    finite path support is not necessary (an infinite constant family holds
    one atom). *)
Definition AtomsFinite (A : AEnv) : Prop := ∃ l : list Atom, ∀ L, AEnvOcc A (NAtom L) → L ∈ l.

Lemma fresh_atom_exists_aenv A : AtomsFinite A → ∃ L, AFresh (NAtom L) A.
Proof.
  intros [l Hl]. exists (fresh (list_to_set l : gset Atom)). intros Ho.
  apply (is_fresh (list_to_set l : gset Atom)). apply elem_of_list_to_set. by apply Hl.
Qed.

(** Finitely many atoms in each family give finitely many atoms in the
    environment. *)
Lemma AtomsFinite_families A :
  (∀ R f, A !! R = Some (Started f) → ∃ l : list Atom, ∀ L, FamOcc f (NAtom L) → L ∈ l) →
  AtomsFinite A.
Proof.
  induction A as [|R s A0 Hn IH] using map_ind; intros Hfam.
  - exists []. intros L (R & s & Ha & _). by rewrite lookup_empty in Ha.
  - destruct IH as [l0 Hl0].
    { intros R' f Ha. apply (Hfam R' f). rewrite lookup_insert_ne; [done|]. intros ->. congruence. }
    assert (∃ l1 : list Atom, ∀ L, AStateOcc s (NAtom L) → L ∈ l1) as [l1 Hl1].
    { destruct s as [|f]; [by exists []|]. apply (Hfam R f). by rewrite lookup_insert. }
    exists (l1 ++ l0). intros L [Ho|[Ho|Ho]]%AEnvOcc_insert; [done| |].
    + apply elem_of_app. left. by apply Hl1.
    + apply elem_of_app. right. apply Hl0. assert (delete R A0 = A0) as Hd by by apply delete_notin.
      by rewrite Hd in Ho.
Qed.

(** A family with finite support has finitely many atoms; hence so has
    every finite environment. *)
Lemma FamOcc_support_finite f :
  (∃ l : list Path, ∀ π, is_Some (f π) → π ∈ l) → ∃ la : list Atom, ∀ L, FamOcc f (NAtom L) → L ∈ la.
Proof.
  intros [l Hl]. exists (omap f l). intros L (π & L' & Hf & [= ->]). apply elem_of_list_omap.
  exists π. split; [apply Hl; by eexists|done].
Qed.

Lemma AtomsFinite_fin A : AtomsFinite (aenv_of_fin A).
Proof.
  apply AtomsFinite_families. intros R f (F & _ & ->)%aenv_of_fin_started.
  apply FamOcc_support_finite, representable_iff. by exists F.
Qed.

Lemma fam_const_atoms_finite {DD : Decls} τ L : ∃ la : list Atom, ∀ L', FamOcc (fam_const DD τ L) (NAtom L') → L' ∈ la.
Proof. exists [L]. intros L' [= ->]%FamOcc_const. by left. Qed.

(** *** Freshness for maps and sets, read member by member *)

Lemma Fresh_locset_iff a (X : LocSet) : Fresh a (locset_names X) ↔ ∀ x, x ∈ X → a ∉ loc_names x.
Proof.
  unfold Fresh, locset_names. split.
  - intros H x Hx Hin. apply H, elem_of_list_join. exists (loc_names x). split; [done|].
    apply elem_of_list_fmap. exists x. split; [done|]. by apply elem_of_elements.
  - intros H Hin. apply elem_of_list_join in Hin as (ys & Hy & (x & -> & Hx)%elem_of_list_fmap).
    apply elem_of_elements in Hx. by apply (H x).
Qed.

Lemma Fresh_tenv_iff a (Γ : TEnv) :
  Fresh a (tenv_names Γ) ↔ ∀ x t, Γ !! x = Some t → a ≠ NVar x ∧ a ∉ lty_names t.
Proof.
  unfold Fresh, tenv_names. split.
  - intros H x t Hx. split.
    + intros ->. apply H, elem_of_list_join. exists (NVar x :: lty_names t). split; [left|].
      apply elem_of_list_fmap. exists (x, t). split; [done|]. by apply elem_of_map_to_list.
    + intros Hin. apply H, elem_of_list_join. exists (NVar x :: lty_names t). split; [by right|].
      apply elem_of_list_fmap. exists (x, t). split; [done|]. by apply elem_of_map_to_list.
  - intros H Hin. apply elem_of_list_join in Hin as (ys & Hy & ([x t] & -> & Hx)%elem_of_list_fmap).
    apply elem_of_map_to_list in Hx. destruct (H x t Hx) as [H1 H2].
    apply elem_of_cons in Hy as [->|Hy]; done.
Qed.

Lemma Fresh_cenv_iff a (C : CEnv) :
  Fresh a (cenv_names C) ↔ ∀ l le, C !! l = Some le → a ∉ loc_names l ∧ a ∉ locexpr_names le.
Proof.
  unfold Fresh, cenv_names. split.
  - intros H l le Hl. split; intros Hin; apply H, elem_of_list_join;
      exists (loc_names l ++ locexpr_names le); (split; [apply elem_of_app; by (left + right)|]);
      apply elem_of_list_fmap; exists (l, le); (split; [done|]); by apply elem_of_map_to_list.
  - intros H Hin. apply elem_of_list_join in Hin as (ys & Hy & ([l le] & -> & Hx)%elem_of_list_fmap).
    apply elem_of_map_to_list in Hx. destruct (H l le Hx) as [H1 H2].
    apply elem_of_app in Hy as [Hy|Hy]; done.
Qed.
