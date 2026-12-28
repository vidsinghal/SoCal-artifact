(** * Bound-name avoidance: facts and bridges (def:avoids)

    - The binder classes ([bound_atom_iff], [bound_region_iff],
      [not_bound_var]): an atom is bound in [e] exactly when a [letloc]
      binds it ([ll_atoms]) or a clause annotation does ([pb_atoms]); a
      region exactly when a [letregion] does ([region_binders]); a
      variable never counts.
    - Paths hold no name ([pos_names_extend], [loc_names_extend]):
      avoidance of a location reads its atom and its region only
      ([loc_avoids_iff], [loc_avoids_extend]).
    - Map entries: a variable key contributes nothing
      ([tenv_entry_avoids_iff]); a constraint entry checks key and value
      ([cenv_entry_avoids_iff]); an allocation entry its region and every
      atom of its family ([aenv_entry_avoids_iff]).
    - Bridges to the existing interfaces, which coincide with def:avoids
      at the binders of [e]:
      - [TargetAvoids_iff] (lem:subst-loc's condition 3);
      - [Avd_iff], [AvdE_iff] (lem:weaken-gs, lem:weaken-u,
        lem:weaken-c);
      - [obs_entry_avoids_iff], [TAvoid_iff] (lem:transport): the entry
        clause, read at an observation the environment actually makes;
      - [LSApplicable_iff]: [σ]'s names avoid [e] exactly when its
        sources and its targets do;
      - [ObjAvoids_iff] (lem:env-in-config's object avoidance).
      [Avd], [AvdE] and [TAvoid] take any binder list [bs] (also a
      pattern's, [pat_binders_names]); def:avoids is the instance
      [bs = expr_binders e], and only there are they compared. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Envs Names Subst Avoids Relocate Results.Subst Results.Weaken
  Results.SubstLoc Effects Results.TransportDefs Results.Rename Rename Results.EnvInConfig.

(** ** Binder classes *)

Lemma mjoin_pair_atoms (bs : list (Var * LTy)) a :
  NAtom a ∈ mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs) ↔
  a ∈ (λ b : Var * LTy, loc_atom (lty_loc b.2)) <$> bs.
Proof.
  induction bs as [|b bs IH]; simpl; [set_solver|].
  rewrite !elem_of_cons, IH. naive_solver.
Qed.

Lemma mjoin_pair_regions (bs : list (Var * LTy)) R :
  NRegion R ∉ mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs).
Proof. induction bs as [|b bs IH]; simpl; [set_solver|]. rewrite !elem_of_cons. naive_solver. Qed.

Theorem bound_atom_iff :
  (∀ e a, NAtom a ∈ expr_binders e ↔ a ∈ ll_atoms e ∨ a ∈ pb_atoms e) ∧
  (∀ p a, NAtom a ∈ pat_binders_names p ↔ a ∈ ll_atoms_pat p ∨ a ∈ pb_atoms_pat p).
Proof.
  apply (Expr_mutind (λ e, ∀ a, NAtom a ∈ expr_binders e ↔ a ∈ ll_atoms e ∨ a ∈ pb_atoms e)
    (λ p, ∀ a, NAtom a ∈ pat_binders_names p ↔ a ∈ ll_atoms_pat p ∨ a ∈ pb_atoms_pat p));
    cbn [expr_binders pat_binders_names ll_atoms ll_atoms_pat pb_atoms pb_atoms_pat].
  1-3: intros; set_solver.
  - intros x t e1 e2 IH1 IH2 a. rewrite elem_of_cons, !elem_of_app, IH1, IH2. naive_solver.
  - intros l le e IH a. rewrite !elem_of_cons, IH. naive_solver.
  - intros R τ e IH a. rewrite elem_of_cons, IH. naive_solver.
  - intros v pats IH a. induction IH as [|p ps Hp _ IHps]; simpl; [set_solver|].
    rewrite !elem_of_app, Hp, IHps. naive_solver.
  - intros K bs e IH a. rewrite !elem_of_app, mjoin_pair_atoms, IH. naive_solver.
Qed.

Theorem bound_region_iff :
  (∀ e R, NRegion R ∈ expr_binders e ↔ R ∈ region_binders e) ∧
  (∀ p R, NRegion R ∈ pat_binders_names p ↔ R ∈ region_binders_pat p).
Proof.
  apply (Expr_mutind (λ e, ∀ R, NRegion R ∈ expr_binders e ↔ R ∈ region_binders e)
    (λ p, ∀ R, NRegion R ∈ pat_binders_names p ↔ R ∈ region_binders_pat p));
    cbn [expr_binders pat_binders_names region_binders region_binders_pat].
  1-3: intros; set_solver.
  - intros x t e1 e2 IH1 IH2 R. rewrite elem_of_cons, !elem_of_app, IH1, IH2. naive_solver.
  - intros l le e IH R. rewrite !elem_of_cons, IH. naive_solver.
  - intros R0 τ e IH R. rewrite !elem_of_cons, IH. naive_solver.
  - intros v pats IH R. induction IH as [|p ps Hp _ IHps]; simpl; [set_solver|].
    rewrite !elem_of_app, Hp, IHps. naive_solver.
  - intros K bs e IH R. rewrite elem_of_app, IH. pose proof (mjoin_pair_regions bs R). naive_solver.
Qed.

(** The three binder classes, and no other. *)
Corollary BoundLR_atom e a : BoundLR e (NAtom a) ↔ a ∈ ll_atoms e ∨ a ∈ pb_atoms e.
Proof. unfold BoundLR. rewrite (proj1 bound_atom_iff). simpl. tauto. Qed.

Corollary BoundLR_region e R : BoundLR e (NRegion R) ↔ R ∈ region_binders e.
Proof. unfold BoundLR. rewrite (proj1 bound_region_iff). simpl. tauto. Qed.

Lemma not_BoundLR_var e x : ¬ BoundLR e (NVar x).
Proof. by intros [[] _]. Qed.

(** ** Paths hold no name *)

Lemma pos_names_extend ρ π : pos_names (pos_extend ρ π) = pos_names ρ.
Proof. done. Qed.

Lemma loc_names_extend L ρ π : loc_names (MkLoc L (pos_extend ρ π)) = loc_names (MkLoc L ρ).
Proof. done. Qed.

(** The names of a location: its atom and its region, its path none. *)
Lemma loc_names_spec l : loc_names l = [NAtom (loc_atom l); NRegion (pos_region (loc_pos l))].
Proof. done. Qed.

Lemma NamesAvoid_iff ns e : NamesAvoid ns e ↔ ∀ n, n ∈ ns → IsLR n → n ∉ expr_binders e.
Proof. unfold NamesAvoid, OccAvoid, BoundLR. naive_solver. Qed.

Lemma NamesAvoid_app ns1 ns2 e : NamesAvoid (ns1 ++ ns2) e ↔ NamesAvoid ns1 e ∧ NamesAvoid ns2 e.
Proof. unfold NamesAvoid, OccAvoid. setoid_rewrite elem_of_app. naive_solver. Qed.

(** On a list holding no variable, avoidance is disjointness from all of
    [e]'s binders. *)
Lemma NamesAvoid_novar ns e : (∀ x, NVar x ∉ ns) → NamesAvoid ns e ↔ ∀ n, n ∈ ns → n ∉ expr_binders e.
Proof.
  intros Hv. rewrite NamesAvoid_iff. split; [|naive_solver]. intros H [a|R|x] Hn; try (apply H; [done|exact I]).
  by destruct (Hv x).
Qed.

Theorem loc_avoids_iff l e :
  loc_avoids l e ↔ NAtom (loc_atom l) ∉ expr_binders e ∧ NRegion (pos_region (loc_pos l)) ∉ expr_binders e.
Proof.
  unfold loc_avoids. rewrite NamesAvoid_novar by apply loc_names_no_var. rewrite loc_names_spec.
  split; [intros H; split; apply H; set_solver|]. intros [H1 H2] n Hn. set_solver.
Qed.

Corollary loc_avoids_extend L ρ π e : loc_avoids (MkLoc L (pos_extend ρ π)) e ↔ loc_avoids (MkLoc L ρ) e.
Proof. done. Qed.

Lemma pos_avoids_iff ρ e : pos_avoids ρ e ↔ NRegion (pos_region ρ) ∉ expr_binders e.
Proof.
  unfold pos_avoids. rewrite NamesAvoid_iff. unfold pos_names. setoid_rewrite elem_of_list_singleton.
  split; [intros H; by apply H|]. by intros H n -> _.
Qed.

(** ** Map entries and set members *)

(** A variable key is checked and contributes nothing. *)
Lemma tenv_entry_avoids_iff x t e : tenv_entry_avoids x t e ↔ loc_avoids (lty_loc t) e.
Proof.
  unfold tenv_entry_avoids, loc_avoids, lty_names, NamesAvoid, OccAvoid. split; intros H n Hn; [apply H; by right|].
  apply elem_of_cons in Hn as [->|Hn]; [apply not_BoundLR_var|by apply H].
Qed.

Lemma cenv_entry_avoids_iff k le e :
  cenv_entry_avoids k le e ↔ loc_avoids k e ∧ ∀ n, n ∈ locexpr_names le → n ∉ expr_binders e.
Proof.
  unfold cenv_entry_avoids, loc_avoids. rewrite NamesAvoid_app.
  rewrite (NamesAvoid_novar (locexpr_names le)); [done|]. apply locexpr_names_no_var.
Qed.

Lemma theta_entry_avoids_iff R τ e : theta_entry_avoids R τ e ↔ NRegion R ∉ expr_binders e.
Proof. unfold theta_entry_avoids. rewrite NamesAvoid_iff. setoid_rewrite elem_of_list_singleton. naive_solver. Qed.

Lemma menv_entry_avoids_iff l c e : menv_entry_avoids l c e ↔ loc_avoids l e.
Proof. done. Qed.

Lemma aenv_entry_avoids_iff R st e :
  aenv_entry_avoids R st e ↔ NRegion R ∉ expr_binders e ∧ ∀ a, AStateOcc st (NAtom a) → NAtom a ∉ expr_binders e.
Proof.
  unfold aenv_entry_avoids, OccAvoid, BoundLR. split.
  - intros H. split.
    + intros Hb. apply (H (NRegion R)); [by left|split; [exact I|done]].
    + intros a Ha Hb. apply (H (NAtom a)); [by right|split; [exact I|done]].
  - intros [H1 H2] n [->|Hn] [Hlr Hb]; [done|]. destruct st as [|f]; [done|].
    destruct Hn as (π & L & HL & ->). apply (H2 L); [by exists π, L|done].
Qed.

Lemma member_avoids_iff l e : member_avoids l e ↔ loc_avoids l e.
Proof. done. Qed.

(** ** Substitution sources and targets *)

Lemma ls_source_avoids_at_iff q e :
  ls_source_avoids_at q e ↔ NAtom q.1 ∉ expr_binders e ∧ NRegion q.2 ∉ expr_binders e.
Proof. unfold ls_source_avoids_at. by rewrite loc_avoids_iff. Qed.

Lemma region_avoids_iff R e : region_avoids R e ↔ R ∉ region_binders e.
Proof.
  unfold region_avoids. rewrite NamesAvoid_iff, <-(proj1 bound_region_iff). setoid_rewrite elem_of_list_singleton.
  split; [intros H; by apply H|]. by intros H n -> _.
Qed.

Lemma rs_source_avoids_iff R e : rs_source_avoids R e ↔ R ∉ region_binders e.
Proof. apply region_avoids_iff. Qed.

Lemma rs_target_avoids_iff Rf e : rs_target_avoids Rf e ↔ Rf ∉ region_binders e.
Proof. apply rs_source_avoids_iff. Qed.

(** ** Bridges *)

(** lem:subst-loc's [TargetAvoids] is def:avoids at the target. *)
Theorem TargetAvoids_iff t e : TargetAvoids t e ↔ ls_target_avoids_at t e.
Proof.
  unfold TargetAvoids, ls_target_avoids_at, loc_avoids. rewrite NamesAvoid_novar; [done|]. apply loc_names_no_var.
Qed.

(** [Avd], [AvdE] at [e]'s binders. *)
Theorem Avd_iff l e : Avd l (expr_binders e) ↔ loc_avoids l e.
Proof. unfold Avd, loc_avoids. rewrite NamesAvoid_novar; [done|]. apply loc_names_no_var. Qed.

Theorem AvdE_iff k le e : AvdE k le (expr_binders e) ↔ cenv_entry_avoids k le e.
Proof. unfold AvdE. rewrite cenv_entry_avoids_iff, Avd_iff. done. Qed.

(** At an observation [A] makes, [q ↦ o]'s names are [obs_names q o]. *)
Lemma obs_at_loc_pos DD Θ A q l : obs_at DD Θ A q = Some (OLoc l) → loc_pos l = q.
Proof.
  unfold obs_at, observe. destruct (Θ !! pos_region q); simpl; [|done]. destruct (decide _); [|done].
  destruct (A !! pos_region q) as [[|f]|]; try done. intros (L & _ & Ho)%fmap_Some. injection Ho as Ho. subst l. by destruct q.
Qed.

Theorem obs_entry_avoids_iff DD Θ A q o e :
  obs_at DD Θ A q = Some o → obs_entry_avoids q o e ↔ ∀ n, n ∈ obs_names q o → n ∉ expr_binders e.
Proof.
  intros Ho. unfold obs_entry_avoids. rewrite NamesAvoid_novar.
  - destruct o as [|l]; cbn [obs_names obs_value_names]; unfold pos_names.
    + split; intros H n Hn; apply H; set_solver.
    + rewrite !loc_names_spec, (obs_at_loc_pos DD Θ A q l Ho). split; intros H n Hn; apply H; set_solver.
  - intros x. rewrite elem_of_app. intros [Hx|Hx]; [unfold pos_names in Hx; set_solver|].
    destruct o; [set_solver|]. by apply loc_names_no_var in Hx.
Qed.

(** lem:transport's [TAvoid] at [e]'s binders: every entry [A₁] does not
    share with [A] avoids [e], and so does every region [A₁] keys and [A]
    does not. *)
Theorem TAvoid_iff DD Θ A A1 e :
  TAvoid DD Θ A A1 (expr_binders e) ↔
  (∀ q o, obs_at DD Θ A1 q = Some o → obs_at DD Θ A q ≠ Some o → obs_entry_avoids q o e) ∧
  (∀ R, is_Some (A1 !! R) → A !! R = None → region_avoids R e).
Proof.
  unfold TAvoid. f_equiv.
  - split; intros H q o Ho Hne; [apply (obs_entry_avoids_iff DD Θ A1 q o e Ho)|eapply (obs_entry_avoids_iff DD Θ A1 q o e Ho)];
      by apply H.
  - setoid_rewrite region_avoids_iff. setoid_rewrite <-(proj1 bound_region_iff). done.
Qed.

(** [LSApplicable] (no binder among [σ]'s names) is avoidance of [σ]'s
    sources and targets together. *)
Theorem LSApplicable_iff σ e : LSApplicable σ e ↔ ls_source_avoids σ e ∧ ls_target_avoids σ e.
Proof.
  unfold LSApplicable, ls_names, ls_source_avoids, ls_target_avoids. setoid_rewrite ls_source_avoids_at_iff.
  setoid_rewrite <-TargetAvoids_iff. unfold TargetAvoids. split.
  - intros H. split.
    + intros q Hq. split; intros Hb; apply (H _ Hb); apply elem_of_app; left; apply elem_of_list_join;
        exists [NAtom q.1; NRegion q.2]; (split; [set_solver|]); apply elem_of_list_fmap; by exists q.
    + intros t Ht n Hn Hb. apply (H _ Hb). apply elem_of_app. right. apply elem_of_list_join.
      exists (loc_names t). split; [done|]. apply elem_of_list_fmap. by exists t.
  - intros [Hs Ht] n Hb Hn. apply elem_of_app in Hn as [Hn|Hn].
    + apply elem_of_list_join in Hn as (ns & Hn & (q & -> & Hq)%elem_of_list_fmap).
      destruct (Hs q Hq) as [H1 H2]. set_solver.
    + apply elem_of_list_join in Hn as (ns & Hn & (t & -> & Hq)%elem_of_list_fmap). by apply (Ht t Hq n).
Qed.

(** lem:env-in-config's [ObjAvoids] (atoms and regions by [sort_of]) is
    [NamesAvoid]. *)
Theorem ObjAvoids_iff ns e : ObjAvoids ns e ↔ NamesAvoid ns e.
Proof.
  rewrite NamesAvoid_iff. unfold ObjAvoids. split; intros H n Hn Hs; apply H; try done; destruct n; simpl in *; done.
Qed.
