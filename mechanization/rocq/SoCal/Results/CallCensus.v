(** * lem:sigma-split, items ss:wf and ss:inj: the call's support

    Where the locations a freshened body and its six initial components
    name stand, derived from the call's own data: the selected
    declaration's T-FunctionDef derivation, the program's scope
    discipline at the configuration's term, and Freshen's output at
    D-App's supply.

    - [free_static]: at a valid clause-complete derivation whose subject
      satisfies the scope discipline [ScopeDisc], every atom or region free
      in the subject occurs in the six inputs. The proof is by the rules;
      T-Let is the one rule that reads [ScopeDisc] (a binder of [e₁] named
      in [e₂] or in the annotation would otherwise escape).
    - [fr_names]: every name of Freshen's output is a supply name or free
      in the input term.
    - [fun_inputs_names]: T-FunctionDef's six body inputs name only the
      scheme's atoms and regions.
    - [call_census]: so every location the freshened body names has a
      scheme atom or a supply atom, and a scheme region or a supply
      region; the six components' names are scheme names.
    - [call_separation]: the output location's atom and region are
      neither scheme names nor supply names.

    The supply's regions are the freshened body's local regions: a
    [letregion] of the body binds a name Freshen replaces by a supply
    region. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Results.Syntax Names Results.Names Envs Results.Envs
  Deriv Results.Deriv Typing Results.Typing Coherent Results.Coherent Results.AllocDomain Results.Inversion
  Results.OutputAtoms Rename Results.Rename Subst Results.Subst Prepare Results.Prepare Admission Results.Admission
  Results.RegionSupport Results.RegionSupportJ Results.FreshenInv LocAction Results.LocAction CallSplit Results.CallSplit
  Traversal.

(** ** Names: binders or free *)

Lemma elem_of_ar n ns : n ∈ ar ns ↔ n ∈ ns ∧ sort_of n ≠ 2.
Proof. unfold ar. rewrite elem_of_list_filter. tauto. Qed.

Lemma names_split :
  (∀ e n, n ∈ expr_names e → sort_of n ≠ 2 → n ∈ expr_binders e ∨ FreeIn n e) ∧
  (∀ p n, n ∈ pat_names p → sort_of n ≠ 2 → n ∈ pat_binders_names p ∨ FreeInPat n p).
Proof.
  apply (Expr_mutind (λ e, ∀ n, n ∈ expr_names e → sort_of n ≠ 2 → n ∈ expr_binders e ∨ FreeIn n e)
    (λ p, ∀ n, n ∈ pat_names p → sort_of n ≠ 2 → n ∈ pat_binders_names p ∨ FreeInPat n p));
    cbn [expr_names pat_names expr_binders pat_binders_names FreeIn FreeInPat].
  - intros v n H _. by right.
  - intros f locs args n H Hs. apply elem_of_cons in H as [->|H]; [done|right; by apply elem_of_app in H].
  - intros K l args n H _. right. by apply elem_of_app in H.
  - intros x t e1 e2 IH1 IH2 n H Hs. apply elem_of_cons in H as [->|H]; [done|].
    apply elem_of_app in H as [H|H]; [right; by left|]. apply elem_of_app in H as [H|H].
    + destruct (IH1 n H Hs) as [Hb|Hf]; [left; right; apply elem_of_app; by left|right; right; by left].
    + destruct (IH2 n H Hs) as [Hb|Hf]; [left; right; apply elem_of_app; by right|].
      right; right; right. split; [done|]. by intros ->.
  - intros l le e IH n H Hs. apply elem_of_app in H as [H|H].
    + apply elem_of_cons in H as [->|H]; [left; by left|]. apply elem_of_list_singleton in H as ->. right. by left.
    + apply elem_of_app in H as [H|H]; [right; right; by left|].
      destruct (IH n H Hs) as [Hb|Hf]; [left; by right|].
      destruct (decide (n = NAtom (loc_atom l))) as [->|Hne]; [left; by left|]. right; right; right. by split.
  - intros R τ e IH n H Hs. apply elem_of_cons in H as [->|H]; [left; by left|].
    destruct (IH n H Hs) as [Hb|Hf]; [left; by right|].
    destruct (decide (n = NRegion R)) as [->|Hne]; [left; by left|]. right. by split.
  - intros v pats IH n H Hs. apply elem_of_app in H as [H|H]; [right; by left|].
    induction IH as [|p ps Hp _ IHps]; [by apply elem_of_nil in H|]. simpl in H. apply elem_of_app in H as [H|H].
    + destruct (Hp n H Hs) as [Hb|Hf]; [left; simpl; apply elem_of_app; by left|right; right; by left].
    + destruct (IHps H) as [Hb|[Hv|Hf]]; [left; simpl; apply elem_of_app; by right|right; by left|right; right; by right].
  - intros K bs e IH n H Hs.
    assert (Hbin : ∀ b, b ∈ bs → n = NAtom (loc_atom (lty_loc b.2)) →
              n ∈ mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs) ++ expr_binders e).
    { intros b Hb ->. apply elem_of_app. left. apply elem_of_list_join. exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))].
      split; [right; by left|]. apply elem_of_list_fmap. by exists b. }
    apply elem_of_app in H as [H|H].
    + apply elem_of_list_join in H as (ns & Hn & (b & -> & Hb)%elem_of_list_fmap).
      apply elem_of_cons in Hn as [->|Hn]; [done|].
      unfold lty_names, loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by apply (Hbin b)|].
      apply elem_of_list_singleton in Hn as ->. right. left. by exists b.
    + destruct (IH n H Hs) as [Hb|Hf]; [left; apply elem_of_app; by right|].
      destruct (decide (Exists (λ b : Var * LTy, n = NAtom (loc_atom (lty_loc b.2))) bs)) as [Hex|Hnex].
      * apply Exists_exists in Hex as (b & Hb & Heq). left. by apply (Hbin b).
      * right. right. split; [done|]. intros b Hb. split; [intros ->; done|].
        intros Heq. apply Hnex. apply Exists_exists. by exists b.
Qed.

(** ** Freshen's names *)

Definition RenSorts (Γ : Ren) : Prop := ∀ a b, (a, b) ∈ Γ → sort_of a = sort_of b.

Lemma RenSorts_cons a b Γ : sort_of a = sort_of b → RenSorts Γ → RenSorts ((a, b) :: Γ).
Proof. intros Hs H a' b' [[= <- <-]|Hin]%elem_of_cons; [done|by apply H]. Qed.

Lemma RenSorts_app Γ1 Γ2 : RenSorts Γ1 → RenSorts Γ2 → RenSorts (Γ1 ++ Γ2).
Proof. intros H1 H2 a b [Hin|Hin]%elem_of_app; [by apply H1|by apply H2]. Qed.

Lemma ren_lookup_cases Γ m : ren_lookup Γ m = m ∨ ∃ b, (m, b) ∈ Γ ∧ ren_lookup Γ m = b.
Proof.
  induction Γ as [|[a b] Γ IH]; simpl; [by left|]. destruct (decide (a = m)) as [->|Hne].
  - right. exists b. split; [by left|done].
  - destruct IH as [H|(b' & Hb & H)]; [by left|right; exists b'; split; [by right|done]].
Qed.

Lemma ren_lookup_sort Γ m : RenSorts Γ → sort_of (ren_lookup Γ m) = sort_of m.
Proof. intros H. destruct (ren_lookup_cases Γ m) as [->|(b & Hb & ->)]; [done|]. symmetry. by apply H. Qed.

Lemma ren_lookup_cons a b Γ m : a ≠ m → ren_lookup ((a, b) :: Γ) m = ren_lookup Γ m.
Proof. intros H. simpl. by rewrite decide_False. Qed.

Lemma ren_lookup_app Γ1 Γ2 m :
  (∃ b, (m, b) ∈ Γ1 ∧ ren_lookup (Γ1 ++ Γ2) m = b) ∨
  ((∀ b, (m, b) ∉ Γ1) ∧ ren_lookup (Γ1 ++ Γ2) m = ren_lookup Γ2 m).
Proof.
  induction Γ1 as [|[a b] Γ1 IH]; simpl.
  - right. split; [by intros b ?%elem_of_nil|done].
  - destruct (decide (a = m)) as [->|Hne].
    + left. exists b. split; [by left|done].
    + destruct IH as [(b' & Hb & H)|[Hn H]]; [left; exists b'; split; [by right|done]|].
      right. split; [|done]. intros b' [[= -> _]|Hin]%elem_of_cons; [done|by apply (Hn b')].
Qed.

Lemma binder_pairs_sorts bs bs' : RenSorts (binder_pairs bs bs').
Proof.
  revert bs'. induction bs as [|[x t] bs IH]; intros [|[x' t'] bs']; simpl; try (by intros ? ? ?%elem_of_nil).
  apply RenSorts_app; [apply IH|]. intros a b Hin. apply elem_of_cons in Hin as [[= -> ->]|Hin]; [done|].
  apply elem_of_list_singleton in Hin. by injection Hin as -> ->.
Qed.

Lemma binder_pairs_keys bs bs' m b :
  (m, b) ∈ binder_pairs bs bs' → (∃ x, x ∈ bs ∧ (m = NVar x.1 ∨ m = NAtom (loc_atom (lty_loc x.2)))) ∧
                                  (∃ y, y ∈ bs' ∧ (b = NVar y.1 ∨ b = NAtom (loc_atom (lty_loc y.2)))).
Proof.
  revert bs'. induction bs as [|[x t] bs IH]; intros [|[x' t'] bs']; simpl; try (by intros ?%elem_of_nil).
  intros [Hin|Hin]%elem_of_app.
  - destruct (IH bs' Hin) as [(z & Hz & Hm) (w & Hw & Hb)]. split; [exists z; split; [by right|done]|].
    exists w. split; [by right|done].
  - apply elem_of_cons in Hin as [[= -> ->]|Hin].
    + split; [exists (x, t); split; [by left|by right]|exists (x', t'); split; [by left|by right]].
    + apply elem_of_list_singleton in Hin. injection Hin as -> ->.
      split; [exists (x, t); split; [by left|by left]|exists (x', t'); split; [by left|by left]].
Qed.

Lemma binder_pairs_has bs bs' x : length bs = length bs' → x ∈ bs →
  (∃ b, (NVar x.1, b) ∈ binder_pairs bs bs') ∧ (∃ b, (NAtom (loc_atom (lty_loc x.2)), b) ∈ binder_pairs bs bs').
Proof.
  revert bs'. induction bs as [|[y t] bs IH]; intros [|[y' t'] bs'] Hl Hx; simpl in *; try done; [by apply elem_of_nil in Hx|].
  injection Hl as Hl. apply elem_of_cons in Hx as [->|Hx].
  - split; [exists (NVar y')|exists (NAtom (loc_atom (lty_loc t')))]; apply elem_of_app; right; simpl; set_solver.
  - destruct (IH bs' Hl Hx) as [[b1 H1] [b2 H2]]. split; [exists b1|exists b2]; apply elem_of_app; by left.
Qed.

Lemma ren_atom_name Γ L : RenSorts Γ → NAtom (ren_atom Γ L) = ren_lookup Γ (NAtom L).
Proof. intros H. unfold ren_atom. apply as_atom_sort. by rewrite ren_lookup_sort. Qed.

Lemma ren_region_name Γ R : RenSorts Γ → NRegion (ren_region Γ R) = ren_lookup Γ (NRegion R).
Proof. intros H. unfold ren_region. apply as_region_sort. by rewrite ren_lookup_sort. Qed.

(** A renamed location, located type, value or location expression names
    the renamings of its own names. *)
Definition RenOf (Γ : Ren) (ns : list Name) (n : Name) : Prop := ∃ m, m ∈ ns ∧ n = ren_lookup Γ m.

Lemma ren_loc_names Γ l n : RenSorts Γ → n ∈ loc_names (ren_loc Γ l) → RenOf Γ (loc_names l) n.
Proof.
  intros HS Hn. unfold loc_names, pos_names, ren_loc, ren_pos in Hn. simpl in Hn.
  apply elem_of_cons in Hn as [->|Hn].
  - exists (NAtom (loc_atom l)). split; [by left|]. by apply ren_atom_name.
  - apply elem_of_list_singleton in Hn as ->. exists (NRegion (pos_region (loc_pos l))).
    split; [right; by left|]. by apply ren_region_name.
Qed.

Lemma ren_lty_names Γ t n : RenSorts Γ → n ∈ lty_names (ren_lty Γ t) → RenOf Γ (lty_names t) n.
Proof. apply ren_loc_names. Qed.

Lemma ren_val_names Γ v n : RenSorts Γ → n ∈ val_names (ren_val Γ v) → sort_of n ≠ 2 → RenOf Γ (val_names v) n.
Proof.
  intros HS Hn Hs. destruct v as [x|l]; simpl in Hn.
  - apply elem_of_list_singleton in Hn as ->. done.
  - by apply ren_loc_names.
Qed.

Lemma ren_le_names Γ le n : RenSorts Γ → n ∈ locexpr_names (ren_le Γ le) → RenOf Γ (locexpr_names le) n.
Proof.
  intros HS Hn. destruct le as [R τ|l K|t|l K j t]; cbn [ren_le locexpr_names] in Hn.
  - apply elem_of_list_singleton in Hn as ->. exists (NRegion R). split; [by left|]. by apply ren_region_name.
  - by apply ren_loc_names.
  - by apply ren_lty_names.
  - apply elem_of_app in Hn as [Hn|Hn].
    + destruct (ren_loc_names Γ l n HS Hn) as (m & Hm & ->). exists m. split; [cbn [locexpr_names]; apply elem_of_app; by left|done].
    + destruct (ren_lty_names Γ t n HS Hn) as (m & Hm & ->). exists m. split; [cbn [locexpr_names]; apply elem_of_app; by right|done].
Qed.

Lemma ren_list_names {X} (h : X → X) (nm : X → list Name) Γ xs n :
  (∀ x n, n ∈ nm (h x) → sort_of n ≠ 2 → RenOf Γ (nm x) n) →
  n ∈ mjoin (nm <$> (h <$> xs)) → sort_of n ≠ 2 → RenOf Γ (mjoin (nm <$> xs)) n.
Proof.
  intros H Hn Hs. apply elem_of_list_join in Hn as (ns & Hn & Hns). rewrite <-list_fmap_compose in Hns.
  apply elem_of_list_fmap in Hns as (x & -> & Hx). destruct (H x n Hn Hs) as (m & Hm & ->). exists m.
  split; [|done]. apply elem_of_list_join. exists (nm x). split; [done|]. by apply elem_of_list_fmap_1.
Qed.

(** Every atom or region Freshen writes is a supply name, or the
    renaming of a name free in its input. *)
Theorem fr_names :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ →
     ∀ n, n ∈ expr_names e' → sort_of n ≠ 2 → n ∈ sup ∨ ∃ m, FreeIn m e ∧ n = ren_lookup Γ m) ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ →
     ∀ n, n ∈ pat_names p' → sort_of n ≠ 2 → n ∈ sup ∨ ∃ m, FreeInPat m p ∧ n = ren_lookup Γ m).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ →
       ∀ n, n ∈ expr_names e' → sort_of n ≠ 2 → n ∈ sup ∨ ∃ m, FreeIn m e ∧ n = ren_lookup Γ m)
    (λ p, ∀ Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ →
       ∀ n, n ∈ pat_names p' → sort_of n ≠ 2 → n ∈ sup ∨ ∃ m, FreeInPat m p ∧ n = ren_lookup Γ m)).
  - intros v Γ sup e' sup' [= <- <-] HS n Hn Hs. cbn [expr_names pat_names] in Hn. right.
    destruct (ren_val_names Γ v n HS Hn Hs) as (m & Hm & ->). by exists m.
  - intros f locs args Γ sup e' sup' [= <- <-] HS n Hn Hs. cbn [expr_names pat_names] in Hn. right.
    apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (ren_list_names (ren_loc Γ) loc_names Γ locs n (λ l n' H _, ren_loc_names Γ l n' HS H) Hn Hs)
        as (m & Hm & ->). exists m. split; [simpl; by left|done].
    + destruct (ren_list_names (ren_val Γ) val_names Γ args n (λ v n' H Hs', ren_val_names Γ v n' HS H Hs') Hn Hs)
        as (m & Hm & ->). exists m. split; [simpl; by right|done].
  - intros K l args Γ sup e' sup' [= <- <-] HS n Hn Hs. cbn [expr_names pat_names] in Hn. right.
    apply elem_of_app in Hn as [Hn|Hn].
    + destruct (ren_loc_names Γ l n HS Hn) as (m & Hm & ->). exists m. split; [simpl; by left|done].
    + destruct (ren_list_names (ren_val Γ) val_names Γ args n (λ v n' H Hs', ren_val_names Γ v n' HS H Hs') Hn Hs)
        as (m & Hm & ->). exists m. split; [simpl; by right|done].
  - intros x t e1 e2 IH1 IH2 Γ sup e' sup' H HS n Hn Hs. simpl in H.
    destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr ((NVar x, nx) :: Γ) e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hsx].
    destruct (proj1 fr_spec _ _ _ _ _ E2) as (u2 & -> & _).
    cbn [expr_names pat_names] in Hn. apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_app in Hn as [Hn|Hn].
    { right. destruct (ren_lty_names Γ t n HS Hn) as (m & Hm & ->). exists m. split; [by left|done]. }
    apply elem_of_app in Hn as [Hn|Hn].
    + destruct (IH1 Γ _ _ _ E2 HS n Hn Hs) as [Hin|(m & Hm & ->)]; [left; by right|].
      right. exists m. split; [right; by left|done].
    + destruct (IH2 _ _ _ _ E3 (RenSorts_cons _ _ _ (eq_sym Hsx) HS) n Hn Hs) as [Hin|(m & Hm & ->)].
      * left. right. apply elem_of_app. by right.
      * destruct (decide (NVar x = m)) as [<-|Hne].
        -- simpl in Hs. rewrite decide_True in Hs by done. exfalso. apply Hs. by rewrite Hsx.
        -- right. exists m. split; [right; right; split; [done|congruence]|]. by rewrite ren_lookup_cons.
  - intros l le e IH Γ sup e' sup' H HS n Hn Hs. simpl in H.
    destruct (take (NAtom (loc_atom l)) sup) as [[na sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr ((NAtom (loc_atom l), na) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. apply take_Some in E1 as [-> Hsa].
    cbn [expr_names pat_names] in Hn. apply elem_of_app in Hn as [Hn|Hn].
    + unfold loc_names, pos_names in Hn. cbn [expr_names pat_names] in Hn. apply elem_of_cons in Hn as [->|Hn].
      * left. simpl. rewrite as_atom_sort by (by rewrite Hsa). by left.
      * apply elem_of_list_singleton in Hn as ->. right. exists (NRegion (pos_region (loc_pos l))).
        split; [by left|]. unfold ren_pos. simpl. by apply ren_region_name.
    + apply elem_of_app in Hn as [Hn|Hn].
      * right. destruct (ren_le_names Γ le n HS Hn) as (m & Hm & ->). exists m. split; [right; by left|done].
      * destruct (IH _ _ _ _ E2 (RenSorts_cons _ _ _ (eq_sym Hsa) HS) n Hn Hs) as [Hin|(m & Hm & ->)]; [left; by right|].
        destruct (decide (NAtom (loc_atom l) = m)) as [<-|Hne]; [left; simpl; rewrite decide_True by done; by left|].
        right. exists m. split; [right; right; split; [done|congruence]|]. by rewrite ren_lookup_cons.
  - intros R τ e IH Γ sup e' sup' H HS n Hn Hs. simpl in H.
    destruct (take (NRegion R) sup) as [[nr sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr ((NRegion R, nr) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. apply take_Some in E1 as [-> Hsr].
    cbn [expr_names pat_names] in Hn. apply elem_of_cons in Hn as [->|Hn]; [left; rewrite as_region_sort by (by rewrite Hsr); by left|].
    destruct (IH _ _ _ _ E2 (RenSorts_cons _ _ _ (eq_sym Hsr) HS) n Hn Hs) as [Hin|(m & Hm & ->)]; [left; by right|].
    destruct (decide (NRegion R = m)) as [<-|Hne]; [left; simpl; rewrite decide_True by done; by left|].
    right. exists m. split; [split; [done|congruence]|]. by rewrite ren_lookup_cons.
  - intros v pats IH Γ sup e' sup' H HS n Hn Hs. simpl in H.
    match type of H with context [?g pats sup] => destruct (g pats sup) as [[pats' sup'']|] eqn:Ego end; [|done].
    simpl in H. injection H as <- <-.
    cbn [expr_names] in Hn. apply elem_of_app in Hn as [Hn|Hn].
    { right. destruct (ren_val_names Γ v n HS Hn Hs) as (m & Hm & ->). exists m. split; [by left|done]. }
    revert sup pats' sup'' Ego Hn. induction IH as [|p ps Hp _ IHps]; intros sup pats' sup'' Ego Hn.
    + injection Ego as <- <-. simpl in Hn. by apply elem_of_nil in Hn.
    + simpl in Ego. destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl in Ego.
      match type of Ego with context [?g ps s1] => destruct (g ps s1) as [[ps'' s2]|] eqn:Eps end; [|done].
      simpl in Ego. injection Ego as <- <-. simpl in Hn. apply elem_of_app in Hn as [Hn|Hn].
      * destruct (Hp _ _ _ _ Ep HS n Hn Hs) as [Hin|(m & Hm & ->)]; [by left|].
        right. exists m. split; [right; by left|done].
      * destruct (IHps s1 ps'' s2 Eps Hn) as [Hin|(m & Hm & ->)].
        -- left. destruct (proj2 fr_spec _ _ _ _ _ Ep) as (u & -> & _). apply elem_of_app. by right.
        -- right. exists m. split; [|done]. destruct Hm as [Hm|Hm]; [by left|right; by right].
  - intros K bs e IH Γ sup p' sup' H HS n Hn Hs. simpl in H.
    destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:Eb; [|done]. simpl in H.
    destruct (fr (P ++ Γ) e sup1) as [[e0' sup2]|] eqn:Ee; [|done]. simpl in H. injection H as <- <-.
    destruct (fr_binders_spec _ _ _ _ _ _ Eb) as (used & -> & _ & Hbn & Hlen & -> & Hpos).
    cbn [pat_names] in Hn. apply elem_of_app in Hn as [Hn|Hn].
    + apply elem_of_list_join in Hn as (ns & Hn & (b' & -> & Hb')%elem_of_list_fmap).
      apply elem_of_cons in Hn as [->|Hn]; [done|].
      unfold lty_names, loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn].
      * left. apply elem_of_app. left. rewrite <-Hbn. unfold bnames. apply elem_of_list_join.
        exists [NVar b'.1; NAtom (loc_atom (lty_loc b'.2))]. split; [right; by left|]. apply elem_of_list_fmap. by exists b'.
      * apply elem_of_list_singleton in Hn as ->. right.
        apply elem_of_list_lookup in Hb' as (i & Hi).
        destruct (Forall2_lookup_r _ _ _ i b' Hpos Hi) as (b & Hb & _ & Hp).
        exists (NRegion (pos_region (loc_pos (lty_loc b.2)))). split.
        -- left. exists b. split; [by eapply elem_of_list_lookup_2|done].
        -- rewrite Hp. unfold ren_pos. simpl. by apply ren_region_name.
    + destruct (IH _ _ _ _ Ee (RenSorts_app _ _ (binder_pairs_sorts bs bs') HS) n Hn Hs) as [Hin|(m & Hm & ->)].
      * left. apply elem_of_app. by right.
      * destruct (ren_lookup_app (binder_pairs bs bs') Γ m) as [(b & Hb & ->)|[Hnot ->]].
        -- left. apply elem_of_app. left. destruct (binder_pairs_keys bs bs' m b Hb) as [_ (y & Hy & Hyb)].
           rewrite <-Hbn. unfold bnames. apply elem_of_list_join. exists [NVar y.1; NAtom (loc_atom (lty_loc y.2))].
           split; [destruct Hyb as [->| ->]; [by left|right; by left]|]. apply elem_of_list_fmap. by exists y.
        -- right. exists m. split; [|done]. right. split; [done|]. intros x Hx.
           destruct (binder_pairs_has bs bs' x (eq_sym Hlen) Hx) as [[b1 H1] [b2 H2]].
           split; intros ->; [by apply (Hnot b1)|by apply (Hnot b2)].
Qed.

(** Freshen leaves no supply over, so the supply is exactly the output's
    binders: "a supply name" in the census is "a binder of [e0]". *)
Corollary freshen_binders sup e e0 : freshen sup e = Some e0 → expr_binders e0 = sup.
Proof.
  unfold freshen. destruct (fr [] e sup) as [[e' [|? ?]]|] eqn:E; try done. intros [= <-].
  destruct (proj1 fr_spec _ _ _ _ _ E) as (used & -> & _ & ->). by rewrite app_nil_r.
Qed.

(** ** Free names of a typed subject occur in its inputs *)

Lemma tenv_names_insert Γ x t n : n ∈ tenv_names (<[x := t]> Γ) → n ∈ tenv_names Γ ∨ n = NVar x ∨ n ∈ lty_names t.
Proof.
  intros (y & s & Hy & Hn)%elem_of_tenv_names. apply lookup_insert_Some in Hy as [[<- <-]|[_ Hy]].
  - destruct Hn as [->|Hn]; [by right; left|by right; right].
  - left. apply elem_of_tenv_names. by exists y, s.
Qed.

Lemma locset_names_union_singleton (X : LocSet) l n : n ∈ locset_names (X ∪ {[l]}) → n ∈ locset_names X ∨ n ∈ loc_names l.
Proof.
  intros (l' & Hl' & Hn)%elem_of_locset_names. apply elem_of_union in Hl' as [Hl'|Hl'].
  - left. apply elem_of_locset_names. by exists l'.
  - apply elem_of_singleton in Hl' as ->. by right.
Qed.

Lemma locset_names_mono (X Y : LocSet) n : X ⊆ Y → n ∈ locset_names X → n ∈ locset_names Y.
Proof. intros HXY (l & Hl & Hn)%elem_of_locset_names. apply elem_of_locset_names. exists l. split; [set_solver|done]. Qed.

Lemma obs_region DD Θ A ρ o : ObsAt DD Θ A ρ o → AEnvOcc A (NRegion (pos_region ρ)).
Proof.
  intros (τR & _ & _ & [[HA _]|(f & L & HA & _ & _)]).
  - exists (pos_region ρ), Unstarted. split; [done|by left].
  - exists (pos_region ρ), (Started f). split; [done|by left].
Qed.

Lemma obs_loc_names DD Θ A ρ l' : ObsAt DD Θ A ρ (OLoc l') → ∀ n, n ∈ loc_names l' → AEnvOcc A n.
Proof.
  intros (τR & _ & _ & [[_ [=]]|(f & L & HA & Hf & [= ->])]) n Hn.
  unfold loc_names, pos_names in Hn. simpl in Hn. apply elem_of_cons in Hn as [->|Hn].
  - exists (pos_region ρ), (Started f). split; [done|]. right. by exists (pos_path ρ), L.
  - apply elem_of_list_singleton in Hn as ->. exists (pos_region ρ), (Started f). split; [done|by left].
Qed.

Lemma optrel_start_occ_g DD Θ A R L A1 a :
  opt_rel AEnvEq (a_start DD Θ A R L) (Some A1) → AEnvOcc A1 a → a = NRegion R ∨ a = NAtom L ∨ AEnvOcc A a.
Proof.
  destruct (a_start DD Θ A R L) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
  apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho.
  apply (a_start_occ (DD := DD) (Θ := Θ) A R L A0 a E) in Ho as [?|[?|?]]; [by left|by right; left|].
  right; right. by eapply AEnvOcc_delete_sub.
Qed.

Lemma optrel_insert_occ_g A R A1 a : opt_rel AEnvEq (a_insert A R) (Some A1) → AEnvOcc A1 a → a = NRegion R ∨ AEnvOcc A a.
Proof.
  destruct (a_insert A R) as [A0|] eqn:E; [|done]. simpl. intros Heq Ho.
  apply (AEnvOcc_proper _ _ _ (symmetry Heq)) in Ho. by apply (a_insert_occ A R A0 _ E) in Ho.
Qed.

Lemma scope_case_pat v pats i p : ScopeDisc (ECase v pats) → pats !! i = Some p → ScopeDiscPat p.
Proof.
  intros [Hgo _]. revert i Hgo. induction pats as [|q ps IH]; intros [|i] Hgo Hp; simpl in *; try done.
  - injection Hp as <-. by destruct Hgo.
  - destruct Hgo as [_ Hgo]. by apply (IH i).
Qed.

Lemma locset_names_sub (N1 N : LocSet) La Rr :
  (∀ x, x ∈ N1 → x ∈ N ∨ (loc_atom x = La ∧ pos_region (loc_pos x) = Rr)) →
  ∀ n, n ∈ locset_names N1 → n ∈ locset_names N ∨ n = NAtom La ∨ n = NRegion Rr.
Proof.
  intros H n (x & Hx & Hn)%elem_of_locset_names. destruct (H x Hx) as [Hx'|[Ha Hr]].
  - left. apply elem_of_locset_names. by exists x.
  - right. unfold loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by rewrite Ha|].
    apply elem_of_list_singleton in Hn as ->. right. by rewrite Hr.
Qed.

Section free.
  Context {DD : Decls} {FD : list FunDecl}.

  Definition FS (J : Judg) : Prop :=
    match J with
    | JExp (MkEJ _ G Ω e _ _) => ScopeDisc e → ∀ n, FreeIn n e → sort_of n ≠ 2 → StaticOcc G Ω n
    | JPat (MkPJ _ s G Ω p _ _) =>
        ScopeDiscPat p → ∀ n, FreeInPat n p → sort_of n ≠ 2 → StaticOcc G Ω n ∨ n ∈ lty_names s
    | _ => True
    end.

  (** A value premise: its own names and its type's are inputs. *)
  Lemma val_static k Θ G Ωk v τk Ok :
    TValid DD FD k → tconcl k = JExp (MkEJ Θ G Ωk (EVal v) τk Ok) →
    (∀ n, n ∈ lty_names τk → StaticOcc G Ωk n) ∧ (∀ n, n ∈ val_names v → sort_of n ≠ 2 → StaticOcc G Ωk n).
  Proof.
    intros Hv Hc. destruct G as [Γ Σ C]. destruct v as [x|l].
    - destruct (tinv_var _ _ _ _ _ _ _ Hv Hc) as (_ & Hr). simpl in Hr. destruct Hr as (Hx & _).
      split.
      + intros n Hn. left. apply elem_of_tenv_names. exists x, τk. by split; [|right].
      + intros n Hn Hs. simpl in Hn. apply elem_of_list_singleton in Hn as ->. done.
    - destruct (tinv_concloc _ _ _ _ _ _ _ Hv Hc) as (_ & Hr). simpl in Hr. destruct Hr as (Hl & HS & _).
      split.
      + intros n Hn. right; left. apply elem_of_locset_names. exists (lty_loc τk). split; [by rewrite Hl|done].
      + intros n Hn _. right; left. apply elem_of_locset_names. exists l. by split.
  Qed.

  Lemma static_back G A0 N U Ω n : AEnvEq (ac_A Ω) A0 → N = ac_N Ω → U = ac_U Ω →
    StaticOcc G (MkAlCtx A0 N U) n → StaticOcc G Ω n.
  Proof.
    intros HA -> ->. apply StaticOcc_same. destruct Ω. split_and!; [by symmetry|done|done].
  Qed.

  Theorem free_static t : TValid DD FD t → ClauseComplete t → FS (tconcl t).
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc.
    assert (IHk : ∀ i k, ks !! i = Some k → FS (tconcl k)).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child|
        by eapply ClauseComplete_child]. }
    assert (Hvk : ∀ i k, ks !! i = Some k → TValid DD FD k) by (intros i k Hk; by eapply TValid_child).
    assert (Hcck : ∀ i k, ks !! i = Some k → ClauseComplete k) by (intros i k Hk; by eapply ClauseComplete_child).
    destruct lab as [r J]. unfold tconcl. simpl.
    destruct J as [j|j| |]; try done.
    - destruct j as [Θ [Γ Σ C] [A N U] e τ Ω'].
      assert (Hc : tconcl (RNode (MkTLabel r (JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω'))) ks) =
                   JExp (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) e τ Ω')) by reflexivity.
      unfold FS. intros Hsd.
      destruct e as [[x|l]|f locs args|K l args|x t1 e1 e2|l le e0|R τa e0|v pats].
      + intros n Hn Hs. simpl in Hn. apply elem_of_list_singleton in Hn as ->. done.
      + destruct (tinv_concloc _ _ _ _ _ _ _ Hv Hc) as (_ & Hr). simpl in Hr. destruct Hr as (Hl & HS & _).
        intros n Hn _. right; left. apply elem_of_locset_names. exists l. split; [done|done].
      + destruct (tinv_app _ _ _ _ _ _ _ _ _ Hv Hc) as (ts & xs & ef & ks' & Ht & Hr & Hlen & Hk).
        injection Ht as -> ->. simpl in Hr. destruct Ω' as [A' N' U'].
        destruct Hr as (_ & _ & Hla & Hll & _ & _ & Hloc & _ & HN & _).
        assert (Harg : ∀ i v, args !! i = Some v → ∃ l', locs !! i = Some l' ∧
                  (∀ n, n ∈ loc_names l' → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n) ∧
                  (∀ n, n ∈ val_names v → sort_of n ≠ 2 → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n)).
        { intros i v Hv0. destruct (lookup_lt_is_Some_2 ks' i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hv0 Hki) as (Hvk' & a & l' & _ & Hl' & Hp).
          apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & HU0 & _).
          destruct (val_static k _ _ _ _ _ _ Hvk' Hc0) as [H1 H2]. exists l'. split; [done|]. split.
          - intros n Hn. eapply static_back; [exact HA0|done|done|]. by apply H1.
          - intros n Hn Hs. eapply static_back; [exact HA0|done|done|]. by apply H2. }
        intros n [Hn|Hn] Hs.
        * apply elem_of_list_join in Hn as (ns & Hn & (l & -> & Hl)%elem_of_list_fmap).
          apply elem_of_list_lookup in Hl as (i & Hi).
          destruct (decide (i < length args)) as [Hlt|Hge].
          -- destruct (lookup_lt_is_Some_2 args i) as [v Hv0]; [done|]. destruct (Harg i v Hv0) as (l' & Hl' & Hh & _).
             rewrite Hi in Hl'. injection Hl' as ->. by apply Hh.
          -- assert (i = length args) as -> by (apply lookup_lt_Some in Hi; lia). rewrite Hloc in Hi.
             injection Hi as <-. do 4 right; left. apply elem_of_locset_names. by exists (lty_loc τ).
        * apply elem_of_list_join in Hn as (ns & Hn & (v & -> & Hvv)%elem_of_list_fmap).
          apply elem_of_list_lookup in Hvv as (i & Hi). destruct (Harg i v Hi) as (l0 & Hl0 & Hl1 & Hh). by apply Hh.
      + destruct (tinv_data _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & Ls & Ls' & ks' & Ht & Hr & Hlen & Hk).
        injection Ht as -> ->. destruct Ω' as [A' N' U']. simpl in Hr.
        destruct Hr as (Hl & _ & _ & _ & _ & _ & _ & _ & _ & HN & _).
        intros n [Hn|Hn] Hs.
        * do 4 right; left. apply elem_of_locset_names. by exists l.
        * apply elem_of_list_join in Hn as (ns & Hn & (v & -> & Hvv)%elem_of_list_fmap).
          apply elem_of_list_lookup in Hvv as (i & Hi).
          destruct (lookup_lt_is_Some_2 ks' i) as [k Hki]; [rewrite Hlen; by eapply lookup_lt_Some|].
          destruct (Hk i v k Hi Hki) as (Hvk' & H1 & H2).
          destruct (decide (i < num_factored τs (lty_ty τ))) as [Hm|Hm].
          -- destruct (H1 Hm) as (τj & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & HU0 & _).
             eapply static_back; [exact HA0|done|done|]. exact (proj2 (val_static k _ _ _ _ _ _ Hvk' Hc0) n Hn Hs).
          -- destruct (H2 ltac:(lia)) as (a & _ & Hp). apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & HU0 & _).
             eapply static_back; [exact HA0|done|done|]. exact (proj2 (val_static k _ _ _ _ _ _ Hvk' Hc0) n Hn Hs).
      + (* T-Let *)
        destruct (tinv_let _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (mid & k0 & k1 & Ht & Hv0 & Hv1 & H0 & H1).
        injection Ht as -> ->.
        apply ExpPrem_inv in H0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & HU0 & HO0).
        apply ExpPrem_inv in H1 as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & HU1 & _).
        destruct Hsd as (Hsd1 & Hsd2 & Hsc1 & _).
        pose proof (IHk 0 k0 eq_refl) as IH0. rewrite Hc0 in IH0. specialize (IH0 Hsd1).
        pose proof (IHk 1 k1 eq_refl) as IH1. rewrite Hc1 in IH1. specialize (IH1 Hsd2).
        assert (Hcc0 : ClauseComplete k0) by (by apply (Hcck 0)).
        assert (Hback : ∀ n, n ∈ expr_names e1 → n ∉ ar (expr_binders e1) → sort_of n ≠ 2 →
                  StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n).
        { intros n Hn Hnb Hs. destruct (proj1 names_split e1 n Hn Hs) as [Hb|Hf]; [exfalso; apply Hnb; by apply elem_of_ar|].
          eapply static_back; [exact HA0|done|done|]. by apply IH0. }
        assert (Hout0 : ∀ n, (OutOcc O0 n ∨ n ∈ lty_names t1) → sort_of n ≠ 2 →
                  n ∈ expr_names e1 ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n).
        { intros n Ho Hs. destruct n as [a|R0|x0]; [| |done].
          - destruct (tree_atoms k0 Hv0 Hcc0 ltac:(by rewrite Hc0)) as (Hoa & Hra & _).
            rewrite Hc0 in Hoa, Hra. simpl in Hoa, Hra.
            assert (He : NAtom a ∈ expr_names e1 ∨ StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A0 N0 U0) (NAtom a)).
            { destruct Ho as [Ho|Ho]; [by apply Hoa|by apply Hra]. }
            destruct He as [He|He]; [by left|]. right. eapply static_back; [exact HA0|done|done|exact He].
          - pose proof (tree_regions_j (DD := DD) (FD := FD) k0 Hv0 Hcc0 ltac:(by rewrite Hc0)) as Hrj.
            pose proof (outj_root k0 _ _ _ _ _ _ R0 Hrj Hc0 Ho) as HR. rewrite Hc0 in HR. simpl in HR.
            destruct HR as [He|[He|He]]; [by left| |by apply elem_of_nil in He].
            right. eapply static_back; [exact HA0|done|done|exact He]. }
        assert (Hlt1 : ∀ n, n ∈ lty_names t1 → n ∉ ar (expr_binders e1) → sort_of n ≠ 2 →
                  StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n).
        { intros n Hn Hnb Hs. destruct (Hout0 n (or_intror Hn) Hs) as [He|He]; [by apply Hback|done]. }
        intros n [Hn|[Hn|[Hn Hnx]]] Hs.
        * apply Hlt1; [done| |done]. intros Hb. by apply (proj1 (Hsc1 n Hb)).
        * eapply static_back; [exact HA0|done|done|]. by apply IH0.
        * assert (Hnb : n ∉ ar (expr_binders e1)).
          { intros Hb. apply (proj2 (Hsc1 n Hb)). by apply (proj1 FreeIn_names). }
          assert (Hmid : OutOcc mid n → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n).
          { intros Ho. apply (OutOcc_proper _ _ _ HO0) in Ho. destruct (Hout0 n (or_introl Ho) Hs) as [He|He];
              [by apply Hback|done]. }
          pose proof (IH1 n Hn Hs) as Hst. unfold StaticOcc in Hst. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in Hst.
          destruct Hst as [H|[H|[H|[H|[H|H]]]]].
          -- apply tenv_names_insert in H as [H|[->|H]]; [by left|done|by apply Hlt1].
          -- apply locset_names_union_singleton in H as [H|H]; [by right; left|by apply Hlt1].
          -- by right; right; left.
          -- apply Hmid. left. by apply (AEnvOcc_proper _ _ _ (symmetry HA1)).
          -- apply Hmid. right; left. by rewrite HN1.
          -- apply Hmid. right; right. by rewrite HU1.
      + (* the four letloc rules *)
        assert (Hcont : ∀ k C' A1 N1 Ok, ks = [k] →
                  tconcl k = JExp (MkEJ Θ (MkTyCtx Γ Σ C') (MkAlCtx A1 N1 U) e0 τ Ok) →
                  (∀ n, n ∈ cenv_names C' → n ∈ cenv_names C ∨ n ∈ loc_names l ∨ n ∈ locexpr_names le) →
                  (∀ n, AEnvOcc A1 n → n = NAtom (loc_atom l) ∨ n = NRegion (pos_region (loc_pos l)) ∨ AEnvOcc A n) →
                  (∀ n, n ∈ locset_names N1 → n ∈ locset_names N ∨ n = NAtom (loc_atom l) ∨
                     n = NRegion (pos_region (loc_pos l))) →
                  (∀ n, n = NRegion (pos_region (loc_pos l)) ∨ n ∈ locexpr_names le → sort_of n ≠ 2 →
                     StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n) →
                  ∀ n, FreeIn n (ELetLoc l le e0) → sort_of n ≠ 2 → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n).
        { intros k C' A1 N1 Ok -> Hck HC HA HN Hown n Hn Hs.
          destruct Hn as [Hn|[Hn|[Hn Hna]]]; [apply Hown; [by left|done]|apply Hown; [by right|done]|].
          pose proof (IHk 0 k eq_refl) as IH0. rewrite Hck in IH0. specialize (IH0 (proj1 Hsd) n Hn Hs).
          unfold StaticOcc in IH0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in IH0.
          assert (Hl : n ∈ loc_names l → StaticOcc (MkTyCtx Γ Σ C) (MkAlCtx A N U) n).
          { intros H. unfold loc_names, pos_names in H. apply elem_of_cons in H as [->|H]; [done|].
            apply elem_of_list_singleton in H as ->. apply Hown; [by left|done]. }
          destruct IH0 as [H|[H|[H|[H|[H|H]]]]]; [by left|by right; left| | | |by do 5 right].
          - destruct (HC n H) as [H'|[H'|H']]; [by right; right; left|by apply Hl|apply Hown; [by right|done]].
          - destruct (HA n H) as [->|[->|H']]; [done|apply Hown; [by left|done]|by do 3 right; left].
          - destruct (HN n H) as [H'|[->| ->]]; [by do 4 right; left|done|apply Hown; [by left|done]]. }
        destruct le as [R0 τ0|l' K|t'|l' K jj t0].
        * destruct (tinv_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hpos & Hobs & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1).
          -- intros n H. apply cenv_names_insert in H. tauto.
          -- intros n H. rewrite Hpos. simpl. destruct (optrel_start_occ_g _ _ _ _ _ _ _ HA1 H) as [->|[->|H']]; tauto.
          -- apply (locset_names_sub N1 N (loc_atom l) (pos_region (loc_pos l))). intros x Hx.
             apply HN1 in Hx as [Hx|(π & _ & ->)]; [by left|right]. rewrite Hpos. by split.
          -- intros n Hn _. assert (n = NRegion R0) as ->.
             { destruct Hn as [->|Hn]; [by rewrite Hpos|by apply elem_of_list_singleton in Hn]. }
             do 3 right; left. pose proof (obs_region _ _ _ _ _ Hobs) as H. done.
        * destruct (tinv_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (τs & L0 & k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hl' & Hobs & HN' & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1).
          -- intros n H. apply cenv_names_insert in H. tauto.
          -- intros n H. destruct (optrel_desc_occ_g _ _ _ _ _ _ HA1 H) as [->|H']; tauto.
          -- apply (locset_names_sub N1 N (loc_atom l) (pos_region (loc_pos l))). intros x Hx.
             apply HN1 in Hx as [[Hx|(q & _ & ->)] _]; [by left|right]. by split.
          -- intros n Hn _. destruct Hn as [->|Hn].
             ++ do 3 right; left. exact (obs_region _ _ _ _ _ Hobs).
             ++ simpl in Hn. do 4 right; left. apply elem_of_locset_names. by exists l'.
        * destruct (tinv_after _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hl' & Hobs & HS' & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & HN1 & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1).
          -- intros n H. apply cenv_names_insert in H. tauto.
          -- intros n H. destruct (optrel_desc_occ_g _ _ _ _ _ _ HA1 H) as [->|H']; tauto.
          -- apply (locset_names_sub N1 N (loc_atom l) (pos_region (loc_pos l))). intros x Hx.
             apply HN1 in Hx as [Hx|(q & _ & ->)]; [by left|right]. by split.
          -- intros n Hn _. destruct Hn as [->|Hn].
             ++ do 3 right; left. exact (obs_region _ _ _ _ _ Hobs).
             ++ simpl in Hn. right; left. apply elem_of_locset_names. by exists (lty_loc t').
        * destruct (tinv_field _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
          simpl in Hr. destruct Hr as (Hl' & Ht0 & Hobs & HN' & HS0 & _).
          apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & _).
          apply (Hcont k _ _ _ _ eq_refl Hc1).
          -- intros n H. apply cenv_names_insert in H. tauto.
          -- intros n H. destruct (optrel_point_occ_g _ _ _ _ _ _ HA1 H) as [->|H']; tauto.
          -- apply (locset_names_sub (N ∪ {[l]}) N (loc_atom l) (pos_region (loc_pos l))). intros x Hx.
             apply elem_of_union in Hx as [Hx|Hx]; [by left|]. apply elem_of_singleton in Hx as ->. by right.
          -- intros n Hn _. destruct Hn as [->|Hn].
             ++ do 3 right; left. exact (obs_region _ _ _ _ _ Hobs).
             ++ cbn [locexpr_names] in Hn. apply elem_of_app in Hn as [Hn|Hn].
                ** do 4 right; left. apply elem_of_locset_names. by exists l'.
                ** right; left. apply elem_of_locset_names. by exists (lty_loc t0).
      + (* T-LetRegion *)
        destruct Ω' as [A' N' U'].
        destruct (tinv_letregion _ _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (A2 & U2 & k & Ht & _ & _ & Hp). injection Ht as -> ->.
        apply ExpPrem_inv in Hp as (G1 & A1 & N1 & U1 & O1 & Hc1 & <- & HA1 & <- & <- & _).
        pose proof (IHk 0 k eq_refl) as IH0. rewrite Hc1 in IH0. specialize (IH0 (proj1 Hsd)).
        intros n [Hn Hne] Hs. pose proof (IH0 n Hn Hs) as Hst. unfold StaticOcc in Hst.
        cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in Hst.
        destruct Hst as [H|[H|[H|[H|[H|H]]]]]; [by left|by right; left|by right; right; left| |by do 4 right; left|by do 5 right].
        destruct (optrel_insert_occ_g _ _ _ _ HA1 H) as [->|H']; [done|by do 3 right; left].
      + (* T-Case *)
        destruct (tinv_case _ _ _ _ _ _ _ _ Hv Hc) as (s & ks' & Ht & _ & Hlen & (k0 & Hk0 & Hv0 & Hp0) & Hcl).
        injection Ht as -> ->.
        apply ExpPrem_inv in Hp0 as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & HU0 & _).
        destruct (val_static k0 _ _ _ _ _ _ Hv0 Hc0) as [Hs0 Hv0'].
        intros n Hn Hs. apply FreeIn_case_inv in Hn as [Hn|(i & p & Hp & Hn)].
        * apply (static_back _ A0 N0 U0); [exact HA0|by symmetry|by symmetry|by apply Hv0'].
        * destruct (lookup_lt_is_Some_2 ks' (S i)) as [k Hk]; [rewrite Hlen; apply lookup_lt_Some in Hp; lia|].
          destruct (Hcl i p k Hp Hk) as (_ & Hpp).
          apply PatPrem_inv in Hpp as (Gc & Ac & Nc & Uc & Oc & Hcc' & <- & HAc & HNc & HUc & _).
          pose proof (IHk (S i) k Hk) as IHc. rewrite Hcc' in IHc.
          destruct (IHc (scope_case_pat _ _ _ _ Hsd Hp) n Hn Hs) as [H|H].
          -- apply (static_back _ Ac Nc Uc); [exact HAc|by symmetry|by symmetry|exact H].
          -- apply (static_back _ A0 N0 U0); [exact HA0|by symmetry|by symmetry|by apply Hs0].
    - (* T-Pattern *)
      destruct j as [Θ s [Γ Σ C] [A N U] [K bs e] τ Ω'].
      assert (Hc : tconcl (RNode (MkTLabel r (JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) τ Ω'))) ks) =
                   JPat (MkPJ Θ s (MkTyCtx Γ Σ C) (MkAlCtx A N U) (PClause K bs e) τ Ω')) by reflexivity.
      destruct (tinv_pattern _ _ _ _ _ _ _ _ _ _ _ _ Hv Hc) as (k & Ht & Hr & _ & Hp). injection Ht as -> ->.
      apply ExpPrem_inv in Hp as (Gb & Ab & Nb & Ub & Ob & Hcb & <- & HAb & HNb & HUb & _).
      simpl in Hr. destruct Hr as (_ & _ & _ & _ & _ & Hpos).
      assert (Hreg : ∀ b, b ∈ bs → pos_region (loc_pos (lty_loc b.2)) = pos_region (loc_pos (lty_loc s))).
      { intros b Hb. apply elem_of_list_lookup in Hb as (i & Hi). rewrite (Hpos i b Hi). by destruct (decide _). }
      assert (Hbr : ∀ b n, b ∈ bs → n ∈ lty_names b.2 → n ≠ NAtom (loc_atom (lty_loc b.2)) → n ∈ lty_names s).
      { intros b n Hb Hn Hne. unfold lty_names, loc_names, pos_names in Hn. apply elem_of_cons in Hn as [->|Hn]; [done|].
        apply elem_of_list_singleton in Hn as ->. rewrite (Hreg b Hb). unfold lty_names, loc_names, pos_names. by right; left. }
      unfold FS. intros [Hsd _] n Hn Hs. destruct Hn as [(b & Hb & ->)|[Hn Hnb]].
      { right. rewrite (Hreg b Hb). unfold lty_names, loc_names, pos_names. by right; left. }
      pose proof (IHk 0 k eq_refl) as IH0. rewrite Hcb in IH0. specialize (IH0 Hsd n Hn Hs).
      unfold StaticOcc in IH0. cbn [tc_G tc_S tc_C ac_A ac_N ac_U] in IH0.
      destruct IH0 as [H|[H|[H|[H|[H|H]]]]].
      + apply tenv_names_bind_vars in H as [H|(b & Hb & [->|H])]; [by left; left|by destruct (Hnb b Hb)|].
        right. apply (Hbr b n Hb H). by destruct (Hnb b Hb).
      + apply elem_of_locset_names in H as (l & Hl & Hn'). unfold bind_locs in Hl. apply elem_of_union in Hl as [Hl|Hl].
        * left. right; left. apply elem_of_locset_names. by exists l.
        * apply elem_of_list_to_set, elem_of_list_fmap in Hl as (b & -> & Hb). right. apply (Hbr b n Hb Hn').
          by destruct (Hnb b Hb).
      + left. by right; right; left.
      + left. do 3 right; left. by apply (AEnvOcc_proper _ _ _ (symmetry HAb)).
      + left. do 4 right; left. by rewrite HNb.
      + left. do 5 right. by rewrite HUb.
  Qed.
End free.

(** ** The six body inputs name only scheme names *)

(** [n] is an atom or region the scheme quantifies. *)
Definition QName (ts : Scheme) (n : Name) : Prop :=
  ∃ q, q ∈ sch_quant ts ∧ (n = NAtom q.1 ∨ n = NRegion q.2).

Lemma loc_root_qname ts q n : q ∈ sch_quant ts → n ∈ loc_names (loc_root q.1 q.2) → QName ts n.
Proof.
  intros Hq Hn. exists q. split; [done|]. unfold loc_names, pos_names, loc_root in Hn. simpl in Hn.
  apply elem_of_cons in Hn as [->|Hn]; [by left|]. apply elem_of_list_singleton in Hn as ->. by right.
Qed.

Lemma arg_qname ts a n : SchemeForm ts → a ∈ sch_args ts → n ∈ lty_names a → QName ts n.
Proof.
  intros (_ & Hargs & _) Ha Hn. apply elem_of_list_lookup in Ha as (i & Hi).
  destruct (Hargs i a Hi) as (q & Hq & Hl). unfold lty_names in Hn. rewrite Hl in Hn.
  apply (loc_root_qname ts q); [by eapply elem_of_list_lookup_2|done].
Qed.

Lemma res_qname ts n : SchemeForm ts → n ∈ lty_names (sch_res ts) → QName ts n.
Proof.
  intros (_ & _ & (q & Hq & Hl)) Hn. unfold lty_names in Hn. rewrite Hl in Hn.
  apply (loc_root_qname ts q); [by eapply elem_of_list_lookup_2|done].
Qed.

Lemma fun_inputs_names DD Θ fd A0 N0 :
  SchemeForm (fd_scheme fd) →
  StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) A0 →
  SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) N0 →
  ∀ n, StaticOcc (fun_ctx fd) (MkAlCtx A0 N0 ∅) n → sort_of n ≠ 2 → QName (fd_scheme fd) n.
Proof.
  intros Hsf (τR & _ & HA) HN n Hn Hs.
  assert (Hres : n = NAtom (loc_atom (lty_loc (sch_res (fd_scheme fd)))) ∨
                 n = NRegion (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) → QName (fd_scheme fd) n).
  { intros Hn'. apply res_qname; [done|]. unfold lty_names, loc_names, pos_names.
    destruct Hn' as [->| ->]; [by left|right; by left]. }
  unfold StaticOcc in Hn. cbn [tc_G tc_S tc_C ac_A ac_N ac_U fun_ctx] in Hn.
  destruct Hn as [H|[H|[H|[H|[H|H]]]]].
  - apply elem_of_tenv_names in H as (x & t & Hx & [->|H]); [done|].
    apply elem_of_list_to_map_2, elem_of_zip_r in Hx. by apply (arg_qname _ t).
  - apply elem_of_locset_names in H as (l & Hl & H). apply elem_of_list_to_set, elem_of_list_fmap in Hl as (a & -> & Ha).
    by apply (arg_qname _ a).
  - apply elem_of_cenv_names in H as (l & le & Hl & _). by rewrite lookup_empty in Hl.
  - apply (AEnvOcc_proper _ _ _ HA) in H as (R & st & Hst & Ho). apply lookup_singleton_Some in Hst as [<- <-].
    destruct Ho as [->|(π & L & Hf & ->)]; [apply Hres; by right|]. apply fam_const_Some in Hf as [-> _].
    apply Hres. by left.
  - apply elem_of_locset_names in H as (l & Hl & H). apply HN in Hl as (π & _ & ->).
    unfold loc_names, pos_names in H. simpl in H. apply elem_of_cons in H as [->|H]; [apply Hres; by left|].
    apply elem_of_list_singleton in H as ->. apply Hres. by right.
  - apply elem_of_locset_names in H as (l & Hl & _). by apply not_elem_of_empty in Hl.
Qed.

(** ** The census *)

Lemma expr_locs_names :
  (∀ e l, l ∈ expr_locs e → NAtom (loc_atom l) ∈ expr_names e ∧ NRegion (pos_region (loc_pos l)) ∈ expr_names e) ∧
  (∀ p l, l ∈ pat_locs p → NAtom (loc_atom l) ∈ pat_names p ∧ NRegion (pos_region (loc_pos l)) ∈ pat_names p).
Proof.
  assert (Hln : ∀ l, NAtom (loc_atom l) ∈ loc_names l ∧ NRegion (pos_region (loc_pos l)) ∈ loc_names l).
  { intros l. unfold loc_names, pos_names. split; [by left|right; by left]. }
  assert (Hlist : ∀ (ls : list Loc) l, l ∈ ls → NAtom (loc_atom l) ∈ mjoin (loc_names <$> ls) ∧
            NRegion (pos_region (loc_pos l)) ∈ mjoin (loc_names <$> ls)).
  { intros ls l Hl. destruct (Hln l) as [H1 H2].
    split; apply elem_of_list_join; exists (loc_names l); (split; [done|by apply elem_of_list_fmap_1]). }
  assert (Hval : ∀ (vs : list Val) l, l ∈ mjoin (val_locs <$> vs) → NAtom (loc_atom l) ∈ mjoin (val_names <$> vs) ∧
            NRegion (pos_region (loc_pos l)) ∈ mjoin (val_names <$> vs)).
  { intros vs l (ls & Hl & (v & -> & Hv)%elem_of_list_fmap)%elem_of_list_join.
    destruct v as [x|l']; simpl in Hl; [by apply elem_of_nil in Hl|]. apply elem_of_list_singleton in Hl as <-.
    destruct (Hln l) as [H1 H2].
    split; apply elem_of_list_join; exists (loc_names l); (split; [done|by apply elem_of_list_fmap_1 with (f := val_names) (x := VLoc l)]). }
  apply (Expr_mutind
    (λ e, ∀ l, l ∈ expr_locs e → NAtom (loc_atom l) ∈ expr_names e ∧ NRegion (pos_region (loc_pos l)) ∈ expr_names e)
    (λ p, ∀ l, l ∈ pat_locs p → NAtom (loc_atom l) ∈ pat_names p ∧ NRegion (pos_region (loc_pos l)) ∈ pat_names p));
    cbn [expr_locs pat_locs expr_names pat_names].
  - intros [x|l'] l Hl; simpl in Hl; [by apply elem_of_nil in Hl|]. apply elem_of_list_singleton in Hl as ->. apply Hln.
  - intros f locs args l Hl. apply elem_of_app in Hl as [Hl|Hl].
    + destruct (Hlist locs l Hl). split; apply elem_of_cons; right; apply elem_of_app; by left.
    + destruct (Hval args l Hl). split; apply elem_of_cons; right; apply elem_of_app; by right.
  - intros K l0 args l Hl. apply elem_of_cons in Hl as [->|Hl].
    + destruct (Hln l0). split; apply elem_of_app; by left.
    + destruct (Hval args l Hl). split; apply elem_of_app; by right.
  - intros x t e1 e2 IH1 IH2 l Hl. apply elem_of_cons in Hl as [->|Hl].
    + destruct (Hln (lty_loc t)). split; apply elem_of_cons; right; apply elem_of_app; by left.
    + apply elem_of_app in Hl as [Hl|Hl].
      * destruct (IH1 l Hl). split; apply elem_of_cons; right; apply elem_of_app; right; apply elem_of_app; by left.
      * destruct (IH2 l Hl). split; apply elem_of_cons; right; apply elem_of_app; right; apply elem_of_app; by right.
  - intros l0 le e IH l Hl. apply elem_of_cons in Hl as [->|Hl].
    + destruct (Hln l0). split; apply elem_of_app; by left.
    + apply elem_of_app in Hl as [Hl|Hl].
      * assert (H : NAtom (loc_atom l) ∈ locexpr_names le ∧ NRegion (pos_region (loc_pos l)) ∈ locexpr_names le).
        { destruct le as [R τ|l' K|t|l' K j t]; simpl in Hl; try (by apply elem_of_nil in Hl).
          - apply elem_of_list_singleton in Hl as ->. apply Hln.
          - apply elem_of_list_singleton in Hl as ->. apply Hln.
          - cbn [locexpr_names]. apply elem_of_cons in Hl as [->|Hl].
            + destruct (Hln l'). split; apply elem_of_app; by left.
            + apply elem_of_list_singleton in Hl as ->. destruct (Hln (lty_loc t)). split; apply elem_of_app; by right. }
        destruct H. split; apply elem_of_app; right; apply elem_of_app; by left.
      * destruct (IH l Hl). split; apply elem_of_app; right; apply elem_of_app; by right.
  - intros R τ e IH l Hl. destruct (IH l Hl). split; by right.
  - intros v pats IH l Hl. apply elem_of_app in Hl as [Hl|Hl].
    + destruct v as [x|l']; simpl in Hl; [by apply elem_of_nil in Hl|]. apply elem_of_list_singleton in Hl as ->.
      destruct (Hln l'). split; apply elem_of_app; by left.
    + apply elem_of_list_join in Hl as (ls & Hl & Hls). apply elem_of_list_In, in_map_iff in Hls as (p & <- & Hp).
      apply elem_of_list_In in Hp. rewrite Forall_forall in IH. destruct (IH p Hp l Hl).
      split; apply elem_of_app; right; apply elem_of_list_join; exists (pat_names p);
        (split; [done|apply elem_of_list_In, in_map; by apply elem_of_list_In]).
  - intros K bs e IH l Hl. apply elem_of_app in Hl as [Hl|Hl].
    + apply elem_of_list_fmap in Hl as (b & -> & Hb). destruct (Hln (lty_loc b.2)).
      split; apply elem_of_app; left; apply elem_of_list_join; exists (NVar b.1 :: lty_names b.2);
        (split; [by right|apply elem_of_list_fmap; by exists b]).
    + destruct (IH l Hl). split; apply elem_of_app; by right.
Qed.

Section census.
  Context {DD : Decls} {FD : list FunDecl}.

  (** Every atom or region of the freshened body is a supply name or a
      scheme name; the six inputs name only scheme names. *)
  Theorem call_census Θ fd Nb ks sup e0 :
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    ScopeDisc (fd_body fd) → freshen sup (fd_body fd) = Some e0 →
    (∀ n, n ∈ expr_names e0 → sort_of n ≠ 2 → n ∈ sup ∨ QName (fd_scheme fd) n) ∧
    (∀ A0 N0, StartedOnly DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) A0 →
       SeedSet DD Θ (pos_region (loc_pos (lty_loc (sch_res (fd_scheme fd))))) (loc_atom (lty_loc (sch_res (fd_scheme fd)))) N0 →
       ∀ n, StaticOcc (fun_ctx fd) (MkAlCtx A0 N0 ∅) n → sort_of n ≠ 2 → QName (fd_scheme fd) n) ∧
    (∀ n, n ∈ lty_names (sch_res (fd_scheme fd)) → QName (fd_scheme fd) n).
  Proof.
    intros Hv Hcc Hsd Hfr. pose proof Hv as Hv'.
    apply adequacy_FunDef in Hv' as (Hr & k & -> & Hvk & Hp). destruct Hr as (Hsf & _).
    apply ExpPrem_inv in Hp as (G0 & A0 & N0 & U0 & O0 & Hc0 & <- & HA0 & HN0 & <- & _).
    split_and!.
    - intros n Hn Hs. unfold freshen in Hfr. destruct (fr [] (fd_body fd) sup) as [[e' []]|] eqn:E; try done.
      injection Hfr as ->. destruct (proj1 fr_names _ _ _ _ _ E ltac:(by intros ? ? ?%elem_of_nil) n Hn Hs)
        as [Hin|(m & Hm & ->)]; [by left|right]. simpl.
      pose proof (free_static (DD := DD) (FD := FD) k Hvk ltac:(by eapply (ClauseComplete_child _ _ 0))) as HF.
      rewrite Hc0 in HF. specialize (HF Hsd m Hm Hs). by apply (fun_inputs_names DD Θ fd A0 N0).
    - intros A1 N1 HA1 HN1. by apply (fun_inputs_names DD Θ fd A1 N1).
    - intros n Hn. by apply res_qname.
  Qed.

  (** The locations: each at a scheme or supply atom and a scheme or supply
      region ([CallNamed]). *)
  Corollary call_census_locs Θ fd Nb ks sup e0 :
    TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) →
    ScopeDisc (fd_body fd) → freshen sup (fd_body fd) = Some e0 →
    ∀ l, l ∈ expr_locs e0 ∨ l = lty_loc (sch_res (fd_scheme fd)) → CallNamed (fd_scheme fd) sup l.
  Proof.
    intros Hv Hcc Hsd Hfr l Hl. destruct (call_census Θ fd Nb ks sup e0 Hv Hcc Hsd Hfr) as (He & _ & Hres).
    assert (Hq : ∀ n, n ∈ sup ∨ QName (fd_scheme fd) n →
              (∀ a, n = NAtom a → a ∈ (sch_quant (fd_scheme fd)).*1 ∨ NAtom a ∈ sup) ∧
              (∀ r, n = NRegion r → r ∈ (sch_quant (fd_scheme fd)).*2 ∨ NRegion r ∈ sup)).
    { intros n [Hn|(q & Hq & [->| ->])]; split; intros ? Heq; subst; try (by right); try discriminate;
        left; apply elem_of_list_fmap; exists q; by injection Heq as ->. }
    assert (Hn : ∀ n, n ∈ loc_names l → n ∈ sup ∨ QName (fd_scheme fd) n).
    { intros n Hn. destruct Hl as [Hl| ->].
      - destruct (proj1 expr_locs_names e0 l Hl) as [Ha Hr]. unfold loc_names, pos_names in Hn.
        apply elem_of_cons in Hn as [->|Hn]; [by apply He|]. apply elem_of_list_singleton in Hn as ->. by apply He.
      - right. by apply Hres. }
    split.
    - apply (proj1 (Hq (NAtom (loc_atom l)) (Hn _ ltac:(by left)))). done.
    - apply (proj2 (Hq (NRegion (pos_region (loc_pos l))) (Hn _ ltac:(right; by left)))). done.
  Qed.
End census.

(** ** Separation of the output location from the body's support *)

(** The output location occurs in the call's own term. Declaration scope
    puts no scheme name there, and Freshen's supply is fresh for it. So
    the output atom and region are neither scheme names nor supply names.
    Nothing compares the output region with an actual parameter region. *)
Theorem call_separation FD E f locs vs Lb Rb Θc S M sup i fd lout :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb → FD !! i = Some fd →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → lout ∈ locs →
  pos_region (loc_pos lout) ∉ (sch_quant (fd_scheme fd)).*2 ∧ loc_atom lout ∉ (sch_quant (fd_scheme fd)).*1 ∧
  NRegion (pos_region (loc_pos lout)) ∉ sup ∧ NAtom (loc_atom lout) ∉ sup.
Proof.
  intros (_ & _ & _ & Hds) Hi [_ Hpk] Hlo.
  assert (Hname : ∀ n, n ∈ loc_names lout → n ∈ expr_names (fill E (EApp f locs vs))).
  { intros n Hn. apply expr_names_fill. simpl. right. apply elem_of_app. left. apply elem_of_list_join.
    exists (loc_names lout). split; [done|by apply elem_of_list_fmap_1]. }
  assert (Hr : NRegion (pos_region (loc_pos lout)) ∈ expr_names (fill E (EApp f locs vs))).
  { apply Hname. unfold loc_names, pos_names. right. by left. }
  assert (Ha : NAtom (loc_atom lout) ∈ expr_names (fill E (EApp f locs vs))) by (apply Hname; by left).
  destruct (Hds i fd Hi) as [Hq _].
  rewrite Forall_forall in Hpk.
  split_and!.
  - intros Hin. apply (proj1 (Hq (NRegion (pos_region (loc_pos lout))) ltac:(unfold quant_names; apply elem_of_app;
      right; by apply elem_of_list_fmap_1))). done.
  - intros Hin. apply (proj1 (Hq (NAtom (loc_atom lout)) ltac:(unfold quant_names; apply elem_of_app;
      left; by apply elem_of_list_fmap_1))). done.
  - intros Hin. apply (proj1 (Hpk _ Hin)). unfold transition_names. apply elem_of_app. right. apply elem_of_app. right.
    apply elem_of_app. by left.
  - intros Hin. apply (proj1 (Hpk _ Hin)). unfold transition_names. apply elem_of_app. right. apply elem_of_app. right.
    apply elem_of_app. by left.
Qed.

(** ** lem:sigma-split, items ss:wf and ss:inj *)

Notation res_atom ts := (loc_atom (lty_loc (sch_res ts))).
Notation res_region ts := (pos_region (loc_pos (lty_loc (sch_res ts)))).

(** At a call [f [locs] vs] standing in the configuration's term
    [fill E (EApp f locs vs)]:
    - [WfDecl DD], [Σ], [N] and [Σ ∩ N = ∅] are the source's hypotheses;
      neither item reads them;
    - the scope discipline is asked of the configuration's term, which is
      where the source's proof reads it (the output location occurs there);
    - [Function(f)] is [FunctionLookup], whose own uniqueness clause is
      the only uniqueness of function names read: no global uniqueness of
      names is assumed;
    - every declaration named [f] is typed by T-FunctionDef at a
      clause-complete derivation (the selected one among them);
    - the supply is D-App's ([FreshPicks]) and [e0] is Freshen's output;
    - [σ = dapp_sigma ts locs] at T-App's length and consistency premises.

    Conclusions: ss:wf (both substitutions well formed, [σ_par] a
    relocation, the factorization at domain regions on locations,
    positions, terms, located types, variable environments and location
    sets), the census and the separation, and ss:inj ([σ_out] injective on
    the named locations and on the positions at scheme regions). *)
(** The core statement: [WfDecl], the output's pendingness, the
    parameter targets in [Σ] and [Σ ∩ N = ∅] are not used. *)
Theorem lem_sigma_split_core DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout :
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd, fd ∈ FD → fd_name fd = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  length (sch_quant ts) = length locs →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  locs !! length (sch_args ts) = Some lout →
  let σ := dapp_sigma ts locs in
  let so := sl_sigma (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) in
  let par := par_loc σ (res_region ts) (pos_region (loc_pos lout)) in
  (* ss:wf *)
  (LSWF σ ∧ LSWF so ∧
   IsRelocation par (par_pos σ (res_region ts)) (par_MA σ) (par_TA σ) (par_MR σ (res_region ts)) ∧
   (∀ l, is_Some (ls_pos σ (pos_region (loc_pos l))) → par (ls_loc so l) = ls_loc σ l) ∧
   (∀ ρ, is_Some (ls_pos σ (pos_region ρ)) →
      par_pos σ (res_region ts) (sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ) =
      ls_posact σ ρ) ∧
   (∀ e', (∀ l, l ∈ expr_locs e' → is_Some (ls_pos σ (pos_region (loc_pos l)))) → lm_expr par (ls_expr so e') = ls_expr σ e') ∧
   (∀ t, is_Some (ls_pos σ (pos_region (loc_pos (lty_loc t)))) → lm_lty par (ls_lty so t) = ls_lty σ t) ∧
   (∀ Γ : TEnv, (∀ x t, Γ !! x = Some t → is_Some (ls_pos σ (pos_region (loc_pos (lty_loc t))))) →
      lm_tenv par (ls_lty so <$> Γ) = ls_lty σ <$> Γ) ∧
   (∀ X : LocSet, (∀ l, l ∈ X → is_Some (ls_pos σ (pos_region (loc_pos l)))) →
      lm_locset par (set_map (ls_loc so) X) = set_map (ls_loc σ) X)) ∧
  (* the census and the separation *)
  (∀ l, l ∈ expr_locs e0 ∨ l = lty_loc (sch_res ts) → CallNamed ts sup l) ∧
  (∀ fd, FunctionLookup FD f ts xs e → fd ∈ FD → fd_name fd = f → fd_scheme fd = ts →
     ∀ A0 N0, StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
     ∀ n, StaticOcc (fun_ctx fd) (MkAlCtx A0 N0 ∅) n → sort_of n ≠ 2 → QName ts n) ∧
  (pos_region (loc_pos lout) ∉ (sch_quant ts).*2 ∧ loc_atom lout ∉ (sch_quant ts).*1 ∧
   NRegion (pos_region (loc_pos lout)) ∉ sup ∧ NAtom (loc_atom lout) ∉ sup) ∧
  (* ss:inj *)
  (∀ l1 l2, CallNamed ts sup l1 → CallNamed ts sup l2 → ls_loc so l1 = ls_loc so l2 → l1 = l2) ∧
  (∀ ρ1 ρ2, pos_region ρ1 ∈ (sch_quant ts).*2 → pos_region ρ2 ∈ (sch_quant ts).*2 →
     sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ1 =
     sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ2 → ρ1 = ρ2).
Proof.
  intros Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo σ so par. subst σ so par.
  destruct Hfun as (fd & Hfd & Hname & Hts & Hxs & Hbody & Huniq). subst ts e.
  destruct (Hok fd Hfd Hname) as (Nb & ks & Hv & Hcc).
  pose proof Hv as Hv'. apply adequacy_FunDef in Hv' as (Hr & _). destruct Hr as (Hsf & _ & Hnd & _).
  destruct (proj1 (elem_of_list_lookup _ _) Hfd) as (i & Hi).
  assert (Hsd : ScopeDisc (fd_body fd)) by (by eapply SinglyBound_ScopeDisc_body).
  assert (Hlout : lout ∈ locs) by (by eapply elem_of_list_lookup_2).
  destruct (call_separation FD E f locs vs Lb Rb Θc S M sup i fd lout Hsb Hi Hpk Hlout) as (HR' & HL' & HR's & HL's).
  assert (Hwf : LSWF (dapp_sigma (fd_scheme fd) locs)) by (by apply dapp_sigma_wf).
  destruct Hsf as (Hql & Hargs & (q & Hq & Hres)).
  assert (HqLR : q = (res_atom (fd_scheme fd), res_region (fd_scheme fd))) by (rewrite Hres; by destruct q).
  rewrite HqLR in Hq.
  destruct (call_split_hyps (fd_scheme fd) locs _ _ lout Hwf Hq Hlo HR' HL') as (HtpR & HaR & HR'nd & HL'nr).
  assert (HtpR' : ls_pos (dapp_sigma (fd_scheme fd) locs) (res_region (fd_scheme fd)) = Some (MkPos (pos_region (loc_pos lout)) (pos_path (loc_pos lout))))
    by exact HtpR.
  split_and!.
  - exact Hwf.
  - apply sl_sigma_wf.
  - by apply par_relocation.
  - intros l Hl. by apply (comp_loc _ (res_atom (fd_scheme fd)) (loc_atom lout) _ _ _ HtpR' HaR HR'nd HL'nr).
  - intros ρ Hρ. by apply (comp_pos _ _ _ _ HtpR' HR'nd).
  - intros e' He'. by apply (comp_expr_dom _ (res_atom (fd_scheme fd)) (loc_atom lout) _ _ _ HtpR' HaR HR'nd HL'nr).
  - intros t Ht. apply (comp_lty _ (res_atom (fd_scheme fd)) (loc_atom lout) _ _ _ HtpR' HaR HL'nr).
    intros He. rewrite He, HR'nd in Ht. by destruct Ht.
  - intros Γ HΓ. apply (comp_tenv _ (res_atom (fd_scheme fd)) (loc_atom lout) _ _ _ HtpR' HaR HL'nr).
    intros x t Hx He. destruct (HΓ x t Hx) as [? E']. by rewrite He, HR'nd in E'.
  - intros X HX. apply (comp_locset _ (res_atom (fd_scheme fd)) (loc_atom lout) _ _ _ HtpR' HaR HL'nr).
    intros l Hl He. destruct (HX l Hl) as [? E']. by rewrite He, HR'nd in E'.
  - intros l Hl. by apply (call_census_locs Θ fd Nb ks sup e0 Hv Hcc Hsd Hfr).
  - intros fd' _ Hfd' Hname' _ A0 N0 HA0 HN0 n Hn Hs.
    pose proof (Huniq fd' Hfd' Hname') as ->.
    destruct (call_census Θ fd Nb ks sup e0 Hv Hcc Hsd Hfr) as (_ & Hin & _). by apply (Hin A0 N0).
  - done.
  - done.
  - done.
  - done.
  - intros l1 l2 [Ha1 Hr1] [Ha2 Hr2] Heq.
    assert (HRRo : res_region (fd_scheme fd) ≠ pos_region (loc_pos lout)) by (apply (split_RR' _ _ _ _ _ _ HtpR' HaR HR'nd)).
    apply (sout_inj _ (res_atom (fd_scheme fd)) (loc_atom lout) (res_region (fd_scheme fd)) (pos_region (loc_pos lout))
      (pos_path (loc_pos lout)) HtpR' HaR HR'nd); try done.
    + intros He. rewrite He in Hr1. by destruct Hr1.
    + right. intros He. rewrite He in Ha1. by destruct Ha1.
    + intros He. rewrite He in Hr2. by destruct Hr2.
    + right. intros He. rewrite He in Ha2. by destruct Ha2.
  - intros ρ1 ρ2 H1 H2. apply (sout_pos_inj _ (res_atom (fd_scheme fd)) (loc_atom lout) _ _ _ HtpR' HaR HR'nd);
      intros He; [rewrite He in H1|rewrite He in H2]; done.
Qed.

Theorem lem_sigma_split DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout (Σ N : LocSet) :
  WfDecl DD →
  SinglyBoundAgainst (fill E (EApp f locs vs)) FD Lb Rb →
  FunctionLookup FD f ts xs e →
  (∀ fd, fd ∈ FD → fd_name fd = f → ∃ Nb ks,
     TValid DD FD (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks) ∧
     ClauseComplete (RNode (MkTLabel (RFunDef Nb) (JFun (MkFJ Θ fd))) ks)) →
  FreshPicks Θc S M E (EApp f locs vs) FD sup → freshen sup e = Some e0 →
  length (sch_quant ts) = length locs →
  (∀ i k qi qk li lk, sch_quant ts !! i = Some qi → sch_quant ts !! k = Some qk →
     locs !! i = Some li → locs !! k = Some lk → qi.2 = qk.2 → loc_pos li = loc_pos lk) →
  locs !! length (sch_args ts) = Some lout →
  lout ∈ N → (∀ l, l ∈ firstn (length (sch_args ts)) locs → l ∈ Σ) → Σ ∩ N = ∅ →
  let σ := dapp_sigma ts locs in
  let so := sl_sigma (res_atom ts) (res_region ts) (loc_atom lout) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) in
  let par := par_loc σ (res_region ts) (pos_region (loc_pos lout)) in
  (* ss:wf *)
  (LSWF σ ∧ LSWF so ∧
   IsRelocation par (par_pos σ (res_region ts)) (par_MA σ) (par_TA σ) (par_MR σ (res_region ts)) ∧
   (∀ l, is_Some (ls_pos σ (pos_region (loc_pos l))) → par (ls_loc so l) = ls_loc σ l) ∧
   (∀ ρ, is_Some (ls_pos σ (pos_region ρ)) →
      par_pos σ (res_region ts) (sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ) =
      ls_posact σ ρ) ∧
   (∀ e', (∀ l, l ∈ expr_locs e' → is_Some (ls_pos σ (pos_region (loc_pos l)))) → lm_expr par (ls_expr so e') = ls_expr σ e') ∧
   (∀ t, is_Some (ls_pos σ (pos_region (loc_pos (lty_loc t)))) → lm_lty par (ls_lty so t) = ls_lty σ t) ∧
   (∀ Γ : TEnv, (∀ x t, Γ !! x = Some t → is_Some (ls_pos σ (pos_region (loc_pos (lty_loc t))))) →
      lm_tenv par (ls_lty so <$> Γ) = ls_lty σ <$> Γ) ∧
   (∀ X : LocSet, (∀ l, l ∈ X → is_Some (ls_pos σ (pos_region (loc_pos l)))) →
      lm_locset par (set_map (ls_loc so) X) = set_map (ls_loc σ) X)) ∧
  (* the census and the separation *)
  (∀ l, l ∈ expr_locs e0 ∨ l = lty_loc (sch_res ts) → CallNamed ts sup l) ∧
  (∀ fd, FunctionLookup FD f ts xs e → fd ∈ FD → fd_name fd = f → fd_scheme fd = ts →
     ∀ A0 N0, StartedOnly DD Θ (res_region ts) (res_atom ts) A0 → SeedSet DD Θ (res_region ts) (res_atom ts) N0 →
     ∀ n, StaticOcc (fun_ctx fd) (MkAlCtx A0 N0 ∅) n → sort_of n ≠ 2 → QName ts n) ∧
  (pos_region (loc_pos lout) ∉ (sch_quant ts).*2 ∧ loc_atom lout ∉ (sch_quant ts).*1 ∧
   NRegion (pos_region (loc_pos lout)) ∉ sup ∧ NAtom (loc_atom lout) ∉ sup) ∧
  (* ss:inj *)
  (∀ l1 l2, CallNamed ts sup l1 → CallNamed ts sup l2 → ls_loc so l1 = ls_loc so l2 → l1 = l2) ∧
  (∀ ρ1 ρ2, pos_region ρ1 ∈ (sch_quant ts).*2 → pos_region ρ2 ∈ (sch_quant ts).*2 →
     sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ1 =
     sl_pos (res_region ts) (pos_region (loc_pos lout)) (pos_path (loc_pos lout)) ρ2 → ρ1 = ρ2).
Proof.
  intros _ Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo _ _ _.
  exact (lem_sigma_split_core DD FD Θ Θc S M E f locs vs ts xs e Lb Rb sup e0 lout Hsb Hfun Hok Hpk Hfr Hlen Hcons Hlo).
Qed.
