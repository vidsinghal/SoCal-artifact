(** * Scope discipline through D-App's three stages

    def:singlybound's main-expression scope ([MainScope]) for the exact
    D-App reduct [vsub θ (σ(Freshen(body)))], through the node-local
    [ScopeDisc]:
    - [ScopeDisc_MainScope]: [ScopeDisc] gives [MainScope] (the converse
      of [LocalSB_ScopeDisc], without distinct binders).
    - [fr_free], [fr_names_bound]: a free name of a freshened term is the
      renaming of a free name of the input, and every other name is one of
      its binders (the supply it consumed).
    - [fr_scope]: Freshen's result is scope-disciplined whenever its
      supply is pairwise distinct and no supply name is the renaming of a
      free name of the input. Nothing is asked of the input's own scope.
    - [lm_scope]: a location map keeping every binder's atom, adding only
      names outside the binders, keeps [ScopeDisc]. It is not asked to be
      injective: σ may identify actual locations.
    - [vsub_scope]: the simultaneous [vsub] keeps [ScopeDisc] when no
      binder is a name of a substituted value. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Rename Subst Prepare CallSplit Admission
  Results.Rename Results.Subst Results.CallCensus Results.Admission.

(** ** Free names of a freshened term *)

Theorem fr_free :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ →
     ∀ n, FreeIn n e' → sort_of n ≠ 2 → ∃ m, FreeIn m e ∧ n = ren_lookup Γ m) ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ →
     ∀ n, FreeInPat n p' → sort_of n ≠ 2 → ∃ m, FreeInPat m p ∧ n = ren_lookup Γ m).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ →
       ∀ n, FreeIn n e' → sort_of n ≠ 2 → ∃ m, FreeIn m e ∧ n = ren_lookup Γ m)
    (λ p, ∀ Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ →
       ∀ n, FreeInPat n p' → sort_of n ≠ 2 → ∃ m, FreeInPat m p ∧ n = ren_lookup Γ m)).
  - intros v Γ sup e' sup' [= <- <-] HS n Hn Hs. cbn [FreeIn] in Hn.
    destruct (ren_val_names Γ v n HS Hn Hs) as (m & Hm & ->). by exists m.
  - intros f locs args Γ sup e' sup' [= <- <-] HS n Hn Hs. cbn [FreeIn] in Hn. destruct Hn as [Hn|Hn].
    + destruct (ren_list_names (ren_loc Γ) loc_names Γ locs n (λ l n' H _, ren_loc_names Γ l n' HS H) Hn Hs)
        as (m & Hm & ->). exists m. split; [by left|done].
    + destruct (ren_list_names (ren_val Γ) val_names Γ args n (λ v n' H Hs', ren_val_names Γ v n' HS H Hs') Hn Hs)
        as (m & Hm & ->). exists m. split; [by right|done].
  - intros K l args Γ sup e' sup' [= <- <-] HS n Hn Hs. cbn [FreeIn] in Hn. destruct Hn as [Hn|Hn].
    + destruct (ren_loc_names Γ l n HS Hn) as (m & Hm & ->). exists m. split; [by left|done].
    + destruct (ren_list_names (ren_val Γ) val_names Γ args n (λ v n' H Hs', ren_val_names Γ v n' HS H Hs') Hn Hs)
        as (m & Hm & ->). exists m. split; [by right|done].
  - intros x t e1 e2 IH1 IH2 Γ sup e' sup' H HS n Hn Hs. simpl in H.
    destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr ((NVar x, nx) :: Γ) e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hsx]. cbn [FreeIn] in Hn. destruct Hn as [Hn|[Hn|[Hn _]]].
    + destruct (ren_lty_names Γ t n HS Hn) as (m & Hm & ->). exists m. split; [by left|done].
    + destruct (IH1 Γ _ _ _ E2 HS n Hn Hs) as (m & Hm & ->). exists m. split; [right; by left|done].
    + destruct (IH2 _ _ _ _ E3 (RenSorts_cons _ _ _ (eq_sym Hsx) HS) n Hn Hs) as (m & Hm & ->).
      destruct (decide (NVar x = m)) as [<-|Hne].
      * simpl in Hs. rewrite decide_True in Hs by done. exfalso. apply Hs. by rewrite Hsx.
      * exists m. split; [right; right; split; [done|congruence]|]. by rewrite ren_lookup_cons.
  - intros l le e IH Γ sup e' sup' H HS n Hn Hs. simpl in H.
    destruct (take (NAtom (loc_atom l)) sup) as [[na sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr ((NAtom (loc_atom l), na) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. apply take_Some in E1 as [-> Hsa]. cbn [FreeIn] in Hn.
    destruct Hn as [->|[Hn|[Hn Hna]]].
    + exists (NRegion (pos_region (loc_pos l))). split; [by left|]. unfold ren_pos. simpl. by apply ren_region_name.
    + destruct (ren_le_names Γ le n HS Hn) as (m & Hm & ->). exists m. split; [right; by left|done].
    + destruct (IH _ _ _ _ E2 (RenSorts_cons _ _ _ (eq_sym Hsa) HS) n Hn Hs) as (m & Hm & ->).
      destruct (decide (NAtom (loc_atom l) = m)) as [<-|Hne].
      * exfalso. apply Hna. simpl. rewrite decide_True by done. simpl. rewrite as_atom_sort; [done|]. by rewrite Hsa.
      * exists m. split; [right; right; split; [done|congruence]|]. by rewrite ren_lookup_cons.
  - intros R τ e IH Γ sup e' sup' H HS n Hn Hs. simpl in H.
    destruct (take (NRegion R) sup) as [[nr sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr ((NRegion R, nr) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. apply take_Some in E1 as [-> Hsr]. cbn [FreeIn] in Hn. destruct Hn as [Hn Hnr].
    destruct (IH _ _ _ _ E2 (RenSorts_cons _ _ _ (eq_sym Hsr) HS) n Hn Hs) as (m & Hm & ->).
    destruct (decide (NRegion R = m)) as [<-|Hne].
    + exfalso. apply Hnr. simpl. rewrite decide_True by done. simpl. rewrite as_region_sort; [done|]. by rewrite Hsr.
    + exists m. split; [split; [done|congruence]|]. by rewrite ren_lookup_cons.
  - intros v pats IH Γ sup e' sup' H HS n Hn Hs. simpl in H.
    match type of H with context [?g pats sup] => destruct (g pats sup) as [[pats' sup'']|] eqn:Ego end; [|done].
    simpl in H. injection H as <- <-. cbn [FreeIn] in Hn. destruct Hn as [Hn|Hn].
    { destruct (ren_val_names Γ v n HS Hn Hs) as (m & Hm & ->). exists m. split; [by left|done]. }
    revert sup pats' sup'' Ego Hn. induction IH as [|p ps Hp _ IHps]; intros sup pats' sup'' Ego Hn.
    + injection Ego as <- <-. done.
    + simpl in Ego. destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl in Ego.
      match type of Ego with context [?g ps s1] => destruct (g ps s1) as [[ps'' s2]|] eqn:Eps end; [|done].
      simpl in Ego. injection Ego as <- <-. destruct Hn as [Hn|Hn].
      * destruct (Hp _ _ _ _ Ep HS n Hn Hs) as (m & Hm & ->). exists m. split; [right; by left|done].
      * destruct (IHps s1 ps'' s2 Eps Hn) as (m & Hm & ->). exists m. split; [|done].
        destruct Hm as [Hm|Hm]; [by left|right; by right].
  - intros K bs e IH Γ sup p' sup' H HS n Hn Hs. simpl in H.
    destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:Eb; [|done]. simpl in H.
    destruct (fr (P ++ Γ) e sup1) as [[e0' sup2]|] eqn:Ee; [|done]. simpl in H. injection H as <- <-.
    destruct (fr_binders_spec _ _ _ _ _ _ Eb) as (used & -> & _ & Hbn & Hlen & -> & Hpos).
    cbn [FreeInPat] in Hn. destruct Hn as [(b' & Hb' & ->)|[Hn Hnb]].
    + apply elem_of_list_lookup in Hb' as (i & Hi).
      destruct (Forall2_lookup_r _ _ _ i b' Hpos Hi) as (b & Hb & _ & Hp).
      exists (NRegion (pos_region (loc_pos (lty_loc b.2)))). split.
      * left. exists b. split; [by eapply elem_of_list_lookup_2|done].
      * rewrite Hp. unfold ren_pos. simpl. by apply ren_region_name.
    + destruct (IH _ _ _ _ Ee (RenSorts_app _ _ (binder_pairs_sorts bs bs') HS) n Hn Hs) as (m & Hm & ->).
      destruct (ren_lookup_app (binder_pairs bs bs') Γ m) as [(b & Hb & Heq)|[Hnot ->]].
      * exfalso. rewrite Heq in Hnb. destruct (binder_pairs_keys bs bs' m b Hb) as [_ (y & Hy & Hyb)].
        destruct (Hnb y Hy) as [H1 H2]. by destruct Hyb as [->| ->].
      * exists m. split; [|done]. right. split; [done|]. intros x Hx.
        destruct (binder_pairs_has bs bs' x (eq_sym Hlen) Hx) as [[b1 H1] [b2 H2]].
        split; intros ->; [by apply (Hnot b1)|by apply (Hnot b2)].
Qed.

(** Every atom or region of a freshened term is one of its binders or the
    renaming of a free name of the input. *)
Corollary fr_names_bound :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ →
     ∀ n, n ∈ expr_names e' → sort_of n ≠ 2 → n ∈ expr_binders e' ∨ ∃ m, FreeIn m e ∧ n = ren_lookup Γ m) ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ →
     ∀ n, n ∈ pat_names p' → sort_of n ≠ 2 → n ∈ pat_binders_names p' ∨ ∃ m, FreeInPat m p ∧ n = ren_lookup Γ m).
Proof.
  split.
  - intros e Γ sup e' sup' H HS n Hn Hs. destruct (proj1 names_split e' n Hn Hs) as [Hb|Hf]; [by left|right].
    by apply (proj1 fr_free e Γ sup e' sup').
  - intros p Γ sup p' sup' H HS n Hn Hs. destruct (proj2 names_split p' n Hn Hs) as [Hb|Hf]; [by left|right].
    by apply (proj2 fr_free p Γ sup p' sup').
Qed.

Lemma NoDup_mjoin_disj {A B} (f : A → list B) (l : list A) i j x y a :
  NoDup (mjoin (f <$> l)) → l !! i = Some x → l !! j = Some y → i ≠ j → a ∈ f x → a ∉ f y.
Proof.
  revert i j. induction l as [|z l IH]; intros i j Hnd Hi Hj Hij Ha Hb; [done|]. simpl in Hnd.
  apply NoDup_app in Hnd as (_ & Hdis & Hnd). destruct i as [|i], j as [|j]; simpl in Hi, Hj; try lia.
  - injection Hi as <-. apply (Hdis a Ha). apply elem_of_list_join. exists (f y). split; [done|].
    apply elem_of_list_fmap. exists y. split; [done|]. by eapply elem_of_list_lookup_2.
  - injection Hj as <-. apply (Hdis a Hb). apply elem_of_list_join. exists (f x). split; [done|].
    apply elem_of_list_fmap. exists x. split; [done|]. by eapply elem_of_list_lookup_2.
  - apply (IH i j Hnd Hi Hj ltac:(lia) Ha Hb).
Qed.

Lemma FreeIn_case_pat m v pats i p : pats !! i = Some p → FreeInPat m p → FreeIn m (ECase v pats).
Proof.
  intros Hi Hm. cbn [FreeIn]. right. revert i Hi. induction pats as [|q ps IH]; intros [|i] Hi; simpl in Hi; try done.
  - injection Hi as ->. by left.
  - right. by apply (IH i).
Qed.

Lemma elem_of_mjoin_lookup {A B} (f : A → list B) (l : list A) i x a : l !! i = Some x → a ∈ f x → a ∈ mjoin (f <$> l).
Proof. intros Hi Ha. apply elem_of_list_join. exists (f x). split; [done|]. apply elem_of_list_fmap. exists x. split; [done|]. by eapply elem_of_list_lookup_2. Qed.

(** ** Freshen's result is scope-disciplined *)

Theorem fr_scope :
  (∀ e Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ → NoDup sup →
     (∀ q m, q ∈ sup → sort_of q ≠ 2 → FreeIn m e → q ≠ ren_lookup Γ m) → ScopeDisc e') ∧
  (∀ p Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ → NoDup sup →
     (∀ q m, q ∈ sup → sort_of q ≠ 2 → FreeInPat m p → q ≠ ren_lookup Γ m) → ScopeDiscPat p').
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ sup e' sup', fr Γ e sup = Some (e', sup') → RenSorts Γ → NoDup sup →
       (∀ q m, q ∈ sup → sort_of q ≠ 2 → FreeIn m e → q ≠ ren_lookup Γ m) → ScopeDisc e')
    (λ p, ∀ Γ sup p' sup', fr_pat Γ p sup = Some (p', sup') → RenSorts Γ → NoDup sup →
       (∀ q m, q ∈ sup → sort_of q ≠ 2 → FreeInPat m p → q ≠ ren_lookup Γ m) → ScopeDiscPat p')).
  - intros v Γ sup e' sup' [= <- <-]. done.
  - intros f locs args Γ sup e' sup' [= <- <-]. done.
  - intros K l args Γ sup e' sup' [= <- <-]. done.
  - intros x t e1 e2 IH1 IH2 Γ sup e' sup' H HS Hnd Hp. simpl in H.
    destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl in H.
    destruct (fr ((NVar x, nx) :: Γ) e2 sup2) as [[e2' sup3]|] eqn:E3; [|done]. simpl in H. injection H as <- <-.
    apply take_Some in E1 as [-> Hsx].
    destruct (proj1 fr_spec _ _ _ _ _ E2) as (u1 & -> & _ & Hb1).
    destruct (proj1 fr_spec _ _ _ _ _ E3) as (u2 & -> & _ & Hb2).
    pose proof Hnd as Hnd0. apply NoDup_cons in Hnd0 as [Hnx Hnd1]. pose proof Hnd1 as Hnd2.
    apply NoDup_app in Hnd2 as (Hu1 & Hdis12 & Hnd3). pose proof Hnd3 as Hnd4. apply NoDup_app in Hnd4 as (Hu2 & _ & _).
    assert (HS2 : RenSorts ((NVar x, nx) :: Γ)) by (apply RenSorts_cons; [by rewrite Hsx|done]).
    assert (Hlt : ∀ n, n ∈ u1 ++ u2 ++ sup3 → sort_of n ≠ 2 → n ∉ lty_names (ren_lty Γ t)).
    { intros n Hn Hs Ht. destruct (ren_lty_names Γ t n HS Ht) as (m & Hm & ->).
      apply (Hp (ren_lookup Γ m) m); [by right|done|by left|done]. }
    split_and!.
    + apply (IH1 Γ (u1 ++ u2 ++ sup3) e1' (u2 ++ sup3) E2 HS Hnd1).
      intros q m Hq Hs Hm. apply Hp; [by right|done|right; by left].
    + apply (IH2 _ (u2 ++ sup3) e2' sup3 E3 HS2 Hnd3). intros q m Hq Hs Hm.
      destruct (decide (NVar x = m)) as [<-|Hne].
      * simpl. rewrite decide_True by done. intros ->. apply Hnx. apply elem_of_app. by right.
      * rewrite ren_lookup_cons by done. apply Hp; [right; apply elem_of_app; by right|done|].
        right; right. split; [done|congruence].
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. rewrite Hb1 in Hn. split.
      * apply Hlt; [apply elem_of_app; by left|done].
      * intros Hn2. destruct (proj1 fr_names_bound _ _ _ _ _ E3 HS2 n Hn2 Hs) as [Hb|(m & Hm & Heq)].
        -- rewrite Hb2 in Hb. apply (Hdis12 n Hn). apply elem_of_app. by left.
        -- destruct (decide (NVar x = m)) as [<-|Hne].
           ++ simpl in Heq. rewrite decide_True in Heq by done. subst n. apply Hs. by rewrite Hsx.
           ++ rewrite ren_lookup_cons in Heq by done. subst n.
              apply (Hp (ren_lookup Γ m) m); [right; apply elem_of_app; by left|done|right; right; split; [done|congruence]|done].
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. rewrite Hb2 in Hn. split.
      * apply Hlt; [apply elem_of_app; right; apply elem_of_app; by left|done].
      * intros Hn1. destruct (proj1 fr_names_bound _ _ _ _ _ E2 HS n Hn1 Hs) as [Hb|(m & Hm & ->)].
        -- rewrite Hb1 in Hb. apply (Hdis12 _ Hb). apply elem_of_app. by left.
        -- apply (Hp (ren_lookup Γ m) m); [right; apply elem_of_app; right; apply elem_of_app; by left|done|right; by left|done].
  - intros l le e IH Γ sup e' sup' H HS Hnd Hp. simpl in H.
    destruct (take (NAtom (loc_atom l)) sup) as [[na sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr ((NAtom (loc_atom l), na) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. apply take_Some in E1 as [-> Hsa].
    destruct (proj1 fr_spec _ _ _ _ _ E2) as (u & -> & _ & Hb).
    pose proof Hnd as Hnd0. apply NoDup_cons in Hnd0 as [Hna Hnd1].
    assert (HS0 : RenSorts ((NAtom (loc_atom l), na) :: Γ)) by (apply RenSorts_cons; [by rewrite Hsa|done]).
    assert (Hna' : NAtom (as_atom na (loc_atom l)) = na) by (apply as_atom_sort; by rewrite Hsa).
    assert (Hle : ∀ n, n ∈ na :: u ++ sup2 → sort_of n ≠ 2 → n ∉ locexpr_names (ren_le Γ le)).
    { intros n Hn Hs Hl. destruct (ren_le_names Γ le n HS Hl) as (m & Hm & ->).
      apply (Hp (ren_lookup Γ m) m); [done|done|right; by left|done]. }
    assert (Hsna : sort_of na ≠ 2) by (by rewrite Hsa).
    cbn [ScopeDisc]. split_and!.
    + apply (IH _ (u ++ sup2) e0' sup2 E2 HS0 Hnd1). intros q m Hq Hs Hm.
      destruct (decide (NAtom (loc_atom l) = m)) as [<-|Hne].
      * simpl. rewrite decide_True by done. intros ->. by apply Hna.
      * rewrite ren_lookup_cons by done. apply Hp; [by right|done|]. right; right. split; [done|congruence].
    + cbn [loc_atom]. rewrite Hna'. apply Hle; [by left|done].
    + intros n Hn. apply elem_of_ar in Hn as [Hn Hs]. rewrite Hb in Hn. split.
      * unfold loc_names, pos_names. simpl. intros Hl. apply elem_of_cons in Hl as [->|Hl].
        -- rewrite Hna' in Hn. apply Hna. apply elem_of_app. by left.
        -- apply elem_of_list_singleton in Hl as ->.
           apply (Hp (ren_lookup Γ (NRegion (pos_region (loc_pos l)))) (NRegion (pos_region (loc_pos l)))).
           ++ right. apply elem_of_app. left. unfold ren_pos in Hn. simpl in Hn. by rewrite <-ren_region_name.
           ++ rewrite ren_lookup_sort; [done|done].
           ++ by left.
           ++ done.
      * apply Hle; [right; apply elem_of_app; by left|done].
  - intros R τ e IH Γ sup e' sup' H HS Hnd Hp. simpl in H.
    destruct (take (NRegion R) sup) as [[nr sup1]|] eqn:E1; [|done]. simpl in H.
    destruct (fr ((NRegion R, nr) :: Γ) e sup1) as [[e0' sup2]|] eqn:E2; [|done]. simpl in H.
    injection H as <- <-. apply take_Some in E1 as [-> Hsr].
    destruct (proj1 fr_spec _ _ _ _ _ E2) as (u & -> & _ & Hb).
    pose proof Hnd as Hnd0. apply NoDup_cons in Hnd0 as [Hnr Hnd1].
    assert (HS0 : RenSorts ((NRegion R, nr) :: Γ)) by (apply RenSorts_cons; [by rewrite Hsr|done]).
    cbn [ScopeDisc]. split.
    + apply (IH _ (u ++ sup2) e0' sup2 E2 HS0 Hnd1). intros q m Hq Hs Hm.
      destruct (decide (NRegion R = m)) as [<-|Hne].
      * simpl. rewrite decide_True by done. intros ->. by apply Hnr.
      * rewrite ren_lookup_cons by done. apply Hp; [by right|done|]. split; [done|congruence].
    + intros n Hn Heq. apply elem_of_ar in Hn as [Hn _]. rewrite Hb in Hn.
      rewrite as_region_sort in Heq by (by rewrite Hsr). subst n. apply Hnr. apply elem_of_app. by left.
  - intros v pats IH Γ sup e' sup' H HS Hnd Hp.
    destruct (proj1 fr_spec _ _ _ _ _ H) as (used & Hsup & _ & Hbe). simpl in H.
    match type of H with context [?g pats sup] => destruct (g pats sup) as [[pats' sup'']|] eqn:Ego end; [|done].
    simpl in H. injection H as <- <-. simpl in Hbe.
    assert (Hrel : ∀ i p', pats' !! i = Some p' → ∃ p s s', pats !! i = Some p ∧ fr_pat Γ p s = Some (p', s') ∧
                    ∃ pre, sup = pre ++ s).
    { clear - Ego. revert sup pats' sup'' Ego. induction pats as [|p ps IHps]; intros sup pats' sup'' Ego i p' Hi.
      - injection Ego as <- <-. by rewrite lookup_nil in Hi.
      - simpl in Ego. destruct (fr_pat Γ p sup) as [[p1 s1]|] eqn:Ep; [|done]. simpl in Ego.
        match type of Ego with context [?g ps s1] => destruct (g ps s1) as [[ps'' s2]|] eqn:Eps end; [|done].
        simpl in Ego. injection Ego as <- <-. destruct i as [|i]; simpl in Hi.
        + injection Hi as <-. exists p, sup, s1. split_and!; [done|done|by exists []].
        + destruct (IHps s1 ps'' s2 Eps i p' Hi) as (q & s & s' & Hq & Hf & pre & ->). exists q, s, s'.
          split_and!; [done|done|]. destruct (proj2 fr_spec _ _ _ _ _ Ep) as (u & Hu & _). exists (u ++ pre).
          rewrite Hu. by rewrite app_assoc. }
    assert (Hused : NoDup (mjoin (pat_binders_names <$> pats'))).
    { rewrite Hsup in Hnd. apply NoDup_app in Hnd as [Hnd _]. rewrite <-Hbe in Hnd. exact Hnd. }
    assert (Hinsup : ∀ i p' n, pats' !! i = Some p' → n ∈ pat_binders_names p' → n ∈ sup).
    { intros i p' n Hi Hn. rewrite Hsup. apply elem_of_app. left. rewrite <-Hbe.
      exact (elem_of_mjoin_lookup pat_binders_names pats' i p' n Hi Hn). }
    assert (Hcl : ∀ i p', pats' !! i = Some p' → ScopeDiscPat p').
    { intros i p' Hi. destruct (Hrel i p' Hi) as (p & s & s' & Hpi & Hf & pre & Hs).
      rewrite Forall_lookup in IH. apply (IH i p Hpi Γ s p' s' Hf HS); [rewrite Hs in Hnd; by apply NoDup_app in Hnd as (_ & _ & ?)|].
      intros q m Hq Hsq Hm. apply Hp; [rewrite Hs; apply elem_of_app; by right|done|by eapply FreeIn_case_pat]. }
    cbn [ScopeDisc]. split_and!.
    + clear - Hcl. induction pats' as [|p' ps' IH]; [done|]. split; [by apply (Hcl 0)|].
      apply IH. intros i q Hi. by apply (Hcl (Datatypes.S i)).
    + intros i p' Hi n Hn Hv. apply elem_of_ar in Hn as [Hn Hs].
      destruct (ren_val_names Γ v n HS Hv Hs) as (m & Hm & ->).
      apply (Hp (ren_lookup Γ m) m); [by eapply Hinsup|done|by left|done].
    + intros i j p' q' Hi Hj Hij n Hn Hq. apply elem_of_ar in Hn as [Hn Hs].
      destruct (Hrel j q' Hj) as (q & s & s' & Hqj & Hf & pre & Hsj).
      destruct (proj2 fr_names_bound _ _ _ _ _ Hf HS n Hq Hs) as [Hb|(m & Hm & ->)].
      * apply (NoDup_mjoin_disj pat_binders_names pats' i j p' q' _ Hused Hi Hj Hij Hn Hb).
      * apply (Hp (ren_lookup Γ m) m); [exact (Hinsup i p' _ Hi Hn)|done|exact (FreeIn_case_pat m v pats j q Hqj Hm)|done].
  - intros K bs e IH Γ sup p' sup' H HS Hnd Hp. simpl in H.
    destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:Eb; [|done]. simpl in H.
    destruct (fr (P ++ Γ) e sup1) as [[e0' sup2]|] eqn:Ee; [|done]. simpl in H. injection H as <- <-.
    destruct (fr_binders_spec _ _ _ _ _ _ Eb) as (used & -> & _ & Hbn & Hlen & -> & Hpos).
    destruct (proj1 fr_spec _ _ _ _ _ Ee) as (u & -> & _ & Hb).
    pose proof Hnd as Hnd0. apply NoDup_app in Hnd0 as (Hused & Hdis & Hnd1).
    assert (HSP : RenSorts (binder_pairs bs bs' ++ Γ)) by (apply RenSorts_app; [apply binder_pairs_sorts|done]).
    assert (Hbin : ∀ y, y ∈ bs' → NAtom (loc_atom (lty_loc y.2)) ∈ used).
    { intros y Hy. rewrite <-Hbn. unfold bnames. apply elem_of_list_join. exists [NVar y.1; NAtom (loc_atom (lty_loc y.2))].
      split; [right; by left|]. apply elem_of_list_fmap. by exists y. }
    assert (Hbinv : ∀ y, y ∈ bs' → NVar y.1 ∈ used).
    { intros y Hy. rewrite <-Hbn. unfold bnames. apply elem_of_list_join. exists [NVar y.1; NAtom (loc_atom (lty_loc y.2))].
      split; [by left|]. apply elem_of_list_fmap. by exists y. }
    cbn [ScopeDiscPat]. split_and!.
    + apply (IH _ (u ++ sup2) e0' sup2 Ee HSP Hnd1). intros q m Hq Hs Hm.
      destruct (ren_lookup_app (binder_pairs bs bs') Γ m) as [(b & Hbm & ->)|[Hnot ->]].
      * intros ->. destruct (binder_pairs_keys bs bs' m b Hbm) as [_ (y & Hy & Hyb)].
        apply (Hdis b); [destruct Hyb as [->| ->]; [by apply Hbinv|by apply Hbin]|done].
      * apply Hp; [apply elem_of_app; by right|done|]. right. split; [done|]. intros x Hx.
        destruct (binder_pairs_has bs bs' x (eq_sym Hlen) Hx) as [[b1 H1] [b2 H2]].
        split; intros ->; [by apply (Hnot b1)|by apply (Hnot b2)].
    + intros n Hn b' Hb' Hl. apply elem_of_ar in Hn as [Hn Hs]. rewrite Hb in Hn.
      unfold lty_names, loc_names, pos_names in Hl. apply elem_of_cons in Hl as [->|Hl].
      * apply (Hdis _ (Hbin b' Hb')). apply elem_of_app. by left.
      * apply elem_of_list_singleton in Hl as ->. apply elem_of_list_lookup in Hb' as (i & Hi).
        destruct (Forall2_lookup_r _ _ _ i b' Hpos Hi) as (b & Hbi & _ & Hpb).
        apply (Hp (NRegion (pos_region (loc_pos (lty_loc b'.2)))) (NRegion (pos_region (loc_pos (lty_loc b.2))))).
        -- apply elem_of_app. right. apply elem_of_app. by left.
        -- done.
        -- left. exists b. split; [by eapply elem_of_list_lookup_2|done].
        -- rewrite Hpb. unfold ren_pos. simpl. by apply ren_region_name.
    + intros i j b c Hi Hj Hij Hl. unfold lty_names, loc_names, pos_names in Hl. apply elem_of_cons in Hl as [Heq|Hl].
      * rewrite <-Hbn in Hused. unfold bnames in Hused.
        apply (NoDup_mjoin_disj (λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) bs' i j b c (NAtom (loc_atom (lty_loc b.2))) Hused Hi Hj Hij);
          [right; by left|rewrite Heq; right; by left].
      * by apply elem_of_list_singleton in Hl.
Qed.

(** ** From [ScopeDisc] to main-expression scope *)

Lemma sites_binders :
  (∀ e n bd o, (n, bd, o) ∈ sites e → n ∈ expr_binders e ∧ sort_of n ≠ 2) ∧
  (∀ p n bd o, (n, bd, o) ∈ pat_sites p → n ∈ pat_binders_names p ∧ sort_of n ≠ 2).
Proof.
  apply (Expr_mutind (λ e, ∀ n bd o, (n, bd, o) ∈ sites e → n ∈ expr_binders e ∧ sort_of n ≠ 2)
    (λ p, ∀ n bd o, (n, bd, o) ∈ pat_sites p → n ∈ pat_binders_names p ∧ sort_of n ≠ 2)); try (intros; set_solver).
  - intros x t e1 e2 IH1 IH2 n bd o H. cbn [sites] in H. apply elem_of_app in H as [H|H];
      apply elem_of_site_out in H as ([[n' bd'] o'] & Hs & [= -> -> _]).
    + destruct (IH1 _ _ _ Hs). split; [right; apply elem_of_app; by left|done].
    + destruct (IH2 _ _ _ Hs). split; [right; apply elem_of_app; by right|done].
  - intros l le e IH n bd o H. cbn [sites] in H. apply elem_of_cons in H as [[= -> -> _]|H]; [split; [by left|done]|].
    apply elem_of_site_out in H as ([[n' bd'] o'] & Hs & [= -> -> _]). destruct (IH _ _ _ Hs). split; [by right|done].
  - intros R τ e IH n bd o H. cbn [sites] in H. apply elem_of_cons in H as [[= -> -> _]|H]; [split; [by left|done]|].
    apply elem_of_site_out in H as ([[n' bd'] o'] & Hs & [= -> -> _]). destruct (IH _ _ _ Hs). split; [by right|done].
  - intros v pats IH n bd o H. apply elem_of_sites_case in H as (k & p & [[n' bd'] o'] & Hk & Hs & [= -> -> _]).
    rewrite Forall_lookup in IH. destruct (IH k p Hk _ _ _ Hs) as [Hb Hs']. split; [|done]. cbn [expr_binders].
    apply elem_of_list_join. exists (pat_binders_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In.
    by eapply elem_of_list_lookup_2.
  - intros K bs e IH n bd o H. apply elem_of_pat_sites in H as [(h & b & Hh & [= -> -> _])|([[n' bd'] o'] & Hs & [= -> -> _])].
    + split; [|done]. rewrite pat_binders_names_eq. apply elem_of_app. left. apply elem_of_list_join.
      exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [right; by left|]. apply elem_of_list_fmap. exists b.
      split; [done|]. by eapply elem_of_list_lookup_2.
    + destruct (IH _ _ _ Hs). split; [rewrite pat_binders_names_eq; apply elem_of_app; by right|done].
Qed.

Lemma others_inv pats i n : n ∈ others pats i → ∃ j q, pats !! j = Some q ∧ j ≠ i ∧ n ∈ pat_names q.
Proof.
  unfold others. intros (ns & Hn & Hl)%elem_of_list_join. apply elem_of_list_In, in_map_iff in Hl as (q & <- & Hq).
  apply elem_of_list_In, elem_of_list_lookup in Hq as (j & Hj). destruct (decide (j < i)).
  - exists j, q. rewrite lookup_delete_lt in Hj by done. split_and!; [done|lia|done].
  - exists (Datatypes.S j), q. rewrite lookup_delete_ge in Hj by lia. split_and!; [done|lia|done].
Qed.

Lemma bs_names_but_inv bs h n : n ∈ bs_names_but bs h →
  (∃ b, bs !! h = Some b ∧ n ∈ NVar b.1 :: pos_names (loc_pos (lty_loc b.2))) ∨
  (∃ j c, bs !! j = Some c ∧ j ≠ h ∧ n ∈ NVar c.1 :: lty_names c.2).
Proof.
  revert h. induction bs as [|b bs IH]; intros h Hn; [destruct h; simpl in Hn; by apply elem_of_nil in Hn|]. destruct h as [|h].
  - assert (Hn' : n ∈ (NVar b.1 :: pos_names (loc_pos (lty_loc b.2))) ++ bs_names bs) by exact Hn. clear Hn.
    apply elem_of_app in Hn' as [Hn|Hn]; [left; by exists b|right].
    apply elem_of_list_join in Hn as (ns & Hn & (c & -> & Hc)%elem_of_list_fmap).
    apply elem_of_list_lookup in Hc as (j & Hj). exists (Datatypes.S j), c. split_and!; [done|lia|done].
  - assert (Hn' : n ∈ (NVar b.1 :: lty_names b.2) ++ bs_names_but bs h) by exact Hn. clear Hn.
    apply elem_of_app in Hn' as [Hn|Hn]; [right; exists 0, b; split_and!; [done|lia|done]|].
    destruct (IH h Hn) as [(c & Hc & H)|(j & c & Hc & Hj & H)]; [left; by exists c|].
    right. exists (Datatypes.S j), c. split_and!; [done|lia|done].
Qed.

Theorem ScopeDisc_MainScope :
  (∀ e, ScopeDisc e → ∀ n bd o, (n, bd, o) ∈ sites e → n ∉ o) ∧
  (∀ p, ScopeDiscPat p → ∀ n bd o, (n, bd, o) ∈ pat_sites p → n ∉ o).
Proof.
  apply (Expr_mutind (λ e, ScopeDisc e → ∀ n bd o, (n, bd, o) ∈ sites e → n ∉ o)
    (λ p, ScopeDiscPat p → ∀ n bd o, (n, bd, o) ∈ pat_sites p → n ∉ o)); try (intros; set_solver).
  - intros x t e1 e2 IH1 IH2 (H1 & H2 & H12 & H21) n bd o H. cbn [sites] in H. apply elem_of_app in H as [H|H];
      apply elem_of_site_out in H as ([[n' bd'] o'] & Hs & [= -> -> ->]).
    + destruct (proj1 sites_binders _ _ _ _ Hs) as [Hb Hsn].
      destruct (H12 n' ltac:(by apply elem_of_ar)) as [Ht He2]. pose proof (IH1 H1 _ _ _ Hs).
      assert (n' ≠ NVar x) by (intros ->; done). unfold lty_names, loc_names, pos_names in *. set_solver.
    + destruct (proj1 sites_binders _ _ _ _ Hs) as [Hb Hsn].
      destruct (H21 n' ltac:(by apply elem_of_ar)) as [Ht He1]. pose proof (IH2 H2 _ _ _ Hs).
      assert (n' ≠ NVar x) by (intros ->; done). unfold lty_names, loc_names, pos_names in *. set_solver.
  - intros l le e IH (H0 & Hown & Hin) n bd o H. cbn [sites] in H. apply elem_of_cons in H as [[= -> -> ->]|H].
    + unfold pos_names in *. set_solver.
    + apply elem_of_site_out in H as ([[n' bd'] o'] & Hs & [= -> -> ->]).
      destruct (proj1 sites_binders _ _ _ _ Hs) as [Hb Hsn]. destruct (Hin n' ltac:(by apply elem_of_ar)) as [Hl Hle].
      pose proof (IH H0 _ _ _ Hs). unfold lty_names, loc_names, pos_names in *. set_solver.
  - intros R τ e IH (H0 & Hin) n bd o H. cbn [sites] in H. apply elem_of_cons in H as [[= -> -> ->]|H]; [set_solver|].
    apply elem_of_site_out in H as ([[n' bd'] o'] & Hs & [= -> -> ->]).
    destruct (proj1 sites_binders _ _ _ _ Hs) as [Hb Hsn]. pose proof (Hin n' ltac:(by apply elem_of_ar)).
    pose proof (IH H0 _ _ _ Hs). set_solver.
  - intros v pats IH Hsd n bd o H. pose proof Hsd as (_ & Hv & Hq).
    apply elem_of_sites_case in H as (k & p & [[n' bd'] o'] & Hk & Hs & [= -> -> ->]).
    destruct (proj2 sites_binders _ _ _ _ Hs) as [Hb Hsn]. rewrite Forall_lookup in IH.
    pose proof (IH k p Hk (scope_case_pat v pats k p Hsd Hk) _ _ _ Hs).
    intros Ho. apply elem_of_app in Ho as [Ho|Ho].
    + apply elem_of_app in Ho as [Ho|Ho]; [by apply (Hv k p Hk n' ltac:(by apply elem_of_ar))|].
      destruct (others_inv pats k n' Ho) as (j & q & Hj & Hjk & Hnq). by apply (Hq k j p q Hk Hj ltac:(lia) n' ltac:(by apply elem_of_ar)).
    + apply elem_of_app in Ho as [Ho|Ho]; [done|by apply elem_of_nil in Ho].
  - intros K bs e IH (H0 & Hbs & Hdis) n bd o H.
    apply elem_of_pat_sites in H as [(h & b & Hh & [= -> -> ->])|([[n' bd'] o'] & Hs & [= -> -> ->])].
    + intros Ho. destruct (bs_names_but_inv bs h _ Ho) as [(b' & Hb' & Hn)|(j & c & Hc & Hjh & Hn)].
      * rewrite Hh in Hb'. injection Hb' as <-. unfold pos_names in Hn. set_solver.
      * apply elem_of_cons in Hn as [Hn|Hn]; [done|]. by apply (Hdis h j b c Hh Hc ltac:(lia)).
    + destruct (proj1 sites_binders _ _ _ _ Hs) as [Hb Hsn]. pose proof (IH H0 _ _ _ Hs).
      intros Ho. apply elem_of_app in Ho as [Ho|Ho].
      * apply elem_of_list_join in Ho as (ns & Hn & (c & -> & Hc)%elem_of_list_fmap).
        apply elem_of_cons in Hn as [->|Hn]; [done|]. by apply (Hbs n' ltac:(by apply elem_of_ar) c Hc).
      * apply elem_of_app in Ho as [Ho|Ho]; [done|by apply elem_of_nil in Ho].
Qed.

Corollary ScopeDisc_MainScope_main e : ScopeDisc e → MainScope e.
Proof. intros H n bd o Hs. by apply (proj1 ScopeDisc_MainScope e H n bd). Qed.

(** ** A location map keeps scope discipline *)

Lemma mjoin_map_names {X} (h : X → X) (nm : X → list Name) (Y : list Name) xs n :
  (∀ x, n ∈ nm (h x) → n ∈ nm x ∨ n ∈ Y) → n ∈ mjoin (nm <$> (h <$> xs)) → n ∈ mjoin (nm <$> xs) ∨ n ∈ Y.
Proof.
  intros H (ns & Hn & Hl)%elem_of_list_join. rewrite <-list_fmap_compose in Hl.
  apply elem_of_list_fmap in Hl as (x & -> & Hx). destruct (H x Hn) as [Hn'|Hn']; [left|by right].
  apply elem_of_list_join. exists (nm x). split; [done|]. by apply elem_of_list_fmap_1.
Qed.

Section lm_scope.
  Context (f : Loc → Loc) (Y : list Name).
  Context (Hf : ∀ l n, n ∈ loc_names (f l) → n ∈ loc_names l ∨ n ∈ Y).

  Lemma lm_lty_names t n : n ∈ lty_names (lm_lty f t) → n ∈ lty_names t ∨ n ∈ Y.
  Proof. apply Hf. Qed.

  Lemma lm_val_names v n : n ∈ val_names (lm_val f v) → n ∈ val_names v ∨ n ∈ Y.
  Proof. destruct v; simpl; [by left|apply Hf]. Qed.

  Lemma lm_le_names le n : n ∈ locexpr_names (lm_le f le) → n ∈ locexpr_names le ∨ n ∈ Y.
  Proof.
    destruct le as [R τ|l K|t|l K j t]; intros Hn.
    - by left.
    - exact (Hf l n Hn).
    - exact (Hf (lty_loc t) n Hn).
    - assert (Hn' : n ∈ loc_names (f l) ++ lty_names (lm_lty f t)) by exact Hn. clear Hn.
      change (n ∈ loc_names l ++ lty_names t ∨ n ∈ Y).
      apply elem_of_app in Hn' as [Hn|Hn]; [destruct (Hf l n Hn); [left|right]; set_solver|].
      destruct (Hf (lty_loc t) n Hn); [left|right]; [|done]. apply elem_of_app. by right.
  Qed.

  Lemma lm_names :
    (∀ e n, n ∈ expr_names (lm_expr f e) → n ∈ expr_names e ∨ n ∈ Y) ∧
    (∀ p n, n ∈ pat_names (lm_pat f p) → n ∈ pat_names p ∨ n ∈ Y).
  Proof.
    apply (Expr_mutind (λ e, ∀ n, n ∈ expr_names (lm_expr f e) → n ∈ expr_names e ∨ n ∈ Y)
      (λ p, ∀ n, n ∈ pat_names (lm_pat f p) → n ∈ pat_names p ∨ n ∈ Y)); cbn [lm_expr lm_pat expr_names pat_names].
    - intros v n Hn. by apply lm_val_names.
    - intros g locs args n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
      apply elem_of_app in Hn as [Hn|Hn].
      + destruct (mjoin_map_names f loc_names Y locs n (λ l H, Hf l n H) Hn); [left; right; set_solver|by right].
      + destruct (mjoin_map_names (lm_val f) val_names Y args n (λ v H, lm_val_names v n H) Hn); [left; right; set_solver|by right].
    - intros K l args n Hn. apply elem_of_app in Hn as [Hn|Hn].
      + destruct (Hf l n Hn); [left; set_solver|by right].
      + destruct (mjoin_map_names (lm_val f) val_names Y args n (λ v H, lm_val_names v n H) Hn); [left; set_solver|by right].
    - intros x t e1 e2 IH1 IH2 n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
      apply elem_of_app in Hn as [Hn|Hn]; [destruct (lm_lty_names t n Hn); [left; set_solver|by right]|].
      apply elem_of_app in Hn as [Hn|Hn]; [destruct (IH1 n Hn); [left; set_solver|by right]|].
      destruct (IH2 n Hn); [left; set_solver|by right].
    - intros l le e IH n Hn. apply elem_of_app in Hn as [Hn|Hn]; [destruct (Hf l n Hn); [left; set_solver|by right]|].
      apply elem_of_app in Hn as [Hn|Hn]; [destruct (lm_le_names le n Hn); [left; set_solver|by right]|].
      destruct (IH n Hn); [left; set_solver|by right].
    - intros R τ e IH n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
      destruct (IH n Hn); [left; set_solver|by right].
    - intros v pats IH n Hn. apply elem_of_app in Hn as [Hn|Hn]; [destruct (lm_val_names v n Hn); [left; set_solver|by right]|].
      apply elem_of_list_join in Hn as (ns & Hn & Hl). apply elem_of_list_In in Hl. rewrite map_map in Hl.
      apply in_map_iff in Hl as (p & <- & Hp). apply elem_of_list_In in Hp.
      rewrite Forall_forall in IH. destruct (IH p Hp n Hn) as [H|H]; [left|by right]. apply elem_of_app. right.
      apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. done.
    - intros K bs e IH n Hn. apply elem_of_app in Hn as [Hn|Hn]; [|destruct (IH n Hn); [left; set_solver|by right]].
      apply elem_of_list_join in Hn as (ns & Hn & Hl). rewrite <-list_fmap_compose in Hl.
      apply elem_of_list_fmap in Hl as (b & -> & Hb). simpl in Hn. apply elem_of_cons in Hn as [->|Hn].
      + left. apply elem_of_app. left. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [by left|].
        apply elem_of_list_fmap. by exists b.
      + destruct (lm_lty_names b.2 n Hn) as [H|H]; [left|by right]. apply elem_of_app. left.
        apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2). split; [by right|]. apply elem_of_list_fmap. by exists b.
  Qed.

  (** Binders are kept where the map keeps their atoms. *)
  Lemma lm_binders :
    (∀ e, (∀ l, NAtom (loc_atom l) ∈ expr_binders e → loc_atom (f l) = loc_atom l) →
       expr_binders (lm_expr f e) = expr_binders e) ∧
    (∀ p, (∀ l, NAtom (loc_atom l) ∈ pat_binders_names p → loc_atom (f l) = loc_atom l) →
       pat_binders_names (lm_pat f p) = pat_binders_names p).
  Proof.
    apply (Expr_mutind
      (λ e, (∀ l, NAtom (loc_atom l) ∈ expr_binders e → loc_atom (f l) = loc_atom l) →
         expr_binders (lm_expr f e) = expr_binders e)
      (λ p, (∀ l, NAtom (loc_atom l) ∈ pat_binders_names p → loc_atom (f l) = loc_atom l) →
         pat_binders_names (lm_pat f p) = pat_binders_names p)); cbn [lm_expr lm_pat expr_binders pat_binders_names];
      try done.
    - intros x t e1 e2 IH1 IH2 H. rewrite IH1, IH2; [done| |]; intros l Hl; apply H; right; set_solver.
    - intros l le e IH H. rewrite IH, H; [done|by left|]. intros l' Hl. apply H. by right.
    - intros R τ e IH H. rewrite IH; [done|]. intros l Hl. apply H. by right.
    - intros v pats IH H. f_equal. induction IH as [|p ps Hp _ IHps]; [done|]. simpl. rewrite Hp, IHps; [done| |];
        intros l Hl; apply H; simpl; set_solver.
    - intros K bs e IH H. rewrite IH by (intros l Hl; apply H; set_solver). f_equal.
      assert (Hbs : ∀ b, b ∈ bs → loc_atom (f (lty_loc b.2)) = loc_atom (lty_loc b.2)).
      { intros b Hb. apply H. apply elem_of_app. left. apply elem_of_list_join.
        exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [right; by left|]. apply elem_of_list_fmap. by exists b. }
      clear H IH. rewrite <-list_fmap_compose. f_equal. apply list_fmap_ext. intros i b Hi. simpl.
      unfold lm_lty. simpl. rewrite Hbs; [done|by eapply elem_of_list_lookup_2].
  Qed.

  Theorem lm_scope :
    (∀ e, ScopeDisc e → (∀ l, NAtom (loc_atom l) ∈ expr_binders e → loc_atom (f l) = loc_atom l) →
       (∀ n, n ∈ ar (expr_binders e) → n ∉ Y) → ScopeDisc (lm_expr f e)) ∧
    (∀ p, ScopeDiscPat p → (∀ l, NAtom (loc_atom l) ∈ pat_binders_names p → loc_atom (f l) = loc_atom l) →
       (∀ n, n ∈ ar (pat_binders_names p) → n ∉ Y) → ScopeDiscPat (lm_pat f p)).
  Proof.
    apply (Expr_mutind
      (λ e, ScopeDisc e → (∀ l, NAtom (loc_atom l) ∈ expr_binders e → loc_atom (f l) = loc_atom l) →
         (∀ n, n ∈ ar (expr_binders e) → n ∉ Y) → ScopeDisc (lm_expr f e))
      (λ p, ScopeDiscPat p → (∀ l, NAtom (loc_atom l) ∈ pat_binders_names p → loc_atom (f l) = loc_atom l) →
         (∀ n, n ∈ ar (pat_binders_names p) → n ∉ Y) → ScopeDiscPat (lm_pat f p))); try done.
    - intros x t e1 e2 IH1 IH2 (H1 & H2 & H12 & H21) Hb HY. cbn [lm_expr ScopeDisc].
      assert (Hb1 : ∀ l, NAtom (loc_atom l) ∈ expr_binders e1 → loc_atom (f l) = loc_atom l)
        by (intros l Hl; apply Hb; right; set_solver).
      assert (Hb2 : ∀ l, NAtom (loc_atom l) ∈ expr_binders e2 → loc_atom (f l) = loc_atom l)
        by (intros l Hl; apply Hb; right; set_solver).
      assert (HY1 : ∀ n, n ∈ ar (expr_binders e1) → n ∉ Y)
        by (intros n Hn; apply HY; apply elem_of_ar in Hn as [? ?]; apply elem_of_ar; split; [right; set_solver|done]).
      assert (HY2 : ∀ n, n ∈ ar (expr_binders e2) → n ∉ Y)
        by (intros n Hn; apply HY; apply elem_of_ar in Hn as [? ?]; apply elem_of_ar; split; [right; set_solver|done]).
      rewrite (proj1 lm_binders e1 Hb1), (proj1 lm_binders e2 Hb2). split_and!; [by apply IH1|by apply IH2| |].
      + intros n Hn. destruct (H12 n Hn) as [Ht He]. pose proof (HY1 n Hn). split.
        * intros Hl. by destruct (lm_lty_names t n Hl).
        * intros Hl. by destruct (proj1 lm_names e2 n Hl).
      + intros n Hn. destruct (H21 n Hn) as [Ht He]. pose proof (HY2 n Hn). split.
        * intros Hl. by destruct (lm_lty_names t n Hl).
        * intros Hl. by destruct (proj1 lm_names e1 n Hl).
    - intros l le e IH (H0 & Hown & Hin) Hb HY. cbn [lm_expr ScopeDisc].
      assert (Hb0 : ∀ l', NAtom (loc_atom l') ∈ expr_binders e → loc_atom (f l') = loc_atom l')
        by (intros l' Hl; apply Hb; by right).
      assert (HY0 : ∀ n, n ∈ ar (expr_binders e) → n ∉ Y)
        by (intros n Hn; apply HY; apply elem_of_ar in Hn as [? ?]; apply elem_of_ar; split; [by right|done]).
      rewrite (proj1 lm_binders e Hb0). split_and!; [by apply IH| |].
      + rewrite (Hb l ltac:(by left)). intros Hl. destruct (lm_le_names le _ Hl); [done|].
        by apply (HY (NAtom (loc_atom l))); [apply elem_of_ar; split; [by left|done]|].
      + intros n Hn. destruct (Hin n Hn) as [Hl Hle]. pose proof (HY0 n Hn). split.
        * intros Hl'. by destruct (Hf l n Hl').
        * intros Hl'. by destruct (lm_le_names le n Hl').
    - intros R τ e IH (H0 & Hin) Hb HY. cbn [lm_expr ScopeDisc].
      assert (Hb0 : ∀ l', NAtom (loc_atom l') ∈ expr_binders e → loc_atom (f l') = loc_atom l')
        by (intros l' Hl; apply Hb; by right).
      rewrite (proj1 lm_binders e Hb0). split; [|done]. apply IH; [done|done|].
      intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?]. apply elem_of_ar. split; [by right|done].
    - intros v pats IH Hsd Hb HY. pose proof Hsd as (Hall & Hv & Hq). cbn [lm_expr ScopeDisc].
      assert (Hbp : ∀ i p, pats !! i = Some p → ∀ l, NAtom (loc_atom l) ∈ pat_binders_names p → loc_atom (f l) = loc_atom l).
      { intros i p Hi l Hl. apply Hb. cbn [expr_binders]. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
        apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2. }
      assert (HYp : ∀ i p, pats !! i = Some p → ∀ n, n ∈ ar (pat_binders_names p) → n ∉ Y).
      { intros i p Hi n Hn. apply HY. apply elem_of_ar in Hn as [Hn Hs]. apply elem_of_ar. split; [|done]. cbn [expr_binders].
        apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
        apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2. }
      assert (Hlk : ∀ i p', List.map (lm_pat f) pats !! i = Some p' → ∃ p, pats !! i = Some p ∧ p' = lm_pat f p).
      { clear. induction pats as [|q ps IHq]; intros [|i] p' Hi; simpl in Hi; try done.
        - injection Hi as <-. by exists q.
        - by apply IHq. }
      split_and!.
      + assert (Hc : ∀ i p', List.map (lm_pat f) pats !! i = Some p' → ScopeDiscPat p').
        { intros i p' Hi. destruct (Hlk i p' Hi) as (p & Hp & ->). rewrite Forall_lookup in IH.
          apply (IH i p Hp (scope_case_pat v pats i p Hsd Hp) (Hbp i p Hp) (HYp i p Hp)). }
        clear - Hc. induction (List.map (lm_pat f) pats) as [|p' ps IHps]; [done|]. split; [by apply (Hc 0)|].
        apply IHps. intros i q Hi. by apply (Hc (Datatypes.S i)).
      + intros i p' Hi n Hn Hvn. destruct (Hlk i p' Hi) as (p & Hp & ->).
        rewrite (proj2 lm_binders p (Hbp i p Hp)) in Hn. destruct (lm_val_names v n Hvn) as [H|H].
        * by apply (Hv i p Hp n Hn).
        * by apply (HYp i p Hp n Hn).
      + intros i j p' q' Hi Hj Hij n Hn Hqn. destruct (Hlk i p' Hi) as (p & Hp & ->). destruct (Hlk j q' Hj) as (q & Hq' & ->).
        rewrite (proj2 lm_binders p (Hbp i p Hp)) in Hn. destruct (proj2 lm_names q n Hqn) as [H|H].
        * by apply (Hq i j p q Hp Hq' Hij n Hn).
        * by apply (HYp i p Hp n Hn).
    - intros K bs e IH (H0 & Hbs & Hdis) Hb HY. cbn [lm_pat ScopeDiscPat].
      assert (Hb0 : ∀ l, NAtom (loc_atom l) ∈ expr_binders e → loc_atom (f l) = loc_atom l)
        by (intros l Hl; apply Hb; rewrite pat_binders_names_eq; set_solver).
      assert (HY0 : ∀ n, n ∈ ar (expr_binders e) → n ∉ Y)
        by (intros n Hn; apply HY; apply elem_of_ar in Hn as [? ?]; apply elem_of_ar; split; [rewrite pat_binders_names_eq; set_solver|done]).
      assert (Hba : ∀ b, b ∈ bs → NAtom (loc_atom (lty_loc b.2)) ∈ pat_binders_names (PClause K bs e)).
      { intros b Hb'. rewrite pat_binders_names_eq. apply elem_of_app. left. apply elem_of_list_join.
        exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [right; by left|]. apply elem_of_list_fmap. by exists b. }
      rewrite (proj1 lm_binders e Hb0). split_and!; [by apply IH| |].
      + intros n Hn b' Hb' Hl. apply elem_of_list_fmap in Hb' as (b & -> & Hb'). simpl in Hl.
        destruct (lm_lty_names b.2 n Hl) as [H|H]; [by apply (Hbs n Hn b Hb')|by apply (HY0 n Hn)].
      + intros i j b' c' Hi Hj Hij Hl. rewrite list_lookup_fmap in Hi, Hj.
        destruct (bs !! i) as [b|] eqn:Ebi; [|done]. destruct (bs !! j) as [c|] eqn:Ecj; [|done].
        injection Hi as <-. injection Hj as <-. simpl in Hl.
        rewrite (Hb (lty_loc b.2) (Hba b ltac:(by eapply elem_of_list_lookup_2))) in Hl.
        destruct (lm_lty_names c.2 _ Hl) as [H|H]; [by apply (Hdis i j b c Ebi Ecj Hij)|].
        apply (HY (NAtom (loc_atom (lty_loc b.2)))); [|done]. apply elem_of_ar. split; [|done].
        apply Hba. by eapply elem_of_list_lookup_2.
  Qed.
End lm_scope.

(** ** The simultaneous [vsub] keeps scope discipline *)

(** [n] is a name of a value [θ] substitutes. *)
Definition SubNamed (θ : gmap Var Val) (n : Name) : Prop := ∃ x w, θ !! x = Some w ∧ n ∈ val_names w.

Lemma SubNamed_delete θ x n : SubNamed (delete x θ) n → SubNamed θ n.
Proof. intros (y & w & Hy & Hn). apply lookup_delete_Some in Hy as [_ Hy]. by exists y, w. Qed.

Lemma SubNamed_foldr θ ks n : SubNamed (foldr delete θ ks) n → SubNamed θ n.
Proof. induction ks as [|k ks IH]; simpl; [done|]. intros H. apply IH. by eapply SubNamed_delete. Qed.

Lemma sv_names θ v n : n ∈ val_names (sv θ v) → n ∈ val_names v ∨ SubNamed θ n.
Proof.
  destruct v as [x|l]; simpl; [|by left]. destruct (θ !! x) as [w|] eqn:E; simpl; [|by left].
  intros Hn. right. by exists x, w.
Qed.

Lemma vsub_names :
  (∀ e θ n, n ∈ expr_names (vsub θ e) → n ∈ expr_names e ∨ SubNamed θ n) ∧
  (∀ p θ n, n ∈ pat_names (vsub_pat θ p) → n ∈ pat_names p ∨ SubNamed θ n).
Proof.
  apply (Expr_mutind (λ e, ∀ θ n, n ∈ expr_names (vsub θ e) → n ∈ expr_names e ∨ SubNamed θ n)
    (λ p, ∀ θ n, n ∈ pat_names (vsub_pat θ p) → n ∈ pat_names p ∨ SubNamed θ n)); cbn [vsub vsub_pat expr_names pat_names].
  - intros v θ n Hn. by apply sv_names.
  - intros g locs args θ n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
    apply elem_of_app in Hn as [Hn|Hn]; [left; right; set_solver|].
    apply elem_of_list_join in Hn as (ns & Hn & Hl). rewrite <-list_fmap_compose in Hl.
    apply elem_of_list_fmap in Hl as (v & -> & Hv). destruct (sv_names θ v n Hn) as [H|H]; [left|by right].
    right. apply elem_of_app. right. apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
  - intros K l args θ n Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
    apply elem_of_list_join in Hn as (ns & Hn & Hl). rewrite <-list_fmap_compose in Hl.
    apply elem_of_list_fmap in Hl as (v & -> & Hv). destruct (sv_names θ v n Hn) as [H|H]; [left|by right].
    apply elem_of_app. right. apply elem_of_list_join. exists (val_names v). split; [done|]. by apply elem_of_list_fmap_1.
  - intros x t e1 e2 IH1 IH2 θ n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
    apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|]. apply elem_of_app in Hn as [Hn|Hn].
    + destruct (IH1 θ n Hn); [left; set_solver|by right].
    + destruct (IH2 _ n Hn) as [H|H]; [left; set_solver|right; by eapply SubNamed_delete].
  - intros l le e IH θ n Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
    apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|]. destruct (IH θ n Hn); [left; set_solver|by right].
  - intros R τ e IH θ n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
    destruct (IH θ n Hn); [left; set_solver|by right].
  - intros v pats IH θ n Hn. apply elem_of_app in Hn as [Hn|Hn]; [destruct (sv_names θ v n Hn); [left; set_solver|by right]|].
    apply elem_of_list_join in Hn as (ns & Hn & Hl). apply elem_of_list_In in Hl. rewrite map_map in Hl.
    apply in_map_iff in Hl as (p & <- & Hp). apply elem_of_list_In in Hp.
    rewrite Forall_forall in IH. destruct (IH p Hp θ n Hn) as [H|H]; [left|by right]. apply elem_of_app. right.
    apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. done.
  - intros K bs e IH θ n Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
    destruct (IH _ n Hn) as [H|H]; [left; set_solver|right; by eapply SubNamed_foldr].
Qed.

Theorem vsub_scope :
  (∀ e θ, ScopeDisc e → (∀ n, n ∈ ar (expr_binders e) → ¬ SubNamed θ n) → ScopeDisc (vsub θ e)) ∧
  (∀ p θ, ScopeDiscPat p → (∀ n, n ∈ ar (pat_binders_names p) → ¬ SubNamed θ n) → ScopeDiscPat (vsub_pat θ p)).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θ, ScopeDisc e → (∀ n, n ∈ ar (expr_binders e) → ¬ SubNamed θ n) → ScopeDisc (vsub θ e))
    (λ p, ∀ θ, ScopeDiscPat p → (∀ n, n ∈ ar (pat_binders_names p) → ¬ SubNamed θ n) → ScopeDiscPat (vsub_pat θ p)));
    try done.
  - intros x t e1 e2 IH1 IH2 θ (H1 & H2 & H12 & H21) HY. cbn [vsub ScopeDisc].
    rewrite !(proj1 (proj1 vsub_binders_calls _ _)).
    assert (HY1 : ∀ n, n ∈ ar (expr_binders e1) → ¬ SubNamed θ n)
      by (intros n Hn; apply HY; apply elem_of_ar in Hn as [? ?]; apply elem_of_ar; split; [right; set_solver|done]).
    assert (HY2 : ∀ n, n ∈ ar (expr_binders e2) → ¬ SubNamed θ n)
      by (intros n Hn; apply HY; apply elem_of_ar in Hn as [? ?]; apply elem_of_ar; split; [right; set_solver|done]).
    split_and!.
    + by apply IH1.
    + apply IH2; [done|]. intros n Hn Hs. by apply (HY2 n Hn), SubNamed_delete with x.
    + intros n Hn. destruct (H12 n Hn) as [Ht He]. split; [done|]. intros Hl.
      destruct (proj1 vsub_names e2 _ n Hl) as [H|H]; [done|]. by apply (HY1 n Hn), SubNamed_delete with x.
    + intros n Hn. destruct (H21 n Hn) as [Ht He]. split; [done|]. intros Hl.
      destruct (proj1 vsub_names e1 _ n Hl) as [H|H]; [done|]. by apply (HY2 n Hn).
  - intros l le e IH θ (H0 & Hown & Hin) HY. cbn [vsub ScopeDisc]. rewrite (proj1 (proj1 vsub_binders_calls _ _)).
    split_and!; [|done|done]. apply IH; [done|]. intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?].
    apply elem_of_ar. split; [by right|done].
  - intros R τ e IH θ (H0 & Hin) HY. cbn [vsub ScopeDisc]. rewrite (proj1 (proj1 vsub_binders_calls _ _)).
    split; [|done]. apply IH; [done|]. intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?].
    apply elem_of_ar. split; [by right|done].
  - intros v pats IH θ Hsd HY. pose proof Hsd as (Hall & Hv & Hq). cbn [vsub ScopeDisc].
    assert (Hlk : ∀ i p', List.map (vsub_pat θ) pats !! i = Some p' → ∃ p, pats !! i = Some p ∧ p' = vsub_pat θ p).
    { clear. induction pats as [|q ps IHq]; intros [|i] p' Hi; simpl in Hi; try done.
      - injection Hi as <-. by exists q.
      - by apply IHq. }
    assert (HYp : ∀ i p, pats !! i = Some p → ∀ n, n ∈ ar (pat_binders_names p) → ¬ SubNamed θ n).
    { intros i p Hi n Hn. apply HY. apply elem_of_ar in Hn as [Hn Hs]. apply elem_of_ar. split; [|done]. cbn [expr_binders].
      apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
      apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2. }
    split_and!.
    + assert (Hc : ∀ i p', List.map (vsub_pat θ) pats !! i = Some p' → ScopeDiscPat p').
      { intros i p' Hi. destruct (Hlk i p' Hi) as (p & Hp & ->). rewrite Forall_lookup in IH.
        apply (IH i p Hp θ (scope_case_pat v pats i p Hsd Hp) (HYp i p Hp)). }
      clear - Hc. induction (List.map (vsub_pat θ) pats) as [|p' ps IHps]; [done|]. split; [by apply (Hc 0)|].
      apply IHps. intros i q Hi. by apply (Hc (Datatypes.S i)).
    + intros i p' Hi n Hn Hvn. destruct (Hlk i p' Hi) as (p & Hp & ->).
      rewrite (proj1 (proj2 vsub_binders_calls _ _)) in Hn. destruct (sv_names θ v n Hvn) as [H|H].
      * by apply (Hv i p Hp n Hn).
      * by apply (HYp i p Hp n Hn).
    + intros i j p' q' Hi Hj Hij n Hn Hqn. destruct (Hlk i p' Hi) as (p & Hp & ->). destruct (Hlk j q' Hj) as (q & Hq' & ->).
      rewrite (proj1 (proj2 vsub_binders_calls _ _)) in Hn. destruct (proj2 vsub_names q _ n Hqn) as [H|H].
      * by apply (Hq i j p q Hp Hq' Hij n Hn).
      * by apply (HYp i p Hp n Hn).
  - intros K bs e IH θ (H0 & Hbs & Hdis) HY. cbn [vsub_pat ScopeDiscPat]. rewrite (proj1 (proj1 vsub_binders_calls _ _)).
    split_and!; [|done|done]. apply IH; [done|]. intros n Hn Hs. apply (HY n); [|by eapply SubNamed_foldr].
    apply elem_of_ar in Hn as [? ?]. apply elem_of_ar. split; [rewrite pat_binders_names_eq; set_solver|done].
Qed.
