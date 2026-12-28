(** * Freshen ignores the names of its own binders

    [fr_inv]: rename a term's atom and region binders, and their bound
    occurrences, by maps [fa], [fg] that send each binder to the supply name
    Freshen will give it, and fix every free name. Freshen of the renamed
    term at the same supply is then Freshen of the original. The two runs
    are compared with stacks related by [conv]:
    - a variable pair stays;
    - an atom or region pair [(b, s)] becomes [(s, s)], since the renamed
      binder already carries [s].

    The hypotheses ([FrRel]):
    - every atom and region pair of the stack maps its binder to its pick;
    - the picks used so far and the supply are distinct;
    - the supply is fresh for the term;
    - every atom or region free in the term is bound above, or is fixed by
      the maps and is no pick;
    - the term's binders are aligned with the supply.

    Variables are not renamed: they are compared through the same stack
    pairs. This is lem:subst-fresh's "Freshen of the renamed subject is
    Freshen(e)". *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Results.Rename AtomMap RegionMap
  Results.AtomMap Results.RegionMap.

(** ** Free occurrences are occurrences *)

Lemma FreeIn_names :
  (∀ e n, FreeIn n e → n ∈ expr_names e) ∧ (∀ p n, FreeInPat n p → n ∈ pat_names p).
Proof.
  apply (Expr_mutind (λ e, ∀ n, FreeIn n e → n ∈ expr_names e) (λ p, ∀ n, FreeInPat n p → n ∈ pat_names p));
    cbn [FreeIn FreeInPat expr_names pat_names].
  - done.
  - intros f locs args n H. set_solver.
  - intros K l args n H. set_solver.
  - intros x t e1 e2 IH1 IH2 n [H|[H|[H _]]]; [set_solver|apply IH1 in H; set_solver|apply IH2 in H; set_solver].
  - intros l le e IH n [->|[H|[H _]]]; [unfold loc_names, pos_names; set_solver|set_solver|apply IH in H; set_solver].
  - intros R τ e IH n [H _]. apply IH in H. set_solver.
  - intros v pats IH n [H|H]; [set_solver|]. apply elem_of_app. right.
    induction IH as [|p ps IHp _ IHps]; [done|]. destruct H as [H|H]; simpl; apply elem_of_app; [left; by apply IHp|right; by apply IHps].
  - intros K bs e IH n [(b & Hb & ->)|[H _]]; apply elem_of_app.
    + left. apply elem_of_list_join. exists (NVar b.1 :: lty_names b.2).
      split; [unfold lty_names, loc_names, pos_names; set_solver|]. apply elem_of_list_fmap. by exists b.
    + right. by apply IH.
Qed.

(** ** The related stacks *)

Definition conv (Γ : Ren) : Ren := (λ ab : Name * Name, if decide (sort_of ab.1 = 2) then ab else (ab.2, ab.2)) <$> Γ.

Lemma conv_app Γ1 Γ2 : conv (Γ1 ++ Γ2) = conv Γ1 ++ conv Γ2.
Proof. apply fmap_app. Qed.

Lemma conv_var x s Γ : conv ((NVar x, s) :: Γ) = (NVar x, s) :: conv Γ.
Proof. done. Qed.

Lemma conv_nonvar a s Γ : sort_of a ≠ 2 → conv ((a, s) :: Γ) = (s, s) :: conv Γ.
Proof. intros H. unfold conv. simpl. by rewrite decide_False. Qed.

Lemma SortOK_conv Γ : SortOK Γ → SortOK (conv Γ).
Proof.
  induction 1 as [|[a b] Γ Hab _ IH]; [constructor|]. unfold conv in *. simpl. constructor; [|done].
  simpl in *. destruct (decide _); done.
Qed.

Lemma conv_snd Γ : (conv Γ).*2 = Γ.*2.
Proof. induction Γ as [|[a b] Γ IH]; [done|]. unfold conv in *. simpl. destruct (decide _); simpl; by f_equal. Qed.

Lemma conv_fst_in Γ n : n ∈ (conv Γ).*1 → sort_of n ≠ 2 → n ∈ Γ.*2.
Proof.
  induction Γ as [|[a b] Γ IH]; simpl; [by intros ?%elem_of_nil|].
  unfold conv. simpl. fold (conv Γ). destruct (decide _) as [Ha|Ha]; simpl; intros [->|Hn]%elem_of_cons Hs.
  - simpl in Ha. congruence.
  - right. by apply IH.
  - by left.
  - right. by apply IH.
Qed.

Section maps.
  Context (fa : Atom → Atom) (fg : Region → Region).

  Definition psin (n : Name) : Name :=
    match n with NAtom a => NAtom (fa a) | NRegion R => NRegion (fg R) | NVar x => NVar x end.

  Local Notation Ψ e := (am_expr fa (rg_expr fg e)).

  (** The stack's atom and region pairs send binders to picks; its picks
      are distinct. *)
  Definition StackMaps (Γ : Ren) : Prop :=
    SortOK Γ ∧ (∀ a b, (a, b) ∈ Γ → sort_of a ≠ 2 → psin a = b) ∧ NoDup Γ.*2.

  (** A name read at the subterm: bound above, or fixed and no pick. *)
  Definition ReadOK (Γ : Ren) (n : Name) : Prop := n ∈ Γ.*1 ∨ (psin n = n ∧ n ∉ (conv Γ).*1).

  Lemma lookup_conv Γ n : StackMaps Γ → sort_of n ≠ 2 → ReadOK Γ n → ren_lookup (conv Γ) (psin n) = ren_lookup Γ n.
  Proof.
    intros HM Hn. induction Γ as [|[a b] Γ IH]; intros Hr.
    - destruct Hr as [Hr|[-> _]]; [by apply elem_of_nil in Hr|]. done.
    - destruct HM as (HS & Hm & Hnd). inversion HS as [|? ? Hab HS']; subst. simpl in Hab.
      simpl in Hnd. apply NoDup_cons in Hnd as [Hb Hnd'].
      assert (HM' : StackMaps Γ) by (split_and!; [done| |done]; intros a' b' ? ?; apply Hm; [by right|done]).
      simpl. destruct (decide (a = n)) as [->|Hne].
      { rewrite (Hm n b ltac:(by left) Hn). unfold conv. simpl. rewrite decide_False by done. simpl.
        by rewrite decide_True. }
      assert (Hr' : ReadOK Γ n).
      { destruct Hr as [Hr|[Hψ Hr]]; [left; simpl in Hr; apply elem_of_cons in Hr as [Hr|Hr]; [congruence|done]|].
        right. split; [done|]. intros Hin. apply Hr. unfold conv. simpl. destruct (decide _); simpl; by right. }
      unfold conv. simpl. fold (conv Γ). destruct (decide (sort_of a = 2)) as [Ha|Ha]; simpl.
      + rewrite decide_False; [by apply IH|]. intros Heq. destruct n as [L|R|z]; simpl in Heq; subst; simpl in *; done.
      + rewrite decide_False; [by apply IH|]. intros Heq. destruct Hr as [Hr|[Hψ Hr]].
        * simpl in Hr. apply elem_of_cons in Hr as [Hr|Hr]; [congruence|].
          apply elem_of_list_fmap in Hr as ([n' b'] & Hn' & Hin). simpl in Hn'. subst n'.
          rewrite (Hm n b' ltac:(by right) Hn) in Heq. subst b'. apply Hb. apply elem_of_list_fmap. by exists (n, b).
        * apply Hr. unfold conv. simpl. rewrite decide_False by done. simpl. rewrite Heq, Hψ. by left.
  Qed.

  Lemma lookup_conv_var Γ x : SortOK Γ → ren_lookup (conv Γ) (NVar x) = ren_lookup Γ (NVar x).
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; [done|]. simpl in Hab. unfold conv. simpl. fold (conv Γ).
    destruct (decide (sort_of a = 2)) as [Ha|Ha]; simpl.
    - destruct (decide (a = NVar x)); [done|]. done.
    - destruct (decide (b = NVar x)); [subst; simpl in *; congruence|]. destruct (decide (a = NVar x)); [subst; simpl in *; congruence|]. done.
  Qed.

  Lemma ren_atom_conv Γ L : StackMaps Γ → ReadOK Γ (NAtom L) → ren_atom (conv Γ) (fa L) = ren_atom Γ L.
  Proof.
    intros HM Hr. pose proof (proj1 HM) as HS. pose proof (lookup_conv Γ (NAtom L) HM ltac:(done) Hr) as H.
    simpl in H. rewrite <-!ren_atom_name in H by (done || by apply SortOK_conv). by injection H.
  Qed.

  Lemma ren_region_conv Γ R : StackMaps Γ → ReadOK Γ (NRegion R) → ren_region (conv Γ) (fg R) = ren_region Γ R.
  Proof.
    intros HM Hr. pose proof (proj1 HM) as HS. pose proof (lookup_conv Γ (NRegion R) HM ltac:(done) Hr) as H.
    simpl in H. rewrite <-!ren_region_name in H by (done || by apply SortOK_conv). by injection H.
  Qed.

  Lemma ren_var_conv Γ x : SortOK Γ → ren_var (conv Γ) x = ren_var Γ x.
  Proof. intros HS. unfold ren_var. by rewrite lookup_conv_var. Qed.

  Definition ReadsOK (Γ : Ren) (ns : list Name) : Prop := ∀ n, n ∈ ns → sort_of n ≠ 2 → ReadOK Γ n.

  Lemma ren_pos_conv Γ ρ : StackMaps Γ → ReadsOK Γ (pos_names ρ) → ren_pos (conv Γ) (rg_pos fg ρ) = ren_pos Γ ρ.
  Proof. intros HM Hr. unfold ren_pos, rg_pos. simpl. f_equal. apply ren_region_conv; [done|]. apply Hr; [by left|done]. Qed.

  Lemma ren_loc_conv Γ l : StackMaps Γ → ReadsOK Γ (loc_names l) →
    ren_loc (conv Γ) (am_loc fa (rg_loc fg l)) = ren_loc Γ l.
  Proof.
    intros HM Hr. unfold ren_loc, am_loc, rg_loc. simpl. f_equal.
    - apply ren_atom_conv; [done|]. apply Hr; [by left|done].
    - apply ren_pos_conv; [done|]. intros n Hn. apply Hr. by right.
  Qed.

  Lemma ren_lty_conv Γ t : StackMaps Γ → ReadsOK Γ (lty_names t) →
    ren_lty (conv Γ) (am_lty fa (rg_lty fg t)) = ren_lty Γ t.
  Proof. intros HM Hr. unfold ren_lty, am_lty, rg_lty. simpl. by rewrite ren_loc_conv. Qed.

  Lemma ren_le_conv Γ le : StackMaps Γ → ReadsOK Γ (locexpr_names le) →
    ren_le (conv Γ) (am_le fa (rg_le fg le)) = ren_le Γ le.
  Proof.
    intros HM Hr. destruct le as [R τ|l K|t|l K j t]; simpl.
    - f_equal. apply ren_region_conv; [done|]. apply Hr; [by left|done].
    - by rewrite ren_loc_conv.
    - by rewrite ren_lty_conv.
    - rewrite ren_loc_conv, ren_lty_conv; [done|done| |done|]; intros n Hn; apply Hr; apply elem_of_app; by (right + left).
  Qed.

  Lemma ren_val_conv Γ v : StackMaps Γ → ReadsOK Γ (val_names v) →
    ren_val (conv Γ) (am_val fa (rg_val fg v)) = ren_val Γ v.
  Proof. intros HM Hr. destruct v as [x|l]; simpl; [by rewrite ren_var_conv by apply HM|by rewrite ren_loc_conv]. Qed.

  Lemma take_sort n n' sup : sort_of n = sort_of n' → take n sup = take n' sup.
  Proof. intros H. unfold take. destruct sup; [done|]. by rewrite H. Qed.

  (** The binders are aligned with the supply: each atom or region binder
      is sent to the name at its own supply position. *)
  Definition Aligned (bs sup : list Name) : Prop := ∀ k b s, bs !! k = Some b → sup !! k = Some s → sort_of b ≠ 2 → psin b = s.

  Lemma Aligned_cons b bs s sup : Aligned (b :: bs) (s :: sup) ↔ (sort_of b ≠ 2 → psin b = s) ∧ Aligned bs sup.
  Proof.
    split.
    - intros H. split; [by apply (H 0)|]. intros k b' s' Hb Hs. by apply (H (S k)).
    - intros [H0 H] [|k] b' s' Hb Hs; simpl in *; [by injection Hb as <-; injection Hs as <-|by apply (H k)].
  Qed.

  Lemma Aligned_app bs1 bs2 u1 sup : length u1 = length bs1 →
    Aligned (bs1 ++ bs2) (u1 ++ sup) ↔ Aligned bs1 u1 ∧ Aligned bs2 sup.
  Proof.
    intros Hl. split.
    - intros H. split.
      + intros k b s Hb Hs. apply (H k); [by apply lookup_app_l_Some|by apply lookup_app_l_Some].
      + intros k b s Hb Hs. apply (H (length bs1 + k)); [rewrite lookup_app_r by lia; by rewrite Nat.add_sub'|].
        rewrite lookup_app_r by lia. by rewrite Hl, Nat.add_sub'.
    - intros [H1 H2] k b s Hb Hs. destruct (decide (k < length bs1)) as [Hk|Hk].
      + rewrite lookup_app_l in Hb by done. rewrite lookup_app_l in Hs by lia. by apply (H1 k).
      + rewrite lookup_app_r in Hb by lia. rewrite lookup_app_r in Hs by lia. rewrite Hl in Hs. by apply (H2 (k - length bs1)).
  Qed.

  Lemma as_atom_irr n L L' : sort_of n = 0 → as_atom n L = as_atom n L'.
  Proof. by destruct n. Qed.
  Lemma as_region_irr n R R' : sort_of n = 1 → as_region n R = as_region n R'.
  Proof. by destruct n. Qed.

  Lemma Aligned_prefix bs1 bs2 sup : Aligned (bs1 ++ bs2) sup → Aligned bs1 sup.
  Proof. intros H k b s Hb Hs. apply (H k); [by apply lookup_app_l_Some|done]. Qed.

  Lemma Aligned_suffix bs1 bs2 u sup : length u = length bs1 → Aligned (bs1 ++ bs2) (u ++ sup) → Aligned bs2 sup.
  Proof. intros Hl H. by apply (Aligned_app bs1 bs2 u sup Hl) in H as [_ H]. Qed.

  Lemma conv_cons_fst a b Γ : (conv ((a, b) :: Γ)).*1 = (if decide (sort_of a = 2) then a else b) :: (conv Γ).*1.
  Proof. unfold conv. simpl. by destruct (decide _). Qed.

  (** The relation between the two runs at one subterm, with names [ns],
      free names [fv] and binders [bs]. *)
  Definition FR (Γ : Ren) (ns : list Name) (fv : Name → Prop) (bs sup : list Name) : Prop :=
    StackMaps Γ ∧ NoDup (Γ.*2 ++ sup) ∧ (∀ s, s ∈ sup → s ∉ ns) ∧
    (∀ n, fv n → sort_of n ≠ 2 → ReadOK Γ n) ∧ Aligned bs sup.

  Lemma FR_push Γ ns fv bs b s sup ns' (fv' : Name → Prop) bs' :
    FR Γ ns fv (b :: bs) (s :: sup) → sort_of s = sort_of b →
    (∀ n, n ∈ ns' → n ∈ ns) → (∀ n, fv' n → n ∈ ns) → (∀ n, fv' n → n ≠ b → fv n) → Aligned bs' sup →
    FR ((b, s) :: Γ) ns' fv' bs' sup.
  Proof.
    intros ((HS & Hm & Hnd2) & Hnd & Hfr & Hr & Hal) Hs Hns Hfv Hfv' Hal'.
    apply Aligned_cons in Hal as [Hb _]. split_and!.
    - split_and!.
      + apply Forall_cons_2; [simpl; by symmetry|done].
      + intros a c [[= -> ->]|Hin]%elem_of_cons Ha; [by apply Hb|by apply Hm].
      + simpl. apply NoDup_cons. split; [|done]. intros Hin. apply NoDup_app in Hnd as (_ & Hd & _).
        apply (Hd s Hin). by left.
    - simpl. by apply NoDup_move.
    - intros s' Hs' Hin. apply (Hfr s'); [by right|by apply Hns].
    - intros n Hn Hn2. destruct (decide (n = b)) as [->|Hne]; [left; by left|].
      destruct (Hr n (Hfv' n Hn Hne) Hn2) as [Hin|[Hψ Hin]]; [left; by right|right; split; [done|]].
      rewrite conv_cons_fst. intros [Hc|Hc]%elem_of_cons; [|by apply Hin].
      destruct (decide (sort_of b = 2)); [congruence|]. apply (Hfr s); [by left|]. rewrite <-Hc. by apply Hfv.
    - done.
  Qed.

  Lemma FR_drop Γ ns fv bs u sup ns' (fv' : Name → Prop) bs' :
    FR Γ ns fv bs (u ++ sup) → (∀ n, n ∈ ns' → n ∈ ns) → (∀ n, fv' n → fv n) → Aligned bs' sup →
    FR Γ ns' fv' bs' sup.
  Proof.
    intros (HM & Hnd & Hfr & Hr & _) Hns Hfv Hal. split_and!; [done| | | |done].
    - by apply (NoDup_drop_mid _ u).
    - intros s Hs Hin. apply (Hfr s); [apply elem_of_app; by right|by apply Hns].
    - intros n Hn. by apply Hr, Hfv.
  Qed.

  Lemma fr_binders_maps Γ bs sup bs' P sup' :
    fr_binders Γ bs sup = Some (bs', P, sup') → Aligned (bnames bs) sup →
    ∀ a b, (a, b) ∈ P → sort_of a ≠ 2 → psin a = b.
  Proof.
    revert sup bs' P sup'. induction bs as [|[x t] bs IH]; intros sup bs' P sup' H Hal; simpl in H.
    - injection H as <- <- <-. intros a b Hin. by apply elem_of_nil in Hin.
    - destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl in H.
      destruct (take _ sup1) as [[na sup2]|] eqn:E2; [|done]. simpl in H.
      destruct (fr_binders Γ bs sup2) as [[[bs'' P'] sup3]|] eqn:E3; [|done]. simpl in H.
      injection H as <- <- <-. apply take_Some in E1 as [-> _]. apply take_Some in E2 as [-> _].
      rewrite bnames_cons in Hal. simpl in Hal. apply Aligned_cons in Hal as [_ Hal].
      apply Aligned_cons in Hal as [Ha Hal].
      intros a b [Hin|Hin]%elem_of_app Hs; [by apply (IH _ _ _ _ E3 Hal)|].
      apply elem_of_cons in Hin as [[= -> ->]|Hin]; [by apply Ha|]. apply elem_of_list_singleton in Hin.
      injection Hin as -> ->. exfalso. by apply Hs.
  Qed.

  Lemma fr_binders_conv Γ bs sup :
    StackMaps Γ → (∀ b, b ∈ bs → ReadOK Γ (NRegion (pos_region (loc_pos (lty_loc b.2))))) →
    Aligned (bnames bs) sup →
    fr_binders (conv Γ) (am_binder fa <$> (rg_binder fg <$> bs)) sup =
    (λ r : list (Var * LTy) * Ren * list Name, (r.1.1, conv r.1.2, r.2)) <$> fr_binders Γ bs sup.
  Proof.
    intros HM. revert sup. induction bs as [|[x t] bs IH]; intros sup Hr Hal; [done|]. simpl.
    destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl.
    assert (Ht : ∀ L, take (NAtom L) sup1 = take (NAtom (loc_atom (lty_loc t))) sup1) by (intros; by apply take_sort).
    rewrite Ht. destruct (take _ sup1) as [[na sup2]|] eqn:E2; [|done]. simpl.
    apply take_Some in E1 as [-> Hs1]. apply take_Some in E2 as [-> Hs2].
    rewrite bnames_cons in Hal. simpl in Hal. apply Aligned_cons in Hal as [_ Hal].
    apply Aligned_cons in Hal as [Ha Hal]. specialize (Ha ltac:(done)). simpl in Ha.
    rewrite IH; [|intros b Hb; apply Hr; by right|done].
    destruct (fr_binders Γ bs sup2) as [[[bs'' P] sup3]|]; [|done]. simpl.
    rewrite conv_app. unfold conv at 3. simpl. rewrite Ha.
    do 7 f_equal; [by apply as_atom_irr|]. apply ren_pos_conv; [done|]. intros n Hn _.
    apply elem_of_list_singleton in Hn as ->. apply (Hr (x, t)). by left.
  Qed.

  Definition FRe Γ e sup := FR Γ (expr_names e) (λ n, FreeIn n e) (expr_binders e) sup.
  Definition FRp Γ p sup := FR Γ (pat_names p) (λ n, FreeInPat n p) (pat_binders_names p) sup.

  Theorem fr_inv :
    (∀ e Γ sup, FRe Γ e sup → fr (conv Γ) (am_expr fa (rg_expr fg e)) sup = fr Γ e sup) ∧
    (∀ p Γ sup, FRp Γ p sup → fr_pat (conv Γ) (am_pat fa (rg_pat fg p)) sup = fr_pat Γ p sup).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Γ sup, FRe Γ e sup → fr (conv Γ) (am_expr fa (rg_expr fg e)) sup = fr Γ e sup)
      (λ p, ∀ Γ sup, FRp Γ p sup → fr_pat (conv Γ) (am_pat fa (rg_pat fg p)) sup = fr_pat Γ p sup)).
    - intros v Γ sup (HM & _ & _ & Hr & _). simpl. rewrite ren_val_conv; [done|done|]. intros n Hn. by apply Hr.
    - intros f locs args Γ sup (HM & _ & _ & Hr & _). simpl. do 3 f_equal.
      + rewrite <-!list_fmap_compose. apply list_fmap_ext. intros i l Hl. apply ren_loc_conv; [done|].
        intros n Hn. apply Hr. left. apply elem_of_mjoin_fmap. exists l. split; [by eapply elem_of_list_lookup_2|done].
      + rewrite <-!list_fmap_compose. apply list_fmap_ext. intros i w Hw. apply ren_val_conv; [done|].
        intros n Hn. apply Hr. right. apply elem_of_mjoin_fmap. exists w. split; [by eapply elem_of_list_lookup_2|done].
    - intros K l args Γ sup (HM & _ & _ & Hr & _). simpl. do 3 f_equal.
      + apply ren_loc_conv; [done|]. intros n Hn. apply Hr. by left.
      + rewrite <-!list_fmap_compose. apply list_fmap_ext. intros i w Hw. apply ren_val_conv; [done|].
        intros n Hn. apply Hr. right. apply elem_of_mjoin_fmap. exists w. split; [by eapply elem_of_list_lookup_2|done].
    - intros x t e1 e2 IH1 IH2 Γ sup Hfr. simpl.
      destruct (take (NVar x) sup) as [[nx sup1]|] eqn:E1; [|done]. simpl.
      apply take_Some in E1 as [-> Hs1].
      assert (Hal : Aligned (expr_binders e1 ++ expr_binders e2) sup1) by (apply (Aligned_cons (NVar x) _ nx), Hfr).
      assert (Hfr1 : FRe Γ e1 sup1).
      { eapply (FR_drop _ _ _ _ [nx]); [exact Hfr| |simpl; intros n Hn; by right; left|by eapply Aligned_prefix].
        intros n Hn. simpl. set_solver. }
      rewrite (IH1 Γ sup1 Hfr1).
      destruct (fr Γ e1 sup1) as [[e1' sup2]|] eqn:E2; [|done]. simpl.
      destruct (proj1 fr_spec _ _ _ _ _ E2) as (u & -> & Hu & _).
      assert (Hfr2 : FRe ((NVar x, nx) :: Γ) e2 sup2).
      { eapply (FR_drop _ _ _ _ u).
        - eapply (FR_push _ _ _ _ _ _ _ (expr_names e2) (λ n, FreeIn n e2)); [exact Hfr|done| | | |exact Hal].
          + intros n Hn. simpl. set_solver.
          + intros n Hn%(proj1 FreeIn_names). simpl. set_solver.
          + intros n Hn Hne. simpl. by right; right.
        - done.
        - done.
        - eapply Aligned_suffix; [|exact Hal]. by eapply Forall2_length. }
      rewrite <-conv_var, (IH2 _ _ Hfr2).
      destruct (fr _ e2 sup2) as [[e2' sup3]|]; [|done]. simpl. destruct Hfr as (HM & _ & _ & Hr & _).
      rewrite ren_lty_conv; [done|done|]. intros n Hn. apply Hr. by left.
    - intros l le e0 IH Γ sup Hfr. simpl.
      assert (Ht : ∀ L, take (NAtom L) sup = take (NAtom (loc_atom l)) sup) by (intros; by apply take_sort).
      rewrite Ht. destruct (take _ sup) as [[na sup1]|] eqn:E1; [|done]. simpl.
      apply take_Some in E1 as [-> Hs1].
      assert (Hna : NAtom (fa (loc_atom l)) = na) by (apply (proj2 (proj2 (proj2 (proj2 Hfr))) 0 (NAtom (loc_atom l))); done).
      assert (Hfr0 : FRe ((NAtom (loc_atom l), na) :: Γ) e0 sup1).
      { eapply FR_push; [exact Hfr|done| | | |].
        - intros n Hn. simpl. unfold loc_names. set_solver.
        - intros n Hn%(proj1 FreeIn_names). simpl. unfold loc_names. set_solver.
        - intros n Hn Hne. simpl. by right; right.
        - by apply (Aligned_cons (NAtom (loc_atom l)) _ na), Hfr. }
      rewrite Hna, <-(conv_nonvar (NAtom (loc_atom l)) na Γ) by done. rewrite (IH _ _ Hfr0).
      destruct (fr _ e0 sup1) as [[e0' sup2]|]; [|done]. simpl. destruct Hfr as (HM & _ & _ & Hr & _).
      do 3 f_equal.
      + f_equal; [by apply as_atom_irr|]. apply ren_pos_conv; [done|]. intros n Hn.
        apply elem_of_list_singleton in Hn as ->. apply Hr. by left.
      + apply ren_le_conv; [done|]. intros n Hn. apply Hr. by right; left.
    - intros R τ e0 IH Γ sup Hfr. simpl.
      assert (Ht : ∀ R', take (NRegion R') sup = take (NRegion R) sup) by (intros; by apply take_sort).
      rewrite Ht. destruct (take _ sup) as [[nr sup1]|] eqn:E1; [|done]. simpl.
      apply take_Some in E1 as [-> Hs1].
      assert (Hnr : NRegion (fg R) = nr) by (apply (proj2 (proj2 (proj2 (proj2 Hfr))) 0 (NRegion R)); done).
      assert (Hfr0 : FRe ((NRegion R, nr) :: Γ) e0 sup1).
      { eapply FR_push; [exact Hfr|done| | | |].
        - intros n Hn. simpl. set_solver.
        - intros n Hn%(proj1 FreeIn_names). simpl. set_solver.
        - intros n Hn Hne. simpl. done.
        - by apply (Aligned_cons (NRegion R) _ nr), Hfr. }
      rewrite Hnr, <-(conv_nonvar (NRegion R) nr Γ) by done. rewrite (IH _ _ Hfr0).
      destruct (fr _ e0 sup1) as [[e0' sup2]|]; [|done]. simpl. do 3 f_equal. by apply as_region_irr.
    - intros v pats IH Γ sup Hfr. simpl.
      rewrite ren_val_conv; [|apply Hfr|intros n Hn; apply Hfr; by left].
      f_equal. revert sup Hfr. induction IH as [|p ps IHp _ IHps]; intros sup Hfr; [done|]. simpl.
      assert (Hal : Aligned (pat_binders_names p ++ mjoin (List.map pat_binders_names ps)) sup) by apply Hfr.
      assert (Hfrp : FRp Γ p sup).
      { eapply (FR_drop _ _ _ _ []); [exact Hfr| | |by eapply Aligned_prefix].
        - intros n Hn. simpl. set_solver.
        - intros n Hn. simpl. by right; left. }
      rewrite (IHp Γ sup Hfrp). destruct (fr_pat Γ p sup) as [[p' s1]|] eqn:Ep; [|done]. simpl.
      destruct (proj2 fr_spec _ _ _ _ _ Ep) as (u & -> & Hu & _).
      assert (Hfrs : FRe Γ (ECase v ps) s1).
      { eapply (FR_drop _ _ _ _ u); [exact Hfr| | |].
        - intros n Hn. simpl in *. set_solver.
        - intros n [Hn|Hn]; [by left|right; by right].
        - eapply Aligned_suffix; [|exact Hal]. by eapply Forall2_length. }
      rewrite (IHps s1 Hfrs). done.
    - intros K bs e0 IH Γ sup Hfr. simpl. pose proof Hfr as (HM & Hnd & Hfs & Hr & Hal).
      rewrite fr_binders_conv; [|done| |by eapply Aligned_prefix].
      2:{ intros b Hb. apply Hr; [left; by exists b|done]. }
      destruct (fr_binders Γ bs sup) as [[[bs' P] sup1]|] eqn:E1; [|done]. simpl.
      destruct (fr_binders_spec _ _ _ _ _ _ E1) as (u & -> & Hu & Hb' & Hl & HP & _).
      assert (Hnd' : NoDup ((P ++ Γ).*2 ++ sup1)).
      { rewrite fmap_app, HP, binder_pairs_rights, Hb' by done. assert (Hp : (u ++ Γ.*2) ++ sup1 ≡ₚ Γ.*2 ++ u ++ sup1) by solve_Permutation. by rewrite Hp. }
      assert (Hfr0 : FRe (P ++ Γ) e0 sup1).
      { split_and!.
        - split_and!.
          + apply Forall_app. split; [rewrite HP; apply binder_pairs_SortOK|apply HM].
          + intros a b [Hin|Hin]%elem_of_app Ha; [eapply fr_binders_maps; [exact E1|by eapply Aligned_prefix|done|done]|].
            by apply HM.
          + rewrite fmap_app. rewrite fmap_app in Hnd'. by apply NoDup_app in Hnd' as [? _].
        - done.
        - intros s Hs Hin. apply (Hfs s); [apply elem_of_app; by right|]. simpl. apply elem_of_app. by right.
        - intros n Hn Hn2. destruct (decide (n ∈ bnames bs)) as [Hb|Hb].
          { left. rewrite fmap_app. apply elem_of_app. left. rewrite HP, binder_pairs_lefts by done. done. }
          assert (Hp : FreeInPat n (PClause K bs e0)).
          { right. split; [done|]. intros b Hb0. split; intros ->; apply Hb; apply elem_of_mjoin_fmap; exists b;
              (split; [done|set_solver]). }
          destruct (Hr n Hp Hn2) as [Hin|[Hψ Hin]].
          + left. rewrite fmap_app. apply elem_of_app. by right.
          + right. split; [done|]. rewrite conv_app, fmap_app. intros [Hc|Hc]%elem_of_app; [|done].
            apply conv_fst_in in Hc; [|done]. rewrite HP, binder_pairs_rights, Hb' in Hc by done.
            apply (Hfs n); [apply elem_of_app; by left|]. simpl. apply elem_of_app. right. by apply (proj1 FreeIn_names).
        - eapply Aligned_suffix; [|exact Hal]. by eapply Forall2_length. }
      rewrite <-conv_app, (IH _ _ Hfr0). done.
  Qed.

  (** At the root: Freshen of the renamed term is Freshen of the term. *)
  Corollary freshen_inv sup e :
    NoDup sup → (∀ s, s ∈ sup → s ∉ expr_names e) → (∀ n, FreeIn n e → sort_of n ≠ 2 → psin n = n) →
    Aligned (expr_binders e) sup → freshen sup (am_expr fa (rg_expr fg e)) = freshen sup e.
  Proof.
    intros Hnd Hfs Hfix Hal. unfold freshen. rewrite <-(proj1 fr_inv e [] sup); [done|].
    split_and!; [|exact Hnd|done| |done].
    - split_and!; [constructor|intros ? ? []%elem_of_nil|constructor].
    - intros n Hn Hs. right. split; [by apply Hfix|]. intros []%elem_of_nil.
  Qed.
End maps.
