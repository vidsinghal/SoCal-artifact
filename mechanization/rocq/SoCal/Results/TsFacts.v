(** * Names, binders, scope discipline and adequacy of [ts]

    [ts x v y_f act yb e] is the term [osub] computes for D-Let-Val's
    [e₂[x ↦ v₁]] (its first branch, [osub_singleton]): free occurrences of
    [x] become [v], binders of [v]'s variable are renamed to [y_f], nothing
    else changes ([SoCal.ValSubst]). Here, for that exact term:
    - [ts_names]: every name of the result is [e]'s, [v]'s, or [y_f];
      [ts_names_sup]: every atom and region of [e] is the result's;
    - [ts_binders]: the binders are [e]'s, variable binders renamed by
      [tb]; atom and region binders are kept ([ar_tbn], [atoms_of_tbn],
      [regions_of_tbn]);
    - [ts_scope]: scope discipline ([ScopeDisc]) is kept when no atom or
      region binder of [e] is a name of [v];
    - [ts_adq]: adequacy is kept when [v] is adequate;
    - [singly_letval]: global binder uniqueness and scope discipline
      against the declarations and bootstrap data pass from
      [let x : τ̂₁ = v in e₂] to [ts x v y_f true false e₂].
    Variable arguments and shadowing are allowed throughout. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Results.Rename ValSubst Prepare Admission
  Results.Admission Coherent Results.ScopeTransport Results.CallCensus.

Section ts_facts.
  Context (x : Var) (v : Val) (yf : Var).

  (** A binder name after renaming. *)
  Definition tbn (n : Name) : Name := match n with NVar z => NVar (tb v yf z) | n => n end.

  Lemma tbn_sort n : sort_of (tbn n) = sort_of n.
  Proof. by destruct n. Qed.

  Lemma tbn_nonvar n : sort_of n ≠ 2 → tbn n = n.
  Proof. by destruct n. Qed.

  Lemma ar_tbn l : ar (tbn <$> l) = ar l.
  Proof.
    induction l as [|n l IH]; [done|]. cbn [fmap list_fmap]. unfold ar in *. rewrite !filter_cons, tbn_sort.
    destruct (decide (sort_of n ≠ 2)) as [Hs|Hs]; [rewrite (tbn_nonvar n Hs); f_equal|]; done.
  Qed.

  Lemma atoms_of_cons n l : atoms_of (n :: l) = match n with NAtom a => a :: atoms_of l | _ => atoms_of l end.
  Proof. by destruct n. Qed.

  Lemma regions_of_cons n l : regions_of (n :: l) = match n with NRegion r => r :: regions_of l | _ => regions_of l end.
  Proof. by destruct n. Qed.

  Lemma atoms_of_tbn l : atoms_of (tbn <$> l) = atoms_of l.
  Proof.
    induction l as [|n l IH]; [done|]. rewrite fmap_cons, !atoms_of_cons, IH. by destruct n.
  Qed.

  Lemma regions_of_tbn l : regions_of (tbn <$> l) = regions_of l.
  Proof.
    induction l as [|n l IH]; [done|]. rewrite fmap_cons, !regions_of_cons, IH. by destruct n.
  Qed.

  Lemma tval_names act yb w n :
    n ∈ val_names (tval x v yf act yb w) → n ∈ val_names w ∨ n ∈ val_names v ∨ n = NVar yf.
  Proof.
    destruct w as [z|l]; simpl; [|by left].
    destruct (act && bool_decide (z = x)); [by right; left|].
    destruct (yb && is_y v z); simpl; intros Hn%elem_of_list_singleton; [by right; right|left; subst n; by apply elem_of_list_singleton].
  Qed.

  Lemma tval_names_sup act yb w n : n ∈ val_names w → sort_of n ≠ 2 → n ∈ val_names (tval x v yf act yb w).
  Proof. destruct w as [z|l]; simpl; [intros Hn%elem_of_list_singleton Hs; subst n; simpl in Hs; done|done]. Qed.

  Lemma mjoin_fmap_cases {X} (f g : X → list Name) (l : list X) (P : Name → Prop) n :
    (∀ w n, n ∈ g w → n ∈ f w ∨ P n) → n ∈ mjoin (g <$> l) → n ∈ mjoin (f <$> l) ∨ P n.
  Proof.
    intros H (ns & Hn & (w & -> & Hw)%elem_of_list_fmap)%elem_of_list_join. destruct (H w n Hn) as [Hf|Hp]; [left|by right].
    apply elem_of_list_join. exists (f w). split; [done|]. by apply elem_of_list_fmap_1.
  Qed.

  Lemma mjoin_fmap_sup {X} (f g : X → list Name) (l : list X) n :
    (∀ w, n ∈ f w → n ∈ g w) → n ∈ mjoin (f <$> l) → n ∈ mjoin (g <$> l).
  Proof.
    intros H (ns & Hn & (w & -> & Hw)%elem_of_list_fmap)%elem_of_list_join.
    apply elem_of_list_join. exists (g w). split; [by apply H|]. by apply elem_of_list_fmap_1.
  Qed.

  Lemma mjoin_cons_eq {A} (a : list A) (l : list (list A)) : mjoin (a :: l) = a ++ mjoin l.
  Proof. done. Qed.

  Lemma tb_names z n : n = NVar (tb v yf z) → n = NVar z ∨ n = NVar yf.
  Proof. unfold tb. destruct (is_y v z); intros ->; [by right|by left]. Qed.

  Theorem ts_names :
    (∀ e act yb n, n ∈ expr_names (ts x v yf act yb e) → n ∈ expr_names e ∨ n ∈ val_names v ∨ n = NVar yf) ∧
    (∀ p act yb n, n ∈ pat_names (ts_pat x v yf act yb p) → n ∈ pat_names p ∨ n ∈ val_names v ∨ n = NVar yf).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ act yb n, n ∈ expr_names (ts x v yf act yb e) → n ∈ expr_names e ∨ n ∈ val_names v ∨ n = NVar yf)
      (λ p, ∀ act yb n, n ∈ pat_names (ts_pat x v yf act yb p) → n ∈ pat_names p ∨ n ∈ val_names v ∨ n = NVar yf));
      cbn [ts ts_pat expr_names pat_names].
    - intros w act yb n Hn. by apply (tval_names act yb).
    - intros f locs args act yb n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
      apply elem_of_app in Hn as [Hn|Hn]; [left; right; by apply elem_of_app; left|].
      rewrite <-list_fmap_compose in Hn.
      destruct (mjoin_fmap_cases val_names (val_names ∘ tval x v yf act yb) args (λ n, n ∈ val_names v ∨ n = NVar yf) n)
        as [H|H]; [intros w m Hm; by apply (tval_names act yb)|done| |by right].
      left. right. apply elem_of_app. by right.
    - intros K l args act yb n Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; by apply elem_of_app; left|].
      rewrite <-list_fmap_compose in Hn.
      destruct (mjoin_fmap_cases val_names (val_names ∘ tval x v yf act yb) args (λ n, n ∈ val_names v ∨ n = NVar yf) n)
        as [H|H]; [intros w m Hm; by apply (tval_names act yb)|done| |by right].
      left. apply elem_of_app. by right.
    - intros z t e1 e2 IH1 IH2 act yb n Hn. apply elem_of_cons in Hn as [Hn|Hn].
      + destruct (tb_names z n Hn) as [->| ->]; [left; by left|by right; right].
      + apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|]. apply elem_of_app in Hn as [Hn|Hn].
        * destruct (IH1 _ _ n Hn) as [H|H]; [left; set_solver|by right].
        * destruct (IH2 _ _ n Hn) as [H|H]; [left; set_solver|by right].
    - intros l le e IH act yb n Hn. apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|].
      apply elem_of_app in Hn as [Hn|Hn]; [left; set_solver|]. destruct (IH _ _ n Hn) as [H|H]; [left; set_solver|by right].
    - intros R τ e IH act yb n Hn. apply elem_of_cons in Hn as [->|Hn]; [left; by left|].
      destruct (IH _ _ n Hn) as [H|H]; [left; set_solver|by right].
    - intros w pats IH act yb n Hn. apply elem_of_app in Hn as [Hn|Hn].
      + destruct (tval_names act yb w n Hn) as [H|H]; [left; set_solver|by right].
      + apply elem_of_list_join in Hn as (ns & Hn & Hl). apply elem_of_list_In in Hl. rewrite map_map in Hl.
        apply in_map_iff in Hl as (p & <- & Hp). apply elem_of_list_In in Hp.
        rewrite Forall_forall in IH. destruct (IH p Hp _ _ n Hn) as [H|H]; [left|by right]. apply elem_of_app. right.
        apply elem_of_list_join. exists (pat_names p). split; [done|]. apply elem_of_list_In, in_map, elem_of_list_In. done.
    - intros K bs e IH act yb n Hn. apply elem_of_app in Hn as [Hn|Hn].
      + rewrite <-list_fmap_compose in Hn.
        destruct (mjoin_fmap_cases (λ b : Var * LTy, NVar b.1 :: lty_names b.2)
          ((λ b : Var * LTy, NVar b.1 :: lty_names b.2) ∘ (λ b : Var * LTy, (tb v yf b.1, b.2))) bs
          (λ n, n ∈ val_names v ∨ n = NVar yf) n) as [H|H].
        * intros b m Hm. simpl in Hm. apply elem_of_cons in Hm as [Hm|Hm]; [|left; by right].
          destruct (tb_names b.1 m Hm) as [->| ->]; [left; by left|by right; right].
        * done.
        * left. apply elem_of_app. by left.
        * by right.
      + destruct (IH _ _ n Hn) as [H|H]; [left; apply elem_of_app; by right|by right].
  Qed.

  Theorem ts_names_sup :
    (∀ e act yb n, n ∈ expr_names e → sort_of n ≠ 2 → n ∈ expr_names (ts x v yf act yb e)) ∧
    (∀ p act yb n, n ∈ pat_names p → sort_of n ≠ 2 → n ∈ pat_names (ts_pat x v yf act yb p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ act yb n, n ∈ expr_names e → sort_of n ≠ 2 → n ∈ expr_names (ts x v yf act yb e))
      (λ p, ∀ act yb n, n ∈ pat_names p → sort_of n ≠ 2 → n ∈ pat_names (ts_pat x v yf act yb p)));
      cbn [ts ts_pat expr_names pat_names].
    - intros w act yb n Hn Hs. by apply tval_names_sup.
    - intros f locs args act yb n Hn Hs. apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_cons. right.
      apply elem_of_app in Hn as [Hn|Hn]; [apply elem_of_app; by left|]. apply elem_of_app. right.
      rewrite <-list_fmap_compose. revert Hn. apply mjoin_fmap_sup. intros w Hw. by apply tval_names_sup.
    - intros K l args act yb n Hn Hs.
      apply elem_of_app in Hn as [Hn|Hn]; [apply elem_of_app; by left|]. apply elem_of_app. right.
      rewrite <-list_fmap_compose. revert Hn. apply mjoin_fmap_sup. intros w Hw. by apply tval_names_sup.
    - intros z t e1 e2 IH1 IH2 act yb n Hn Hs. apply elem_of_cons in Hn as [->|Hn]; [done|]. apply elem_of_cons. right.
      apply elem_of_app in Hn as [Hn|Hn]; [apply elem_of_app; by left|]. apply elem_of_app. right.
      apply elem_of_app in Hn as [Hn|Hn]; apply elem_of_app; [left; by apply IH1|right; by apply IH2].
    - intros l le e IH act yb n Hn Hs. apply elem_of_app in Hn as [Hn|Hn]; [apply elem_of_app; by left|].
      apply elem_of_app. right. apply elem_of_app in Hn as [Hn|Hn]; apply elem_of_app; [by left|right; by apply IH].
    - intros R τ e IH act yb n Hn Hs. apply elem_of_cons in Hn as [->|Hn]; [by left|]. right. by apply IH.
    - intros w pats IH act yb n Hn Hs. apply elem_of_app in Hn as [Hn|Hn]; [apply elem_of_app; left; by apply tval_names_sup|].
      apply elem_of_app. right. apply elem_of_list_join in Hn as (ns & Hn & Hl). apply elem_of_list_In in Hl.
      apply in_map_iff in Hl as (p & <- & Hp). apply elem_of_list_In in Hp. rewrite Forall_forall in IH.
      apply elem_of_list_join. exists (pat_names (ts_pat x v yf act yb p)). split; [by apply IH|].
      apply elem_of_list_In. rewrite map_map. apply in_map_iff. exists p. split; [done|]. by apply elem_of_list_In.
    - intros K bs e IH act yb n Hn Hs. apply elem_of_app in Hn as [Hn|Hn].
      + apply elem_of_app. left. rewrite <-list_fmap_compose. revert Hn. apply mjoin_fmap_sup.
        intros b Hb. simpl in *. apply elem_of_cons in Hb as [->|Hb]; [done|]. by right.
      + apply elem_of_app. right. by apply IH.
  Qed.

  Theorem ts_binders :
    (∀ e act yb, expr_binders (ts x v yf act yb e) = tbn <$> expr_binders e) ∧
    (∀ p act yb, pat_binders_names (ts_pat x v yf act yb p) = tbn <$> pat_binders_names p).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ act yb, expr_binders (ts x v yf act yb e) = tbn <$> expr_binders e)
      (λ p, ∀ act yb, pat_binders_names (ts_pat x v yf act yb p) = tbn <$> pat_binders_names p));
      cbn [ts ts_pat expr_binders pat_binders_names]; try done.
    - intros z t e1 e2 IH1 IH2 act yb. rewrite IH1, IH2. by rewrite fmap_cons, fmap_app.
    - intros l le e IH act yb. by rewrite IH.
    - intros R τ e IH act yb. by rewrite IH.
    - intros w pats IH act yb. induction IH as [|p ps Hp Hps IHps]; [done|]. simpl. rewrite fmap_app, Hp.
      f_equal. exact IHps.
    - intros K bs e IH act yb. rewrite IH, fmap_app. f_equal. clear. induction bs as [|b bs IHb]; [done|].
      rewrite !fmap_cons, !mjoin_cons_eq, fmap_app, IHb. done.
  Qed.

  (** An atom or region absent from [e] and [v] is absent from the result. *)
  Lemma ts_avoid n act yb e : sort_of n ≠ 2 → n ∉ expr_names e → n ∉ val_names v → n ∉ expr_names (ts x v yf act yb e).
  Proof. intros Hs He Hv Hn. destruct (proj1 ts_names e act yb n Hn) as [H|[H| ->]]; [done|done|done]. Qed.

  Lemma ts_pat_avoid n act yb p : sort_of n ≠ 2 → n ∉ pat_names p → n ∉ val_names v → n ∉ pat_names (ts_pat x v yf act yb p).
  Proof. intros Hs He Hv Hn. destruct (proj2 ts_names p act yb n Hn) as [H|[H| ->]]; [done|done|done]. Qed.

  Lemma tval_avoid n act yb w : sort_of n ≠ 2 → n ∉ val_names w → n ∉ val_names v → n ∉ val_names (tval x v yf act yb w).
  Proof. intros Hs He Hv Hn. destruct (tval_names act yb w n Hn) as [H|[H| ->]]; [done|done|done]. Qed.

  Lemma ar_ts_binders act yb e : ar (expr_binders (ts x v yf act yb e)) = ar (expr_binders e).
  Proof. by rewrite (proj1 ts_binders), ar_tbn. Qed.

  Lemma ar_ts_pat_binders act yb p : ar (pat_binders_names (ts_pat x v yf act yb p)) = ar (pat_binders_names p).
  Proof. by rewrite (proj2 ts_binders), ar_tbn. Qed.

  Lemma map_ts_pat_lookup act yb pats i p' :
    List.map (ts_pat x v yf act yb) pats !! i = Some p' → ∃ p, pats !! i = Some p ∧ p' = ts_pat x v yf act yb p.
  Proof.
    revert i. induction pats as [|q ps IHq]; intros [|i] Hi; simpl in Hi; try done.
    - injection Hi as <-. by exists q.
    - by apply IHq.
  Qed.

  (** Scope discipline is kept when no atom or region binder of [e] is a
      name of [v]. *)
  Theorem ts_scope :
    (∀ e act yb, ScopeDisc e → (∀ n, n ∈ ar (expr_binders e) → n ∉ val_names v) → ScopeDisc (ts x v yf act yb e)) ∧
    (∀ p act yb, ScopeDiscPat p → (∀ n, n ∈ ar (pat_binders_names p) → n ∉ val_names v) →
       ScopeDiscPat (ts_pat x v yf act yb p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ act yb, ScopeDisc e → (∀ n, n ∈ ar (expr_binders e) → n ∉ val_names v) → ScopeDisc (ts x v yf act yb e))
      (λ p, ∀ act yb, ScopeDiscPat p → (∀ n, n ∈ ar (pat_binders_names p) → n ∉ val_names v) →
         ScopeDiscPat (ts_pat x v yf act yb p))); try done.
    - intros z t e1 e2 IH1 IH2 act yb (H1 & H2 & H12 & H21) HY. cbn [ts ScopeDisc]. rewrite !ar_ts_binders.
      assert (HY1 : ∀ n, n ∈ ar (expr_binders e1) → n ∉ val_names v).
      { intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?]. apply elem_of_ar. split; [right; set_solver|done]. }
      assert (HY2 : ∀ n, n ∈ ar (expr_binders e2) → n ∉ val_names v).
      { intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?]. apply elem_of_ar. split; [right; set_solver|done]. }
      split_and!.
      + by apply IH1.
      + by apply IH2.
      + intros n Hn. destruct (H12 n Hn) as [Ht He]. split; [done|].
        pose proof Hn as [_ Hs]%elem_of_ar. apply ts_avoid; [done|done|by apply HY1].
      + intros n Hn. destruct (H21 n Hn) as [Ht He]. split; [done|].
        pose proof Hn as [_ Hs]%elem_of_ar. apply ts_avoid; [done|done|by apply HY2].
    - intros l le e IH act yb (H0 & Hown & Hin) HY. cbn [ts ScopeDisc]. rewrite ar_ts_binders.
      split_and!; [|done|done]. apply IH; [done|]. intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?].
      apply elem_of_ar. split; [by right|done].
    - intros R τ e IH act yb (H0 & Hin) HY. cbn [ts ScopeDisc]. rewrite ar_ts_binders.
      split; [|done]. apply IH; [done|]. intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?].
      apply elem_of_ar. split; [by right|done].
    - intros w pats IH act yb Hsd HY. pose proof Hsd as (Hall & Hv & Hq).
      change (ts x v yf act yb (ECase w pats)) with (ECase (tval x v yf act yb w) (List.map (ts_pat x v yf act yb) pats)).
      cbn [ScopeDisc].
      assert (HYp : ∀ i p, pats !! i = Some p → ∀ n, n ∈ ar (pat_binders_names p) → n ∉ val_names v).
      { intros i p Hi n Hn. apply HY. apply elem_of_ar in Hn as [Hn Hs]. apply elem_of_ar. split; [|done]. cbn [expr_binders].
        apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
        apply elem_of_list_In, in_map, elem_of_list_In. by eapply elem_of_list_lookup_2. }
      split_and!.
      + assert (Hc : ∀ i p', List.map (ts_pat x v yf act yb) pats !! i = Some p' → ScopeDiscPat p').
        { intros i p' Hi. destruct (map_ts_pat_lookup act yb pats i p' Hi) as (p & Hp & ->). rewrite Forall_lookup in IH.
          apply (IH i p Hp act yb (scope_case_pat w pats i p Hsd Hp) (HYp i p Hp)). }
        clear - Hc. induction (List.map (ts_pat x v yf act yb) pats) as [|p' ps IHps]; [done|]. split; [by apply (Hc 0)|].
        apply IHps. intros i q Hi. by apply (Hc (Datatypes.S i)).
      + intros i p' Hi n Hn. destruct (map_ts_pat_lookup act yb pats i p' Hi) as (p & Hp & ->).
        rewrite ar_ts_pat_binders in Hn. pose proof Hn as [_ Hs]%elem_of_ar.
        apply tval_avoid; [done|by apply (Hv i p Hp n Hn)|by apply (HYp i p Hp n Hn)].
      + intros i j p' q' Hi Hj Hij n Hn. destruct (map_ts_pat_lookup act yb pats i p' Hi) as (p & Hp & ->).
        destruct (map_ts_pat_lookup act yb pats j q' Hj) as (q & Hq' & ->).
        rewrite ar_ts_pat_binders in Hn. pose proof Hn as [_ Hs]%elem_of_ar.
        apply ts_pat_avoid; [done|by apply (Hq i j p q Hp Hq' Hij n Hn)|by apply (HYp i p Hp n Hn)].
    - intros K bs e IH act yb (H0 & Hbs & Hdis) HY. cbn [ts_pat ScopeDiscPat]. rewrite ar_ts_binders.
      assert (HYe : ∀ n, n ∈ ar (expr_binders e) → n ∉ val_names v).
      { intros n Hn. apply HY. apply elem_of_ar in Hn as [? ?]. apply elem_of_ar. split; [|done].
        cbn [pat_binders_names]. apply elem_of_app. by right. }
      split_and!.
      + by apply IH.
      + intros n Hn b' (b & -> & Hb)%elem_of_list_fmap. by apply (Hbs n Hn b).
      + intros i j b' c' Hi Hj Hij. rewrite list_lookup_fmap in Hi, Hj.
        destruct (bs !! i) as [b|] eqn:Ei, (bs !! j) as [c|] eqn:Ej; try done. injection Hi as <-. injection Hj as <-.
        by apply (Hdis i j b c).
  Qed.

  (** Adequacy is kept when [v] is adequate. *)
  Lemma LocAdq_insert DD Θ R τ l : Θ !! R = None → LocAdq DD Θ l → LocAdq DD (<[R := τ]> Θ) l.
  Proof.
    intros HR (τ' & Hl & Hd). exists τ'. split; [|done]. rewrite lookup_insert_ne; [done|]. intros ->. congruence.
  Qed.

  Lemma ValAdq_insert DD Θ R τ w : Θ !! R = None → ValAdq DD Θ w → ValAdq DD (<[R := τ]> Θ) w.
  Proof. destruct w; simpl; [done|]. by apply LocAdq_insert. Qed.

  Lemma tval_adq DD Θ act yb w : ValAdq DD Θ v → ValAdq DD Θ w → ValAdq DD Θ (tval x v yf act yb w).
  Proof.
    intros Hv Hw. destruct w as [z|l]; simpl; [|done].
    destruct (act && bool_decide (z = x)); [done|]. by destruct (yb && is_y v z).
  Qed.

  Theorem ts_adq DD :
    (∀ e act yb Θ, ValAdq DD Θ v → ExprAdq DD Θ e → ExprAdq DD Θ (ts x v yf act yb e)) ∧
    (∀ p act yb Θ, ValAdq DD Θ v → PatAdq DD Θ p → PatAdq DD Θ (ts_pat x v yf act yb p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ act yb Θ, ValAdq DD Θ v → ExprAdq DD Θ e → ExprAdq DD Θ (ts x v yf act yb e))
      (λ p, ∀ act yb Θ, ValAdq DD Θ v → PatAdq DD Θ p → PatAdq DD Θ (ts_pat x v yf act yb p)));
      cbn [ts ts_pat ExprAdq PatAdq].
    - intros w act yb Θ Hv Hw. by apply tval_adq.
    - intros f locs args act yb Θ Hv [Hl Ha]. split; [done|]. apply Forall_fmap, (Forall_impl _ _ _ Ha).
      intros w Hw. by apply tval_adq.
    - intros K l args act yb Θ Hv [Hl Ha]. split; [done|]. apply Forall_fmap, (Forall_impl _ _ _ Ha).
      intros w Hw. by apply tval_adq.
    - intros z t e1 e2 IH1 IH2 act yb Θ Hv (Ht & H1 & H2). split_and!; [done|by apply IH1|by apply IH2].
    - intros l le e IH act yb Θ Hv (Hl & Hle & He). split_and!; [done|done|by apply IH].
    - intros R τ e IH act yb Θ Hv (HR & Hd & He). split_and!; [done|done|]. apply IH; [|done].
      by apply ValAdq_insert.
    - intros w pats IH act yb Θ Hv [Hw Hps]. split; [by apply tval_adq|].
      clear Hw. induction IH as [|p ps Hp Hps' IHps]; [done|]. destruct Hps as [Hp0 Hps]. simpl. split.
      + by apply Hp.
      + by apply IHps.
    - intros K bs e IH act yb Θ Hv [Hbs He]. split; [|by apply IH].
      apply Forall_fmap, (Forall_impl _ _ _ Hbs). intros b Hb. done.
  Qed.
End ts_facts.

Lemma quant_names_sort ts n : n ∈ quant_names ts → sort_of n ≠ 2.
Proof. unfold quant_names. intros [(q & -> & _)%elem_of_list_fmap|(q & -> & _)%elem_of_list_fmap]%elem_of_app; done. Qed.

(** rp:singly at D-Let-Val: global binder uniqueness and scope discipline
    pass from [let x : τ̂₁ = v in e₂] to the exact reduct
    [ts x v y_f true false e₂]. Its atom and region binders are [e₂]'s, and
    its names are [e₂]'s, [v]'s and the variable [y_f]. *)
Theorem singly_letval z t v e2 yf FD Lb Rb :
  SinglyBoundAgainst (ELet z t (EVal v) e2) FD Lb Rb → SinglyBoundAgainst (ts z v yf true false e2) FD Lb Rb.
Proof.
  intros Hsb. pose proof (SinglyBound_ScopeDisc_main _ _ _ _ Hsb) as Hsd. destruct Hsb as (Ha & Hr & Hm & Hd).
  cbn [ScopeDisc] in Hsd. destruct Hsd as (_ & H2 & _ & H21).
  assert (HS : ScopeDisc (ts z v yf true false e2)).
  { apply (proj1 (ts_scope z v yf)); [done|]. intros n Hn. exact (proj2 (H21 n Hn)). }
  assert (Hnames : ∀ n, n ∈ expr_names e2 ∨ n ∈ val_names v → n ∈ expr_names (ELet z t (EVal v) e2)).
  { intros n [Hn|Hn]; cbn [expr_names]; set_solver. }
  split_and!.
  - unfold sb_atoms in *. rewrite (proj1 (ts_binders z v yf)), atoms_of_tbn. cbn [expr_binders] in Ha.
    rewrite atoms_of_cons, app_nil_l in Ha. exact Ha.
  - unfold sb_regions in *. rewrite (proj1 (ts_binders z v yf)), regions_of_tbn. cbn [expr_binders] in Hr.
    rewrite regions_of_cons, app_nil_l in Hr. exact Hr.
  - by apply ScopeDisc_MainScope_main.
  - intros i fd Hfd. destruct (Hd i fd Hfd) as [Hq Hb]. split.
    + intros n Hn. destruct (Hq n Hn) as [Hne Hoth]. split; [|done].
      apply ts_avoid; [by apply (quant_names_sort (fd_scheme fd))|intros H; apply Hne, Hnames; by left|
        intros H; apply Hne, Hnames; by right].
    + intros n bd o Hs. destruct (Hb n bd o Hs) as (H1 & H2' & Hne & Hoth). split_and!; [done|done|]. split; [|done].
      apply ts_avoid; [exact (proj2 (proj1 sites_binders _ _ _ _ Hs))|intros H; apply Hne, Hnames; by left|
        intros H; apply Hne, Hnames; by right].
Qed.
