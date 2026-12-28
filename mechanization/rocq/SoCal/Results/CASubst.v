(** * Capture-avoiding substitution: facts

    - [csub_spec]: [csub θ e] is a capture-avoiding substitution of [θ]
      into [e] ([CaSubst]), for every finite [e] and [θ].
    - [casub_unique]: all results of [CaSubst θ e] are α-equivalent; so
      [csub] is determined up to α-equivalence by the specification, and
      any admissible supply gives an α-equivalent result
      ([csub_with_alpha]).
    - [vsub_casub]: under [NoCapture], [vsub θ e] is itself a result of
      [CaSubst θ e]; hence α-equivalent to [csub θ e] ([vsub_csub_alpha]).
      Agreement is up to α-equivalence, not syntactic: [csub] freshens
      every binder.
    - [csub_FreeIn]: a name is free in [csub θ e] exactly when it is free
      in [e] and not a substituted variable, or is a name of a value
      substituted for a free variable of [e]; [casub_FreeIn] transfers it
      to every result.
    - [csub_calls]: calls are unchanged. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Results.Rename Subst Results.Subst CASubst.

(** ** The supply *)

Lemma pick_sort n avoid : sort_of (pick n avoid) = sort_of n.
Proof. by destruct n. Qed.

Lemma pick_fresh n avoid : pick n avoid ∉ avoid.
Proof. destruct n; simpl; [apply fresh_atom_exists|apply fresh_region_exists|apply fresh_var_exists]. Qed.

Lemma gen_supply_spec avoid tmpl :
  SameSorts (gen_supply avoid tmpl) tmpl ∧ NoDup (gen_supply avoid tmpl) ∧
  ∀ n, n ∈ gen_supply avoid tmpl → n ∉ avoid.
Proof.
  induction tmpl as [|m tmpl (IH1 & IH2 & IH3)]; simpl.
  - split_and!; [constructor|constructor|set_solver].
  - split_and!.
    + constructor; [apply pick_sort|done].
    + constructor; [|done]. intros Hin. apply (pick_fresh m (avoid ++ gen_supply avoid tmpl)). set_solver.
    + intros n [->|Hn]%elem_of_cons; [|by apply IH3]. intros Hin.
      apply (pick_fresh m (avoid ++ gen_supply avoid tmpl)). set_solver.
Qed.

Definition csub_supply (θ : gmap Var Val) (e : Expr) : list Name := gen_supply (csub_avoid θ e) (expr_binders e).

Lemma csub_freshen θ e : ∃ e1, freshen (csub_supply θ e) e = Some e1 ∧ csub θ e = vsub θ e1.
Proof.
  destruct (proj2 (freshen_defined (csub_supply θ e) e) (proj1 (gen_supply_spec _ _))) as [e1 He1].
  exists e1. split; [done|]. unfold csub. fold (csub_supply θ e). by rewrite He1.
Qed.

(** ** Names under a binder stack *)

Lemma alpha_name_bound Γ n1 n2 : alpha_name Γ n1 n2 → n1 ∈ Γ.*1 → n2 ∈ Γ.*2.
Proof.
  induction Γ as [|[a b] Γ IH]; simpl; [set_solver|]. destruct (decide (a = n1)) as [->|Hne].
  - intros ->. intros _. by left.
  - intros [Hb H] [->|Hin]%elem_of_cons; [done|]. right. by apply IH.
Qed.

Lemma alpha_name_free Γ n1 n2 : alpha_name Γ n1 n2 → n1 ∉ Γ.*1 → n2 = n1 ∧ n1 ∉ Γ.*2.
Proof.
  induction Γ as [|[a b] Γ IH]; simpl; [intros -> _; set_solver|]. destruct (decide (a = n1)) as [->|Hne]; [set_solver|].
  intros [Hb H] Hn. destruct (IH H ltac:(set_solver)) as [-> Hn2]. split; [done|]. set_solver.
Qed.

Definition IdStack (Γ : Ren) : Prop := Forall (λ ab : Name * Name, ab.1 = ab.2) Γ.

Lemma alpha_name_id Γ n : IdStack Γ → alpha_name Γ n n.
Proof.
  induction 1 as [|[a b] Γ Hab _ IH]; simpl in *; [done|]. subst b. destruct (decide (a = n)); [done|]. by split.
Qed.

Lemma alpha_pos_id Γ ρ : IdStack Γ → alpha_pos Γ ρ ρ.
Proof. intros H. split; [by apply alpha_name_id|done]. Qed.
Lemma alpha_loc_id Γ l : IdStack Γ → alpha_loc Γ l l.
Proof. intros H. split; [by apply alpha_name_id|by apply alpha_pos_id]. Qed.
Lemma alpha_lty_id Γ t : IdStack Γ → alpha_lty Γ t t.
Proof. intros H. split; [done|by apply alpha_loc_id]. Qed.
Lemma alpha_le_id Γ le : IdStack Γ → alpha_le Γ le le.
Proof.
  intros H. destruct le; simpl; [split; [by apply alpha_name_id|done]|split; [by apply alpha_loc_id|done]
    |by apply alpha_lty_id|split_and!; [by apply alpha_loc_id|done|done|by apply alpha_lty_id]].
Qed.

Lemma binder_pairs_id bs : IdStack (binder_pairs bs bs).
Proof.
  induction bs as [|[x t] bs IH]; simpl; [constructor|]. apply Forall_app. split; [done|]. repeat constructor.
Qed.

Lemma IdStack_app Γ1 Γ2 : IdStack Γ1 → IdStack Γ2 → IdStack (Γ1 ++ Γ2).
Proof. apply Forall_app_2. Qed.

Lemma IdStack_rights Γ : IdStack Γ → Γ.*2 = Γ.*1.
Proof. induction 1 as [|[a b] Γ Hab _ IH]; [done|]. rewrite !fmap_cons, IH. simpl in *. by rewrite Hab. Qed.

Lemma binder_pairs_vars bs bs' x : length bs = length bs' → NVar x ∈ (binder_pairs bs bs').*1 ↔ x ∈ bs.*1.
Proof.
  intros Hl. rewrite binder_pairs_lefts by done. unfold bnames. rewrite elem_of_mjoin_fmap, elem_of_list_fmap.
  split.
  - intros (b & Hb & Hn). exists b. split; [|done]. set_solver.
  - intros (b & -> & Hb). exists b. split; [done|]. set_solver.
Qed.

(** ** [csub] meets the specification *)

(** The names [ns] are no variable of [dom θ] and no name of [θ]'s values. *)
Definition Avoids (θ : gmap Var Val) (ns : list Name) : Prop :=
  ∀ n, n ∈ ns → (∀ x, n = NVar x → θ !! x = None) ∧ ∀ y v, θ !! y = Some v → n ∉ val_names v.

Lemma Avoids_sub θ ns ns' : Avoids θ ns → (∀ n, n ∈ ns' → n ∈ ns) → Avoids θ ns'.
Proof. intros H Hs n Hn. by apply H, Hs. Qed.

Lemma foldr_delete_notin (θ : gmap Var Val) xs : (∀ x, x ∈ xs → θ !! x = None) → foldr delete θ xs = θ.
Proof. induction xs as [|x xs IH]; simpl; [done|]. intros H. rewrite IH by set_solver. apply delete_notin. set_solver. Qed.

Lemma csv_alpha θ Γ v1 v2 : alpha_val Γ v1 v2 → Avoids θ Γ.*2 → csv Γ θ v1 (sv θ v2).
Proof.
  intros Ha Hav. destruct v1 as [x1|l1], v2 as [x2|l2]; simpl in *; try done.
  destruct (decide (NVar x1 ∈ Γ.*1)) as [Hin|Hout].
  - pose proof (alpha_name_bound _ _ _ Ha Hin) as Hr. by rewrite (proj1 (Hav _ Hr) x2 eq_refl).
  - destruct (alpha_name_free _ _ _ Ha Hout) as [[= ->] Hr]. destruct (θ !! x1) as [v|] eqn:E; simpl; [|done].
    split; [done|]. intros n Hn Hn'. by apply (proj2 (Hav n Hn') x1 v E).
Qed.

Lemma csv_alpha_list θ Γ vs1 vs2 : Forall2 (alpha_val Γ) vs1 vs2 → Avoids θ Γ.*2 → Forall2 (csv Γ θ) vs1 (sv θ <$> vs2).
Proof. intros HF Hav. apply Forall2_fmap_r. eapply Forall2_impl; [exact HF|]. intros. by apply csv_alpha. Qed.

Theorem alpha_vsub_casub :
  (∀ e1 Γ e2 θ, alpha Γ e1 e2 → Avoids θ (Γ.*2 ++ expr_binders e2) → casub Γ θ e1 (vsub θ e2)) ∧
  (∀ p1 Γ p2 θ, alpha_pat Γ p1 p2 → Avoids θ (Γ.*2 ++ pat_binders_names p2) → casub_pat Γ θ p1 (vsub_pat θ p2)).
Proof.
  apply (Expr_mutind
    (λ e1, ∀ Γ e2 θ, alpha Γ e1 e2 → Avoids θ (Γ.*2 ++ expr_binders e2) → casub Γ θ e1 (vsub θ e2))
    (λ p1, ∀ Γ p2 θ, alpha_pat Γ p1 p2 → Avoids θ (Γ.*2 ++ pat_binders_names p2) → casub_pat Γ θ p1 (vsub_pat θ p2))).
  - intros v Γ [] θ H Hav; simpl in *; try done. apply csv_alpha; [done|]. eapply Avoids_sub; [done|set_solver].
  - intros f locs args Γ [] θ H Hav; simpl in *; try done. destruct H as (-> & H1 & H2). split_and!; [done|done|].
    apply csv_alpha_list; [done|]. eapply Avoids_sub; [done|set_solver].
  - intros K l args Γ [] θ H Hav; simpl in *; try done. destruct H as (-> & H1 & H2). split_and!; [done|done|].
    apply csv_alpha_list; [done|]. eapply Avoids_sub; [done|set_solver].
  - intros x t e1 e2 IH1 IH2 Γ [] θ H Hav; simpl in *; try done. destruct H as (Ht & H1 & H2).
    rewrite (delete_notin θ x0) by (apply (proj1 (Hav (NVar x0) ltac:(set_solver)) x0 eq_refl)).
    split_and!; [done|apply IH1; [done|]; eapply Avoids_sub; [done|set_solver]|].
    apply (IH2 ((NVar x, NVar x0) :: Γ)); [done|]. eapply Avoids_sub; [done|]. simpl. set_solver.
  - intros l le e IH Γ [] θ H Hav; simpl in *; try done. destruct H as (H1 & H2 & H3). split_and!; [done|done|].
    apply (IH ((NAtom _, NAtom _) :: Γ)); [done|]. eapply Avoids_sub; [done|]. simpl. set_solver.
  - intros R τ e IH Γ [] θ H Hav; simpl in *; try done. destruct H as (-> & H). split; [done|].
    apply (IH ((NRegion _, NRegion _) :: Γ)); [done|]. eapply Avoids_sub; [done|]. simpl. set_solver.
  - intros v pats IH Γ [] θ H Hav; simpl in *; try done. destruct H as [Hv H]. split.
    + apply csv_alpha; [done|]. eapply Avoids_sub; [done|set_solver].
    + assert (Hav' : Avoids θ (Γ.*2 ++ mjoin (List.map pat_binders_names pats0))) by (eapply Avoids_sub; [done|set_solver]).
      clear Hav. revert pats0 H Hav'. induction IH as [|p ps IHp _ IHps]; intros [|p' ps'] H Hav; simpl in *; try done.
      destruct H as [Hp Hps]. split.
      * apply IHp; [done|]. eapply Avoids_sub; [done|set_solver].
      * apply IHps; [done|]. eapply Avoids_sub; [done|set_solver].
  - intros K bs e IH Γ [K' bs' e'] θ H Hav. simpl in *. destruct H as (-> & HF & H).
    rewrite foldr_delete_notin.
    2:{ intros y Hy. apply (proj1 (Hav (NVar y) ltac:(apply elem_of_app; right; apply elem_of_app; left;
          apply elem_of_list_fmap in Hy as (b & -> & Hb); apply elem_of_mjoin_fmap; exists b; set_solver)) y eq_refl). }
    split_and!; [done|done|]. apply IH; [done|]. eapply Avoids_sub; [done|].
    pose proof (Forall2_length _ _ _ HF) as Hl. intros n. rewrite fmap_app, elem_of_app, binder_pairs_rights by done.
    unfold bnames. set_solver.
Qed.

(** Substituting into a fresh α-variant: any supply that is
    duplicate-free and avoids [e]'s names, [dom θ] and [θ]'s values gives
    a capture-avoiding substitution. *)
Theorem csub_with_spec θ e sup e1 :
  freshen sup e = Some e1 → NoDup sup → (∀ n, n ∈ sup → n ∉ csub_avoid θ e) → CaSubst θ e (vsub θ e1).
Proof.
  intros Hf Hnd Hav. apply (proj1 alpha_vsub_casub).
  - apply (freshen_alpha sup); [done|done|]. intros n Hn Hs. apply (Hav n Hs). unfold csub_avoid. set_solver.
  - rewrite (freshen_binders _ _ _ Hf). simpl. intros n Hn. split.
    + intros x ->. destruct (θ !! x) eqn:E; [|done]. exfalso. apply (Hav _ Hn). unfold csub_avoid.
      apply elem_of_app. right. apply elem_of_app. left. apply elem_of_list_fmap. exists x. split; [done|].
      apply elem_of_list_fmap. exists (x, v). split; [done|]. by apply elem_of_map_to_list.
    + intros y v Hy Hv. apply (Hav _ Hn). unfold csub_avoid. apply elem_of_app. right. apply elem_of_app. right.
      apply elem_of_mjoin_fmap. exists v. split; [|done]. apply elem_of_list_fmap. exists (y, v). split; [done|].
      by apply elem_of_map_to_list.
Qed.

(** Existence, on every finite term and substitution: [csub] is total,
    and its result is a capture-avoiding substitution. *)
Theorem csub_spec θ e : CaSubst θ e (csub θ e).
Proof.
  destruct (csub_freshen θ e) as (e1 & He1 & ->). destruct (gen_supply_spec (csub_avoid θ e) (expr_binders e)) as (_ & Hnd & Hav).
  by apply (csub_with_spec θ e (csub_supply θ e)).
Qed.

(** ** Uniqueness up to α-equivalence *)

Definition zipr (Γ1 Γ2 : Ren) : Ren := zip Γ1.*2 Γ2.*2.

Lemma zip_app' {A B} (l1 l2 : list A) (k1 k2 : list B) :
  length l1 = length k1 → zip (l1 ++ l2) (k1 ++ k2) = zip l1 k1 ++ zip l2 k2.
Proof. apply zip_with_app. Qed.

Lemma alpha_name_compose Γ1 Γ2 n n1 n2 :
  Γ1.*1 = Γ2.*1 → alpha_name Γ1 n n1 → alpha_name Γ2 n n2 → alpha_name (zipr Γ1 Γ2) n1 n2.
Proof.
  revert Γ2. induction Γ1 as [|[a b1] Γ1 IH]; intros [|[a' b2] Γ2] Hl H1 H2; simpl in *; try done.
  - by subst.
  - injection Hl as <- Hl. unfold zipr in *. simpl. destruct (decide (a = n)) as [->|Hne].
    + subst. by rewrite decide_True.
    + destruct H1 as [Hb1 H1], H2 as [Hb2 H2]. rewrite decide_False by done. split; [done|]. by apply IH.
Qed.

Lemma alpha_name_free_both Γ1 Γ2 n : n ∉ Γ1.*2 → n ∉ Γ2.*2 → length Γ1 = length Γ2 → alpha_name (zipr Γ1 Γ2) n n.
Proof.
  revert Γ2. induction Γ1 as [|[a b1] Γ1 IH]; intros [|[a' b2] Γ2] H1 H2 Hl; simpl in *; try done; try lia.
  unfold zipr in *. simpl. rewrite decide_False by set_solver. split; [set_solver|]. apply IH; set_solver || lia.
Qed.

Lemma lefts_length (Γ1 Γ2 : Ren) : Γ1.*1 = Γ2.*1 → length Γ1 = length Γ2.
Proof. intros H. rewrite <-(length_fmap (@fst Name Name) Γ1), <-(length_fmap (@fst Name Name) Γ2). by rewrite H. Qed.

Lemma alpha_val_free_both Γ1 Γ2 v : (∀ n, n ∈ val_names v → n ∉ Γ1.*2) → (∀ n, n ∈ val_names v → n ∉ Γ2.*2) →
  length Γ1 = length Γ2 → alpha_val (zipr Γ1 Γ2) v v.
Proof.
  intros H1 H2 Hl. destruct v as [x|l]; simpl in *.
  - apply alpha_name_free_both; [apply H1|apply H2|done]; set_solver.
  - unfold loc_names, pos_names in *. split; [apply alpha_name_free_both; [apply H1|apply H2|done]; set_solver|].
    split; [apply alpha_name_free_both; [apply H1|apply H2|done]; set_solver|done].
Qed.

Lemma alpha_val_compose Γ1 Γ2 v v1 v2 : Γ1.*1 = Γ2.*1 → alpha_val Γ1 v v1 → alpha_val Γ2 v v2 → alpha_val (zipr Γ1 Γ2) v1 v2.
Proof.
  intros Hl. destruct v as [x|l], v1 as [x1|l1], v2 as [x2|l2]; simpl; try done; [apply alpha_name_compose; done|].
  intros (Ha1 & Hr1 & Hp1) (Ha2 & Hr2 & Hp2). split; [by eapply alpha_name_compose|].
  split; [by eapply alpha_name_compose|congruence].
Qed.

Lemma alpha_loc_compose Γ1 Γ2 l l1 l2 : Γ1.*1 = Γ2.*1 → alpha_loc Γ1 l l1 → alpha_loc Γ2 l l2 → alpha_loc (zipr Γ1 Γ2) l1 l2.
Proof. intros Hl H1 H2. exact (alpha_val_compose Γ1 Γ2 (VLoc l) (VLoc l1) (VLoc l2) Hl H1 H2). Qed.

Lemma alpha_pos_compose Γ1 Γ2 ρ ρ1 ρ2 : Γ1.*1 = Γ2.*1 → alpha_pos Γ1 ρ ρ1 → alpha_pos Γ2 ρ ρ2 → alpha_pos (zipr Γ1 Γ2) ρ1 ρ2.
Proof. intros Hl [H1 P1] [H2 P2]. split; [by eapply alpha_name_compose|congruence]. Qed.

Lemma alpha_lty_compose Γ1 Γ2 t t1 t2 : Γ1.*1 = Γ2.*1 → alpha_lty Γ1 t t1 → alpha_lty Γ2 t t2 → alpha_lty (zipr Γ1 Γ2) t1 t2.
Proof. intros Hl [T1 H1] [T2 H2]. split; [congruence|by eapply alpha_loc_compose]. Qed.

Lemma alpha_le_compose Γ1 Γ2 le le1 le2 : Γ1.*1 = Γ2.*1 → alpha_le Γ1 le le1 → alpha_le Γ2 le le2 → alpha_le (zipr Γ1 Γ2) le1 le2.
Proof.
  intros Hl. destruct le, le1, le2; simpl; try done.
  - intros [H1 <-] [H2 <-]. split; [by eapply alpha_name_compose|done].
  - intros [H1 <-] [H2 <-]. split; [by eapply alpha_loc_compose|done].
  - apply alpha_lty_compose, Hl.
  - intros (H1 & <- & <- & T1) (H2 & <- & <- & T2). split_and!; [by eapply alpha_loc_compose|done|done|by eapply alpha_lty_compose].
Qed.

Lemma csv_compose Γ1 Γ2 θ v v1 v2 : Γ1.*1 = Γ2.*1 → csv Γ1 θ v v1 → csv Γ2 θ v v2 → alpha_val (zipr Γ1 Γ2) v1 v2.
Proof.
  intros Hl H1 H2. destruct v as [x|l]; cbn [csv] in H1, H2; [|exact (alpha_val_compose _ _ (VLoc l) _ _ Hl H1 H2)].
  rewrite <-Hl in H2. destruct (decide (NVar x ∈ Γ1.*1)); [exact (alpha_val_compose _ _ _ _ _ Hl H1 H2)|].
  destruct (θ !! x) as [v|]; [|exact (alpha_val_compose _ _ _ _ _ Hl H1 H2)].
  destruct H1 as [-> H1], H2 as [-> H2]. apply alpha_val_free_both; [done|done|by apply lefts_length].
Qed.

Lemma binder_pairs_lefts_eq bs bs1 bs2 : length bs = length bs1 → length bs = length bs2 →
  (binder_pairs bs bs1).*1 = (binder_pairs bs bs2).*1.
Proof.
  revert bs1 bs2. induction bs as [|[x t] bs IH]; intros [|[x1 t1] bs1] [|[x2 t2] bs2] H1 H2; simpl in *; try done; try lia.
  rewrite !fmap_app, (IH bs1 bs2) by lia. done.
Qed.

Lemma binder_pairs_zipr bs bs1 bs2 : length bs = length bs1 → length bs = length bs2 →
  zipr (binder_pairs bs bs1) (binder_pairs bs bs2) = binder_pairs bs1 bs2.
Proof.
  revert bs1 bs2. induction bs as [|[x t] bs IH]; intros [|[x1 t1] bs1] [|[x2 t2] bs2] H1 H2; simpl in *; try done; try lia.
  unfold zipr in *. rewrite !fmap_app, zip_app'.
  - rewrite IH by lia. done.
  - rewrite !length_fmap. apply lefts_length. apply binder_pairs_lefts_eq; lia.
Qed.

Lemma zipr_app P1 P2 Γ1 Γ2 : length P1 = length P2 → zipr (P1 ++ Γ1) (P2 ++ Γ2) = zipr P1 P2 ++ zipr Γ1 Γ2.
Proof. intros Hl. unfold zipr. rewrite !fmap_app, zip_app'; [done|]. by rewrite !length_fmap. Qed.

Theorem casub_compose :
  (∀ e Γ1 Γ2 θ e1 e2, Γ1.*1 = Γ2.*1 → casub Γ1 θ e e1 → casub Γ2 θ e e2 → alpha (zipr Γ1 Γ2) e1 e2) ∧
  (∀ p Γ1 Γ2 θ p1 p2, Γ1.*1 = Γ2.*1 → casub_pat Γ1 θ p p1 → casub_pat Γ2 θ p p2 → alpha_pat (zipr Γ1 Γ2) p1 p2).
Proof.
  apply (Expr_mutind
    (λ e, ∀ Γ1 Γ2 θ e1 e2, Γ1.*1 = Γ2.*1 → casub Γ1 θ e e1 → casub Γ2 θ e e2 → alpha (zipr Γ1 Γ2) e1 e2)
    (λ p, ∀ Γ1 Γ2 θ p1 p2, Γ1.*1 = Γ2.*1 → casub_pat Γ1 θ p p1 → casub_pat Γ2 θ p p2 → alpha_pat (zipr Γ1 Γ2) p1 p2)).
  - intros v Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done. by eapply csv_compose.
  - intros f locs args Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done.
    destruct H1 as (<- & L1 & A1), H2 as (<- & L2 & A2). split_and!; [done| |].
    + clear -L1 L2 Hl. revert locs0 locs1 L1 L2. induction locs as [|l ls IH]; intros [|l1 ls1] [|l2 ls2] L1 L2;
        inversion L1; inversion L2; subst; constructor; [by eapply alpha_loc_compose|by apply IH].
    + clear -A1 A2 Hl. revert args0 args1 A1 A2. induction args as [|a as' IH]; intros [|a1 as1] [|a2 as2] A1 A2;
        inversion A1; inversion A2; subst; constructor; [by eapply csv_compose|by apply IH].
  - intros K l args Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done.
    destruct H1 as (<- & L1 & A1), H2 as (<- & L2 & A2). split_and!; [done|by eapply alpha_loc_compose|].
    clear -A1 A2 Hl. revert args0 args1 A1 A2. induction args as [|a as' IH]; intros [|a1 as1] [|a2 as2] A1 A2;
      inversion A1; inversion A2; subst; constructor; [by eapply csv_compose|by apply IH].
  - intros x t e1 e2 IH1 IH2 Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done.
    destruct H1 as (T1 & A1 & B1), H2 as (T2 & A2 & B2). split_and!; [by eapply alpha_lty_compose|by eapply IH1|].
    apply (IH2 ((NVar x, NVar x0) :: Γ1) ((NVar x, NVar x1) :: Γ2) θ); [simpl; by f_equal|done|done].
  - intros l le e IH Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done.
    destruct H1 as (P1 & L1 & B1), H2 as (P2 & L2 & B2). split_and!; [by eapply alpha_pos_compose|by eapply alpha_le_compose|].
    refine (IH _ _ θ _ _ _ B1 B2). simpl. by f_equal.
  - intros R τ e IH Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done.
    destruct H1 as (<- & B1), H2 as (<- & B2). split; [done|].
    refine (IH _ _ θ _ _ _ B1 B2). simpl. by f_equal.
  - intros v pats IH Γ1 Γ2 θ [] [] Hl H1 H2; simpl in *; try done.
    destruct H1 as [V1 P1], H2 as [V2 P2]. split; [by eapply csv_compose|].
    revert pats0 pats1 P1 P2. induction IH as [|p ps IHp _ IHps]; intros [|p1 ps1] [|p2 ps2] P1 P2; simpl in *; try done.
    destruct P1 as [Q1 R1], P2 as [Q2 R2]. split; [by eapply IHp|by apply IHps].
  - intros K bs e IH Γ1 Γ2 θ [K1 bs1 e1] [K2 bs2 e2] Hl (<- & F1 & B1) (<- & F2 & B2). simpl.
    pose proof (Forall2_length _ _ _ F1) as L1. pose proof (Forall2_length _ _ _ F2) as L2.
    split_and!; [done| |].
    + clear -F1 F2 Hl. revert bs1 bs2 F1 F2. induction bs as [|b bs IH]; intros [|b1 bs1] [|b2 bs2] F1 F2;
        inversion F1 as [|? ? ? ? [T1 Q1]]; inversion F2 as [|? ? ? ? [T2 Q2]]; subst; constructor; [|by apply IH].
      split; [congruence|by eapply alpha_pos_compose].
    + rewrite <-(binder_pairs_zipr bs bs1 bs2) by done. rewrite <-zipr_app.
      * apply (IH _ _ θ); [|done|done]. rewrite !fmap_app, (binder_pairs_lefts_eq bs bs1 bs2) by done. by rewrite Hl.
      * apply lefts_length. by apply binder_pairs_lefts_eq.
Qed.

(** All results of a capture-avoiding substitution are α-equivalent. *)
Theorem casub_unique θ e e1 e2 : CaSubst θ e e1 → CaSubst θ e e2 → alpha [] e1 e2.
Proof. intros H1 H2. by apply (proj1 casub_compose e [] [] θ). Qed.

(** Any two admissible supplies give α-equivalent results. *)
Corollary csub_with_alpha θ e sup1 sup2 e1 e2 :
  freshen sup1 e = Some e1 → NoDup sup1 → (∀ n, n ∈ sup1 → n ∉ csub_avoid θ e) →
  freshen sup2 e = Some e2 → NoDup sup2 → (∀ n, n ∈ sup2 → n ∉ csub_avoid θ e) →
  alpha [] (vsub θ e1) (vsub θ e2).
Proof. intros. eapply casub_unique; by eapply csub_with_spec. Qed.

(** ** Agreement with [vsub] *)

(** Under the identity stack, [vsub] (which drops bound variables from
    [θ] as it passes their binders) meets the specification when no
    binder names a name of a substituted value. *)
Theorem vsub_casub_id :
  (∀ e Γ θ θ', IdStack Γ → (∀ x, θ' !! x = if decide (NVar x ∈ Γ.*1) then None else θ !! x) →
     (∀ n, n ∈ Γ.*2 → ∀ y v, θ !! y = Some v → n ∉ val_names v) → NoCapture θ e → casub Γ θ e (vsub θ' e)) ∧
  (∀ p Γ θ θ', IdStack Γ → (∀ x, θ' !! x = if decide (NVar x ∈ Γ.*1) then None else θ !! x) →
     (∀ n, n ∈ Γ.*2 → ∀ y v, θ !! y = Some v → n ∉ val_names v) →
     (∀ n, n ∈ pat_binders_names p → ∀ y v, θ !! y = Some v → n ∉ val_names v) → casub_pat Γ θ p (vsub_pat θ' p)).
Proof.
  assert (Hv : ∀ Γ θ θ' w, IdStack Γ → (∀ x, θ' !! x = if decide (NVar x ∈ Γ.*1) then None else θ !! x) →
     (∀ n, n ∈ Γ.*2 → ∀ y v, θ !! y = Some v → n ∉ val_names v) → csv Γ θ w (sv θ' w)).
  { intros Γ θ θ' [x|l] HI Hθ HG; simpl; [|by apply alpha_loc_id]. rewrite Hθ.
    destruct (decide (NVar x ∈ Γ.*1)); simpl; [by apply alpha_name_id|].
    destruct (θ !! x) as [v|] eqn:E; simpl; [|by apply alpha_name_id]. split; [done|]. intros m Hm Hm'. by apply (HG m Hm' x v E). }
  assert (Hvs : ∀ Γ θ θ' ws, IdStack Γ → (∀ x, θ' !! x = if decide (NVar x ∈ Γ.*1) then None else θ !! x) →
     (∀ n, n ∈ Γ.*2 → ∀ y v, θ !! y = Some v → n ∉ val_names v) → Forall2 (csv Γ θ) ws (sv θ' <$> ws)).
  { intros. apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros. by apply Hv. }
  apply (Expr_mutind
    (λ e, ∀ Γ θ θ', IdStack Γ → (∀ x, θ' !! x = if decide (NVar x ∈ Γ.*1) then None else θ !! x) →
       (∀ n, n ∈ Γ.*2 → ∀ y v, θ !! y = Some v → n ∉ val_names v) → NoCapture θ e → casub Γ θ e (vsub θ' e))
    (λ p, ∀ Γ θ θ', IdStack Γ → (∀ x, θ' !! x = if decide (NVar x ∈ Γ.*1) then None else θ !! x) →
       (∀ n, n ∈ Γ.*2 → ∀ y v, θ !! y = Some v → n ∉ val_names v) →
       (∀ n, n ∈ pat_binders_names p → ∀ y v, θ !! y = Some v → n ∉ val_names v) → casub_pat Γ θ p (vsub_pat θ' p)));
    unfold NoCapture; simpl.
  - intros w Γ θ θ' HI Hθ HG _. by apply Hv.
  - intros f locs args Γ θ θ' HI Hθ HG _. split_and!; [done| |by apply Hvs].
    apply Forall_Forall2_diag, Forall_forall. intros. by apply alpha_loc_id.
  - intros K l args Γ θ θ' HI Hθ HG _. split_and!; [done|by apply alpha_loc_id|by apply Hvs].
  - intros x t e1 e2 IH1 IH2 Γ θ θ' HI Hθ HG Hc. split_and!; [by apply alpha_lty_id| |].
    + apply IH1; try done. intros n Hn. apply Hc. set_solver.
    + apply IH2.
      * by constructor.
      * intros y. simpl. destruct (decide (NVar x = NVar y)) as [[= ->]|Hne].
        -- rewrite lookup_delete. rewrite decide_True; [done|]. by left.
        -- rewrite lookup_delete_ne by congruence. rewrite Hθ.
           assert (Heq : NVar y ∈ NVar x :: Γ.*1 ↔ NVar y ∈ Γ.*1)
             by (rewrite elem_of_cons; split; [intros [H|H]; [congruence|done]|by right]).
           destruct (decide (NVar y ∈ Γ.*1)) as [H1|H1];
             [rewrite decide_True by (by apply Heq)|rewrite decide_False by (by rewrite Heq)]; done.
      * intros n Hn. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [apply Hc; set_solver|by apply HG].
      * intros n Hn. apply Hc. set_solver.
  - intros l le e IH Γ θ θ' HI Hθ HG Hc. split_and!; [by apply alpha_pos_id|by apply alpha_le_id|].
    apply IH.
    + by constructor.
    + intros y. simpl. rewrite Hθ.
      assert (Heq : NVar y ∈ NAtom (loc_atom l) :: Γ.*1 ↔ NVar y ∈ Γ.*1)
        by (rewrite elem_of_cons; split; [intros [H|H]; [discriminate|done]|by right]).
      destruct (decide (NVar y ∈ Γ.*1)) as [H1|H1];
        [rewrite decide_True by (by apply Heq)|rewrite decide_False by (by rewrite Heq)]; done.
    + intros n Hn. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [apply Hc; set_solver|by apply HG].
    + intros n Hn. apply Hc. set_solver.
  - intros R τ e IH Γ θ θ' HI Hθ HG Hc. split; [done|]. apply IH.
    + by constructor.
    + intros y. simpl. rewrite Hθ.
      assert (Heq : NVar y ∈ NRegion R :: Γ.*1 ↔ NVar y ∈ Γ.*1)
        by (rewrite elem_of_cons; split; [intros [H|H]; [discriminate|done]|by right]).
      destruct (decide (NVar y ∈ Γ.*1)) as [H1|H1];
        [rewrite decide_True by (by apply Heq)|rewrite decide_False by (by rewrite Heq)]; done.
    + intros n Hn. simpl in Hn. apply elem_of_cons in Hn as [->|Hn]; [apply Hc; set_solver|by apply HG].
    + intros n Hn. apply Hc. set_solver.
  - intros w pats IH Γ θ θ' HI Hθ HG Hc. split; [by apply Hv|].
    assert (Hc' : ∀ p, p ∈ pats → ∀ n, n ∈ pat_binders_names p → ∀ y v, θ !! y = Some v → n ∉ val_names v).
    { intros p Hp n Hn. apply Hc. apply elem_of_list_join. exists (pat_binders_names p). split; [done|].
      apply elem_of_list_In, in_map_iff. exists p. split; [done|by apply elem_of_list_In]. }
    clear Hc. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. split.
    + apply IHp; try done. apply Hc'. by left.
    + apply IHps. intros p' Hp'. apply Hc'. by right.
  - intros K bs e IH Γ θ θ' HI Hθ HG Hc. split_and!; [done| |].
    + apply Forall_Forall2_diag, Forall_forall. intros b _. split; [done|by apply alpha_pos_id].
    + apply IH.
      * apply IdStack_app; [apply binder_pairs_id|done].
      * intros y. rewrite lookup_foldr_delete, Hθ.
        assert (Heq : NVar y ∈ (binder_pairs bs bs ++ Γ).*1 ↔ y ∈ bs.*1 ∨ NVar y ∈ Γ.*1)
          by (rewrite fmap_app, elem_of_app, binder_pairs_vars by done; done).
        destruct (decide (y ∈ bs.*1)) as [H1|H1]; [rewrite decide_True by (apply Heq; by left); done|].
        destruct (decide (NVar y ∈ Γ.*1)) as [H2|H2]; [rewrite decide_True by (apply Heq; by right); done|].
        rewrite decide_False by (rewrite Heq; tauto). done.
      * intros n Hn. rewrite fmap_app, elem_of_app, binder_pairs_rights in Hn by done. destruct Hn as [Hn|Hn]; [|by apply HG].
        apply Hc. apply elem_of_app. by left.
      * intros n Hn. apply Hc. apply elem_of_app. by right.
Qed.

(** [vsub θ e] is a capture-avoiding substitution when no binder of [e]
    names a name of a substituted value. *)
Theorem vsub_casub θ e : NoCapture θ e → CaSubst θ e (vsub θ e).
Proof.
  intros Hc. apply (proj1 vsub_casub_id e [] θ θ).
  - by apply Forall_nil.
  - intros x. rewrite decide_False; [done|]. simpl. apply not_elem_of_nil.
  - intros n Hn. simpl in Hn. by apply not_elem_of_nil in Hn.
  - done.
Qed.

(** So under [NoCapture], [vsub] and [csub] agree up to α-equivalence. *)
Corollary vsub_csub_alpha θ e : NoCapture θ e → alpha [] (vsub θ e) (csub θ e).
Proof. intros Hc. apply (casub_unique θ e); [by apply vsub_casub|apply csub_spec]. Qed.

(** ** Free occurrences *)

Lemma sv_names_ds θ w n :
  n ∈ val_names (sv θ w) →
  (n ∈ val_names w ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ NVar x ∈ val_names w ∧ n ∈ val_names v.
Proof.
  destruct w as [y|l]; simpl.
  - destruct (θ !! y) as [v|] eqn:E; simpl.
    + intros Hn. right. exists y, v. split_and!; [done|set_solver|done].
    + intros ->%elem_of_list_singleton. left. split; [set_solver|]. by intros x [= <-].
  - intros Hn. left. split; [done|]. intros x ->. by apply loc_names_no_var in Hn.
Qed.

(** A free occurrence of the result is an unsubstituted free occurrence of
    [e], or a name of a value substituted for a free variable of [e]. *)
Theorem vsub_FreeIn_ds :
  (∀ e θ n, FreeIn n (vsub θ e) →
     (FreeIn n e ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v) ∧
  (∀ p θ n, FreeInPat n (vsub_pat θ p) →
     (FreeInPat n p ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeInPat (NVar x) p ∧ n ∈ val_names v).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θ n, FreeIn n (vsub θ e) →
       (FreeIn n e ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v)
    (λ p, ∀ θ n, FreeInPat n (vsub_pat θ p) →
       (FreeInPat n p ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeInPat (NVar x) p ∧ n ∈ val_names v)).
  - intros w θ n H. simpl in *. destruct (sv_names_ds θ w n H) as [[? ?]|(x & v & ? & ? & ?)]; [by left|right; eauto].
  - intros f locs args θ n [H|H]; simpl in *.
    + left. split; [by left|]. intros x ->. by apply locs_names_no_var in H.
    + rewrite elem_of_mjoin_fmap in H. destruct H as (w' & (w & -> & Hw)%elem_of_list_fmap & Hn).
      destruct (sv_names_ds θ w n Hn) as [[Hn' Hx]|(x & v & Hx & Hxw & Hv)].
      * left. split; [right; apply elem_of_mjoin_fmap; eauto|done].
      * right. exists x, v. split_and!; [done| |done]. right. apply elem_of_mjoin_fmap. eauto.
  - intros K l args θ n [H|H]; simpl in *.
    + left. split; [by left|]. intros x ->. by apply loc_names_no_var in H.
    + rewrite elem_of_mjoin_fmap in H. destruct H as (w' & (w & -> & Hw)%elem_of_list_fmap & Hn).
      destruct (sv_names_ds θ w n Hn) as [[Hn' Hx]|(x & v & Hx & Hxw & Hv)].
      * left. split; [right; apply elem_of_mjoin_fmap; eauto|done].
      * right. exists x, v. split_and!; [done| |done]. right. apply elem_of_mjoin_fmap. eauto.
  - intros x t e1 e2 IH1 IH2 θ n H. simpl in *. destruct H as [H|[H|[H Hne]]].
    + left. split; [by left|]. intros y ->. by apply lty_names_no_var in H.
    + destruct (IH1 θ n H) as [[? ?]|(y & v & ? & ? & ?)]; [left; split; [by right; left|done]|right; exists y, v; split_and!; auto].
    + destruct (IH2 (delete x θ) n H) as [[Hf Hx]|(y & v & Hy & ? & ?)].
      * left. split; [by right; right|]. intros y ->. rewrite <-(lookup_delete_ne θ x y) by congruence. by apply Hx.
      * right. exists y, v. apply lookup_delete_Some in Hy as [Hyx Hy]. split_and!; [done| |done].
        right; right. split; [done|congruence].
  - intros l le e IH θ n H. simpl in *. destruct H as [H|[H|[H Hne]]].
    + left. split; [by left|]. by intros y ->.
    + left. split; [by right; left|]. intros y ->. by apply locexpr_names_no_var in H.
    + destruct (IH θ n H) as [[? ?]|(y & v & ? & ? & ?)]; [left; split; [by right; right|done]|].
      right. exists y, v. split_and!; [done| |done]. right; right. split; [done|congruence].
  - intros R τ e IH θ n [H Hne]. simpl in *. destruct (IH θ n H) as [[? ?]|(y & v & ? & ? & ?)]; [by left|].
    right. exists y, v. split_and!; [done|done|congruence|done].
  - intros w pats IH θ n H. simpl in *. destruct H as [H|H].
    + destruct (sv_names_ds θ w n H) as [[? ?]|(x & v & ? & ? & ?)]; [left; split; [by left|done]|right; exists x, v; split_and!; auto].
    + induction IH as [|p ps IHp _ IHps]; simpl in *; [done|]. destruct H as [H|H].
      * destruct (IHp θ n H) as [[? ?]|(x & v & ? & ? & ?)]; [left; split; [right; by left|done]|right; exists x, v; split_and!; auto].
      * destruct (IHps H) as [[[?|?] ?]|(x & v & ? & [?|?] & ?)].
        -- left. split; [by left|done].
        -- left. split; [right; by right|done].
        -- right. exists x, v. split_and!; [done|by left|done].
        -- right. exists x, v. split_and!; [done|right; by right|done].
  - intros K bs e IH θ n H. simpl in *. destruct H as [H|[H Hnb]].
    + left. split; [by left|]. intros y ->. destruct H as (b & _ & ?). discriminate.
    + destruct (IH _ n H) as [[Hf Hx]|(y & v & Hy & ? & ?)].
      * left. split; [right; by split|]. intros y ->. specialize (Hx y eq_refl). rewrite lookup_foldr_delete in Hx.
        destruct (decide (y ∈ bs.*1)) as [Hin|]; [|done]. exfalso. apply elem_of_list_fmap in Hin as (b & -> & Hb).
        by destruct (Hnb b Hb).
      * rewrite lookup_foldr_delete in Hy. destruct (decide (y ∈ bs.*1)) as [|Hyn]; [done|].
        right. exists y, v. split_and!; [done| |done]. right. split; [done|]. intros b Hb.
        split; [intros [= ->]; apply Hyn; apply elem_of_list_fmap; by exists b|done].
Qed.

Lemma csub_NoCapture θ e e1 : freshen (csub_supply θ e) e = Some e1 → NoCapture θ e1.
Proof.
  intros He1 n Hn y v Hy Hv. rewrite (freshen_binders _ _ _ He1) in Hn.
  destruct (gen_supply_spec (csub_avoid θ e) (expr_binders e)) as (_ & _ & Hav). apply (Hav n Hn).
  unfold csub_avoid. apply elem_of_app. right. apply elem_of_app. right. apply elem_of_mjoin_fmap. exists v.
  split; [|done]. apply elem_of_list_fmap. exists (y, v). split; [done|]. by apply elem_of_map_to_list.
Qed.

(** The free occurrences of [csub θ e]: exactly the unsubstituted free
    occurrences of [e] and the names of the values substituted for free
    variables of [e]. *)
Theorem csub_FreeIn θ e n :
  FreeIn n (csub θ e) ↔
  (FreeIn n e ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v.
Proof.
  destruct (csub_freshen θ e) as (e1 & He1 & ->).
  destruct (gen_supply_spec (csub_avoid θ e) (expr_binders e)) as (_ & Hnd & Hav).
  assert (Hav' : ∀ m, m ∈ expr_names e → m ∉ csub_supply θ e).
  { intros m Hm Hs. apply (Hav m Hs). unfold csub_avoid. apply elem_of_app. by left. }
  pose proof (λ m, freshen_free _ _ _ m He1 Hnd Hav') as Hfree.
  pose proof (csub_NoCapture θ e e1 He1) as Hc. split.
  - intros H. destruct (proj1 vsub_FreeIn_ds e1 θ n H) as [[Hf Hx]|(x & v & Hx & Hf & Hv)].
    + left. split; [by apply Hfree|done].
    + right. exists x, v. split_and!; [done|by apply Hfree|done].
  - intros [[Hf Hx]|(x & v & Hx & Hf & Hv)].
    + apply (proj1 vsub_FreeIn_b); [by apply Hfree|done].
    + apply (proj1 vsub_FreeIn_a e1 θ x v n); [done|done|by apply Hfree|done].
Qed.

(** And of every result of the specification. *)
Corollary casub_FreeIn θ e e' n :
  CaSubst θ e e' →
  (FreeIn n e' ↔
   (FreeIn n e ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v).
Proof.
  intros H. rewrite <-csub_FreeIn. pose proof (casub_unique _ _ _ _ H (csub_spec θ e)) as Ha. split; intros Hf.
  - by destruct (proj1 alpha_FreeIn _ [] _ n Ha Hf) as (n2 & ? & ->).
  - apply (proj1 alpha_sym) in Ha. by destruct (proj1 alpha_FreeIn _ [] _ n Ha Hf) as (n2 & ? & ->).
Qed.

(** ** Calls *)

Theorem alpha_calls :
  (∀ e Γ e', alpha Γ e e' → expr_calls e' = expr_calls e) ∧ (∀ p Γ p', alpha_pat Γ p p' → pat_calls p' = pat_calls p).
Proof.
  apply (Expr_mutind (λ e, ∀ Γ e', alpha Γ e e' → expr_calls e' = expr_calls e)
    (λ p, ∀ Γ p', alpha_pat Γ p p' → pat_calls p' = pat_calls p)); simpl.
  - intros v Γ [] H; done.
  - intros f locs args Γ [] H; try done. by destruct H as [-> _].
  - intros K l args Γ [] H; done.
  - intros x t e1 e2 IH1 IH2 Γ [] H; try done. destruct H as (_ & H1 & H2). simpl. by rewrite (IH1 _ _ H1), (IH2 _ _ H2).
  - intros l le e IH Γ [] H; try done. destruct H as (_ & _ & H). simpl. by rewrite (IH _ _ H).
  - intros R τ e IH Γ [] H; try done. destruct H as (_ & H). simpl. by rewrite (IH _ _ H).
  - intros v pats IH Γ [] H; try done. destruct H as [_ H]. simpl. revert pats0 H.
    induction IH as [|p ps IHp _ IHps]; intros [|p' ps'] H; simpl in *; try done.
    destruct H as [Hp Hps]. by rewrite (IHp _ _ Hp), (IHps _ Hps).
  - intros K bs e IH Γ [K' bs' e'] (_ & _ & H). simpl. by rewrite (IH _ _ H).
Qed.

Theorem csub_calls θ e : expr_calls (csub θ e) = expr_calls e.
Proof.
  destruct (csub_freshen θ e) as (e1 & He1 & ->). rewrite (proj2 (proj1 vsub_binders_calls e1 θ)).
  destruct (gen_supply_spec (csub_avoid θ e) (expr_binders e)) as (_ & Hnd & Hav).
  apply (proj1 alpha_calls e []). apply (freshen_alpha _ _ _ He1 Hnd). intros m Hm Hs. apply (Hav m Hs).
  unfold csub_avoid. apply elem_of_app. by left.
Qed.

Corollary casub_calls θ e e' : CaSubst θ e e' → expr_calls e' = expr_calls e.
Proof.
  intros H. rewrite <-(csub_calls θ e). apply (proj1 alpha_calls (csub θ e) []).
  apply (proj1 alpha_sym (e') []). exact (casub_unique _ _ _ _ H (csub_spec θ e)).
Qed.

(** ** The representative avoiding ambient names *)

Definition csub_avoiding_supply (extra : list Name) (θ : gmap Var Val) (e : Expr) : list Name :=
  gen_supply (csub_avoid θ e ++ extra) (expr_binders e).

Lemma csub_avoiding_freshen extra θ e :
  ∃ e1, freshen (csub_avoiding_supply extra θ e) e = Some e1 ∧ csub_avoiding extra θ e = vsub θ e1.
Proof.
  destruct (proj2 (freshen_defined (csub_avoiding_supply extra θ e) e) (proj1 (gen_supply_spec _ _))) as [e1 He1].
  exists e1. split; [done|]. unfold csub_avoiding. fold (csub_avoiding_supply extra θ e). by rewrite He1.
Qed.

(** It is a capture-avoiding substitution, α-equivalent to [csub]'s. *)
Theorem csub_avoiding_spec extra θ e : CaSubst θ e (csub_avoiding extra θ e).
Proof.
  destruct (csub_avoiding_freshen extra θ e) as (e1 & He1 & ->).
  destruct (gen_supply_spec (csub_avoid θ e ++ extra) (expr_binders e)) as (_ & Hnd & Hav).
  apply (csub_with_spec θ e (csub_avoiding_supply extra θ e)); [done|done|]. intros n Hn Hin. apply (Hav n Hn). set_solver.
Qed.

Corollary csub_avoiding_alpha extra θ e : alpha [] (csub_avoiding extra θ e) (csub θ e).
Proof. apply (casub_unique θ e); [apply csub_avoiding_spec|apply csub_spec]. Qed.

(** Its binders are distinct and avoid the ambient names, the term's names,
    [dom θ] and [θ]'s values. *)
Theorem csub_avoiding_binders extra θ e :
  NoDup (expr_binders (csub_avoiding extra θ e)) ∧
  ∀ n, n ∈ expr_binders (csub_avoiding extra θ e) → n ∉ extra ∧ n ∉ csub_avoid θ e.
Proof.
  destruct (csub_avoiding_freshen extra θ e) as (e1 & He1 & ->).
  rewrite (proj1 (proj1 vsub_binders_calls e1 θ)), (freshen_binders _ _ _ He1).
  destruct (gen_supply_spec (csub_avoid θ e ++ extra) (expr_binders e)) as (_ & Hnd & Hav).
  split; [done|]. intros n Hn. split; intros Hin; apply (Hav n Hn); set_solver.
Qed.

Corollary csub_avoiding_FreeIn extra θ e n :
  FreeIn n (csub_avoiding extra θ e) ↔
  (FreeIn n e ∧ ∀ x, n = NVar x → θ !! x = None) ∨ ∃ x v, θ !! x = Some v ∧ FreeIn (NVar x) e ∧ n ∈ val_names v.
Proof. apply casub_FreeIn, csub_avoiding_spec. Qed.

Corollary csub_avoiding_calls extra θ e : expr_calls (csub_avoiding extra θ e) = expr_calls e.
Proof. apply (casub_calls θ), csub_avoiding_spec. Qed.

(** ** α-equivalence as def:value-subst defines it

    def:value-subst defines [e ≡α e'] as: [e'] is a capture-avoiding
    instance of [e] under the empty substitution. That is [CaSubst ∅], and
    it is [alpha []]: with no substituted variable, [csv] is [alpha_val].
    So [casub_unique] reads, in the definition's terms, that any two
    results are α-equivalent ([casub_unique_empty]). *)

Lemma csv_empty Γ v1 v2 : csv Γ ∅ v1 v2 ↔ alpha_val Γ v1 v2.
Proof. destruct v1 as [x|l]; simpl; [|done]. case_decide; [done|]. by rewrite lookup_empty. Qed.

Theorem casub_empty_alpha :
  (∀ e Γ e', casub Γ ∅ e e' ↔ alpha Γ e e') ∧ (∀ p Γ p', casub_pat Γ ∅ p p' ↔ alpha_pat Γ p p').
Proof.
  assert (Hl : ∀ Γ vs vs', Forall2 (csv Γ ∅) vs vs' ↔ Forall2 (alpha_val Γ) vs vs').
  { intros Γ vs vs'. split; intros H; (eapply Forall2_impl; [exact H|]); intros a b; apply csv_empty. }
  apply (Expr_mutind (λ e, ∀ Γ e', casub Γ ∅ e e' ↔ alpha Γ e e')
    (λ p, ∀ Γ p', casub_pat Γ ∅ p p' ↔ alpha_pat Γ p p')).
  - intros v Γ []; simpl; try done. apply csv_empty.
  - intros f locs args Γ []; simpl; try done. by rewrite Hl.
  - intros K l args Γ []; simpl; try done. by rewrite Hl.
  - intros x t e1 e2 IH1 IH2 Γ []; simpl; try done. by rewrite IH1, IH2.
  - intros l le e IH Γ []; simpl; try done. by rewrite IH.
  - intros R τ e IH Γ []; simpl; try done. by rewrite IH.
  - intros v pats IH Γ []; simpl; try done. rewrite csv_empty. apply and_iff_compat_l.
    revert pats0. induction IH as [|p ps IHp _ IHps]; intros [|p' ps']; simpl; try done.
    by rewrite IHp, IHps.
  - intros K bs e IH Γ [K' bs' e']; simpl. by rewrite IH.
Qed.

Corollary casub_unique_empty θ e e1 e2 : CaSubst θ e e1 → CaSubst θ e e2 → CaSubst ∅ e1 e2.
Proof. intros H1 H2. apply (proj1 casub_empty_alpha). by apply (casub_unique θ e). Qed.

(** ** α-equivalence at identical binders is equality

    At a stack that pairs every name with itself, [alpha] relates a term
    only to terms whose free names agree with it; if the two terms also
    have the same binders, in order, they are equal ([alpha_eq_binders]).
    This is what turns "every result is α-equivalent to the plain
    replacement" into "the plain replacement is the only result" where no
    binder clashes. *)

Lemma Forall2_eq_of {A} (P : A → A → Prop) (l1 l2 : list A) : (∀ a b, P a b → a = b) → Forall2 P l1 l2 → l1 = l2.
Proof. intros HP. induction 1; f_equal; auto. Qed.

Lemma alpha_name_id_eq Γ n1 n2 : IdStack Γ → alpha_name Γ n1 n2 → n1 = n2.
Proof.
  intros Hid. revert n1 n2. induction Hid as [|[a b] Γ Hab _ IH]; intros n1 n2; simpl in *; [done|]. subst b.
  destruct (decide (a = n1)); [intros; congruence|]. intros [_ H]. by apply IH.
Qed.

Lemma alpha_pos_id_eq Γ ρ1 ρ2 : IdStack Γ → alpha_pos Γ ρ1 ρ2 → ρ1 = ρ2.
Proof.
  intros Hid [Hr Hp]. apply (alpha_name_id_eq Γ) in Hr; [|done]. destruct ρ1, ρ2; simpl in *. congruence.
Qed.

Lemma alpha_loc_id_eq Γ l1 l2 : IdStack Γ → alpha_loc Γ l1 l2 → l1 = l2.
Proof.
  intros Hid [Ha Hp]. apply (alpha_name_id_eq Γ) in Ha; [|done]. apply (alpha_pos_id_eq Γ) in Hp; [|done].
  destruct l1, l2; simpl in *. congruence.
Qed.

Lemma alpha_lty_id_eq Γ t1 t2 : IdStack Γ → alpha_lty Γ t1 t2 → t1 = t2.
Proof. intros Hid [Ht Hl]. apply (alpha_loc_id_eq Γ) in Hl; [|done]. destruct t1, t2; simpl in *. congruence. Qed.

Lemma alpha_le_id_eq Γ le1 le2 : IdStack Γ → alpha_le Γ le1 le2 → le1 = le2.
Proof.
  intros Hid. destruct le1, le2; simpl; try done.
  - intros [Hr ->]. apply (alpha_name_id_eq Γ) in Hr; [|done]. congruence.
  - intros [Hl ->]. by rewrite (alpha_loc_id_eq Γ _ _ Hid Hl).
  - intros Ht. by rewrite (alpha_lty_id_eq Γ _ _ Hid Ht).
  - intros (Hl & -> & -> & Ht). by rewrite (alpha_loc_id_eq Γ _ _ Hid Hl), (alpha_lty_id_eq Γ _ _ Hid Ht).
Qed.

Lemma alpha_val_id_eq Γ v1 v2 : IdStack Γ → alpha_val Γ v1 v2 → v1 = v2.
Proof.
  intros Hid. destruct v1, v2; simpl; try done.
  - intros H. apply (alpha_name_id_eq Γ) in H; [|done]. congruence.
  - intros H. by rewrite (alpha_loc_id_eq Γ _ _ Hid H).
Qed.

Lemma bnames_length (bs : list (Var * LTy)) :
  length (mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs)) = 2 * length bs.
Proof.
  induction bs as [|b bs IH]; [done|]. rewrite fmap_cons.
  change (mjoin (?x :: ?l)) with (x ++ mjoin l). rewrite length_app, IH. simpl. lia.
Qed.

Lemma bnames_length2 Γ bs1 bs2 :
  Forall2 (alpha_binder Γ) bs1 bs2 →
  length (mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs1)) =
  length (mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs2)).
Proof. intros H. rewrite !bnames_length. by rewrite (Forall2_length _ _ _ H). Qed.

Theorem alpha_binders_length :
  (∀ e1 Γ e2, alpha Γ e1 e2 → length (expr_binders e1) = length (expr_binders e2)) ∧
  (∀ p1 Γ p2, alpha_pat Γ p1 p2 → length (pat_binders_names p1) = length (pat_binders_names p2)).
Proof.
  apply (Expr_mutind
    (λ e1, ∀ Γ e2, alpha Γ e1 e2 → length (expr_binders e1) = length (expr_binders e2))
    (λ p1, ∀ Γ p2, alpha_pat Γ p1 p2 → length (pat_binders_names p1) = length (pat_binders_names p2))); simpl.
  - intros v Γ [] H; simpl in *; done.
  - intros f locs args Γ [] H; simpl in *; done.
  - intros K l args Γ [] H; simpl in *; done.
  - intros x t e1 e2 IH1 IH2 Γ []; simpl; try done. intros (_ & H1 & H2).
    rewrite !length_app, (IH1 _ _ H1), (IH2 _ _ H2). done.
  - intros l le e IH Γ []; simpl; try done. intros (_ & _ & H). by rewrite (IH _ _ H).
  - intros R τ e IH Γ []; simpl; try done. intros (_ & H). by rewrite (IH _ _ H).
  - intros v pats IH Γ []; simpl; try done. intros [_ H]. revert pats0 H.
    induction IH as [|p ps IHp _ IHps]; intros [|p' ps']; simpl; try done. intros [Hp Hps].
    rewrite !length_app, (IHp _ _ Hp), (IHps _ Hps). done.
  - intros K bs e IH Γ [K' bs' e']; simpl. intros (_ & Hbs & H).
    rewrite !length_app, (IH _ _ H). f_equal. by apply (bnames_length2 Γ).
Qed.

Lemma binders_id_eq Γ bs1 bs2 :
  IdStack Γ → Forall2 (alpha_binder Γ) bs1 bs2 →
  mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs1) =
  mjoin ((λ b : Var * LTy, [NVar b.1; NAtom (loc_atom (lty_loc b.2))]) <$> bs2) → bs1 = bs2.
Proof.
  intros Hid. induction 1 as [|[x1 [τ1 [a1 ρ1]]] [x2 [τ2 [a2 ρ2]]] bs1 bs2 Hb _ IH]; [done|].
  simpl. intros Heq. injection Heq as Hx Ha Hrest. destruct Hb as [Hτ Hρ]. simpl in *.
  apply (alpha_pos_id_eq Γ) in Hρ; [|done]. subst. f_equal. by apply IH.
Qed.

Lemma IdStack_cons n Γ : IdStack Γ → IdStack ((n, n) :: Γ).
Proof. intros H. by constructor. Qed.

Theorem alpha_id_eq :
  (∀ e1 Γ e2, IdStack Γ → alpha Γ e1 e2 → expr_binders e1 = expr_binders e2 → e1 = e2) ∧
  (∀ p1 Γ p2, IdStack Γ → alpha_pat Γ p1 p2 → pat_binders_names p1 = pat_binders_names p2 → p1 = p2).
Proof.
  apply (Expr_mutind
    (λ e1, ∀ Γ e2, IdStack Γ → alpha Γ e1 e2 → expr_binders e1 = expr_binders e2 → e1 = e2)
    (λ p1, ∀ Γ p2, IdStack Γ → alpha_pat Γ p1 p2 → pat_binders_names p1 = pat_binders_names p2 → p1 = p2)); simpl.
  - intros v Γ [] Hid; simpl; try done. intros H _. by rewrite (alpha_val_id_eq Γ _ _ Hid H).
  - intros f locs args Γ [] Hid; simpl; try done. intros (-> & Hl & Ha) _.
    rewrite (Forall2_eq_of _ _ _ (λ a b, alpha_loc_id_eq Γ a b Hid) Hl), (Forall2_eq_of _ _ _ (λ a b, alpha_val_id_eq Γ a b Hid) Ha). done.
  - intros K l args Γ [] Hid; simpl; try done. intros (-> & Hl & Ha) _.
    rewrite (alpha_loc_id_eq Γ _ _ Hid Hl), (Forall2_eq_of _ _ _ (λ a b, alpha_val_id_eq Γ a b Hid) Ha). done.
  - intros x t e1 e2 IH1 IH2 Γ [] Hid; simpl; try done. intros (Ht & H1 & H2) Hb.
    injection Hb as Hx Hb. apply app_inj_1 in Hb as [Hb1 Hb2]; [|exact (proj1 alpha_binders_length _ _ _ H1)].
    subst. rewrite (alpha_lty_id_eq Γ _ _ Hid Ht), (IH1 _ _ Hid H1 Hb1). f_equal.
    apply (IH2 _ _ (IdStack_cons _ _ Hid) H2 Hb2).
  - intros l le e IH Γ [] Hid; simpl; try done. intros (Hp & Hle & H) Hb. injection Hb as Ha Hb.
    assert (l = l0) as <-.
    { destruct l, l0; simpl in *. apply (alpha_pos_id_eq Γ) in Hp; [|done]. congruence. }
    rewrite (alpha_le_id_eq Γ _ _ Hid Hle). f_equal. apply (IH _ _ (IdStack_cons _ _ Hid) H Hb).
  - intros R τ e IH Γ [] Hid; simpl; try done. intros (-> & H) Hb. injection Hb as -> Hb. f_equal.
    apply (IH _ _ (IdStack_cons _ _ Hid) H Hb).
  - intros v pats IH Γ [] Hid; simpl; try done. intros [Hv H] Hb. rewrite (alpha_val_id_eq Γ _ _ Hid Hv). f_equal.
    revert pats0 H Hb. induction IH as [|p ps IHp _ IHps]; intros [|p' ps']; simpl; try done.
    intros [Hp Hps] Hb. apply app_inj_1 in Hb as [Hb1 Hb2]; [|exact (proj2 alpha_binders_length _ _ _ Hp)].
    rewrite (IHp _ _ Hid Hp Hb1), (IHps _ Hps Hb2). done.
  - intros K bs e IH Γ [K' bs' e'] Hid; simpl. intros (-> & Hbs & H) Hb.
    apply app_inj_1 in Hb as [Hb1 Hb2]; [|by apply (bnames_length2 Γ)].
    pose proof (binders_id_eq Γ _ _ Hid Hbs Hb1) as <-.
    rewrite (IH _ _ (IdStack_app _ _ (binder_pairs_id bs) Hid) H Hb2). done.
Qed.

Corollary alpha_eq_binders e1 e2 : alpha [] e1 e2 → expr_binders e1 = expr_binders e2 → e1 = e2.
Proof. apply (proj1 alpha_id_eq e1 [] e2). constructor. Qed.
