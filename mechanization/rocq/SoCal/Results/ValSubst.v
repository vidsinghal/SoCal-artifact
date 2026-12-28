(** * The typed representative meets the capture-avoiding specification

    - [ts_casub]: [ts x v y_f true false e] is a capture-avoiding
      substitution of [{x ↦ v}] into [e] ([CaSubst], the existing
      binding-aware specification). The binder stack pairs each renamed
      binder of [v]'s variable with [y_f], every other variable binder
      with itself, and every atom and region binder with itself
      ([StackOK]). It suffices that no atom or region binder of [e] is a
      name of [v] ([ArFree]); [CaSubst] itself restricts only binders
      enclosing a free occurrence of [x]. For a variable [v] this is
      automatic.
      For a location [v] it is a consequence of typing
      ([SoCal.Results.SubstVal.typed_ArFree]), not an added hypothesis of
      lem:subst-val.
    - [tsubst_csub_alpha]: hence [tsubst x v e] and [csub {x ↦ v} e] are
      α-equivalent, and so is every other representative
      ([csub_avoiding]). Typing transports along α-equivalence only where
      a theorem says so; α-equivalence alone gives none. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Results.Rename Subst CASubst
  Results.CASubst ValSubst.

Lemma tb_inj v yf a b : a ≠ yf → b ≠ yf → tb v yf a = tb v yf b → a = b.
Proof. unfold tb, is_y. destruct v as [y|l]; [|done]. intros Ha Hb. repeat case_bool_decide; subst; congruence. Qed.

Lemma tb_not_y v yf (Hyf : is_y v yf = false) z : match v with VVar y => tb v yf z ≠ y | VLoc _ => True end.
Proof.
  unfold tb, is_y in *. destruct v as [y|l]; [|done]. intros Heq.
  case_bool_decide as Hz; [|congruence]. apply bool_decide_eq_false in Hyf. congruence.
Qed.

(** No atom or region binder of [e] is a name of [v]. *)
Definition ArFree (v : Val) (e : Expr) : Prop := ∀ n, n ∈ expr_binders e → n ∈ val_names v → ∃ z, n = NVar z.

Section stack.
  Context (v : Val) (yf : Var) (Hyf : is_y v yf = false).

  Definition StackOK (Γ : Ren) : Prop :=
    Forall (λ ab : Name * Name, (∃ w, w ≠ yf ∧ ab = (NVar w, NVar (tb v yf w))) ∨ (ab.1 = ab.2 ∧ ∀ w, ab.1 ≠ NVar w)) Γ.

  Lemma stack_nonvar Γ n : StackOK Γ → (∀ w, n ≠ NVar w) → alpha_name Γ n n.
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; intros Hn; simpl; [done|].
    destruct Hab as [(w & _ & [= -> ->])|[Heq Ha]]; simpl in *.
    - rewrite decide_False by (intros Heq; exact (Hn w (eq_sym Heq))).
      split; [intros Heq; exact (Hn _ (eq_sym Heq))|by apply IH].
    - subst b. destruct (decide (a = n)) as [->|Hne]; [done|]. split; [done|by apply IH].
  Qed.

  Lemma stack_bound Γ z : StackOK Γ → z ≠ yf → NVar z ∈ Γ.*1 → alpha_name Γ (NVar z) (NVar (tb v yf z)).
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; intros Hz Hin; simpl in *; [by apply elem_of_nil in Hin|].
    destruct Hab as [(w & Hw & [= -> ->])|[Heq Ha]]; simpl in *.
    - destruct (decide (NVar w = NVar z)) as [[= ->]|Hne]; [done|]. split.
      + intros [= Hb]. apply Hne. f_equal. by apply (tb_inj v yf).
      + apply IH; [done|]. apply elem_of_cons in Hin as [Hin|Hin]; [congruence|done].
    - subst b. rewrite decide_False by (intros Heq'; exact (Ha z Heq')). split; [intros Heq'; exact (Ha _ Heq')|].
      apply IH; [done|]. apply elem_of_cons in Hin as [Heq'|Hin]; [exact (False_rect _ (Ha z (eq_sym Heq')))|done].
  Qed.

  Lemma stack_free Γ z : StackOK Γ → z ≠ yf → NVar z ∉ Γ.*1 → alpha_name Γ (NVar z) (NVar z).
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; intros Hz Hin; simpl in *; [done|].
    destruct Hab as [(w & Hw & [= -> ->])|[Heq Ha]]; simpl in *.
    - rewrite decide_False by (intros Heq'; apply Hin; rewrite Heq'; by left). split; [|apply IH; [done|set_solver]].
      intros [= Hb]. unfold tb in Hb. destruct (is_y v w); [congruence|]. subst. apply Hin. by left.
    - subst b. rewrite decide_False by (intros Heq'; exact (Ha z Heq')). split; [intros Heq'; exact (Ha _ Heq')|].
      apply IH; [done|set_solver].
  Qed.

  Lemma stack_not_y Γ y : v = VVar y → StackOK Γ → NVar y ∉ Γ.*2.
  Proof.
    intros Hv. induction 1 as [|[a b] Γ Hab _ IH]; simpl; [set_solver|]. intros [Hb|Hin]%elem_of_cons; [|done].
    destruct Hab as [(w & Hw & [= -> ->])|[Heq Ha]]; simpl in *.
    - pose proof (tb_not_y v yf Hyf w) as Hn. revert Hn Hb. rewrite Hv. intros Hn [= Hb]. by apply Hn.
    - subst. by apply (Ha y).
  Qed.

  Lemma StackOK_binder_pairs Γ bs :
    (∀ b, b ∈ bs.*1 → b ≠ yf) → StackOK Γ →
    StackOK (binder_pairs bs ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs) ++ Γ).
  Proof.
    intros Hb HΓ. apply Forall_app. split; [|done]. induction bs as [|[z t] bs IH]; simpl; [constructor|].
    apply Forall_app. split; [apply IH; intros b Hb'; apply Hb; set_solver|].
    constructor; [right; simpl; split; [done|intros w [=]]|].
    constructor; [left; exists z; split; [apply Hb; set_solver|done]|constructor].
  Qed.
End stack.

Lemma binder_pairs_vars_map v yf bs x :
  NVar x ∈ (binder_pairs bs ((λ b : Var * LTy, (tb v yf b.1, b.2)) <$> bs)).*1 ↔ x ∈ bs.*1.
Proof. apply binder_pairs_vars. by rewrite length_fmap. Qed.

Section spec.
  Context (x : Var) (v : Val) (yf : Var) (Hyf_x : yf ≠ x) (Hyf_v : is_y v yf = false).

  Local Notation θ := ({[x := v]} : gmap Var Val).

  Definition SpecInv (Γ : Ren) (act yb : bool) : Prop :=
    StackOK v yf Γ ∧ (act = true ↔ NVar x ∉ Γ.*1) ∧ (∀ y, v = VVar y → yb = true ↔ NVar y ∈ Γ.*1) ∧
    (∀ n, n ∈ val_names v → (∀ w, n ≠ NVar w) → n ∉ Γ.*2).

  Lemma ts_csv Γ act yb w :
    SpecInv Γ act yb → NVar yf ∉ val_names w → csv Γ θ w (tval x v yf act yb w).
  Proof.
    intros (HS & Hact & Hyb & Hn) Hw. destruct w as [z|l]; simpl.
    - assert (Hz : z ≠ yf) by (intros ->; apply Hw; by left).
      destruct (decide (NVar z ∈ Γ.*1)) as [Hin|Hout].
      + assert (Hax : act && bool_decide (z = x) = false).
        { destruct act eqn:Ea; [|done]. simpl. apply bool_decide_eq_false. intros ->. by apply Hact. }
        rewrite Hax. simpl. replace (if yb && is_y v z then VVar yf else VVar z) with (VVar (tb v yf z)).
        * by eapply stack_bound.
        * unfold tb. destruct (is_y v z) eqn:Ey; rewrite ?andb_false_r, ?andb_true_r; [|done].
          unfold is_y in Ey. destruct v as [y|l] eqn:Ev; [|done]. apply bool_decide_eq_true in Ey as ->.
          by rewrite (proj2 (Hyb y eq_refl) Hin).
      + destruct (decide (z = x)) as [->|Hne].
        * rewrite lookup_singleton. assert (Ha : act = true) by (by apply Hact). rewrite Ha. simpl.
          rewrite bool_decide_eq_true_2 by done. split; [done|]. intros n Hn' Hn2.
          destruct v as [y|l] eqn:Ev.
          -- apply elem_of_list_singleton in Hn' as ->. exact (stack_not_y (VVar y) yf Hyf_v Γ y eq_refl HS Hn2).
          -- apply (Hn n); [done| |done]. intros w' ->. unfold val_names, loc_names, pos_names in Hn'. set_solver.
        * rewrite lookup_singleton_ne by done. simpl. rewrite andb_comm, bool_decide_eq_false_2 by done. simpl.
          replace (if yb && is_y v z then VVar yf else VVar z) with (VVar z); [by eapply stack_free|].
          destruct (is_y v z) eqn:Ey; rewrite ?andb_false_r; [|done].
          unfold is_y in Ey. destruct v as [y|l] eqn:Ev; [|done]. apply bool_decide_eq_true in Ey as ->.
          destruct yb eqn:Eyb; [|done]. exfalso. by apply Hout, (Hyb y eq_refl).
    - split; [|split; [|done]]; eapply stack_nonvar; try done; intros w' [=].
  Qed.

  Lemma ts_alpha_loc Γ l : StackOK v yf Γ → alpha_loc Γ l l.
  Proof. intros HS. split; [|split; [|done]]; eapply stack_nonvar; try done; intros w [=]. Qed.

  Lemma ts_alpha_lty Γ t : StackOK v yf Γ → alpha_lty Γ t t.
  Proof. intros HS. split; [done|]. by apply ts_alpha_loc. Qed.

  Lemma ts_alpha_le Γ le : StackOK v yf Γ → alpha_le Γ le le.
  Proof.
    intros HS. destruct le; simpl; try (split; [|done]); try (by apply ts_alpha_loc); try (by apply ts_alpha_lty).
    - eapply stack_nonvar; [done|]. intros w [=].
    - split_and!; [by apply ts_alpha_loc|done|done|by apply ts_alpha_lty].
  Qed.

  Theorem ts_casub :
    (∀ e Γ act yb, SpecInv Γ act yb → ArFree v e → NVar yf ∉ expr_names e → casub Γ θ e (ts x v yf act yb e)) ∧
    (∀ p Γ act yb, SpecInv Γ act yb → (∀ n, n ∈ pat_binders_names p → n ∈ val_names v → ∃ z, n = NVar z) →
       NVar yf ∉ pat_names p → casub_pat Γ θ p (ts_pat x v yf act yb p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Γ act yb, SpecInv Γ act yb → ArFree v e → NVar yf ∉ expr_names e → casub Γ θ e (ts x v yf act yb e))
      (λ p, ∀ Γ act yb, SpecInv Γ act yb → (∀ n, n ∈ pat_binders_names p → n ∈ val_names v → ∃ z, n = NVar z) →
         NVar yf ∉ pat_names p → casub_pat Γ θ p (ts_pat x v yf act yb p))); simpl.
    - intros w Γ act yb HI _ Hn. by apply ts_csv.
    - intros f locs args Γ act yb HI _ Hn. split_and!; [done| |].
      + apply Forall_Forall2_diag, Forall_forall. intros. apply ts_alpha_loc, HI.
      + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros w Hw. apply ts_csv; [done|].
        intros Hin. apply Hn. apply elem_of_list_further, elem_of_app. right. apply elem_of_list_join.
        exists (val_names w). split; [done|]. by apply elem_of_list_fmap_1.
    - intros K l args Γ act yb HI _ Hn. split_and!; [done|apply ts_alpha_loc, HI|].
      apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros w Hw. apply ts_csv; [done|].
      intros Hin. apply Hn. do 2 apply elem_of_list_further. apply elem_of_list_join.
      exists (val_names w). split; [done|]. by apply elem_of_list_fmap_1.
    - intros z t e1 e2 IH1 IH2 Γ act yb HI Har Hn. destruct HI as (HS & Hact & Hyb & Hnv).
      assert (Hz : z ≠ yf) by (intros ->; apply Hn; by left).
      split_and!; [by apply ts_alpha_lty| |].
      + apply IH1; [done| |set_solver]. intros n Hn1 Hn2. apply Har; [set_solver|done].
      + apply IH2; [| |set_solver].
        * split_and!.
          -- constructor; [left; by exists z|done].
          -- simpl. rewrite andb_true_iff, bool_decide_eq_true, Hact. set_solver.
          -- intros y Hv. simpl. rewrite orb_true_iff, (Hyb y Hv). unfold is_y. rewrite Hv, bool_decide_eq_true.
             set_solver.
          -- intros n Hn1 Hn2. simpl. intros [Heq|Hin]%elem_of_cons; [|by apply (Hnv n)]. by apply (Hn2 (tb v yf z)).
        * intros n Hn1 Hn2. apply Har; [set_solver|done].
    - intros l le e IH Γ act yb HI Har Hn. destruct HI as (HS & Hact & Hyb & Hnv).
      split_and!; [split; [eapply stack_nonvar; [done|intros w [=]]|done]|by apply ts_alpha_le|].
      apply IH; [| |set_solver].
      + split_and!.
        * constructor; [right; split; [done|intros w [=]]|done].
        * simpl. rewrite Hact. set_solver.
        * intros y Hv. simpl. rewrite (Hyb y Hv). set_solver.
        * intros n Hn1 Hn2. simpl. intros [Heq|Hin]%elem_of_cons; [|by apply (Hnv n)]. subst n.
          destruct (Har (NAtom (loc_atom l)) ltac:(by left) Hn1) as [w [=]].
      + intros n Hn1 Hn2. apply Har; [by right|done].
    - intros R τ e IH Γ act yb HI Har Hn. destruct HI as (HS & Hact & Hyb & Hnv). split; [done|].
      apply IH; [| |set_solver].
      + split_and!.
        * constructor; [right; split; [done|intros w [=]]|done].
        * simpl. rewrite Hact. set_solver.
        * intros y Hv. simpl. rewrite (Hyb y Hv). set_solver.
        * intros n Hn1 Hn2. simpl. intros [Heq|Hin]%elem_of_cons; [|by apply (Hnv n)]. subst n.
          destruct (Har (NRegion R) ltac:(by left) Hn1) as [w [=]].
      + intros n Hn1 Hn2. apply Har; [by right|done].
    - intros w pats IH Γ act yb HI Har Hn. split; [apply ts_csv; [done|set_solver]|].
      assert (Har' : ∀ p, p ∈ pats → ∀ n, n ∈ pat_binders_names p → n ∈ val_names v → ∃ z, n = NVar z).
      { intros p Hp n Hn1 Hn2. apply Har; [|done]. apply elem_of_list_join. exists (pat_binders_names p).
        split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|by apply elem_of_list_In]. }
      assert (Hn' : ∀ p, p ∈ pats → NVar yf ∉ pat_names p).
      { intros p Hp Hin. apply Hn. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p).
        split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|by apply elem_of_list_In]. }
      clear Har Hn. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. split.
      + apply IHp; [done|apply Har'; by left|apply Hn'; by left].
      + apply IHps; [intros p' Hp'; apply Har'; by right|intros p' Hp'; apply Hn'; by right].
    - intros K bs e IH Γ act yb HI Har Hn. destruct HI as (HS & Hact & Hyb & Hnv).
      assert (Hyb' : ∀ b, b ∈ bs.*1 → b ≠ yf).
      { intros b Hb ->. apply Hn. apply elem_of_app. left. apply elem_of_list_join.
        apply elem_of_list_fmap in Hb as ([b' t'] & -> & Hb). exists (NVar b' :: lty_names t'). split; [by left|].
        apply elem_of_list_fmap. by exists (b', t'). }
      split_and!; [done| |].
      + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros [z t] _. split; [done|].
        split; [eapply stack_nonvar; [done|intros w [=]]|done].
      + apply IH; [| |set_solver].
        * split_and!.
          -- by apply StackOK_binder_pairs.
          -- rewrite fmap_app, elem_of_app, binder_pairs_vars_map, andb_true_iff, Hact, bool_decide_eq_true.
             set_solver.
          -- intros y Hv. rewrite fmap_app, elem_of_app, binder_pairs_vars_map, orb_true_iff, (Hyb y Hv).
             rewrite existsb_exists. split.
             ++ intros [?|(z & Hz & Ez)]; [by right|left]. apply elem_of_list_In in Hz. unfold is_y in Ez. rewrite Hv in Ez.
                apply bool_decide_eq_true in Ez as ->. done.
             ++ intros [Hin|?]; [right|by left]. exists y. split; [by apply elem_of_list_In|]. unfold is_y. rewrite Hv.
                by apply bool_decide_eq_true.
          -- intros n Hn1 Hn2. rewrite fmap_app, elem_of_app, binder_pairs_rights by (by rewrite length_fmap).
             intros [Hin|Hin]; [|by apply (Hnv n)]. unfold bnames in Hin. apply elem_of_mjoin_fmap in Hin as ([z t] & Hb & Hin).
             apply elem_of_list_fmap in Hb as ([z0 t0] & [= -> ->] & Hb). simpl in Hin.
             apply elem_of_cons in Hin as [->|Hin]; [by apply (Hn2 (tb v yf z0))|].
             apply elem_of_list_singleton in Hin as ->.
             destruct (Har (NAtom (loc_atom (lty_loc t0)))) as [w [=]]; [|done].
             apply elem_of_app. left. apply elem_of_mjoin_fmap. exists (z0, t0). split; [done|]. by right; left.
        * intros n Hn1 Hn2. apply Har; [apply elem_of_app; by right|done].
  Qed.

  (** [tsubst]'s specification. *)
  Theorem ts_CaSubst e : ArFree v e → NVar yf ∉ expr_names e → CaSubst θ e (ts x v yf true false e).
  Proof.
    intros Har Hn. apply (proj1 ts_casub); [|done|done]. split_and!.
    - constructor.
    - simpl. set_solver.
    - intros y _. simpl. set_solver.
    - intros n _ _. simpl. set_solver.
  Qed.
End spec.

Lemma tsub_fresh_spec' x v e : NVar (tsub_fresh x v e) ∉ NVar x :: val_names v ++ expr_names e.
Proof. apply fresh_var_exists. Qed.

Theorem tsubst_CaSubst x v e : ArFree v e → CaSubst {[x := v]} e (tsubst x v e).
Proof.
  intros Har. pose proof (tsub_fresh_spec' x v e) as Hf. apply ts_CaSubst.
  - intros H. apply Hf. rewrite H. by left.
  - unfold is_y. destruct v as [y|l]; [|done]. apply bool_decide_eq_false. intros H. apply Hf. rewrite H. right. by left.
  - done.
  - intros H. apply Hf. right. apply elem_of_app. by right.
Qed.

(** α-equivalence with the operational representatives. *)
Corollary tsubst_csub_alpha x v e : ArFree v e → alpha [] (tsubst x v e) (csub {[x := v]} e).
Proof. intros Har. apply (casub_unique {[x := v]} e); [by apply tsubst_CaSubst|apply csub_spec]. Qed.

Corollary tsubst_csub_avoiding_alpha extra x v e :
  ArFree v e → alpha [] (tsubst x v e) (csub_avoiding extra {[x := v]} e).
Proof. intros Har. apply (casub_unique {[x := v]} e); [by apply tsubst_CaSubst|apply csub_avoiding_spec]. Qed.

(** A variable value captures no atom or region. *)
Lemma ArFree_var y e : ArFree (VVar y) e.
Proof. intros n _ Hn. apply elem_of_list_singleton in Hn as ->. by exists y. Qed.
