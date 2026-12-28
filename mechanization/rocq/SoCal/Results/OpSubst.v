(** * [osub]: totality, specification, binders, and its special cases

    - [osub_CaSubst]: [osub extra θ e] is a capture-avoiding substitution
      of [θ] into [e] ([CaSubst]), for every [extra], [θ] and [e]. The
      first branch is [vs_casub], which generalizes [ts_casub] to
      simultaneous [θ] and an injective renaming of the conflict set. The
      fallback is [csub_avoiding_spec].
    - [vs_binders]: in the first branch the binders are [e]'s, each
      variable binder of the conflict set renamed and every other binder
      kept. Atom and region binders are kept in place
      ([osub_safe_binders]).
    - [osub_binders_fresh]: a binder of the result is a binder of [e], or
      avoids [extra] and [csub_avoid θ e]. This is the freshness the new
      representative has. The older "every binder is newly chosen" holds
      of [csub_avoiding] alone.
    - [vrep_nil]: with no variable in [θ]'s values, [vrep] is [vsub].
    - [vrep_singleton]: at [{x ↦ v}], [vrep] is [ts x v y_f true false] at
      a fresh [y_f] ([osub_singleton] for the operational form).
    - [vsub_union_loc]: [vsub θ₁ ∘ vsub θ₂ = vsub (θ₂ ∪ θ₁)] when [θ₂]'s
      values are locations. The condition matters:
      [SoCal.Examples.OpSubst.ex_raw_swap] shows naive iteration and
      simultaneous substitution differ at a swap. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Names Results.Names Rename Results.Rename Subst CASubst
  Results.CASubst ValSubst Results.ValSubst OpSubst.
From SoCal Require Results.Subst.

Lemma NVar_inj_iff a b : NVar a = NVar b ↔ a = b.
Proof. split; [congruence|by intros ->]. Qed.

(** ** The supply *)

Lemma var_supply_spec avoid k :
  length (var_supply avoid k) = k ∧ NoDup (var_supply avoid k) ∧ ∀ y, y ∈ var_supply avoid k → NVar y ∉ avoid.
Proof.
  induction k as [|k (IH1 & IH2 & IH3)]; simpl; [split_and!; [done|constructor|set_solver]|].
  pose proof (fresh_var_exists (avoid ++ (NVar <$> var_supply avoid k))) as Hf. unfold Fresh in Hf.
  split_and!; [by rewrite IH1| |].
  - constructor; [|done]. intros Hin. apply Hf. apply elem_of_app. right. by apply elem_of_list_fmap_1.
  - intros y [->|Hy]%elem_of_cons; [|by apply IH3]. intros Hin. apply Hf. apply elem_of_app. by left.
Qed.

Lemma elem_of_sub_names θ n : n ∈ sub_names θ ↔ ∃ x u, θ !! x = Some u ∧ n ∈ val_names u.
Proof.
  unfold sub_names. rewrite elem_of_mjoin_fmap. split.
  - intros (u & Hu & Hn). apply elem_of_list_fmap in Hu as ([x u'] & -> & Hxu).
    apply elem_of_map_to_list in Hxu. by exists x, u'.
  - intros (x & u & Hxu & Hn). exists u. split; [|done]. apply elem_of_list_fmap. exists (x, u).
    split; [done|]. by apply elem_of_map_to_list.
Qed.

Lemma elem_of_sub_conf θ z : z ∈ sub_conf θ ↔ NVar z ∈ sub_names θ.
Proof. unfold sub_conf. by rewrite elem_of_remove_dups, elem_of_vars_of. Qed.

Lemma sub_names_avoid θ e n : n ∈ sub_names θ → n ∈ csub_avoid θ e.
Proof. unfold csub_avoid, sub_names. set_solver. Qed.

Lemma lookup_zip_map (ks vs : list Var) k v :
  NoDup ks → length ks = length vs →
  (list_to_map (zip ks vs) : gmap Var Var) !! k = Some v ↔ ∃ i, ks !! i = Some k ∧ vs !! i = Some v.
Proof.
  intros Hk Hl. rewrite <-elem_of_list_to_map by (rewrite fst_zip by lia; done).
  rewrite elem_of_list_lookup. split.
  - intros (i & Hi). apply lookup_zip_Some in Hi. by exists i.
  - intros (i & Hi). exists i. by apply lookup_zip_Some.
Qed.

Section supply.
  Context (extra : list Name) (θ : gmap Var Val) (e : Expr).

  Local Notation C := (sub_conf θ).
  Local Notation r := (vrep_r extra θ e).
  Local Notation sup := (var_supply (vrep_avoid extra θ e) (length (sub_conf θ))).

  Lemma vrep_r_lookup c : c ∈ C → ∃ i, C !! i = Some c ∧ sup !! i = Some (r c).
  Proof.
    intros Hc. destruct (var_supply_spec (vrep_avoid extra θ e) (length C)) as (Hl & _ & _).
    apply elem_of_list_lookup in Hc as (i & Hi). destruct (lookup_lt_is_Some_2 sup i) as [y Hy].
    { rewrite Hl. by eapply lookup_lt_Some. }
    exists i. split; [done|]. unfold vrep_r.
    rewrite (proj2 (lookup_zip_map C sup c y (NoDup_remove_dups _) (eq_sym Hl))); [done|]. by exists i.
  Qed.

  Lemma vrep_r_fresh c : c ∈ C → NVar (r c) ∉ vrep_avoid extra θ e.
  Proof.
    intros Hc. destruct (vrep_r_lookup c Hc) as (i & _ & Hi).
    destruct (var_supply_spec (vrep_avoid extra θ e) (length C)) as (_ & _ & H3). apply H3.
    by eapply elem_of_list_lookup_2.
  Qed.

  Lemma vrep_r_inj a b : a ∈ C → b ∈ C → r a = r b → a = b.
  Proof.
    intros Ha Hb Hab. destruct (vrep_r_lookup a Ha) as (i & Hi & Hri), (vrep_r_lookup b Hb) as (j & Hj & Hrj).
    rewrite Hab in Hri. destruct (var_supply_spec (vrep_avoid extra θ e) (length C)) as (_ & Hnd & _).
    assert (i = j) as -> by (eapply NoDup_lookup; [exact Hnd|exact Hri|exact Hrj]). congruence.
  Qed.

  Lemma vrep_r_out a : a ∈ C → r a ∉ C.
  Proof.
    intros Ha Hin. apply (vrep_r_fresh a Ha). apply elem_of_sub_conf in Hin. unfold vrep_avoid.
    apply elem_of_app. left. by apply sub_names_avoid.
  Qed.

  Lemma vrep_r_expr a : a ∈ C → NVar (r a) ∉ expr_names e.
  Proof. intros Ha Hin. apply (vrep_r_fresh a Ha). unfold vrep_avoid, csub_avoid. set_solver. Qed.

  Lemma vrep_r_extra a : a ∈ C → NVar (r a) ∉ extra.
  Proof. intros Ha Hin. apply (vrep_r_fresh a Ha). unfold vrep_avoid. set_solver. Qed.

  Lemma vrep_r_dom a : a ∈ C → θ !! r a = None.
  Proof.
    intros Ha. destruct (θ !! r a) eqn:E; [|done]. exfalso. apply (vrep_r_fresh a Ha).
    unfold vrep_avoid, csub_avoid. apply elem_of_app. left. apply elem_of_app. right. apply elem_of_app. left.
    apply elem_of_list_fmap_1. apply elem_of_list_fmap. exists (r a, v). split; [done|]. by apply elem_of_map_to_list.
  Qed.
End supply.

(** ** The specification, in general *)

Section gen.
  Context (θ : gmap Var Val) (C : list Var) (r : Var → Var).
  Context (Hinj : ∀ a b, a ∈ C → b ∈ C → r a = r b → a = b) (Hout : ∀ a, a ∈ C → r a ∉ C)
    (Hconf : ∀ y, NVar y ∈ sub_names θ → y ∈ C).

  (** [w] is not a fresh name. *)
  Definition NotR (w : Var) : Prop := ∀ c, c ∈ C → w ≠ r c.

  Lemma vb_inj a b : NotR a → NotR b → vb C r a = vb C r b → a = b.
  Proof.
    unfold vb. intros Ha Hb. destruct (decide (a ∈ C)), (decide (b ∈ C)); intros Hab.
    - by apply Hinj.
    - exfalso. by apply (Hb a).
    - exfalso. by apply (Ha b).
    - done.
  Qed.

  Lemma vb_notC w : vb C r w ∉ C.
  Proof. unfold vb. destruct (decide (w ∈ C)); [by apply Hout|done]. Qed.

  Definition VStack (Γ : Ren) : Prop :=
    Forall (λ ab : Name * Name, (∃ w, NotR w ∧ ab = (NVar w, NVar (vb C r w))) ∨
                                (ab.1 = ab.2 ∧ is_var_name ab.1 = false)) Γ.

  Lemma vstack_nonvar Γ n : VStack Γ → is_var_name n = false → alpha_name Γ n n.
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; intros Hn; simpl; [done|].
    destruct Hab as [(w & _ & [= -> ->])|[Heq Ha]]; simpl in *.
    - rewrite decide_False by (intros <-; done). split; [intros <-; done|by apply IH].
    - subst b. destruct (decide (a = n)) as [->|Hne]; [done|]. split; [done|by apply IH].
  Qed.

  Lemma vstack_bound Γ z : VStack Γ → NotR z → NVar z ∈ Γ.*1 → alpha_name Γ (NVar z) (NVar (vb C r z)).
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; intros Hz Hin; simpl in *; [by apply elem_of_nil in Hin|].
    destruct Hab as [(w & Hw & [= -> ->])|[Heq Ha]]; simpl in *.
    - destruct (decide (NVar w = NVar z)) as [[= ->]|Hne]; [done|]. split.
      + intros [= Hb]. apply Hne. f_equal. by apply vb_inj.
      + apply IH; [done|]. apply elem_of_cons in Hin as [Hin|Hin]; [congruence|done].
    - subst b. rewrite decide_False by (intros ->; simpl in Ha; discriminate). split; [intros ->; simpl in Ha; discriminate|].
      apply IH; [done|]. apply elem_of_cons in Hin as [Hin|Hin]; [subst a; simpl in Ha; discriminate|done].
  Qed.

  Lemma vstack_free Γ z : VStack Γ → NotR z → NVar z ∉ Γ.*1 → alpha_name Γ (NVar z) (NVar z).
  Proof.
    induction 1 as [|[a b] Γ Hab _ IH]; intros Hz Hin; simpl in *; [done|].
    destruct Hab as [(w & Hw & [= -> ->])|[Heq Ha]]; simpl in *.
    - rewrite decide_False by (intros Heq'; apply Hin; rewrite Heq'; by left). split; [|apply IH; [done|set_solver]].
      intros [= Hb]. unfold vb in Hb. destruct (decide (w ∈ C)) as [Hc|Hc].
      + by apply (Hz w).
      + subst. apply Hin. by left.
    - subst b. rewrite decide_False by (intros ->; simpl in Ha; discriminate). split; [intros ->; simpl in Ha; discriminate|].
      apply IH; [done|set_solver].
  Qed.

  Lemma vstack_notC Γ y : VStack Γ → y ∈ C → NVar y ∉ Γ.*2.
  Proof.
    intros HS Hy. induction HS as [|[a b] Γ Hab _ IH]; simpl; [set_solver|]. intros [Hb|Hin]%elem_of_cons; [|done].
    destruct Hab as [(w & Hw & [= -> ->])|[Heq Ha]]; simpl in *.
    - injection Hb as Hb. apply (vb_notC w). by rewrite <-Hb.
    - subst. done.
  Qed.

  Lemma VStack_binder_pairs Γ bs :
    (∀ b, b ∈ bs.*1 → NotR b) → VStack Γ →
    VStack (binder_pairs bs ((λ b : Var * LTy, (vb C r b.1, b.2)) <$> bs) ++ Γ).
  Proof.
    intros Hb HΓ. apply Forall_app. split; [|done]. induction bs as [|[z t] bs IH]; simpl; [constructor|].
    apply Forall_app. split; [apply IH; intros b Hb'; apply Hb; set_solver|].
    constructor; [right; simpl; split; [done|done]|].
    constructor; [left; exists z; split; [apply Hb; set_solver|done]|constructor].
  Qed.

  Definition VInv (Γ : Ren) (θa : gmap Var Val) (Y : list Var) : Prop :=
    VStack Γ ∧
    (∀ z, NVar z ∈ Γ.*1 → θa !! z = None) ∧ (∀ z, NVar z ∉ Γ.*1 → θa !! z = θ !! z) ∧
    (∀ z, z ∈ Y → z ∈ C) ∧ (∀ z, z ∈ C → z ∈ Y ↔ NVar z ∈ Γ.*1) ∧
    (∀ n, n ∈ sub_names θ → is_var_name n = false → n ∉ Γ.*2).

  Lemma vs_csv Γ θa Y w : VInv Γ θa Y → (∀ z, w = VVar z → NotR z) → csv Γ θ w (vval r θa Y w).
  Proof.
    intros (HS & Hin & Hout' & HY1 & HY2 & Hnv) Hw. destruct w as [z|l]; simpl.
    - specialize (Hw z eq_refl). destruct (decide (NVar z ∈ Γ.*1)) as [HzΓ|HzΓ].
      + rewrite (Hin z HzΓ). replace (if decide (z ∈ Y) then VVar (r z) else VVar z) with (VVar (vb C r z)).
        * by apply vstack_bound.
        * unfold vb. destruct (decide (z ∈ C)) as [Hc|Hc].
          -- by rewrite decide_True by (by apply HY2).
          -- rewrite decide_False; [done|]. intros Hy. by apply Hc, HY1.
      + rewrite (Hout' z HzΓ). destruct (θ !! z) as [u|] eqn:E.
        * split; [done|]. intros n Hn Hn2. destruct n as [a|R|y]; simpl in *.
          -- apply (Hnv (NAtom a)); [apply elem_of_sub_names; by exists z, u|done|done].
          -- apply (Hnv (NRegion R)); [apply elem_of_sub_names; by exists z, u|done|done].
          -- apply (vstack_notC Γ y HS); [|done]. apply Hconf, elem_of_sub_names. by exists z, u.
        * rewrite decide_False; [by apply vstack_free|]. intros Hy. by apply HzΓ, HY2; [apply HY1|].
    - split; [eapply vstack_nonvar; [done|done]|split; [eapply vstack_nonvar; [done|done]|done]].
  Qed.

  Lemma vs_alpha_loc Γ l : VStack Γ → alpha_loc Γ l l.
  Proof. intros HS. split; [|split; [|done]]; by eapply vstack_nonvar. Qed.

  Lemma vs_alpha_lty Γ t : VStack Γ → alpha_lty Γ t t.
  Proof. intros HS. split; [done|]. by apply vs_alpha_loc. Qed.

  Lemma vs_alpha_le Γ le : VStack Γ → alpha_le Γ le le.
  Proof.
    intros HS. destruct le; simpl; try (split; [|done]); try (by apply vs_alpha_loc); try (by apply vs_alpha_lty).
    - by eapply vstack_nonvar.
    - split_and!; [by apply vs_alpha_loc|done|done|by apply vs_alpha_lty].
  Qed.

  Local Notation SA ns := (∀ n, n ∈ ns → n ∈ sub_names θ → is_var_name n = true).
  Local Notation FR ns := (∀ z, NVar z ∈ ns → NotR z).

  Lemma VInv_nonvar Γ θa Y a :
    VInv Γ θa Y → is_var_name a = false → (a ∈ sub_names θ → is_var_name a = true) → VInv ((a, a) :: Γ) θa Y.
  Proof.
    intros (HS & Hin & Hout' & HY1 & HY2 & Hnv) Ha Hsa. split_and!.
    - constructor; [right; by split|done].
    - intros z [Hz|Hz]%elem_of_cons; [simpl in Hz; subst a; simpl in Ha; discriminate|by apply Hin].
    - intros z Hz. apply Hout'. set_solver.
    - done.
    - intros z Hz. rewrite (HY2 z Hz). simpl. rewrite elem_of_cons. split; [by right|]. intros [<-|?]; [done|done].
    - intros n Hn Hn2. simpl. intros [->|Hin2]%elem_of_cons; [|by apply (Hnv n)]. rewrite (Hsa Hn) in Hn2. done.
  Qed.

  Theorem vs_casub :
    (∀ e Γ θa Y, VInv Γ θa Y → SA (expr_binders e) → FR (expr_names e) → casub Γ θ e (vs C r θa Y e)) ∧
    (∀ p Γ θa Y, VInv Γ θa Y → SA (pat_binders_names p) → FR (pat_names p) → casub_pat Γ θ p (vs_pat C r θa Y p)).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ Γ θa Y, VInv Γ θa Y → SA (expr_binders e) → FR (expr_names e) → casub Γ θ e (vs C r θa Y e))
      (λ p, ∀ Γ θa Y, VInv Γ θa Y → SA (pat_binders_names p) → FR (pat_names p) →
         casub_pat Γ θ p (vs_pat C r θa Y p))); simpl.
    - intros w Γ θa Y HI _ Hn. apply vs_csv; [done|]. intros z ->. apply Hn. by left.
    - intros f locs args Γ θa Y HI _ Hn. split_and!; [done| |].
      + apply Forall_Forall2_diag, Forall_forall. intros. apply vs_alpha_loc, HI.
      + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros w Hw. apply vs_csv; [done|].
        intros z ->. apply Hn. apply elem_of_list_further, elem_of_app. right. apply elem_of_list_join.
        exists (val_names (VVar z)). split; [by left|]. by apply elem_of_list_fmap_1.
    - intros K l args Γ θa Y HI _ Hn. split_and!; [done|apply vs_alpha_loc, HI|].
      apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros w Hw. apply vs_csv; [done|].
      intros z ->. apply Hn. do 2 apply elem_of_list_further. apply elem_of_list_join.
      exists (val_names (VVar z)). split; [by left|]. by apply elem_of_list_fmap_1.
    - intros z t e1 e2 IH1 IH2 Γ θa Y HI Hsa Hfr. pose proof HI as (HS & Hin & Hout' & HY1 & HY2 & Hnv).
      assert (Hz : NotR z) by (apply Hfr; by left).
      split_and!; [by apply vs_alpha_lty| |].
      + apply IH1; [done| |]; [intros n Hn ?; apply Hsa; [set_solver|done]|intros w Hw; apply Hfr; set_solver].
      + apply IH2; [| |intros w Hw; apply Hfr; set_solver]; [|intros n Hn ?; apply Hsa; [set_solver|done]].
        split_and!.
        * constructor; [left; by exists z|done].
        * intros w Hw. simpl in Hw. destruct (decide (w = z)) as [->|Hne]; [apply lookup_delete|].
          rewrite lookup_delete_ne by done. apply Hin. apply elem_of_cons in Hw as [Hw|Hw]; [congruence|done].
        * intros w Hw. simpl in Hw. rewrite lookup_delete_ne by (intros ->; apply Hw; by left). apply Hout'. set_solver.
        * intros w. destruct (decide (z ∈ C)); [|by apply HY1]. intros [->|Hw]%elem_of_cons; [done|by apply HY1].
        * intros w Hw. simpl. rewrite elem_of_cons, NVar_inj_iff, <-(HY2 w Hw). destruct (decide (z ∈ C)) as [Hc|Hc].
          -- by rewrite elem_of_cons.
          -- split; [by right|]. intros [->|?]; [done|done].
        * intros n Hn Hn2. simpl. intros [->|Hin2]%elem_of_cons; [done|by apply (Hnv n)].
    - intros l le e IH Γ θa Y HI Hsa Hfr.
      split_and!; [split; [eapply vstack_nonvar; [apply HI|done]|done]|by apply vs_alpha_le, HI|].
      apply IH; [apply VInv_nonvar; [done|done|apply Hsa; by left]|intros n Hn ?; apply Hsa; [by right|done]|].
      intros w Hw. apply Hfr. unfold loc_names, pos_names. set_solver.
    - intros R τ e IH Γ θa Y HI Hsa Hfr. split; [done|].
      apply IH; [apply VInv_nonvar; [done|done|apply Hsa; by left]|intros n Hn ?; apply Hsa; [by right|done]|].
      intros w Hw. apply Hfr. by right.
    - intros w pats IH Γ θa Y HI Hsa Hfr. split; [apply vs_csv; [done|]; intros z ->; apply Hfr; set_solver|].
      assert (Hsa' : ∀ p, p ∈ pats → SA (pat_binders_names p)).
      { intros p Hp n Hn1 Hn2. apply Hsa; [|done]. apply elem_of_list_join. exists (pat_binders_names p).
        split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|by apply elem_of_list_In]. }
      assert (Hfr' : ∀ p, p ∈ pats → FR (pat_names p)).
      { intros p Hp z Hz. apply Hfr. apply elem_of_app. right. apply elem_of_list_join. exists (pat_names p).
        split; [done|]. apply elem_of_list_In, in_map_iff. exists p. split; [done|by apply elem_of_list_In]. }
      clear Hsa Hfr. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. split.
      + apply IHp; [done|apply Hsa'; by left|apply Hfr'; by left].
      + apply IHps; [intros p' Hp'; apply Hsa'; by right|intros p' Hp'; apply Hfr'; by right].
    - intros K bs e IH Γ θa Y HI Hsa Hfr. pose proof HI as (HS & Hin & Hout' & HY1 & HY2 & Hnv).
      assert (Hbs : ∀ b, b ∈ bs.*1 → NotR b).
      { intros b Hb. apply Hfr. apply elem_of_app. left. apply elem_of_list_join.
        apply elem_of_list_fmap in Hb as ([b' t'] & -> & Hb). exists (NVar b' :: lty_names t'). split; [by left|].
        apply elem_of_list_fmap. by exists (b', t'). }
      assert (Hl : length bs = length ((λ b : Var * LTy, (vb C r b.1, b.2)) <$> bs)) by (by rewrite length_fmap).
      split_and!; [done| |].
      + apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall. intros [z t] _. split; [done|].
        split; [by eapply vstack_nonvar|done].
      + apply IH; [|intros n Hn ?; apply Hsa; [apply elem_of_app; by right|done]|intros w Hw; apply Hfr; set_solver].
        split_and!.
        * by apply VStack_binder_pairs.
        * intros w Hw. rewrite fmap_app, elem_of_app, binder_pairs_vars in Hw by done. destruct Hw as [Hw|Hw].
          -- by apply lookup_foldr_delete.
          -- destruct (decide (w ∈ bs.*1)); [by apply lookup_foldr_delete|].
             rewrite lookup_foldr_delete_not_elem_of by done. by apply Hin.
        * intros w Hw. rewrite fmap_app, elem_of_app, binder_pairs_vars in Hw by done.
          rewrite lookup_foldr_delete_not_elem_of by (intros ?; apply Hw; by left). apply Hout'. intros ?; apply Hw; by right.
        * intros w [(Hw & _)%elem_of_list_filter|Hw]%elem_of_app; [done|by apply HY1].
        * intros w Hw. rewrite fmap_app, !elem_of_app, binder_pairs_vars by done.
          rewrite elem_of_list_filter, (HY2 w Hw). tauto.
        * intros n Hn1 Hn2. rewrite fmap_app, elem_of_app, binder_pairs_rights by done.
          intros [Hin2|Hin2]; [|by apply (Hnv n)]. unfold bnames in Hin2.
          apply elem_of_mjoin_fmap in Hin2 as ([z t] & Hb & Hin2).
          apply elem_of_list_fmap in Hb as ([z0 t0] & [= -> ->] & Hb). simpl in Hin2.
          apply elem_of_cons in Hin2 as [->|Hin2]; [done|]. apply elem_of_list_singleton in Hin2 as ->.
          rewrite (Hsa (NAtom (loc_atom (lty_loc t0)))) in Hn2; [done| |done].
          apply elem_of_app. left. apply elem_of_mjoin_fmap. exists (z0, t0). split; [done|]. by right; left.
  Qed.

  Theorem vs_CaSubst e : SafeAR θ e → (∀ c, c ∈ C → NVar (r c) ∉ expr_names e) → CaSubst θ e (vs C r θ [] e).
  Proof.
    intros Hsa Hfr. apply (proj1 vs_casub).
    - split_and!; [constructor|set_solver|done|set_solver|set_solver|set_solver].
    - intros n Hn. by apply Forall_forall with (x := n) in Hsa.
    - intros z Hz c Hc ->. by apply (Hfr c Hc).
  Qed.
End gen.

(** ** [osub] *)

Theorem vrep_CaSubst extra θ e : SafeAR θ e → CaSubst θ e (vrep extra θ e).
Proof.
  intros Hsa. apply vs_CaSubst; [apply vrep_r_inj|apply vrep_r_out| |done|apply vrep_r_expr].
  intros y Hy. by apply elem_of_sub_conf.
Qed.

(** Unconditional: every [osub] result is a capture-avoiding
    substitution. *)
Theorem osub_CaSubst extra θ e : CaSubst θ e (osub extra θ e).
Proof. unfold osub. destruct (decide (SafeAR θ e)); [by apply vrep_CaSubst|apply csub_avoiding_spec]. Qed.

Corollary osub_csub_alpha extra θ e : alpha [] (osub extra θ e) (csub θ e).
Proof. apply (casub_unique θ e); [apply osub_CaSubst|apply csub_spec]. Qed.

Corollary osub_csub_avoiding_alpha extra extra' θ e : alpha [] (osub extra θ e) (csub_avoiding extra' θ e).
Proof. apply (casub_unique θ e); [apply osub_CaSubst|apply csub_avoiding_spec]. Qed.

(** ** Binders *)

Definition vbn (C : list Var) (r : Var → Var) (n : Name) : Name :=
  match n with NVar z => NVar (vb C r z) | _ => n end.

Lemma mjoin_cons {A} (x : list A) (l : list (list A)) : mjoin (x :: l) = x ++ mjoin l.
Proof. done. Qed.

Theorem vs_binders C r :
  (∀ e θa Y, expr_binders (vs C r θa Y e) = vbn C r <$> expr_binders e) ∧
  (∀ p θa Y, pat_binders_names (vs_pat C r θa Y p) = vbn C r <$> pat_binders_names p).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θa Y, expr_binders (vs C r θa Y e) = vbn C r <$> expr_binders e)
    (λ p, ∀ θa Y, pat_binders_names (vs_pat C r θa Y p) = vbn C r <$> pat_binders_names p)); simpl; try done.
  - intros z t e1 e2 IH1 IH2 θa Y. by rewrite IH1, IH2, fmap_app.
  - intros l le e IH θa Y. by rewrite IH.
  - intros R τ e IH θa Y. by rewrite IH.
  - intros w pats IH θa Y. induction IH as [|p ps IHp _ IHps]; simpl; [done|].
    rewrite ?mjoin_cons, IHp, IHps, fmap_app. done.
  - intros K bs e IH θa Y. rewrite IH, fmap_app. f_equal. induction bs as [|[z t] bs IHb]; simpl; [done|].
    do 2 f_equal. exact IHb.
Qed.

Lemma vbn_nonvar C r n : is_var_name n = false → vbn C r n = n.
Proof. by destruct n. Qed.

Lemma filter_vbn C r (l : list Name) :
  filter (λ n, is_var_name n = false) (vbn C r <$> l) = filter (λ n, is_var_name n = false) l.
Proof.
  induction l as [|n l IH]; [done|]. rewrite fmap_cons, !filter_cons. destruct n as [a|R|z].
  - rewrite !decide_True by done. by rewrite IH.
  - rewrite !decide_True by done. by rewrite IH.
  - rewrite !decide_False by (cbn; discriminate). exact IH.
Qed.

(** In the first branch every atom and region binder of [e] is kept, in
    place: [osub]'s binder list is [e]'s, mapped by [vbn]. *)
Theorem osub_safe_binders extra θ e :
  SafeAR θ e → expr_binders (osub extra θ e) = vbn (sub_conf θ) (vrep_r extra θ e) <$> expr_binders e.
Proof. intros Hs. unfold osub. rewrite decide_True by done. apply vs_binders. Qed.

Corollary osub_safe_ar_binders extra θ e :
  SafeAR θ e →
  filter (λ n, is_var_name n = false) (expr_binders (osub extra θ e)) = filter (λ n, is_var_name n = false) (expr_binders e).
Proof. intros Hs. rewrite osub_safe_binders by done. apply filter_vbn. Qed.

(** The freshness [osub] has: a binder is [e]'s own, or newly chosen
    against [extra] and [csub_avoid θ e]. *)
Theorem osub_binders_fresh extra θ e n :
  n ∈ expr_binders (osub extra θ e) → n ∈ expr_binders e ∨ (n ∉ extra ∧ n ∉ csub_avoid θ e).
Proof.
  unfold osub. destruct (decide (SafeAR θ e)) as [Hs|Hs].
  - unfold vrep. rewrite (proj1 (vs_binders _ _)). intros (m & -> & Hm)%elem_of_list_fmap.
    destruct m as [a|R|z]; simpl; [by left|by left|]. unfold vb. destruct (decide (z ∈ sub_conf θ)) as [Hc|Hc]; [|by left].
    right. pose proof (vrep_r_fresh extra θ e z Hc) as Hf. unfold vrep_avoid in Hf. set_solver.
  - intros Hn. right. destruct (proj2 (csub_avoiding_binders extra θ e) n Hn). done.
Qed.

(** The same, binder by binder, in def:value-subst's wording: the binders of
    [osub extra θ e] correspond to [e]'s in order, and each binder either
    keeps its name or bears a name occurring nowhere in [e] (and not in
    [dom θ], nor in a value of [θ]) and not in [extra]. At a step [extra] is
    the transition's footprint, so a renamed binder is fresh for the
    transition. *)
Theorem osub_binders_pointwise extra θ e :
  Forall2 (λ n n', n' = n ∨ (n' ∉ extra ∧ n' ∉ csub_avoid θ e)) (expr_binders e) (expr_binders (osub extra θ e)).
Proof.
  unfold osub. destruct (decide (SafeAR θ e)) as [Hs|Hs].
  - unfold vrep. rewrite (proj1 (vs_binders _ _)). apply Forall2_fmap_r, Forall_Forall2_diag, Forall_forall.
    intros m _. destruct m as [a|R|z]; simpl; [by left|by left|]. unfold vb.
    destruct (decide (z ∈ sub_conf θ)) as [Hc|Hc]; [|by left].
    right. pose proof (vrep_r_fresh extra θ e z Hc) as Hf. unfold vrep_avoid in Hf. set_solver.
  - destruct (csub_avoiding_freshen extra θ e) as (e1 & He1 & ->).
    rewrite (proj1 (proj1 SoCal.Results.Subst.vsub_binders_calls e1 θ)), (freshen_binders _ _ _ He1).
    destruct (gen_supply_spec (csub_avoid θ e ++ extra) (expr_binders e)) as (Hss & _ & Hav).
    unfold csub_avoiding_supply. apply Forall_Forall2_r; [by apply Forall2_length in Hss|].
    apply Forall_forall. intros n' Hn' n. right. split; intros Hin; apply (Hav n' Hn'); set_solver.
Qed.

(** Hence a binder whose name changed bears a name that occurs nowhere in
    [e] and is outside [extra]. *)
Corollary osub_changed_binders extra θ e :
  Forall2 (λ n n', n' ≠ n → n' ∉ extra ∧ n' ∉ expr_names e) (expr_binders e) (expr_binders (osub extra θ e)).
Proof.
  apply (Forall2_impl _ _ _ _ (osub_binders_pointwise extra θ e)).
  intros n n' [->|[H1 H2]] Hne; [done|]. split; [done|]. unfold csub_avoid in H2. set_solver.
Qed.

(** ** No variable in the values: [vsub] *)

Lemma filter_in_nil (l : list Var) : filter (λ z, z ∈ ([] : list Var)) l = [].
Proof. induction l as [|z l IH]; simpl; [done|]. rewrite filter_cons, decide_False by set_solver. done. Qed.

Lemma vs_nil r :
  (∀ e θa, vs [] r θa [] e = vsub θa e) ∧ (∀ p θa, vs_pat [] r θa [] p = vsub_pat θa p).
Proof.
  assert (Hv : ∀ θa w, vval r θa [] w = sv θa w).
  { intros θa [z|l]; simpl; [|done]. destruct (θa !! z); simpl; [done|]. try (rewrite decide_False by set_solver); done. }
  assert (Hb : ∀ z, vb [] r z = z) by (intros z; unfold vb; by rewrite decide_False by set_solver).
  apply (Expr_mutind
    (λ e, ∀ θa, vs [] r θa [] e = vsub θa e) (λ p, ∀ θa, vs_pat [] r θa [] p = vsub_pat θa p)); simpl.
  - intros w θa. by rewrite Hv.
  - intros f locs args θa. f_equal; try (apply list_fmap_ext; intros; apply Hv).
  - intros K l args θa. f_equal; try (apply list_fmap_ext; intros; apply Hv).
  - intros z t e1 e2 IH1 IH2 θa. rewrite Hb, IH1. try (rewrite decide_False by set_solver). by rewrite IH2.
  - intros l le e IH θa. by rewrite IH.
  - intros R τ e IH θa. by rewrite IH.
  - intros w pats IH θa. rewrite Hv. f_equal. induction IH as [|p ps IHp _ IHps]; simpl; [done|]. by rewrite IHp, IHps.
  - intros K bs e IH θa. rewrite filter_in_nil, app_nil_l, IH. f_equal.
    induction bs as [|[z t] bs IHb]; [done|]. rewrite fmap_cons, IHb. cbn. by rewrite ?Hb.
Qed.

Lemma sub_conf_nil θ : (∀ x u, θ !! x = Some u → ∃ l, u = VLoc l) → sub_conf θ = [].
Proof.
  intros Hl. unfold sub_conf. destruct (vars_of (sub_names θ)) as [|y ys] eqn:E; [done|]. exfalso.
  assert (Hy : y ∈ vars_of (sub_names θ)) by (rewrite E; by left).
  apply elem_of_vars_of, elem_of_sub_names in Hy as (x & u & Hxu & Hy). destruct (Hl x u Hxu) as [l ->].
  unfold val_names, loc_names, pos_names in Hy. set_solver.
Qed.

Theorem vrep_nil extra θ e : (∀ x u, θ !! x = Some u → ∃ l, u = VLoc l) → vrep extra θ e = vsub θ e.
Proof. intros Hl. unfold vrep. rewrite (sub_conf_nil θ Hl). apply vs_nil. Qed.

(** Where no binder of [e] bears a name of a substituted value
    ([NoCapture], def:value-subst's no-clash case), the representative is
    the plain replacement: no binder is renamed. *)
Lemma vs_nobind C r :
  (∀ e θa, (∀ z, NVar z ∈ expr_binders e → z ∉ C) → vs C r θa [] e = vsub θa e) ∧
  (∀ p θa, (∀ z, NVar z ∈ pat_binders_names p → z ∉ C) → vs_pat C r θa [] p = vsub_pat θa p).
Proof.
  assert (Hv : ∀ θa w, vval r θa [] w = sv θa w).
  { intros θa [z|l]; simpl; [|done]. destruct (θa !! z); simpl; [done|]. try (rewrite decide_False by set_solver); done. }
  assert (Hb : ∀ z, z ∉ C → vb C r z = z) by (intros z Hz; unfold vb; by rewrite decide_False).
  apply (Expr_mutind
    (λ e, ∀ θa, (∀ z, NVar z ∈ expr_binders e → z ∉ C) → vs C r θa [] e = vsub θa e)
    (λ p, ∀ θa, (∀ z, NVar z ∈ pat_binders_names p → z ∉ C) → vs_pat C r θa [] p = vsub_pat θa p)); simpl.
  - intros w θa _. by rewrite Hv.
  - intros f locs args θa _. f_equal; try (apply list_fmap_ext; intros; apply Hv).
  - intros K l args θa _. f_equal; try (apply list_fmap_ext; intros; apply Hv).
  - intros z t e1 e2 IH1 IH2 θa H.
    assert (Hz : z ∉ C) by (apply H; set_solver).
    rewrite (Hb z Hz), IH1 by (intros; apply H; set_solver).
    match goal with |- context [if ?d then _ else _] => destruct d as [Hc|_]; [by destruct (Hz Hc)|] end.
    by rewrite IH2 by (intros; apply H; set_solver).
  - intros l le e IH θa H. by rewrite IH by (intros; apply H; set_solver).
  - intros R τ e IH θa H. by rewrite IH by (intros; apply H; set_solver).
  - intros w pats IH θa H. rewrite Hv. f_equal.
    induction IH as [|p ps IHp _ IHps]; simpl; [done|]. simpl in H.
    rewrite IHp by (intros; apply H; set_solver). by rewrite IHps by (intros; apply H; set_solver).
  - intros K bs e IH θa H.
    assert (Hbs : ∀ b, b ∈ bs → b.1 ∉ C).
    { intros b Hin. apply H. apply elem_of_app. left. apply elem_of_list_join.
      exists [NVar b.1; NAtom (loc_atom (lty_loc b.2))]. split; [set_solver|]. apply elem_of_list_fmap. by exists b. }
    assert (Hf : filter (λ z, z ∈ C) bs.*1 = []).
    { clear -Hbs. induction bs as [|b bs IHb]; [done|]. rewrite fmap_cons, filter_cons, decide_False by (apply Hbs; set_solver).
      apply IHb. intros b' Hb'. apply Hbs. set_solver. }
    rewrite Hf, app_nil_l, IH by (intros; apply H; set_solver). f_equal.
    clear -Hbs Hb. induction bs as [|[z t] bs IHb]; [done|]. rewrite fmap_cons. cbn.
    rewrite (Hb z) by (apply (Hbs (z, t)); set_solver). f_equal. apply IHb. intros b' Hb'. apply Hbs. set_solver.
Qed.

Theorem osub_nocapture extra θ e : NoCapture θ e → osub extra θ e = vsub θ e.
Proof.
  intros Hnc.
  assert (Hout : ∀ n, n ∈ expr_binders e → n ∉ sub_names θ).
  { intros n Hn (x & u & Hxu & Hu)%elem_of_sub_names. exact (Hnc n Hn x u Hxu Hu). }
  unfold osub. rewrite decide_True.
  - unfold vrep. apply (proj1 (vs_nobind _ _)). intros z Hz Hc. unfold sub_conf in Hc.
    apply elem_of_remove_dups, elem_of_vars_of in Hc. exact (Hout _ Hz Hc).
  - apply Forall_forall. intros n Hn Hs. by destruct (Hout n Hn Hs).
Qed.

(** ** The singleton: [ts] *)

Section single.
  Context (x : Var) (v : Val) (yf : Var) (C : list Var) (r : Var → Var).
  Context (HC : ∀ z, z ∈ C ↔ is_y v z = true) (Hr : ∀ z, z ∈ C → r z = yf).

  Lemma is_y_eq a b : is_y v a = true → is_y v b = true → a = b.
  Proof. unfold is_y. destruct v; [|done]. rewrite !bool_decide_eq_true. congruence. Qed.

  Lemma vb_tb z : vb C r z = tb v yf z.
  Proof.
    unfold vb, tb. destruct (decide (z ∈ C)) as [Hc|Hc].
    - rewrite (proj1 (HC z) Hc). by apply Hr.
    - destruct (is_y v z) eqn:E; [|done]. exfalso. by apply Hc, HC.
  Qed.

  Definition act_map (act : bool) : gmap Var Val := if act then {[x := v]} else ∅.
  Local Notation Act act := (act_map act).
  Local Notation YInv Y yb := (∀ z, z ∈ Y ↔ yb = true ∧ is_y v z = true).

  Lemma vval_tval act yb Y w : YInv Y yb → vval r (Act act) Y w = tval x v yf act yb w.
  Proof.
    intros HY. destruct w as [z|l]; simpl; [|done].
    assert (Hrest : (if decide (z ∈ Y) then VVar (r z) else VVar z) = if yb && is_y v z then VVar yf else VVar z).
    { destruct (decide (z ∈ Y)) as [Hy|Hy].
      - destruct (proj1 (HY z) Hy) as [-> Hz]. rewrite Hz. simpl. f_equal. apply Hr, HC, Hz.
      - destruct yb, (is_y v z) eqn:E; simpl; try done. exfalso. by apply Hy, HY. }
    unfold act_map. destruct act; simpl.
    - destruct (decide (z = x)) as [->|Hne].
      + rewrite lookup_singleton. by rewrite bool_decide_eq_true_2.
      + rewrite lookup_singleton_ne by done. rewrite bool_decide_eq_false_2 by done. done.
    - by rewrite lookup_empty.
  Qed.

  Lemma foldr_delete_single xs :
    foldr delete {[x := v]} xs = if decide (x ∈ xs) then ∅ else ({[x := v]} : gmap Var Val).
  Proof.
    induction xs as [|a xs IH]; simpl; [done|]. rewrite IH. destruct (decide (x ∈ xs)) as [Hin|Hin].
    - rewrite decide_True by set_solver. apply delete_empty.
    - destruct (decide (a = x)) as [->|Hne].
      + rewrite decide_True by set_solver. apply delete_singleton.
      + rewrite decide_False by set_solver. by apply delete_singleton_ne.
  Qed.

  Lemma foldr_delete_empty xs : foldr delete (∅ : gmap Var Val) xs = ∅.
  Proof. induction xs as [|a xs IH]; simpl; [done|]. rewrite IH. apply delete_empty. Qed.

  Theorem vs_ts :
    (∀ e act yb Y, YInv Y yb → vs C r (Act act) Y e = ts x v yf act yb e) ∧
    (∀ p act yb Y, YInv Y yb → vs_pat C r (Act act) Y p = ts_pat x v yf act yb p).
  Proof.
    apply (Expr_mutind
      (λ e, ∀ act yb Y, YInv Y yb → vs C r (Act act) Y e = ts x v yf act yb e)
      (λ p, ∀ act yb Y, YInv Y yb → vs_pat C r (Act act) Y p = ts_pat x v yf act yb p)); simpl.
    - intros w act yb Y HY. by rewrite (vval_tval act yb Y w HY).
    - intros f locs args act yb Y HY. f_equal. apply list_fmap_ext. intros. by apply vval_tval.
    - intros K l args act yb Y HY. f_equal. apply list_fmap_ext. intros. by apply vval_tval.
    - intros z t e1 e2 IH1 IH2 act yb Y HY. rewrite vb_tb, (IH1 act yb Y HY). f_equal.
      replace (delete z (Act act)) with (Act (act && bool_decide (z ≠ x))).
      + apply IH2. intros w. destruct (decide (z ∈ C)) as [Hc|Hc].
        * pose proof (proj1 (HC z) Hc) as Hz. rewrite elem_of_cons, HY, Hz, orb_true_r. split.
          -- intros [->|[_ Hw]]; [done|done].
          -- intros [_ Hw]. left. by apply (is_y_eq w z).
        * assert (Hz : is_y v z = false) by (destruct (is_y v z) eqn:E; [exfalso; by apply Hc, HC|done]).
          by rewrite HY, Hz, orb_false_r.
      + unfold act_map. destruct act; simpl; [|by rewrite delete_empty]. destruct (decide (z = x)) as [->|Hne].
        * rewrite bool_decide_eq_false_2 by (intros H; by apply H). by rewrite delete_singleton.
        * rewrite bool_decide_eq_true_2 by done. by rewrite delete_singleton_ne.
    - intros l le e IH act yb Y HY. by rewrite (IH act yb Y HY).
    - intros R τ e IH act yb Y HY. by rewrite (IH act yb Y HY).
    - intros w pats IH act yb Y HY. rewrite (vval_tval act yb Y w HY). f_equal.
      induction IH as [|p ps IHp _ IHps]; simpl; [done|]. by rewrite (IHp act yb Y HY), IHps.
    - intros K bs e IH act yb Y HY. f_equal.
      + apply list_fmap_ext. intros i [z t] _. simpl. by rewrite vb_tb.
      + replace (foldr delete (Act act) bs.*1) with (Act (act && bool_decide (x ∉ bs.*1))).
        * apply IH. intros w. rewrite elem_of_app, elem_of_list_filter, HY, orb_true_iff, existsb_exists. split.
          -- intros [[Hw Hin]|[Hyb Hw]]; [|by split; [left|]]. apply HC in Hw. split; [right|done].
             exists w. split; [by apply elem_of_list_In|done].
          -- intros [[Hyb|(z & Hz & Ez)] Hw]; [by right|]. left. apply elem_of_list_In in Hz.
             rewrite (is_y_eq w z Hw Ez). split; [by apply HC|done].
        * unfold act_map. destruct act; simpl; [|by rewrite foldr_delete_empty]. rewrite foldr_delete_single.
          destruct (decide (x ∈ bs.*1)) as [Hin|Hin].
          -- rewrite bool_decide_eq_false_2 by (intros H; by apply H). done.
          -- by rewrite bool_decide_eq_true_2.
  Qed.
End single.

Lemma sub_names_singleton x v : sub_names {[x := v]} = val_names v.
Proof. unfold sub_names. rewrite map_to_list_singleton. simpl. by rewrite app_nil_r. Qed.

(** At [{x ↦ v}], [vrep] is [ts] at a fresh [y_f], one lem:subst-val
    accepts ([SoCal.Results.SubstVal.lem_subst_val_any]). *)
Theorem vrep_singleton extra x v e :
  ∃ yf, yf ≠ x ∧ is_y v yf = false ∧ NVar yf ∉ expr_names e ∧ vrep extra {[x := v]} e = ts x v yf true false e.
Proof.
  assert (HC : sub_conf {[x := v]} = match v with VVar y => [y] | VLoc _ => [] end).
  { unfold sub_conf. rewrite sub_names_singleton. by destruct v. }
  destruct v as [y|l].
  - exists (vrep_r extra {[x := VVar y]} e y).
    assert (Hy : y ∈ sub_conf {[x := VVar y]}) by (rewrite HC; by left).
    pose proof (vrep_r_fresh extra {[x := VVar y]} e y Hy) as Hf. unfold vrep_avoid, csub_avoid in Hf.
    rewrite map_to_list_singleton in Hf. simpl in Hf. split_and!.
    + intros Heq. apply Hf. rewrite Heq. set_solver.
    + unfold is_y. apply bool_decide_eq_false. intros Heq. apply Hf. rewrite Heq. set_solver.
    + intros Hin. apply Hf. set_solver.
    + unfold vrep.
      refine (proj1 (vs_ts x (VVar y) (vrep_r extra {[x := VVar y]} e y) (sub_conf {[x := VVar y]})
        (vrep_r extra {[x := VVar y]} e) _ _) e true false [] _).
      * intros z. rewrite HC. unfold is_y. rewrite bool_decide_eq_true. set_solver.
      * intros z Hz. rewrite HC in Hz. apply elem_of_list_singleton in Hz as ->. done.
      * intros z. split; [set_solver|by intros [? _]].
  - exists (tsub_fresh x (VLoc l) e). pose proof (tsub_fresh_spec' x (VLoc l) e) as Hf. split_and!.
    + intros Heq. apply Hf. rewrite Heq. by left.
    + done.
    + intros Hin. apply Hf. right. apply elem_of_app. by right.
    + unfold vrep.
      refine (proj1 (vs_ts x (VLoc l) (tsub_fresh x (VLoc l) e) (sub_conf {[x := VLoc l]})
        (vrep_r extra {[x := VLoc l]} e) _ _) e true false [] _).
      * intros z. rewrite HC. split; [set_solver|done].
      * intros z Hz. rewrite HC in Hz. set_solver.
      * intros z. split; [set_solver|by intros [? _]].
Qed.

(** A typed [let]-bound value captures no atom or region: the first
    branch is taken. *)
Lemma SafeAR_singleton x v e : ArFree v e → SafeAR {[x := v]} e.
Proof.
  intros Har. apply Forall_forall. intros n Hn Hv. rewrite sub_names_singleton in Hv.
  destruct (Har n Hn Hv) as [z ->]. done.
Qed.

Corollary osub_singleton extra x v e :
  ArFree v e → ∃ yf, yf ≠ x ∧ is_y v yf = false ∧ NVar yf ∉ expr_names e ∧
    osub extra {[x := v]} e = ts x v yf true false e.
Proof. intros Har. unfold osub. rewrite decide_True by (by apply SafeAR_singleton). apply vrep_singleton. Qed.

(** ** Sequential composition, under a condition

    [vsub θ₁ (vsub θ₂ e) = vsub (θ₂ ∪ θ₁) e] when [θ₂]'s values are
    locations: they contain no variable for [θ₁] to reach. Without the
    condition, iteration and simultaneous substitution differ
    ([SoCal.Examples.OpSubst.ex_raw_swap]). *)
Definition LocVals (θ : gmap Var Val) : Prop := ∀ x u, θ !! x = Some u → ∃ l, u = VLoc l.

Lemma LocVals_delete θ z : LocVals θ → LocVals (delete z θ).
Proof. intros H x u (_ & Hx)%lookup_delete_Some. by apply (H x). Qed.

Lemma LocVals_foldr_delete θ xs : LocVals θ → LocVals (foldr delete θ xs).
Proof. intros H x u (_ & Hx)%lookup_foldr_delete_Some. by apply (H x). Qed.

Lemma sv_compose θ1 θ2 w : LocVals θ2 → sv θ1 (sv θ2 w) = sv (θ2 ∪ θ1) w.
Proof.
  intros H2. destruct w as [z|l]; simpl; [|done]. destruct (θ2 !! z) as [u|] eqn:E; simpl.
  - destruct (H2 z u E) as [l ->]. by rewrite (lookup_union_Some_l _ _ _ _ E).
  - by rewrite lookup_union_r.
Qed.

Theorem vsub_union_loc :
  (∀ e θ1 θ2, LocVals θ2 → vsub θ1 (vsub θ2 e) = vsub (θ2 ∪ θ1) e) ∧
  (∀ p θ1 θ2, LocVals θ2 → vsub_pat θ1 (vsub_pat θ2 p) = vsub_pat (θ2 ∪ θ1) p).
Proof.
  apply (Expr_mutind
    (λ e, ∀ θ1 θ2, LocVals θ2 → vsub θ1 (vsub θ2 e) = vsub (θ2 ∪ θ1) e)
    (λ p, ∀ θ1 θ2, LocVals θ2 → vsub_pat θ1 (vsub_pat θ2 p) = vsub_pat (θ2 ∪ θ1) p)); simpl.
  - intros w θ1 θ2 H. by rewrite sv_compose.
  - intros f locs args θ1 θ2 H. f_equal. rewrite <-list_fmap_compose. apply list_fmap_ext. intros. by apply sv_compose.
  - intros K l args θ1 θ2 H. f_equal. rewrite <-list_fmap_compose. apply list_fmap_ext. intros. by apply sv_compose.
  - intros z t e1 e2 IH1 IH2 θ1 θ2 H. rewrite IH1, IH2 by (by apply LocVals_delete || done). by rewrite delete_union.
  - intros l le e IH θ1 θ2 H. by rewrite IH.
  - intros R τ e IH θ1 θ2 H. by rewrite IH.
  - intros w pats IH θ1 θ2 H. rewrite sv_compose by done. f_equal.
    induction IH as [|p ps IHp _ IHps]; simpl; [done|]. by rewrite IHp, IHps.
  - intros K bs e IH θ1 θ2 H. rewrite IH by (by apply LocVals_foldr_delete). by rewrite foldr_delete_union.
Qed.

(** ** Results, as def:value-subst defines them

    [VResult fresh θ e e'] reads the definition's notion of a result:
    [e'] is a capture-avoiding instance of [e] under [θ], and its binders,
    taken in order beside [e]'s, are [e]'s except where a binder of [e]
    clashes ([¬ NoCapture θ e]); a renamed binder bears a name occurring
    nowhere in [e] and satisfying [fresh] (at a step: outside the
    transition's names); and two renamed binders that bore different names
    bear different names ([RenamedApart]: def:value-subst's rule that
    renamed binders bearing different names of one sort receive different
    fresh names, while binders that bore the same name may receive the same
    fresh name or different ones; [Name] carries the sort, so binders of
    different sorts never compare equal). The source admits every result;
    [Step] takes [osub], which is one ([osub_result]). Any two results are
    α-equivalent ([vresult_alpha]). Without a clash the plain replacement
    is the only result, syntactically ([vresult_nocapture_exact]). *)

Lemma NoCapture_iff θ e : NoCapture θ e ↔ Forall (λ n, n ∉ sub_names θ) (expr_binders e).
Proof.
  rewrite Forall_forall. split.
  - intros Hnc n Hn (x & u & Hxu & Hu)%elem_of_sub_names. exact (Hnc n Hn x u Hxu Hu).
  - intros H n Hn x u Hxu Hu. apply (H n Hn), elem_of_sub_names. by exists x, u.
Qed.

Global Instance NoCapture_dec θ e : Decision (NoCapture θ e).
Proof.
  destruct (decide (Forall (λ n, n ∉ sub_names θ) (expr_binders e))) as [H|H];
    [left|right]; by rewrite NoCapture_iff.
Defined.

(** Binder lists [bs] (old) and [bs'] (new), position by position: two
    positions whose names both changed and whose old names differ have
    different new names. *)
Definition RenamedApart (bs bs' : list Name) : Prop :=
  ∀ i j n1 n2 m1 m2, bs !! i = Some n1 → bs !! j = Some n2 → bs' !! i = Some m1 → bs' !! j = Some m2 →
    m1 ≠ n1 → m2 ≠ n2 → n1 ≠ n2 → m1 ≠ m2.

Lemma RenamedApart_refl bs : RenamedApart bs bs.
Proof. intros i j n1 n2 m1 m2 H1 _ H1' _ Hne. congruence. Qed.

Lemma RenamedApart_NoDup bs bs' : NoDup bs' → RenamedApart bs bs'.
Proof.
  intros Hnd i j n1 n2 m1 m2 H1 H2 H1' H2' _ _ Hn ->.
  pose proof (NoDup_lookup _ _ _ _ Hnd H1' H2') as ->. congruence.
Qed.

Lemma RenamedApart_fmap (f : Name → Name) bs :
  (∀ a b, f a ≠ a → f b ≠ b → f a = f b → a = b) → RenamedApart bs (f <$> bs).
Proof.
  intros Hf i j n1 n2 m1 m2 H1 H2 H1' H2'. rewrite list_lookup_fmap, H1 in H1'. rewrite list_lookup_fmap, H2 in H2'.
  injection H1' as <-. injection H2' as <-. intros Ha Hb Hn Heq. exact (Hn (Hf _ _ Ha Hb Heq)).
Qed.

Definition VResult (fresh : Name → Prop) (θ : gmap Var Val) (e e' : Expr) : Prop :=
  CaSubst θ e e' ∧
  Forall2 (λ n n', n' ≠ n → ¬ NoCapture θ e ∧ n' ∉ expr_names e ∧ fresh n') (expr_binders e) (expr_binders e') ∧
  RenamedApart (expr_binders e) (expr_binders e').

(** [osub]'s renamed binders that bore different names bear different
    names: in the first branch the renaming is injective on the conflict
    set, in the fallback every binder is newly and distinctly chosen. *)
Theorem osub_renamed_apart extra θ e : RenamedApart (expr_binders e) (expr_binders (osub extra θ e)).
Proof.
  destruct (decide (SafeAR θ e)) as [Hs|Hs].
  - rewrite osub_safe_binders by done. apply RenamedApart_fmap.
    intros [a|R|z] [a'|R'|z']; simpl; try congruence. unfold vb.
    destruct (decide (z ∈ sub_conf θ)) as [Hz|]; [|congruence].
    destruct (decide (z' ∈ sub_conf θ)) as [Hz'|]; [|congruence].
    intros _ _ Heq. injection Heq as Heq. by rewrite (vrep_r_inj extra θ e z z' Hz Hz' Heq).
  - unfold osub. rewrite decide_False by done. apply RenamedApart_NoDup, csub_avoiding_binders.
Qed.

Theorem osub_result extra θ e : VResult (λ n, n ∉ extra) θ e (osub extra θ e).
Proof.
  split_and!; [apply osub_CaSubst| |apply osub_renamed_apart]. destruct (decide (NoCapture θ e)) as [Hnc|Hnc].
  - rewrite (osub_nocapture extra θ e Hnc), (proj1 (proj1 SoCal.Results.Subst.vsub_binders_calls e θ)).
    apply Forall_Forall2_diag, Forall_forall. intros n _ Hne. by destruct Hne.
  - apply (Forall2_impl _ _ _ _ (osub_changed_binders extra θ e)). intros n n' H Hne.
    destruct (H Hne) as [H1 H2]. done.
Qed.

Theorem vresult_alpha fresh1 fresh2 θ e e1 e2 :
  VResult fresh1 θ e e1 → VResult fresh2 θ e e2 → CaSubst ∅ e1 e2.
Proof. intros [H1 _] [H2 _]. by apply (casub_unique_empty θ e). Qed.

Theorem vsub_result fresh θ e : NoCapture θ e → VResult fresh θ e (vsub θ e).
Proof.
  intros Hnc. unfold VResult. rewrite (proj1 (proj1 SoCal.Results.Subst.vsub_binders_calls e θ)).
  split_and!; [by apply vsub_casub| |apply RenamedApart_refl].
  apply Forall_Forall2_diag, Forall_forall. intros n _ Hne. by destruct Hne.
Qed.

Lemma VResult_mono (P Q : Name → Prop) θ e e' : (∀ n, P n → Q n) → VResult P θ e e' → VResult Q θ e e'.
Proof.
  intros HPQ (Hc & Hb & Hr). split_and!; [done| |done].
  eapply Forall2_impl; [exact Hb|]. intros n n' H Hne. destruct (H Hne) as (H1 & H2 & H3). auto.
Qed.

(** def:value-subst's first case, exactly: where no binder clashes, a
    result is the plain replacement and nothing else — syntactic equality,
    not α-equivalence. A result keeps every binder's name, so it and
    [vsub θ e] are α-equivalent with the same binders, hence equal
    ([alpha_eq_binders]). *)
Theorem vresult_nocapture_exact fresh θ e e' : NoCapture θ e → VResult fresh θ e e' ↔ e' = vsub θ e.
Proof.
  intros Hnc. split; [|intros ->; by apply vsub_result].
  intros (Hc & Hb & _).
  assert (Hbe : expr_binders e = expr_binders e').
  { apply (Forall2_eq_of (λ n n', n' ≠ n → ¬ NoCapture θ e ∧ n' ∉ expr_names e ∧ fresh n')); [|done].
    intros n n' H. destruct (decide (n' = n)) as [->|Hne]; [done|]. by destruct (proj1 (H Hne)). }
  apply alpha_eq_binders.
  - apply (casub_unique θ e); [done|by apply vsub_casub].
  - by rewrite <- Hbe, (proj1 (proj1 SoCal.Results.Subst.vsub_binders_calls e θ)).
Qed.
