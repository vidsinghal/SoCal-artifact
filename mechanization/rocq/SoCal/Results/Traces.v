(** * Static allocation-environment traces: facts

    - [traces_nonempty]: a valid clause-complete derivation of an
      expression or clause judgment has a trace; hence [W_all_sub_W].
    - [IsTrace_rel], [W_rel], [W_all_rel], [FirstRead_rel],
      [MustAgree_rel]: invariance under typing-tree equivalence.
    - Flattening. [flatten_exists]: finite blocks admit an ordinary
      event-list flattening; [flatten_finite]: only finite blocks do;
      [flatten_kproj]: every flattening has the trace's keywise
      projections, so every write enumeration gives the same projections
      ([flatten_eproj_unique]) and the same derived sets
      ([flatten_writes], [flatten_first_read]).
    - [traces_finite_WfDecl]: under [⊢data] every block of every trace is
      finite, so every trace has a flattening ([traces_flatten_WfDecl]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide
  Envs Results.Envs Deriv Results.Deriv Typing Results.Typing Results.AllocDomain Flow Results.Flow Traces.

(** ** Trace equality *)

#[global] Instance BlockEq_equiv : Equivalence BlockEq.
Proof.
  split.
  - intros []; simpl; done.
  - intros [] []; simpl; try done; intros H q; by rewrite H.
  - intros [] [] []; simpl; try done; [congruence|]. intros H1 H2 q. by rewrite H1, H2.
Qed.

Lemma block_kproj_eq q b1 b2 : BlockEq b1 b2 → block_kproj q b1 = block_kproj q b2.
Proof. destruct b1, b2; simpl; try done; [intros ->|intros H; by rewrite H]; done. Qed.

Lemma kproj_cons q b tr : kproj q (b :: tr) = block_kproj q b ++ kproj q tr.
Proof. done. Qed.

Lemma kproj_eq q tr1 tr2 : TraceEq tr1 tr2 → kproj q tr1 = kproj q tr2.
Proof. induction 1 as [|b1 b2 tr1 tr2 Hb _ IH]; [done|]. by rewrite !kproj_cons, (block_kproj_eq q b1 b2 Hb), IH. Qed.

(** The derived predicates on a trace read only its keywise projections. *)
Lemma writes_eq q tr1 tr2 : TraceEq tr1 tr2 → writes q tr1 ↔ writes q tr2.
Proof. intros H. unfold writes. by rewrite (kproj_eq q _ _ H). Qed.

Lemma first_read_eq q tr1 tr2 : TraceEq tr1 tr2 → first_read q tr1 ↔ first_read q tr2.
Proof. intros H. unfold first_read. by rewrite (kproj_eq q _ _ H). Qed.

Lemma kproj_app q tr1 tr2 : kproj q (tr1 ++ tr2) = kproj q tr1 ++ kproj q tr2.
Proof. unfold kproj. by rewrite fmap_app, join_app. Qed.

(** ** Nonemptiness *)

Section nonempty.
  Context {DD : Decls} {FD : list FunDecl}.

  Ltac bad Hv := let Hbad := fresh "Hbad" in
    apply TValid_adequacy in Hv as [Hbad _]; unfold RuleConcl in Hbad; simpl in Hbad; contradiction.

  Theorem traces_nonempty t :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → ∃ tr, IsTrace DD t tr.
  Proof.
    induction t as [lab ks IH] using rtree_ind'. intros Hv Hcc HE.
    assert (IHk : ∀ i k, ks !! i = Some k → ∃ tr, IsTrace DD k tr).
    { intros i k Hk. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|by eapply TValid_child
        |by eapply ClauseComplete_child|by eapply TValid_child_expclause]. }
    destruct lab as [r J].
    destruct J as [[Θ [Γ Σ C] [A N U] e t [A' N' U']]|[Θ s [Γ Σ C] [A N U] p t [A' N' U']]|j|j]; simpl in HE; try done.
    - destruct r as [| |ts xs ef|τs Ls Ls'|mid| |sc| |τs L0| | |A2 U2|Nb|R L]; try (bad Hv).
      + eexists. apply IT_leaf. by left.
      + eexists. apply IT_leaf. by right; left.
      + eexists. apply IT_leaf. by right; right; left.
      + eexists. apply IT_leaf. by right; right; right.
      + destruct e as [| | |x t1 e1 e2| | |]; try (bad Hv).
        apply adequacy_Let in Hv as (k0 & k1 & -> & _).
        destruct (IHk 0 k0 eq_refl) as [tr0 H0], (IHk 1 k1 eq_refl) as [tr1 H1].
        eexists. by apply IT_let.
      + destruct e as [| | | | | |v pats]; try (bad Hv).
        apply ClauseComplete_node in Hcc as [Hn _]. specialize (Hn (length pats) eq_refl).
        apply adequacy_Case in Hv as (_ & Hlen & _).
        destruct (lookup_lt_is_Some_2 ks 1) as [k Hk]; [lia|].
        destruct (IHk 1 k Hk) as [tr Htr]. exists tr. by eapply (IT_case _ _ _ 1 k).
      + destruct e as [| | | |l [R τ| | |] e0| |]; try (bad Hv).
        apply adequacy_Start in Hv as (_ & k & -> & _). destruct (IHk 0 k eq_refl) as [tr Htr].
        eexists. apply IT_prefix; [by left|done].
      + destruct e as [| | | |l [|l' K| |] e0| |]; try (bad Hv).
        apply adequacy_Tags in Hv as (_ & k & -> & _). destruct (IHk 0 k eq_refl) as [tr Htr].
        eexists. apply IT_prefix; [by right; left|done].
      + destruct e as [| | | |l [| | |l' K jj t0] e0| |]; try (bad Hv).
        apply adequacy_Field in Hv as (_ & k & -> & _). destruct (IHk 0 k eq_refl) as [tr Htr].
        eexists. apply IT_prefix; [by right; right; left|done].
      + destruct e as [| | | |l [| |t'|] e0| |]; try (bad Hv).
        apply adequacy_After in Hv as (_ & k & -> & _). destruct (IHk 0 k eq_refl) as [tr Htr].
        eexists. apply IT_prefix; [by right; right; right|done].
      + destruct e as [| | | | |R τa e0|]; try (bad Hv).
        apply adequacy_LetRegion in Hv as (_ & k & -> & _). destruct (IHk 0 k eq_refl) as [tr Htr].
        eexists. by eapply IT_letregion.
    - destruct r; try (bad Hv). destruct p as [K bs e0].
      apply adequacy_Pattern in Hv as (_ & k & -> & _). destruct (IHk 0 k eq_refl) as [tr Htr].
      eexists. by apply IT_pattern.
  Qed.

  (** [W_all(D) ⊆ W(D)]. *)
  Corollary W_all_sub_W t q :
    TValid DD FD t → ClauseComplete t → ExpClause (tconcl t) → W_all DD t q → W DD t q.
  Proof. intros Hv Hc HE Hall. destruct (traces_nonempty t Hv Hc HE) as [tr Htr]. exists tr. split; [done|by apply Hall]. Qed.
End nonempty.

(** ** Case-free derivations have one trace *)

(** No T-Case node, at the root or beneath. *)
Definition CaseFree (t : rtree TLabel) : Prop :=
  ∀ p lab, label_at t p = Some lab → rule_name (lrule lab) ≠ NCaseR.

Lemma CaseFree_root lab ks : CaseFree (RNode lab ks) → rule_name (lrule lab) ≠ NCaseR.
Proof. intros H. by apply (H []). Qed.

Lemma CaseFree_child lab ks i k : CaseFree (RNode lab ks) → ks !! i = Some k → CaseFree k.
Proof. intros H Hk p lab' Hl. apply (H (i :: p)). unfold label_at in *. simpl. by rewrite Hk. Qed.

Section casefree.
  Context {DD : Decls}.

  Ltac names := unfold leaf_rule, prefix_rule in *; repeat match goal with H : _ ∨ _ |- _ => destruct H end; congruence.

  (** The source: "Where D contains no T-Case node, D has exactly one
      trace and the two sets are equal." *)
  Theorem trace_unique_casefree t tr1 tr2 : CaseFree t → IsTrace DD t tr1 → IsTrace DD t tr2 → tr1 = tr2.
  Proof.
    intros Hcf H1. revert tr2 Hcf. induction H1 as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH
      |lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH]; intros tr' Hcf H2; inversion H2; subst; try names.
    - f_equal. apply IH; [by apply (CaseFree_child lab [k] 0)|done].
    - apply IH; [by apply (CaseFree_child lab [k] 0)|done].
    - assert (R = R0) as -> by congruence. f_equal. apply IH; [by apply (CaseFree_child lab [k] 0)|done].
    - f_equal; [apply IH0; [by apply (CaseFree_child lab [k0; k1] 0)|done]|apply IH1; [by apply (CaseFree_child lab [k0; k1] 1)|done]].
    - exfalso. by apply (CaseFree_root lab ks).
  Qed.

  Corollary W_all_casefree t q : CaseFree t → (∃ tr, IsTrace DD t tr) → W DD t q ↔ W_all DD t q.
  Proof.
    intros Hcf [tr0 H0]. split.
    - intros (tr & Htr & Hq) tr' Htr'. by rewrite <-(trace_unique_casefree t tr tr' Hcf Htr Htr').
    - intros Hall. exists tr0. split; [done|by apply Hall].
  Qed.
End casefree.

(** ** Invariance under typing-tree equivalence *)

Section rel.
  Context {DD : Decls}.

  Lemma own_block_rel l1 l2 : LabelEq l1 l2 → own_block DD l1 = own_block DD l2.
  Proof.
    destruct l1 as [r1 J1], l2 as [r2 J2]. intros [Hr HJ]. unfold own_block. simpl in *.
    destruct J1 as [j1|j1|j1|j1], J2 as [j2|j2|j2|j2]; simpl in HJ; try contradiction;
      destruct r1, r2; simpl in Hr; try discriminate; try contradiction; try done.
    all: destruct j1, j2; destruct HJ as (HΘ & _ & _ & He & Ht & _); simpl in *; by subst.
  Qed.

  Lemma letregion_of_rel l1 l2 : LabelEq l1 l2 → letregion_of l1 = letregion_of l2.
  Proof.
    destruct l1 as [r1 J1], l2 as [r2 J2]. intros [_ HJ]. unfold letregion_of. simpl in *.
    destruct J1, J2; simpl in HJ; try contradiction; try done. destruct HJ as (_ & _ & _ & -> & _). done.
  Qed.

  Lemma rule_name_rel l1 l2 : LabelEq l1 l2 → rule_name (lrule l1) = rule_name (lrule l2).
  Proof. intros [Hr _]. by apply RuleEq_name. Qed.

  Lemma IsTrace_rel_1 t u tr : rtree_rel LabelEq t u → IsTrace DD t tr → IsTrace DD u tr.
  Proof.
    intros Hr Ht. revert u Hr. induction Ht as [lab ks Hl|lab k tr Hp _ IH|lab k tr Hp _ IH|lab k tr R Hp HR _ IH
      |lab k0 k1 tr0 tr1 Hp _ IH0 _ IH1|lab ks i k tr Hp Hi Hk _ IH]; intros [lab' ks'] Hrel;
      apply rtree_rel_node in Hrel as [HL Hks]; pose proof (rule_name_rel _ _ HL) as Hn.
    - rewrite (own_block_rel _ _ HL). apply IT_leaf. by rewrite <-Hn.
    - inversion Hks as [|? k' ? ? Hkk Hnil]; subst. inversion Hnil; subst.
      rewrite (own_block_rel _ _ HL). apply IT_prefix; [by rewrite <-Hn|by apply IH].
    - inversion Hks as [|? k' ? ? Hkk Hnil]; subst. inversion Hnil; subst.
      apply IT_pattern; [by rewrite <-Hn|by apply IH].
    - inversion Hks as [|? k' ? ? Hkk Hnil]; subst. inversion Hnil; subst.
      apply IT_letregion; [by rewrite <-Hn|by rewrite <-(letregion_of_rel _ _ HL)|by apply IH].
    - inversion Hks as [|? k0' ? ? Hk0 Hrest]; subst. inversion Hrest as [|? k1' ? ? Hk1 Hnil]; subst.
      inversion Hnil; subst. apply IT_let; [by rewrite <-Hn|by apply IH0|by apply IH1].
    - destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & Hkk).
      eapply IT_case; [by rewrite <-Hn|exact Hi|exact Hk'|by apply IH].
  Qed.

  Theorem IsTrace_rel t u tr : rtree_rel LabelEq t u → IsTrace DD t tr ↔ IsTrace DD u tr.
  Proof. intros Hr. split; [by apply IsTrace_rel_1|apply IsTrace_rel_1; by symmetry]. Qed.

  Theorem W_rel t u q : rtree_rel LabelEq t u → W DD t q ↔ W DD u q.
  Proof. intros Hr. unfold W. by setoid_rewrite (IsTrace_rel t u _ Hr). Qed.

  Theorem W_all_rel t u q : rtree_rel LabelEq t u → W_all DD t q ↔ W_all DD u q.
  Proof. intros Hr. unfold W_all. by setoid_rewrite (IsTrace_rel t u _ Hr). Qed.

  Theorem FirstRead_rel t u q : rtree_rel LabelEq t u → FirstRead DD t q ↔ FirstRead DD u q.
  Proof. intros Hr. unfold FirstRead. by setoid_rewrite (IsTrace_rel t u _ Hr). Qed.

  Lemma OwnRead_rel l1 l2 q : LabelEq l1 l2 → OwnRead DD l1 q ↔ OwnRead DD l2 q.
  Proof. intros H. unfold OwnRead. by rewrite (own_block_rel _ _ H). Qed.

  Lemma OwnWrite_rel l1 l2 q : LabelEq l1 l2 → OwnWrite DD l1 q ↔ OwnWrite DD l2 q.
  Proof. intros H. unfold OwnWrite. by rewrite (own_block_rel _ _ H). Qed.

  Lemma map_lookup_rel (ks ks' : list (rtree TLabel)) (f : rtree TLabel → Pos → Prop) i q :
    Forall2 (λ k k', ∀ q, f k q ↔ f k' q) ks ks' →
    (∃ M, List.map f ks !! i = Some M ∧ M q) ↔ (∃ M, List.map f ks' !! i = Some M ∧ M q).
  Proof.
    intros H. rewrite !list_lookup_map_std. split.
    - intros (M & HM & Hq). destruct (ks !! i) as [k|] eqn:Hk; simpl in HM; [|done]. injection HM as <-.
      destruct (Forall2_lookup_l _ _ _ _ _ H Hk) as (k' & Hk' & Hkk). rewrite Hk'. eexists. split; [done|]. by apply Hkk.
    - intros (M & HM & Hq). destruct (ks' !! i) as [k'|] eqn:Hk'; simpl in HM; [|done]. injection HM as <-.
      destruct (Forall2_lookup_r _ _ _ _ _ H Hk') as (k & Hk & Hkk). rewrite Hk. eexists. split; [done|]. by apply Hkk.
  Qed.

  Theorem MustAgree_rel t u q : rtree_rel LabelEq t u → MustAgree DD t q ↔ MustAgree DD u q.
  Proof.
    revert u q. induction t as [lab ks IH] using rtree_ind'. intros [lab' ks'] q Hrel.
    apply rtree_rel_node in Hrel as [HL Hks]. pose proof (rule_name_rel _ _ HL) as Hn. simpl. rewrite <-Hn.
    assert (HF : Forall2 (λ k k', ∀ q, MustAgree DD k q ↔ MustAgree DD k' q) ks ks').
    { clear Hn. induction Hks as [|k k' ks ks' Hkk Hks IHks]; constructor.
      - inversion IH; subst. intros q'. eauto.
      - apply IHks. by inversion IH. }
    assert (HW : ∀ i k k', ks !! i = Some k → ks' !! i = Some k' → ∀ q, W DD k q ↔ W DD k' q).
    { intros i k k' Hk Hk' q'. apply W_rel. destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k'' & Hk'' & H).
      rewrite Hk' in Hk''. by injection Hk'' as <-. }
    assert (Hk0 : (∃ k0, ks !! 0 = Some k0 ∧ ¬ W DD k0 q) ↔ (∃ k0, ks' !! 0 = Some k0 ∧ ¬ W DD k0 q)).
    { split; intros (k0 & Hk0 & Hw).
      - destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk0) as (k0' & Hk0' & _). exists k0'. split; [done|].
        by rewrite <-(HW 0 k0 k0' Hk0 Hk0').
      - destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk0) as (k0' & Hk0' & _). exists k0'. split; [done|].
        by rewrite (HW 0 k0' k0 Hk0' Hk0). }
    assert (Hc : (∃ i M, 1 ≤ i ∧ List.map (MustAgree DD) ks !! i = Some M ∧ M q) ↔
                 (∃ i M, 1 ≤ i ∧ List.map (MustAgree DD) ks' !! i = Some M ∧ M q)).
    { split; intros (i & M & Hi & HM & Hq).
      - destruct (proj1 (map_lookup_rel ks ks' _ i q HF) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). eauto.
      - destruct (proj2 (map_lookup_rel ks ks' _ i q HF) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). eauto. }
    assert (Ha : Asym DD ks q ↔ Asym DD ks' q).
    { unfold Asym. split; intros [(i & k & Hi & Hk & Hw) Hn'].
      - destruct (Forall2_lookup_l _ _ _ _ _ Hks Hk) as (k' & Hk' & _). split.
        + exists i, k'. split_and!; [done|done|]. by rewrite <-(HW i k k' Hk Hk').
        + intros Hall. apply Hn'. intros j kj Hj Hkj. destruct (Forall2_lookup_l _ _ _ _ _ Hks Hkj) as (kj' & Hkj' & _).
          rewrite (HW j kj kj' Hkj Hkj'). by apply (Hall j kj').
      - destruct (Forall2_lookup_r _ _ _ _ _ Hks Hk) as (k0 & Hki & _). split.
        + exists i, k0. split_and!; [done|done|]. by rewrite (HW i k0 k Hki Hk).
        + intros Hall. apply Hn'. intros j kj Hj Hkj. destruct (Forall2_lookup_r _ _ _ _ _ Hks Hkj) as (kj0 & Hkj0 & _).
          rewrite <-(HW j kj0 kj Hkj0 Hkj). by apply (Hall j kj0). }
    destruct (rule_name (lrule lab)); try done.
    all: repeat first [rewrite (OwnRead_rel _ _ q HL) | rewrite (OwnWrite_rel _ _ q HL)
      | rewrite (letregion_of_rel _ _ HL) | rewrite (map_lookup_rel ks ks' _ 0 q HF)
      | rewrite (map_lookup_rel ks ks' _ 1 q HF) | rewrite Hk0 | rewrite Hc | rewrite Ha]; done.
  Qed.
End rel.

(** ** Flattenings *)

Lemma filter_key_nodup (l : list Pos) q :
  NoDup l → filter (λ e, ev_key e = q) (EWrite <$> l) = if decide (q ∈ l) then [EWrite q] else [].
Proof.
  induction 1 as [|x l Hx Hnd IH]; [done|].
  rewrite fmap_cons, filter_cons, IH. change (ev_key (EWrite x)) with x. destruct (decide (x = q)) as [->|Hne].
  - rewrite decide_False by done. rewrite decide_True by (by left). done.
  - destruct (decide (q ∈ l)) as [Hq|Hq].
    + rewrite decide_True by (by right). done.
    + rewrite decide_False; [done|]. intros [->|?]%elem_of_cons; done.
Qed.

Lemma flatten_block_kproj b evs q : FlattensBlock b evs → eproj q evs = block_kproj q b.
Proof.
  unfold eproj. destruct b as [q'|w]; simpl.
  - intros ->. rewrite filter_cons, filter_nil. simpl. destruct (decide (q' = q)) as [->|]; done.
  - intros (l & Hnd & Hl & ->). rewrite filter_key_nodup by done.
    destruct (w q) eqn:Hw.
    + rewrite decide_True; [done|]. by apply Hl.
    + rewrite decide_False; [done|]. intros Hq%Hl. congruence.
Qed.

(** Every flattening has the trace's keywise projections. *)
Theorem flatten_kproj tr evs q : Flattens tr evs → eproj q evs = kproj q tr.
Proof.
  induction 1 as [|b tr e1 e2 Hb _ IH]; [done|]. unfold eproj in *. rewrite filter_app, IH.
  unfold kproj. simpl. f_equal. by apply flatten_block_kproj.
Qed.

(** Hence any two write enumerations agree key by key. *)
Corollary flatten_eproj_unique tr evs1 evs2 q : Flattens tr evs1 → Flattens tr evs2 → eproj q evs1 = eproj q evs2.
Proof. intros H1 H2. by rewrite (flatten_kproj _ _ q H1), (flatten_kproj _ _ q H2). Qed.

(** And the derived sets read on a flattening are the symbolic ones. *)
Corollary flatten_writes tr evs q : Flattens tr evs → writes q tr ↔ ev_writes q evs.
Proof.
  intros H. unfold writes, ev_writes. rewrite <-(flatten_kproj _ _ q H). unfold eproj.
  rewrite elem_of_list_filter. simpl. split; [by intros [_ ?]|done].
Qed.

Corollary flatten_first_read tr evs q : Flattens tr evs → first_read q tr ↔ ev_first_read q evs.
Proof. intros H. unfold first_read, ev_first_read. by rewrite (flatten_kproj _ _ q H). Qed.

(** Finite blocks admit flattenings; only finite blocks do. *)
Theorem flatten_exists tr : Forall BlockFinite tr → ∃ evs, Flattens tr evs.
Proof.
  induction 1 as [|b tr Hb _ [evs IH]].
  - exists []. constructor.
  - destruct b as [q|w].
    + exists (ERead q :: evs). by apply (F_cons _ _ [ERead q]).
    + destruct Hb as [l Hl]. exists ((EWrite <$> remove_dups l) ++ evs). apply F_cons; [|done].
      exists (remove_dups l). split_and!; [apply NoDup_remove_dups| |done]. intros q. by rewrite elem_of_remove_dups.
Qed.

Theorem flatten_finite tr evs : Flattens tr evs → Forall BlockFinite tr.
Proof.
  induction 1 as [|b tr e1 e2 Hb _ IH]; constructor; [|done].
  destruct b as [q|w]; simpl in *; [done|]. destruct Hb as (l & _ & Hl & _). by exists l.
Qed.

(** ** Finite blocks under [⊢data] *)

Section wf.
  Context {DD : Decls}.

  Lemma region_set_finite Θ R : WfDecl DD → ∃ l : list Pos, ∀ q, region_set DD Θ R q = true ↔ q ∈ l.
  Proof.
    intros Hwf. destruct (Θ !! R) as [τR|] eqn:HΘ.
    - exists ((λ π, MkPos R π) <$> paths_of DD τR). intros [R' π].
      unfold region_set. rewrite bool_decide_eq_true, elem_of_list_fmap. unfold PathsReg. simpl. rewrite HΘ. split.
      + intros [-> (τ & [= <-] & Hp)]. exists π. split; [done|]. by apply paths_of_spec.
      + intros (π' & [= -> ->] & Hp). split; [done|]. exists τR. split; [done|]. by apply (paths_of_spec _ _ Hwf).
    - exists []. intros q. unfold region_set. rewrite bool_decide_eq_true. unfold PathsReg. rewrite HΘ.
      split; [by intros [_ (? & ? & _)]|by intros ?%not_elem_of_nil].
  Qed.

  Lemma desc_set_finite Θ ρ : WfDecl DD → ∃ l : list Pos, ∀ q, desc_set DD Θ ρ q = true ↔ q ∈ l.
  Proof.
    intros Hwf. destruct (Θ !! pos_region ρ) as [τR|] eqn:HΘ.
    - destruct (type_at_exact DD τR (pos_path ρ)) as [τ|] eqn:Ht.
      + apply type_at_exact_spec in Ht.
        exists ((λ πc, MkPos (pos_region ρ) (pos_path ρ ++ πc)) <$> paths_of DD τ). intros [R' π].
        unfold desc_set. rewrite bool_decide_eq_true, elem_of_list_fmap. unfold DescAt, Desc. simpl. rewrite HΘ. split.
        * intros [-> (τR' & [= <-] & (τ' & πc & Ht' & Hp & ->))].
          rewrite (TypeAt_functional _ _ _ _ Ht Ht'). exists πc. split; [done|]. by apply paths_of_spec.
        * intros (πc & [= -> ->] & Hp). split; [done|]. exists τR. split; [done|].
          exists τ, πc. split_and!; [done|by apply (paths_of_spec _ _ Hwf)|done].
      + exists []. intros q. unfold desc_set. rewrite bool_decide_eq_true. unfold DescAt, Desc. rewrite HΘ.
        split; [|by intros ?%not_elem_of_nil].
        intros [_ (τR' & [= <-] & (τ & πc & Hta & _))]. apply type_at_exact_spec in Hta. congruence.
    - exists []. intros q. unfold desc_set. rewrite bool_decide_eq_true. unfold DescAt. rewrite HΘ.
      split; [by intros [_ (? & ? & _)]|by intros ?%not_elem_of_nil].
  Qed.

  Lemma own_block_finite lab : WfDecl DD → Forall BlockFinite (own_block DD lab).
  Proof.
    intros Hwf. destruct lab as [r J]. unfold own_block. simpl.
    repeat match goal with
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor
    | |- BlockFinite (BRead _) => exact I
    | |- BlockFinite (BWrite (desc_set _ _ _)) => by apply desc_set_finite
    | |- BlockFinite (BWrite (region_set _ _ _)) => by apply region_set_finite
    | |- BlockFinite (BWrite (λ q, bool_decide (q = ?x))) =>
        exists [x]; intros q; rewrite bool_decide_eq_true; set_solver
    | |- Forall _ (match ?e with _ => _ end) => destruct e
    end.
  Qed.

  Lemma erase_finite R tr : Forall BlockFinite tr → Forall BlockFinite (erase R tr).
  Proof.
    induction 1 as [|b tr Hb _ IH]; [constructor|]. unfold erase. simpl.
    destruct b as [q|w]; simpl.
    - destruct (decide _); [done|]. by constructor.
    - constructor; [|done]. destruct Hb as [l Hl]. exists (filter (λ q, pos_region q ≠ R) l). intros q.
      rewrite andb_true_iff, Hl, bool_decide_eq_true, elem_of_list_filter. tauto.
  Qed.

  Theorem traces_finite_WfDecl t tr : WfDecl DD → IsTrace DD t tr → Forall BlockFinite tr.
  Proof.
    intros Hwf. induction 1; try done.
    - by apply own_block_finite.
    - apply Forall_app. split; [by apply own_block_finite|done].
    - by apply erase_finite.
    - by apply Forall_app.
  Qed.

  Corollary traces_flatten_WfDecl t tr : WfDecl DD → IsTrace DD t tr → ∃ evs, Flattens tr evs.
  Proof. intros Hwf Ht. by apply flatten_exists, (traces_finite_WfDecl t). Qed.
End wf.

(** ** Set-level flattening *)

(** Every trace of [t] has a finite flattening. *)
Definition TracesFlatten (DD : Decls) (t : rtree TLabel) : Prop := ∀ tr, IsTrace DD t tr → ∃ evs, Flattens tr evs.

(** The derived sets read off ordinary event lists: on some flattening
    of some trace ([W_flat]), and on every flattening of some trace that
    has one ([W_flat_all]). *)
Definition W_flat (DD : Decls) (t : rtree TLabel) (q : Pos) : Prop :=
  ∃ tr evs, IsTrace DD t tr ∧ Flattens tr evs ∧ ev_writes q evs.
Definition W_flat_all (DD : Decls) (t : rtree TLabel) (q : Pos) : Prop :=
  ∃ tr, IsTrace DD t tr ∧ (∃ evs, Flattens tr evs) ∧ ∀ evs, Flattens tr evs → ev_writes q evs.

Section setlevel.
  Context {DD : Decls}.

  Lemma TracesFlatten_WfDecl t : WfDecl DD → TracesFlatten DD t.
  Proof. intros Hwf tr Ht. by apply (traces_flatten_WfDecl (DD := DD) t). Qed.

  Theorem W_flat_iff t q : TracesFlatten DD t → W DD t q ↔ W_flat DD t q.
  Proof.
    intros Hf. split.
    - intros (tr & Ht & Hq). destruct (Hf tr Ht) as [evs He]. exists tr, evs. split_and!; [done|done|].
      by apply (flatten_writes tr).
    - intros (tr & evs & Ht & He & Hq). exists tr. split; [done|]. by apply (flatten_writes tr evs q He).
  Qed.

  Theorem W_flat_all_iff t q : TracesFlatten DD t → W DD t q ↔ W_flat_all DD t q.
  Proof.
    intros Hf. split.
    - intros (tr & Ht & Hq). exists tr. split_and!; [done|by apply Hf|]. intros evs He. by apply (flatten_writes tr).
    - intros (tr & Ht & [evs He] & Hall). exists tr. split; [done|]. by apply (flatten_writes tr evs q He), Hall.
  Qed.

  (** [W_all], over every permitted enumeration of every trace. The
      forward direction needs no hypothesis; the converse needs every
      trace to have a flattening, since a trace with none would otherwise
      be dropped ([ex_cyclic_W_all_flat_vacuous]). *)
  Theorem W_all_flat_1 t q : W_all DD t q → ∀ tr evs, IsTrace DD t tr → Flattens tr evs → ev_writes q evs.
  Proof. intros Hall tr evs Ht He. by apply (flatten_writes tr evs q He), Hall. Qed.

  Theorem W_all_flat_iff t q :
    TracesFlatten DD t → W_all DD t q ↔ ∀ tr evs, IsTrace DD t tr → Flattens tr evs → ev_writes q evs.
  Proof.
    intros Hf. split; [apply W_all_flat_1|]. intros Hall tr Ht. destruct (Hf tr Ht) as [evs He].
    by apply (flatten_writes tr evs q He), (Hall tr evs).
  Qed.

  Theorem FirstRead_flat_iff t q :
    TracesFlatten DD t →
    (FirstRead DD t q ↔ ∃ tr evs, IsTrace DD t tr ∧ Flattens tr evs ∧ ev_first_read q evs) ∧
    (FirstRead DD t q ↔ ∃ tr, IsTrace DD t tr ∧ (∃ evs, Flattens tr evs) ∧
       ∀ evs, Flattens tr evs → ev_first_read q evs).
  Proof.
    intros Hf. split; split.
    - intros (tr & Ht & Hq). destruct (Hf tr Ht) as [evs He]. exists tr, evs. split_and!; [done|done|].
      by apply (flatten_first_read tr).
    - intros (tr & evs & Ht & He & Hq). exists tr. split; [done|]. by apply (flatten_first_read tr evs q He).
    - intros (tr & Ht & Hq). exists tr. split_and!; [done|by apply Hf|]. intros evs He. by apply (flatten_first_read tr).
    - intros (tr & Ht & [evs He] & Hall). exists tr. split; [done|]. by apply (flatten_first_read tr evs q He), Hall.
  Qed.
End setlevel.

(** ** MustAgree is independent of the write enumeration

    [MustAgree]'s equations read the traces only through [W] of
    subderivations (at T-Let and in [Asym]); its other ingredients,
    [OwnRead], [OwnWrite] and the bound region, are key sets with no
    order. [MustAgreeWith Wf] is the same recursion with [W] replaced by
    a parameter. [MustAgree] is [MustAgreeWith W] ([MustAgree_With_W]),
    and [MustAgreeWith] respects pointwise-equal parameters on every
    subtree ([MustAgreeWith_ext]). So where every subderivation's traces
    flatten, [MustAgree] is [MustAgreeWith] of [W] read on any
    enumeration ([MustAgree_flat], [MustAgree_flat_all]). [MustAgree]
    itself is unchanged. *)

Section with_W.
  Context (DD : Decls) (Wf : rtree TLabel → Pos → Prop).

  Definition AsymWith (ks : list (rtree TLabel)) (q : Pos) : Prop :=
    (∃ i k, 1 ≤ i ∧ ks !! i = Some k ∧ Wf k q) ∧ ¬ (∀ i k, 1 ≤ i → ks !! i = Some k → Wf k q).

  Fixpoint MustAgreeWith (t : rtree TLabel) : Pos → Prop :=
    match t with
    | RNode lab ks =>
        let mas := List.map MustAgreeWith ks in
        match rule_name (lrule lab) with
        | NVarR | NConcLocR => λ q, False
        | NAppR | NDataR => λ q, OwnRead DD lab q
        | NStartR | NTagsR | NFieldR | NAfterR =>
            λ q, OwnRead DD lab q ∨ ((∃ M, mas !! 0 = Some M ∧ M q) ∧ ¬ OwnWrite DD lab q)
        | NLetRegionR => λ q, (∃ M, mas !! 0 = Some M ∧ M q) ∧ letregion_of lab ≠ Some (pos_region q)
        | NPatternR => λ q, ∃ M, mas !! 0 = Some M ∧ M q
        | NLetR =>
            λ q, (∃ M, mas !! 0 = Some M ∧ M q) ∨
                 ((∃ M, mas !! 1 = Some M ∧ M q) ∧ ∃ k0, ks !! 0 = Some k0 ∧ ¬ Wf k0 q)
        | NCaseR => λ q, (∃ i M, 1 ≤ i ∧ mas !! i = Some M ∧ M q) ∨ AsymWith ks q
        | NFunDefR | NProgramR => λ q, False
        end
    end.
End with_W.

Lemma map_lookup_two (ks : list (rtree TLabel)) (f g : rtree TLabel → Pos → Prop) i q :
  Forall (λ k, ∀ q, f k q ↔ g k q) ks →
  (∃ M, List.map f ks !! i = Some M ∧ M q) ↔ (∃ M, List.map g ks !! i = Some M ∧ M q).
Proof.
  intros H. rewrite !list_lookup_map_std. destruct (ks !! i) as [k|] eqn:Hk; simpl; [|split; by intros (? & ? & _)].
  pose proof (Forall_lookup_1 _ _ _ _ H Hk) as Hfg. split; intros (M & [= <-] & Hq); eexists; split; try done; by apply Hfg.
Qed.

Lemma map_lookup_two_case (ks : list (rtree TLabel)) (f g : rtree TLabel → Pos → Prop) q :
  Forall (λ k, ∀ q, f k q ↔ g k q) ks →
  (∃ i M, 1 ≤ i ∧ List.map f ks !! i = Some M ∧ M q) ↔ (∃ i M, 1 ≤ i ∧ List.map g ks !! i = Some M ∧ M q).
Proof.
  intros H. split; intros (i & M & Hi & HM & Hq).
  - destruct (proj1 (map_lookup_two ks f g i q H) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). eauto.
  - destruct (proj2 (map_lookup_two ks f g i q H) (ex_intro _ M (conj HM Hq))) as (M' & ? & ?). eauto.
Qed.

Section with_W_facts.
  Context {DD : Decls}.

  Theorem MustAgree_With_W t q : MustAgree DD t q ↔ MustAgreeWith DD (W DD) t q.
  Proof.
    revert q. induction t as [lab ks IH] using rtree_ind'. intros q. simpl.
    destruct (rule_name (lrule lab)); try done.
    all: try rewrite (map_lookup_two ks _ _ 0 q IH); try rewrite (map_lookup_two ks _ _ 1 q IH);
      try rewrite (map_lookup_two_case ks _ _ q IH); done.
  Qed.

  Theorem MustAgreeWith_ext Wf1 Wf2 t q :
    (∀ p s, subtree_at t p = Some s → ∀ q, Wf1 s q ↔ Wf2 s q) →
    MustAgreeWith DD Wf1 t q ↔ MustAgreeWith DD Wf2 t q.
  Proof.
    revert q. induction t as [lab ks IH] using rtree_ind'. intros q Hext. simpl.
    assert (HF : Forall (λ k, ∀ q, MustAgreeWith DD Wf1 k q ↔ MustAgreeWith DD Wf2 k q) ks).
    { apply Forall_lookup_2. intros i k Hk q'. rewrite Forall_forall in IH. apply IH; [by eapply elem_of_list_lookup_2|].
      intros p s Hs. apply (Hext (i :: p)). simpl. by rewrite Hk. }
    assert (Hch : ∀ i k, ks !! i = Some k → ∀ q, Wf1 k q ↔ Wf2 k q).
    { intros i k Hk. apply (Hext [i]). simpl. by rewrite Hk. }
    assert (Ha : AsymWith Wf1 ks q ↔ AsymWith Wf2 ks q).
    { unfold AsymWith. split; intros [(i & k & Hi & Hk & Hw) Hn]; split.
      - exists i, k. split_and!; [done|done|]. by apply (Hch i k Hk).
      - intros Hall. apply Hn. intros j kj Hj Hkj. apply (Hch j kj Hkj). by apply (Hall j).
      - exists i, k. split_and!; [done|done|]. by apply (Hch i k Hk).
      - intros Hall. apply Hn. intros j kj Hj Hkj. apply (Hch j kj Hkj). by apply (Hall j). }
    assert (H0 : (∃ k0, ks !! 0 = Some k0 ∧ ¬ Wf1 k0 q) ↔ (∃ k0, ks !! 0 = Some k0 ∧ ¬ Wf2 k0 q)).
    { split; intros (k0 & Hk0 & Hn); exists k0; split; try done; rewrite (Hch 0 k0 Hk0) in *; done. }
    destruct (rule_name (lrule lab)); try done.
    all: try rewrite (map_lookup_two ks _ _ 0 q HF); try rewrite (map_lookup_two ks _ _ 1 q HF);
      try rewrite (map_lookup_two_case ks _ _ q HF); try rewrite H0; try rewrite Ha; done.
  Qed.

  (** Where every subderivation's traces flatten, [MustAgree] is the same
      recursion with [W] read on some flattening, or on every flattening,
      of the subderivations' traces ([MustAgree_flat_WfDecl]: under
      [⊢data]). *)
  Corollary MustAgree_flat t q :
    (∀ p s, subtree_at t p = Some s → TracesFlatten DD s) →
    (MustAgree DD t q ↔ MustAgreeWith DD (W_flat DD) t q) ∧
    (MustAgree DD t q ↔ MustAgreeWith DD (W_flat_all DD) t q).
  Proof.
    intros Hf. rewrite MustAgree_With_W. split; apply MustAgreeWith_ext; intros p s Hs q'.
    - by apply W_flat_iff, (Hf p).
    - by apply W_flat_all_iff, (Hf p).
  Qed.

  (** Any fixed choice of enumerations: a reading [Wc] of [W] that holds
      wherever every flattening writes and only where some flattening
      writes gives [MustAgree] again. *)
  Corollary MustAgree_enum Wc t q :
    (∀ p s, subtree_at t p = Some s → TracesFlatten DD s) →
    (∀ p s, subtree_at t p = Some s → ∀ q, W_flat_all DD s q → Wc s q) →
    (∀ p s, subtree_at t p = Some s → ∀ q, Wc s q → W_flat DD s q) →
    MustAgree DD t q ↔ MustAgreeWith DD Wc t q.
  Proof.
    intros Hf Hlo Hhi. rewrite MustAgree_With_W. apply MustAgreeWith_ext. intros p s Hs q'. split.
    - intros Hw. apply (Hlo p s Hs). exact (proj1 (W_flat_all_iff s q' (Hf p s Hs)) Hw).
    - intros Hc. apply (proj2 (W_flat_iff s q' (Hf p s Hs))). by apply (Hhi p s Hs).
  Qed.

  Corollary MustAgree_flat_WfDecl t q :
    WfDecl DD →
    (MustAgree DD t q ↔ MustAgreeWith DD (W_flat DD) t q) ∧
    (MustAgree DD t q ↔ MustAgreeWith DD (W_flat_all DD) t q).
  Proof. intros Hwf. apply MustAgree_flat. intros p s _. by apply TracesFlatten_WfDecl. Qed.
End with_W_facts.
