(** * Deciding traversal existence, and def:front's totality

    [SoCal.TraversalDecide]'s enumeration [traversals] is sound and
    complete for rule:vwfdata, with no hypothesis on the declarations, the
    store or the cursor:
    - [trav_sound], [traversals_sound]: every tree returned is a valid
      derivation from the given position, cursor and datatype;
    - [trav_complete], [traversals_complete]: every end cursor the rule
      derives is the end cursor of a tree returned, at any fuel no smaller
      than [cone_size], the number of events at the cursor's position and
      at or above its index, or at a position strictly below it in the
      same region. The measure
      decreases at every premise ([cone_size_child], [cone_size_next]): a
      factored premise is read one key deeper; a self-recursive one at the
      same position and a larger index, by [tagNext] and the forward
      motion of the premises before it ([vwf_curle]). A derivation reads
      its root cell, so the measure is positive wherever there is one, and
      it is at most [length S] ([cone_size_le]);
    - [traversals_nil_iff]: at the fuel [length S] an empty result is a
      proof that no traversal exists. Below a sufficient fuel it is not
      ([SoCal.Examples.TraversalDecide]);
    - [VWF_decide], [VWF_ex_dec], [TyAt_VWF_dec]: the decision, with a
      derivation tree in the positive case;
    - under [⊢data] the enumeration has one member, the derivation
      ([traversals_tree]).

    def:front. [Front_total]: at a write-once store every location [M]
    resolves has a frontier. [Front_defined_iff]: a frontier exists exactly
    at a resolved location that is pending or read at a write-once store.
    [Front_exists_unique]: with [⊢data] and distinct key atoms it is
    unique. [Front_front_of]: the computed [front_of] is it, with
    [front_of_pending], [front_of_traversal], [front_of_failed] for the
    three cases and [front_of_resolved] for its reading of the
    enumeration. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Store Results.Store Syntax
  Envs Results.Envs Resolve Results.Resolve Traversal Results.Traversal Typing Chains Alloc Results.Alloc
  Results.VWFMeta TraversalDecide.

(** ** Lists *)

Lemma hd_filter_Some {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) x :
  head (filter P l) = Some x → x ∈ l ∧ P x.
Proof.
  induction l as [|y l IH]; simpl; [done|]. rewrite filter_cons.
  destruct (decide (P y)); simpl.
  - intros [= <-]. split; [left|done].
  - intros Hx. destruct (IH Hx). split; [by right|done].
Qed.

Lemma hd_filter_is_Some {A} (P : A → Prop) `{∀ x, Decision (P x)} (l : list A) x :
  x ∈ l → P x → is_Some (head (filter P l)).
Proof.
  induction l as [|y l IH]; simpl; [by intros ?%not_elem_of_nil|].
  rewrite filter_cons. intros Hx HP. destruct (decide (P y)); [by eexists|].
  apply elem_of_cons in Hx as [->|Hx]; [done|]. by apply IH.
Qed.

Lemma filter_length_mono {A} (P Q : A → Prop) `{∀ x, Decision (P x)} `{∀ x, Decision (Q x)} (l : list A) :
  (∀ y, Q y → P y) → length (filter Q l) ≤ length (filter P l).
Proof.
  intros HQP. induction l as [|y l IH]; [done|]. rewrite !filter_cons.
  destruct (decide (Q y)) as [HQ|HQ], (decide (P y)) as [HP|HP]; simpl; try lia.
  destruct HP. by apply HQP.
Qed.

(** A smaller predicate that misses a member the larger one holds keeps
    strictly fewer entries. *)
Lemma filter_length_lt {A} (P Q : A → Prop) `{∀ x, Decision (P x)} `{∀ x, Decision (Q x)} (l : list A) x :
  (∀ y, Q y → P y) → x ∈ l → P x → ¬ Q x → length (filter Q l) < length (filter P l).
Proof.
  intros HQP Hx HP HnQ. induction l as [|y l IH]; [by apply not_elem_of_nil in Hx|].
  pose proof (filter_length_mono P Q l HQP) as Hle. rewrite !filter_cons.
  apply elem_of_cons in Hx as [<-|Hx].
  - rewrite (decide_True (P := P x)) by done. rewrite (decide_False (P := Q x)) by done. simpl. lia.
  - specialize (IH Hx). destruct (decide (Q y)) as [HQ|HQ], (decide (P y)) as [HP'|HP']; simpl; try lia.
    destruct HP'. by apply HQP.
Qed.

Lemma last_cons_lookup {A} (c : A) (ds : list A) : (c :: ds) !! length ds = Some (default c (last ds)).
Proof.
  destruct ds as [|x ds _] using rev_ind; [done|]. rewrite last_snoc, length_app, Nat.add_1_r. simpl.
  by apply list_lookup_middle.
Qed.

Lemma fmap_seq_cons {A} (f : nat → A) n : f 0 :: (f <$> seq 1 n) = f <$> seq 0 (S n).
Proof. done. Qed.

Lemma map_fold_andb {A} (f : Key → A → bool) (s : gmap Key A) :
  map_fold (λ κ x b, b && f κ x) true s = true ↔ ∀ κ x, s !! κ = Some x → f κ x = true.
Proof.
  apply (map_fold_weak_ind (λ r m, r = true ↔ ∀ κ x, m !! κ = Some x → f κ x = true)).
  - split; [|done]. intros _ κ x Hx. by rewrite lookup_empty in Hx.
  - intros i x m r Hi IH. rewrite andb_true_iff, IH. split.
    + intros [Hm Hx] κ y [[-> ->]|[? ?]]%lookup_insert_Some; eauto.
    + intros H. split; [|apply H, lookup_insert].
      intros κ y Hy. apply H. rewrite lookup_insert_ne; [done|congruence].
Qed.

(** ** The size of a cursor, for induction on its entries *)

Fixpoint cur_size (c : cursor) : nat :=
  match c with CMk _ s => S (map_fold (λ _ c' n, cur_size c' + n) 0 s) end.

Lemma cur_size_sub i s κ c' : s !! κ = Some c' → cur_size c' < cur_size (CMk i s).
Proof.
  simpl. intros H. apply Nat.lt_succ_r. revert κ c' H.
  apply (map_fold_weak_ind (λ r m, ∀ κ c', m !! κ = Some c' → cur_size c' ≤ r)).
  - intros κ c' H. by rewrite lookup_empty in H.
  - intros i' x m r _ IH κ c' [[-> ->]|[_ H]]%lookup_insert_Some; [lia|]. specialize (IH _ _ H). lia.
Qed.

(** ** The computed readings of the declarations *)

Section readings.
  Context {DD : Decls}.

  Lemma tof_spec K j τ' : tof DD K j = Some τ' ↔ TypeOfField DD K j τ'.
  Proof.
    unfold tof, TypeOfField.
    destruct (filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD)) as [|e es] eqn:Hf.
    - split; [done|]. intros (τ & τs & Hc & _). apply elem_of_ctor_entries in Hc.
      assert (Hin : (τ, (K, τs)) ∈ filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD))
        by (by apply elem_of_list_filter).
      rewrite Hf in Hin. by apply not_elem_of_nil in Hin.
    - assert (He : e ∈ filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD))
        by (rewrite Hf; left).
      apply elem_of_list_filter in He as [HeK Hein]. destruct e as [τ [K' τs]]; simpl in HeK; subst K'.
      apply elem_of_ctor_entries in Hein.
      assert (Hall : ∀ τ2 τs2, InCtors DD τ2 K τs2 → (τ2, (K, τs2)) ∈ (τ, (K, τs)) :: es).
      { intros τ2 τs2 H2. rewrite <-Hf. apply elem_of_list_filter. split; [done|].
        by apply elem_of_ctor_entries. }
      destruct (decide (Forall (λ e', e' = (τ, (K, τs))) es)) as [Hsame|Hdiff].
      + destruct (decide (j = 0)) as [->|Hj].
        * split; [done|]. intros (? & ? & ? & ? & ? & ?). lia.
        * simpl. split.
          -- intros Hl. exists τ, τs. split_and!; [done| |lia|done].
             intros τ2 τs2 H2. apply Hall, elem_of_cons in H2 as [H2|H2]; [by simplify_eq|].
             rewrite Forall_forall in Hsame. specialize (Hsame _ H2). by simplify_eq.
          -- intros (τ0 & τs0 & Hc & Hu & _ & Hl). by destruct (Hu _ _ Hein) as [-> ->].
      + split; [done|]. intros (τ0 & τs0 & Hc & Hu & _). destruct Hdiff. apply Forall_forall.
        intros [τ2 [K2 τs2]] Hin.
        assert (Hin' : (τ2, (K2, τs2)) ∈ filter (λ e : Ty * (Con * list Ty), e.2.1 = K) (ctor_entries DD))
          by (rewrite Hf; by right).
        apply elem_of_list_filter in Hin' as [HK2 H2]. simpl in HK2; subst K2.
        apply elem_of_ctor_entries in H2. destruct (Hu _ _ H2) as [-> ->]. by destruct (Hu _ _ Hein) as [-> ->].
  Qed.

  Lemma tyat_spec τ π τ' : tyat DD τ π = Some τ' ↔ TypeAt DD τ π τ'.
  Proof.
    revert τ. induction π as [|κ π IH]; intros τ; simpl.
    - split; [intros [= ->]; constructor|]. by intros ->%TypeAt_nil_inv.
    - destruct (decide (κ ∈ (fac_keys DD τ).*1)) as [Hin|Hnin].
      + rewrite bind_Some. split.
        * intros (τj & Htof & Ht). econstructor; [by apply InFac_iff_fac_keys|by apply tof_spec|by apply IH].
        * intros H. inversion H; subst. eexists. split; [by apply tof_spec|by apply IH].
      + split; [done|]. inversion 1; subst. destruct Hnin. by apply InFac_iff_fac_keys.
  Qed.

  Lemma ty_at_spec Θ ρ τ : ty_at DD Θ ρ = Some τ ↔ TyAt DD Θ ρ τ.
  Proof. unfold ty_at, TyAt. rewrite bind_Some. by setoid_rewrite tyat_spec. Qed.

  Lemma is_cursor_spec c τ : is_cursor DD c τ = true ↔ IsCursor DD τ c.
  Proof.
    assert (H : ∀ n c, cur_size c < n → ∀ τ, is_cursor DD c τ = true ↔ IsCursor DD τ c); [|by eauto].
    clear c τ. induction n as [|n IH]; [lia|]. intros [i s] Hn τ.
    rewrite IsCursor_unfold. unfold CursorStep. cbn [is_cursor cur_sub].
    rewrite andb_true_iff, forallb_forall, map_fold_andb. split.
    - intros [Hall Hent]. split.
      + intros κ. rewrite InFac_iff_fac_keys. split.
        * intros [c' Hc']. specialize (Hent _ _ Hc'). apply andb_true_iff in Hent as [Hent _].
          by apply bool_decide_eq_true in Hent.
        * intros Hin. apply elem_of_list_In, Hall in Hin. by apply bool_decide_eq_true in Hin.
      + intros κ c' Hc'. specialize (Hent _ _ Hc'). apply andb_true_iff in Hent as [_ Hent].
        destruct (tof DD (kcon κ) (kidx κ)) as [τj|] eqn:Ht; [|done]. exists τj.
        split; [by apply tof_spec|]. apply IH; [|done]. pose proof (cur_size_sub i s κ c' Hc'). lia.
    - intros [Hdom Hent]. split.
      + intros κ Hin%elem_of_list_In. apply bool_decide_eq_true, Hdom. by apply InFac_iff_fac_keys.
      + intros κ c' Hc'. apply andb_true_iff. split.
        * apply bool_decide_eq_true, InFac_iff_fac_keys, Hdom. by eexists.
        * destruct (Hent _ _ Hc') as (τj & Htf & Hc). apply tof_spec in Htf. rewrite Htf.
          apply IH; [|done]. pose proof (cur_size_sub i s κ c' Hc'). lia.
  Qed.

  Lemma ctor_cands_spec τ K τs : τs ∈ ctor_cands DD τ K ↔ InCtors DD τ K τs.
  Proof.
    unfold ctor_cands. rewrite elem_of_list_omap, <-elem_of_ctor_entries. split.
    - intros ([τ' [K' τs']] & Hin & Hs). simpl in Hs.
      destruct (decide (τ' = τ ∧ K' = K)) as [[-> ->]|]; [|done]. by injection Hs as ->.
    - intros Hin. exists (τ, (K, τs)). split; [done|]. simpl. by rewrite decide_True.
  Qed.
End readings.

(** ** The phases *)

Lemma fac_phase_sound rec ρ K τs cnt : ∀ j d ds gs kids,
  (ds, gs, kids) ∈ fac_phase rec ρ K τs j cnt d →
  length ds = cnt ∧ length gs = cnt ∧ length kids = cnt ∧
  ∀ a, a < cnt → ∃ da τj cj t,
    (d :: ds) !! a = Some da ∧ τs !! (j + a) = Some τj ∧
    cur_sub da !! MkKey K (S (j + a)) = Some cj ∧ kids !! a = Some t ∧
    t ∈ rec (pos_child ρ (MkKey K (S (j + a)))) cj τj ∧
    gs !! a = Some (vj_out (vconcl t)) ∧
    ds !! a = Some (replace da (MkKey K (S (j + a))) (vj_out (vconcl t))).
Proof.
  induction cnt as [|cnt IH]; intros j d ds gs kids; simpl.
  - intros H%elem_of_list_singleton. simplify_eq. split_and!; [done..|]. intros; lia.
  - destruct (τs !! j) as [τj|] eqn:Hτ; [|by intros ?%not_elem_of_nil].
    destruct (cur_sub d !! MkKey K (S j)) as [cj|] eqn:Hc; [|by intros ?%not_elem_of_nil].
    intros (t & (r & Hres%elem_of_list_singleton & Hr)%elem_of_list_bind & Ht)%elem_of_list_bind.
    destruct r as [[ds' gs'] kids']. simpl in Hres. simplify_eq.
    destruct (IH _ _ _ _ _ Hr) as (L1 & L2 & L3 & Hall). simpl. split_and!; [lia..|].
    intros [|a] Ha.
    + exists d, τj, cj, t. rewrite Nat.add_0_r. done.
    + destruct (Hall a ltac:(lia)) as (da & τa & ca & t' & H1 & H2 & H3 & H4 & H5 & H6 & H7).
      exists da, τa, ca, t'. replace (j + S a) with (S j + a) by lia. done.
Qed.

Lemma self_phase_sound rec cnt : ∀ f fs kids,
  (fs, kids) ∈ self_phase rec cnt f →
  length fs = cnt ∧ length kids = cnt ∧
  ∀ a, a < cnt → ∃ fa t,
    (f :: fs) !! a = Some fa ∧ kids !! a = Some t ∧ t ∈ rec fa ∧ fs !! a = Some (vj_out (vconcl t)).
Proof.
  induction cnt as [|cnt IH]; intros f fs kids; simpl.
  - intros H%elem_of_list_singleton. simplify_eq. split_and!; [done..|]. intros; lia.
  - intros (t & (r & Hres%elem_of_list_singleton & Hr)%elem_of_list_bind & Ht)%elem_of_list_bind.
    destruct r as [fs' kids']. simpl in Hres. simplify_eq.
    destruct (IH _ _ _ Hr) as (L1 & L2 & Hall). simpl. split_and!; [lia..|].
    intros [|a] Ha.
    + by exists f, t.
    + destruct (Hall a ltac:(lia)) as (fa & t' & H1 & H2 & H3 & H4). by exists fa, t'.
Qed.

Lemma fac_phase_complete rec ρ K τs (d g : nat → cursor) (τf : nat → Ty) (cj : nat → cursor) m :
  (∀ j, 1 ≤ j → j ≤ m → τs !! (j - 1) = Some (τf j)) →
  (∀ j, 1 ≤ j → j ≤ m → proj (d (j - 1)) [MkKey K j] = Some (cj j)) →
  (∀ j, 1 ≤ j → j ≤ m → ∃ t, t ∈ rec (pos_child ρ (MkKey K j)) (cj j) (τf j) ∧ vj_out (vconcl t) = g j) →
  (∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)) →
  ∀ cnt j0, j0 + cnt = m →
    ∃ kids, (d <$> seq (S j0) cnt, g <$> seq (S j0) cnt, kids) ∈ fac_phase rec ρ K τs j0 cnt (d j0).
Proof.
  intros Hτ Hcj Hrec Hd. induction cnt as [|cnt IH]; intros j0 Hm; cbn [fac_phase].
  - exists []. by apply elem_of_list_singleton.
  - specialize (Hτ (S j0) ltac:(lia) ltac:(lia)). specialize (Hcj (S j0) ltac:(lia) ltac:(lia)).
    specialize (Hd (S j0) ltac:(lia) ltac:(lia)).
    rewrite Nat.sub_succ, Nat.sub_0_r in Hτ, Hcj, Hd. rewrite proj_single in Hcj. rewrite Hτ, Hcj.
    destruct (Hrec (S j0) ltac:(lia) ltac:(lia)) as (t & Ht & Hg).
    destruct (IH (S j0) ltac:(lia)) as [kids Hk]. exists (t :: kids).
    apply elem_of_list_bind. exists t. split; [|done]. apply elem_of_list_bind.
    eexists (_, _, _). rewrite Hg, <-Hd. split; [|exact Hk]. by apply elem_of_list_singleton.
Qed.

Lemma self_phase_complete rec (f : nat → cursor) p :
  (∀ k, 1 ≤ k → k ≤ p → ∃ t, t ∈ rec (f (k - 1)) ∧ vj_out (vconcl t) = f k) →
  ∀ cnt k0, k0 + cnt = p → ∃ kids, (f <$> seq (S k0) cnt, kids) ∈ self_phase rec cnt (f k0).
Proof.
  intros Hrec. induction cnt as [|cnt IH]; intros k0 Hp; cbn [self_phase].
  - exists []. by apply elem_of_list_singleton.
  - destruct (Hrec (S k0) ltac:(lia) ltac:(lia)) as (t & Ht & Hf). rewrite Nat.sub_succ, Nat.sub_0_r in Ht.
    destruct (IH (S k0) ltac:(lia)) as [kids Hk]. exists (t :: kids).
    apply elem_of_list_bind. exists t. split; [|done]. apply elem_of_list_bind.
    eexists (_, _). rewrite Hf. split; [|exact Hk]. by apply elem_of_list_singleton.
Qed.

(** ** The measure *)

(** [a] is at [ρ] at an index no smaller than [i], or at a position
    strictly below [ρ]: the cells a traversal from index [i] at [ρ] can
    read. *)
Definition in_cone (ρ : Pos) (i : nat) (a : Addr) : Prop :=
  (addr_pos a = ρ ∧ i ≤ addr_idx a) ∨
  (pos_region (addr_pos a) = pos_region ρ ∧ pos_path ρ `prefix_of` pos_path (addr_pos a) ∧
   pos_path (addr_pos a) ≠ pos_path ρ).

#[global] Instance in_cone_dec ρ i a : Decision (in_cone ρ i a).
Proof. unfold in_cone. apply _. Defined.

Section measure.
  Context (St : Store).

  (** The number of events of [S] in the cone of [ρ[i]]. *)
  Definition cone_size (ρ : Pos) (i : nat) : nat := length (filter (in_cone ρ i) (addrs St)).

  Lemma cone_size_le ρ i : cone_size ρ i ≤ length St.
  Proof. unfold cone_size. etrans; [apply length_filter|]. unfold addrs. by rewrite length_fmap. Qed.

  Lemma cone_size_pos ρ i : MkAddr ρ i ∈ addrs St → 0 < cone_size ρ i.
  Proof.
    intros Hin. unfold cone_size.
    assert (H : MkAddr ρ i ∈ filter (in_cone ρ i) (addrs St)).
    { apply elem_of_list_filter. split; [|done]. left. done. }
    destruct (filter _ _); [by apply not_elem_of_nil in H|simpl; lia].
  Qed.

  (** A factored premise: one key deeper, at any index. *)
  Lemma cone_size_child ρ i κ i' : MkAddr ρ i ∈ addrs St → cone_size (pos_child ρ κ) i' < cone_size ρ i.
  Proof.
    intros Hin. apply filter_length_lt with (x := MkAddr ρ i); [|done|by left|].
    - intros a [[Hp _]|(Hr & Hpre & Hne)]; right.
      + rewrite Hp. simpl. split_and!; [done|by apply prefix_app_r|].
        intros Heq%(f_equal length). rewrite length_app in Heq. simpl in Heq. lia.
      + simpl in Hr, Hpre, Hne. split_and!; [done|by etrans; [apply prefix_app_r|exact Hpre]|].
        intros Heq. rewrite Heq in Hpre. apply prefix_length in Hpre. rewrite length_app in Hpre.
        simpl in Hpre. lia.
    - intros [[Hp _]|(_ & Hpre & _)]; simpl in *.
      + apply (f_equal pos_path), (f_equal length) in Hp. simpl in Hp. rewrite length_app in Hp.
        simpl in Hp. lia.
      + apply prefix_length in Hpre. rewrite length_app in Hpre. simpl in Hpre. lia.
  Qed.

  (** A self-recursive premise: the same position, a larger index. *)
  Lemma cone_size_next ρ i i' : MkAddr ρ i ∈ addrs St → i < i' → cone_size ρ i' < cone_size ρ i.
  Proof.
    intros Hin Hlt. apply filter_length_lt with (x := MkAddr ρ i); [|done|by left|].
    - intros a [[Hp Hi]|H]; [left; split; [done|lia]|by right].
    - intros [[_ Hi]|(_ & _ & Hne)]; simpl in *; [lia|done].
  Qed.
End measure.

(** ** Soundness and completeness *)

Section decide.
  Context {DD : Decls} (St : Store).

  Lemma tag_at_Lookup ρ i K : tag_at St ρ i = Some K → Lookup St ρ i K.
  Proof.
    unfold tag_at. destruct (head _) as [[a K']|] eqn:Hh; [|done]. simpl. intros [= <-].
    apply hd_filter_Some in Hh as [Hin Ha]. simpl in Ha; subst. by apply elem_of_list_lookup in Hin.
  Qed.

  Lemma Lookup_tag_at ρ i K : WriteOnce St → Lookup St ρ i K → tag_at St ρ i = Some K.
  Proof.
    intros Hwo [n Hn]. unfold tag_at.
    destruct (hd_filter_is_Some (λ e : Event, e.1 = MkAddr ρ i) St (MkAddr ρ i, K)) as [[a K'] Hh];
      [by eapply elem_of_list_lookup_2|done|].
    rewrite Hh. simpl. apply hd_filter_Some in Hh as [Hin Ha]. simpl in Ha; subst.
    apply elem_of_list_lookup in Hin as [n' Hn']. f_equal.
    eapply Lookup_functional; [done|by exists n'|by exists n].
  Qed.

  (** Every tree the procedure returns, at any fuel, is a valid derivation
      from the position, cursor and datatype given. *)
  Theorem trav_sound n : ∀ ρ c τ t, WriteOnce St → t ∈ trav DD St n ρ c τ →
    Valid DD St t ∧ vconcl t = VJ ρ c τ (vj_out (vconcl t)).
  Proof.
    induction n as [|n IH]; intros ρ c τ t Hwo Hin; simpl in Hin; [by apply not_elem_of_nil in Hin|].
    destruct (is_cursor DD c τ) eqn:Hsort; [|by apply not_elem_of_nil in Hin].
    destruct (tag_at St ρ (cur_idx c)) as [K|] eqn:Htag; [|by apply not_elem_of_nil in Hin].
    apply elem_of_list_bind in Hin as (τs & Hin & Hτs).
    apply elem_of_list_bind in Hin as ([[ds gs] kids1] & Hin & Ha).
    apply elem_of_list_bind in Hin as ([fs kids2] & Hin & Hb). simpl in Hin, Hb.
    destruct (is_cursor DD (vi_out (mk_inst ρ c τ K τs ds gs fs)) τ) eqn:Hout;
      [|by apply not_elem_of_nil in Hin].
    apply elem_of_list_singleton in Hin as ->.
    destruct (fac_phase_sound _ _ _ _ _ _ _ _ _ _ Ha) as (Ld & Lg & Lk1 & Hfac).
    destruct (self_phase_sound _ _ _ _ _ Hb) as (Lf & Lk2 & Hself).
    split; [|by destruct c]. constructor.
    - constructor; cbn [mk_inst vi_pos vi_i vi_con vi_ty vi_fields vi_n vi_m vi_p vi_d vi_g vi_f].
      + split; [done|by apply tag_at_Lookup].
      + by apply ctor_cands_spec.
      + done.
      + done.
      + done.
      + simpl. by rewrite Ld.
      + done.
      + simpl. by rewrite Lf.
      + by destruct c.
      + intros j dj gj Hdj Hgj. assert (Hj : j < num_factored τs τ) by (apply lookup_lt_Some in Hgj; lia).
        destruct (Hfac j Hj) as (da & τj & cj & t & H1 & H2 & H3 & H4 & H5 & H6 & H7).
        simpl in H2, H3, H5, H7. simplify_eq. exact H7.
      + intros dm Hdm. rewrite <-Ld, last_cons_lookup in Hdm. by simplify_eq.
      + apply is_cursor_spec. by destruct c.
      + by apply is_cursor_spec.
    - unfold premises. rewrite fmap_app. f_equal; cbn [mk_inst vi_m vi_p]; apply list_eq; intros j;
        rewrite !list_lookup_fmap.
      + destruct (decide (j < num_factored τs τ)) as [Hj|Hj].
        * rewrite lookup_seq_lt by done.
          destruct (Hfac j Hj) as (da & τj & cj & t & H1 & H2 & H3 & H4 & H5 & H6 & H7).
          simpl in H2, H3, H5, H7. rewrite H4. simpl. f_equal. symmetry. apply fac_premise_Some.
          exists da, (vj_out (vconcl t)), τj, cj. split_and!; [done..|].
          by destruct (IH _ _ _ _ Hwo H5) as [_ ->].
        * rewrite lookup_seq_ge by lia. by rewrite lookup_ge_None_2 by lia.
      + destruct (decide (j < length τs - num_factored τs τ)) as [Hj|Hj].
        * rewrite lookup_seq_lt by done. destruct (Hself j Hj) as (fa & t & H1 & H2 & H3 & H4).
          rewrite H2. simpl. f_equal. symmetry. apply self_premise_Some.
          exists fa, (vj_out (vconcl t)). split_and!; [done..|]. by destruct (IH _ _ _ _ Hwo H3) as [_ ->].
        * rewrite lookup_seq_ge by lia. by rewrite lookup_ge_None_2 by lia.
    - intros t [Ht|Ht]%elem_of_app; apply elem_of_list_lookup in Ht as [a Ha'].
      + destruct (Hfac a) as (da & τj & cj & t' & H1 & H2 & H3 & H4 & H5 & H6 & H7);
          [apply lookup_lt_Some in Ha'; lia|].
        simplify_eq. by destruct (IH _ _ _ _ Hwo H5).
      + destruct (Hself a) as (fa & t' & H1 & H2 & H3 & H4); [apply lookup_lt_Some in Ha'; lia|].
        simplify_eq. by destruct (IH _ _ _ _ Hwo H3).
  Qed.

  (** Every end cursor rule:vwfdata derives is the end cursor of a tree the
      procedure returns, at every fuel no smaller than the measure at the
      input. *)
  Theorem trav_complete n : ∀ ρ c τ c', WriteOnce St → cone_size St ρ (cur_idx c) ≤ n →
    VWF DD St ρ c τ c' → ∃ t, t ∈ trav DD St n ρ c τ ∧ vj_out (vconcl t) = c'.
  Proof.
    induction n as [|n IH]; intros ρ c τ c' Hwo Hn Hv.
    - inversion Hv as [ρ' i CF τ' K τs n' m p d g f τf cj Htag]; subst.
      pose proof (cone_size_pos St ρ i (Lookup_addrs _ _ _ _ (proj2 Htag))). simpl in Hn. lia.
    - inversion Hv as [ρ' i CF τ' K τs n' m' p' d g f τf cj Htag Hctor Hn' Hm' Hp' Hd0 Hτf Hcj Hfac Hdstep
                       Hf0 Hself Hin Hout]; subst.
      set (m := num_factored τs τ) in *. set (p := length τs - m) in *.
      pose proof (Lookup_addrs _ _ _ _ (proj2 Htag)) as Haddr. cbn [cur_idx] in Hn.
      assert (Hrec1 : ∀ j, 1 ≤ j → j ≤ m → ∃ t,
                t ∈ trav DD St n (pos_child ρ (MkKey K j)) (cj j) (τf j) ∧ vj_out (vconcl t) = g j).
      { intros j H1 H2. apply IH; [done| |by apply Hfac].
        pose proof (cone_size_child St ρ i (MkKey K j) (cur_idx (cj j)) Haddr). lia. }
      assert (Hdidx : ∀ j, j ≤ m → cur_idx (d j) = i).
      { induction j as [|j IHj]; intros Hj; [by rewrite Hd0|].
        rewrite (Hdstep (S j)) by lia. rewrite replace_idx, Nat.sub_succ, Nat.sub_0_r. apply IHj. lia. }
      assert (Hfidx : ∀ k, k ≤ p → i < cur_idx (f k)).
      { induction k as [|k IHk]; intros Hk.
        - rewrite Hf0. simpl. rewrite Hdidx by lia. lia.
        - pose proof (Hself (S k) ltac:(lia) Hk) as Hs. rewrite Nat.sub_succ, Nat.sub_0_r in Hs.
          apply vwf_curle in Hs as [_ Hs]. specialize (IHk ltac:(lia)). lia. }
      assert (Hrec2 : ∀ k, 1 ≤ k → k ≤ p → ∃ t,
                t ∈ trav DD St n ρ (f (k - 1)) τ ∧ vj_out (vconcl t) = f k).
      { intros k H1 H2. apply IH; [done| |by apply Hself].
        pose proof (cone_size_next St ρ i (cur_idx (f (k - 1))) Haddr (Hfidx (k - 1) ltac:(lia))). lia. }
      destruct (fac_phase_complete (trav DD St n) ρ K τs d g τf cj m Hτf Hcj Hrec1 Hdstep m 0 eq_refl)
        as [kids1 Hk1].
      destruct (self_phase_complete (λ f, trav DD St n ρ f τ) f p Hrec2 p 0 eq_refl) as [kids2 Hk2].
      assert (Hdm : default (d 0) (last (d <$> seq 1 m)) = d m).
      { pose proof (last_cons_lookup (d 0) (d <$> seq 1 m)) as Hl.
        rewrite length_fmap, length_seq, fmap_seq_cons, list_lookup_fmap, lookup_seq_lt in Hl by lia.
        simpl in Hl. by injection Hl. }
      exists (VNode (mk_inst ρ (CMk i CF) τ K τs (d <$> seq 1 m) (g <$> seq 1 m) (f <$> seq 1 p)) (kids1 ++ kids2)).
      assert (Hvo : vi_out (mk_inst ρ (CMk i CF) τ K τs (d <$> seq 1 m) (g <$> seq 1 m) (f <$> seq 1 p)) = f p).
      { unfold vi_out, mk_inst. cbn [vi_f vi_p]. rewrite <-Hd0, Hdm, <-Hf0, fmap_seq_cons.
        fold m. fold p. by rewrite list_lookup_fmap, lookup_seq_lt by lia. }
      split; [|exact Hvo].
      cbn [trav]. rewrite (proj2 (is_cursor_spec _ _) Hin). cbn [cur_idx].
      rewrite (Lookup_tag_at ρ i K Hwo (proj2 Htag)).
      apply elem_of_list_bind. exists τs. split; [|by apply ctor_cands_spec].
      apply elem_of_list_bind. eexists (_, _, _). split; [|rewrite <-Hd0; exact Hk1].
      apply elem_of_list_bind. eexists (_, _). cbn [fst snd].
      split; [|rewrite <-Hd0, Hdm, <-Hf0; exact Hk2]. cbn [fst snd].
      rewrite Hvo, (proj2 (is_cursor_spec _ _) Hout). by apply elem_of_list_singleton.
  Qed.

  (** ** The enumeration at the fuel [length S] *)

  Theorem traversals_sound ρ c τ t : t ∈ traversals DD St ρ c τ →
    Valid DD St t ∧ vconcl t = VJ ρ c τ (vj_out (vconcl t)).
  Proof.
    unfold traversals. destruct (decide (WriteOnce St)); [|by intros ?%not_elem_of_nil].
    by apply trav_sound.
  Qed.

  Corollary traversals_VWF ρ c τ t : t ∈ traversals DD St ρ c τ → VWF DD St ρ c τ (vj_out (vconcl t)).
  Proof. intros [Hv Hc]%traversals_sound. apply VWF_iff_tree. by exists t. Qed.

  Theorem traversals_complete ρ c τ c' : VWF DD St ρ c τ c' →
    ∃ t, t ∈ traversals DD St ρ c τ ∧ vj_out (vconcl t) = c'.
  Proof.
    intros Hv. unfold traversals. rewrite decide_True by (by eapply VWF_WO).
    apply trav_complete; [by eapply VWF_WO|apply cone_size_le|done].
  Qed.

  (** At the fuel [length S] an empty enumeration is a proof that no
      traversal exists, and conversely. *)
  Theorem traversals_nil_iff ρ c τ : traversals DD St ρ c τ = [] ↔ ¬ ∃ c', VWF DD St ρ c τ c'.
  Proof.
    split.
    - intros Hnil (c' & (t & Ht & _)%traversals_complete). rewrite Hnil in Ht. by apply not_elem_of_nil in Ht.
    - intros Hno. destruct (traversals DD St ρ c τ) as [|t l] eqn:E; [done|]. destruct Hno.
      exists (vj_out (vconcl t)). apply traversals_VWF. rewrite E. left.
  Qed.

  (** Under [⊢data] the enumeration holds the derivation and nothing else
      (lem:vwf-fun (1)). *)
  Theorem traversals_tree ρ c τ c' t : WfDecl DD → Valid DD St t → vconcl t = VJ ρ c τ c' →
    ∀ t', t' ∈ traversals DD St ρ c τ ↔ t' = t.
  Proof.
    intros Hwf Hv Hc.
    assert (Hwo : WriteOnce St) by (by eapply Valid_WO).
    assert (Huniq : ∀ t', t' ∈ traversals DD St ρ c τ → t' = t).
    { intros t' [Hv' Hc']%traversals_sound. eapply vtree_unique; [done..| | |]; by rewrite Hc, Hc'. }
    intros t'. split; [apply Huniq|]. intros ->.
    destruct (traversals_complete ρ c τ c') as (t' & Ht' & _); [apply VWF_iff_tree; by exists t|].
    by rewrite <-(Huniq _ Ht').
  Qed.

  (** The decision: a derivation tree with its end cursor, or a proof that
      the rule derives no traversal. *)
  Definition VWF_decide ρ c τ :
    {t | Valid DD St t ∧ vconcl t = VJ ρ c τ (vj_out (vconcl t))} + {¬ ∃ c', VWF DD St ρ c τ c'}.
  Proof.
    destruct (traversals DD St ρ c τ) as [|t l] eqn:E.
    - right. by apply traversals_nil_iff.
    - left. exists t. apply traversals_sound. rewrite E. left.
  Defined.

  #[global] Instance VWF_ex_dec ρ c τ : Decision (∃ c', VWF DD St ρ c τ c').
  Proof.
    destruct (VWF_decide ρ c τ) as [[t [Hv Hc]]|Hno]; [left|by right].
    exists (vj_out (vconcl t)). apply VWF_iff_tree. by exists t.
  Defined.

  #[global] Instance TyAt_VWF_dec Θ ρ c : Decision (∃ τ c1, TyAt DD Θ ρ τ ∧ VWF DD St ρ c τ c1).
  Proof.
    destruct (ty_at DD Θ ρ) as [τ|] eqn:E.
    - destruct (decide (∃ c', VWF DD St ρ c τ c')) as [Hy|Hn].
      + left. destruct Hy as [c1 Hv]. exists τ, c1. split; [by apply ty_at_spec|done].
      + right. intros (τ' & c1 & HT%ty_at_spec & Hv). rewrite E in HT. simplify_eq. apply Hn. by exists c1.
    - right. intros (τ' & c1 & HT%ty_at_spec & _). by rewrite E in HT.
  Defined.
End decide.

(** ** def:front *)

Section front.
  Context {DD : Decls} {Θ : Theta}.

  (** Totality: at a write-once store, where def:front is read, every
      location [M] resolves has a frontier. No other formation condition
      is asked. *)
  Theorem Front_total S M N l c : WriteOnce S → MRes DD Θ M l c → ∃ c', Front DD Θ S M N l c'.
  Proof. intros Hwo Hc. eapply Front_total_of_decision; [done..|apply _]. Qed.

  (** No frontier where [M] does not resolve the location: a missing
      resolution is not a failed traversal, and no cursor stands in. *)
  Lemma Front_unresolved S M N l : ¬ MDef DD Θ M l → ¬ ∃ c, Front DD Θ S M N l c.
  Proof. intros Hn (c & c0 & Hc0 & _). apply Hn. by exists c0. Qed.

  (** The domain of def:front, exactly: a resolved location that is pending,
      or that is read at a write-once store. *)
  Theorem Front_defined_iff S M N l :
    (∃ c', Front DD Θ S M N l c') ↔ MDef DD Θ M l ∧ (l ∈ N ∨ WriteOnce S).
  Proof.
    split.
    - intros (c' & c0 & Hc0 & [(HN & τ & HT & Hv)|([HN|[Hwo _]] & _)]); (split; [by exists c0|]).
      + right. by eapply VWF_WO.
      + by left.
      + by right.
    - intros ([c Hc] & [HN|Hwo]); [exists c; by apply Front_pending|by eapply Front_total].
  Qed.

  (** Unique existence, under the formation conditions uniqueness asks:
      [⊢data] and distinct key atoms. *)
  Theorem Front_exists_unique S M N l c :
    WfDecl DD → MAtomsUnique M → WriteOnce S → MRes DD Θ M l c →
    ∃ c', Front DD Θ S M N l c' ∧ ∀ c'', Front DD Θ S M N l c'' → c'' = c'.
  Proof.
    intros Hwf Hu Hwo Hc. destruct (Front_total S M N l c Hwo Hc) as [c' Hc']. exists c'.
    split; [done|]. intros c'' Hc''. by eapply Front_functional.
  Qed.

  (** The computed frontier is the frontier. *)
  Theorem Front_front_of S M N l c :
    l ∈ N ∨ WriteOnce S → MRes DD Θ M l c → Front DD Θ S M N l (front_of DD S Θ N l c).
  Proof.
    intros Hdom Hc. unfold front_of. destruct (decide (l ∈ N)) as [HN|HN]; [by apply Front_pending|].
    destruct Hdom as [?|Hwo]; [done|].
    destruct (ty_at DD Θ (loc_pos l)) as [τ|] eqn:Eτ.
    - destruct (traversals DD S (loc_pos l) c τ) as [|t ts] eqn:Et.
      + apply Front_failed; [done..|]. intros (τ' & c1 & HT%ty_at_spec & Hv).
        rewrite Eτ in HT. simplify_eq. apply traversals_nil_iff in Et. apply Et. by exists c1.
      + eapply Front_traversal; [done|done|by apply ty_at_spec|]. apply traversals_VWF. rewrite Et. left.
    - apply Front_failed; [done..|]. intros (τ' & c1 & HT%ty_at_spec & _). by rewrite Eτ in HT.
  Qed.

  (** The three cases of def:front, on the computed frontier. A pending
      location's frontier is its resolving cursor, whether or not a
      traversal exists. *)
  Lemma front_of_pending S N l c : l ∈ N → front_of DD S Θ N l c = c.
  Proof. intros HN. unfold front_of. by rewrite decide_True. Qed.

  (** At a nonpending location whose position has a type, the computed
      frontier reads the enumeration. *)
  Lemma front_of_resolved S N l c τ :
    l ∉ N → TyAt DD Θ (loc_pos l) τ →
    front_of DD S Θ N l c =
      match traversals DD S (loc_pos l) c τ with t :: _ => vj_out (vconcl t) | [] => c end.
  Proof. intros HN HT%ty_at_spec. unfold front_of. rewrite decide_False by done. by rewrite HT. Qed.

  (** The function at a nonpending location with a traversal from [c]: the
      end cursor of one (the end cursor, under [⊢data]). A statement about
      [front_of] alone; [Front_front_of] makes it the frontier where [M]
      resolves the location to [c]. *)
  Lemma front_of_traversal S N l c τ :
    l ∉ N → TyAt DD Θ (loc_pos l) τ → (∃ c', VWF DD S (loc_pos l) c τ c') →
    VWF DD S (loc_pos l) c τ (front_of DD S Θ N l c).
  Proof.
    intros HN HT%ty_at_spec Hex. unfold front_of. rewrite decide_False by done. rewrite HT.
    destruct (traversals DD S (loc_pos l) c τ) as [|t ts] eqn:Et.
    - apply traversals_nil_iff in Et. by destruct Et.
    - apply traversals_VWF. rewrite Et. left.
  Qed.

  Lemma front_of_traversal_eq S N l c τ c' :
    WfDecl DD → l ∉ N → TyAt DD Θ (loc_pos l) τ → VWF DD S (loc_pos l) c τ c' →
    front_of DD S Θ N l c = c'.
  Proof.
    intros Hwf HN HT Hv. eapply lem_vwf_fun_functional_VWF; [done|by eapply VWF_WO| |done].
    eapply front_of_traversal; [done..|]. by exists c'.
  Qed.

  (** The function at a nonpending location with no traversal from [c]:
      [c] itself. Again about [front_of] alone: it is the frontier only
      where [M] resolves the location to [c] and the store is write-once
      ([Front_front_of]). *)
  Lemma front_of_failed S N l c :
    l ∉ N → (¬ ∃ τ c1, TyAt DD Θ (loc_pos l) τ ∧ VWF DD S (loc_pos l) c τ c1) → front_of DD S Θ N l c = c.
  Proof.
    intros HN Hno. unfold front_of. rewrite decide_False by done.
    destruct (ty_at DD Θ (loc_pos l)) as [τ|] eqn:Eτ; [|done].
    destruct (traversals DD S (loc_pos l) c τ) as [|t ts] eqn:Et; [done|]. destruct Hno.
    exists τ, (vj_out (vconcl t)). split; [by apply ty_at_spec|]. apply traversals_VWF. rewrite Et. left.
  Qed.
End front.
