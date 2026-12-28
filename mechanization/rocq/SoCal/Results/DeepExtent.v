(** * lem:deep-extent: read coverage at each traversal path

    The Rocq counterpart of Lean's [deep_core], [lem_deep_extent]
    ([Results/DeepExtent.lean]), on valid traversal trees.

    [deep_core]: at a valid tree concluding [S ⊢^ρ_val c : τ ⇝ c'] and every
    [π ∈ paths(τ)], both projections [c↓π], [c'↓π] are defined, with root
    indices [i ≤ e]; every read at [π] ([ReadAt]) is a cell of
    [S(ρ.π)] in [[i, e)]; and every index of [[i, e)] is the index of a read
    at [π]. The last is stronger than the source's items 3 and 4 together:
    at [π = ε] the interval's first index [i] is the root's own tag read.
    The induction reads, at a node:
    - [ε]: the root's own read at [i], then the self-recursive premises'
      intervals, abutting from [i + 1] (the tag advance) to [e];
    - a key [(K,j)] of the node's own constructor: the factored premise for
      field [j], from [c]'s own projection (the earlier fields replace
      their own keys only, [thread]) to [g_j], then the self-recursive
      premises from there;
    - another key: the self-recursive premises only, the factored steps and
      the tag advance carrying the projection unchanged; with [p = 0] the
      interval is empty.
    The traversal types of nested premises are reached through the cursors
    they share ([proj_defined_iff]), not by equating datatype names.

    [lem_deep_extent]: the source's four items, at a write-once store. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Traversal Results.Traversal
  Results.VWFMeta Results.ReadAddress.

(** ** Reads of a node *)

Lemma ReadAt_fac r kids j k y π :
  j < vi_m r → kids !! j = Some k → ReadAt k y π → ReadAt (VNode r kids) y (MkKey (vi_con r) (S j) :: π).
Proof.
  intros Hj Hk (a & t' & HU & Ho & ->). exists (j :: a), t'. split_and!; [by eapply UA_fac|by rewrite occ_node, Hk|done].
Qed.

Lemma ReadAt_self r kids j k y π :
  vi_m r ≤ j → kids !! j = Some k → ReadAt k y π → ReadAt (VNode r kids) y π.
Proof.
  intros Hj Hk (a & t' & HU & Ho & ->). exists (j :: a), t'. split_and!; [by eapply UA_self|by rewrite occ_node, Hk|done].
Qed.

Lemma ReadAt_node_inv r kids y π :
  ReadAt (VNode r kids) y π →
  (π = [] ∧ y = root_cell (VNode r kids)) ∨
  (∃ j k π', j < vi_m r ∧ kids !! j = Some k ∧ π = MkKey (vi_con r) (S j) :: π' ∧ ReadAt k y π') ∨
  (∃ j k, vi_m r ≤ j ∧ kids !! j = Some k ∧ ReadAt k y π).
Proof.
  intros (a & t' & HU & Ho & ->). inversion HU as [t0|r0 kids0 j k a' π' Hj Hk HU'|r0 kids0 j k a' π' Hj Hk HU'];
    subst.
  - left. simpl in Ho. injection Ho as <-. done.
  - right; left. exists j, k, π'. rewrite occ_node, Hk in Ho. split_and!; [done|done|done|by exists a', t'].
  - right; right. exists j, k. rewrite occ_node, Hk in Ho. split_and!; [done|done|by exists a', t'].
Qed.

(** ** Abutting intervals *)

Lemma abut_mem (x : nat → nat) p :
  (∀ k, 1 ≤ k → k ≤ p → x (k - 1) ≤ x k) →
  ∀ n, x 0 ≤ n → n < x p → ∃ k, 1 ≤ k ∧ k ≤ p ∧ x (k - 1) ≤ n ∧ n < x k.
Proof.
  induction p as [|p IH]; intros Hx n H1 H2; [lia|].
  destruct (decide (n < x p)) as [Hn|Hn].
  - destruct (IH ltac:(intros k ? ?; apply Hx; lia) n H1 Hn) as (k & ? & ? & ? & ?). exists k. split_and!; lia.
  - exists (S p). simpl. rewrite Nat.sub_0_r. split_and!; lia.
Qed.

Lemma abut_mono (x : nat → nat) p :
  (∀ k, 1 ≤ k → k ≤ p → x (k - 1) ≤ x k) → ∀ a b, a ≤ b → b ≤ p → x a ≤ x b.
Proof.
  intros Hx a b Hab. induction Hab as [|b Hab IH]; intros Hb; [done|].
  etrans; [apply IH; lia|]. specialize (Hx (S b) ltac:(lia) Hb). simpl in Hx. by rewrite Nat.sub_0_r in Hx.
Qed.

Section deep.
  Context {DD : Decls}.

  (** The core: definedness, reads inside the interval, every index read. *)
  Definition DeepS (t : vtree) (π : Path) : Prop :=
    ∃ i e, root_at (vj_in (vconcl t)) π = Some i ∧ root_at (vj_out (vconcl t)) π = Some e ∧ i ≤ e ∧
      (∀ x, ReadAt t x π → addr_pos x = pos_extend (vj_pos (vconcl t)) π ∧ i ≤ addr_idx x ∧ addr_idx x < e) ∧
      (∀ n, i ≤ n → n < e → ReadAt t (MkAddr (pos_extend (vj_pos (vconcl t)) π) n) π).

  Lemma valid_sorts St t : Valid DD St t → IsCursor DD (vj_ty (vconcl t)) (vj_in (vconcl t)) ∧
    IsCursor DD (vj_ty (vconcl t)) (vj_out (vconcl t)).
  Proof. intros Hv. exact (VWF_sorts _ _ _ _ _ (VWF_of_tree St t Hv)). Qed.

  Lemma root_at_of_IsCursor τ c π : IsCursor DD τ c → PathOf DD τ π → ∃ i, root_at c π = Some i.
  Proof.
    intros Hc Hπ. destruct (proj2 (proj_defined_iff _ _ _ Hc) Hπ) as [c0 Hc0]. exists (cur_idx c0).
    unfold root_at. by rewrite Hc0.
  Qed.

  Theorem deep_core St t : Valid DD St t → ∀ π, PathOf DD (vj_ty (vconcl t)) π → DeepS t π.
  Proof.
    induction t as [r kids IH] using vtree_ind'. intros Hv π Hπ.
    pose proof Hv as Hv'.
    destruct (node_view _ _ _ Hv') as (d & g & f & τf & cj & Hok & Hlen & Hd0 & Hfac & Hf0 & Hself & Hout).
    unfold vconcl, vi_concl in Hπ |- *. simpl in Hπ |- *.
    set (ρ := vi_pos r) in *. set (τ := vi_ty r) in *. set (K := vi_con r) in *.
    set (m := vi_m r) in *. set (p := vi_p r) in *.
    assert (Hdstep : ∀ j, 1 ≤ j → j ≤ m → d j = replace (d (j - 1)) (MkKey K j) (g j)).
    { intros j ? ?. by destruct (Hfac j) as (? & _ & _ & _ & _ & _ & ?). }
    pose proof (thread d g K m Hdstep) as Ht.
    (* the self-recursive chain at [π] *)
    assert (Hcur : ∀ k, k ≤ p → IsCursor DD τ (f k)).
    { intros k Hk. destruct (decide (k = p)) as [->|Hne].
      - rewrite <-Hout. apply Hok.
      - destruct (Hself (S k) ltac:(lia) ltac:(lia)) as (t & _ & Hvt & HJ).
        pose proof (valid_sorts _ _ Hvt) as [Hs _]. rewrite HJ in Hs. simpl in Hs. by rewrite Nat.sub_0_r in Hs. }
    set (x := λ k, default 0 (root_at (f k) π)).
    assert (Hx : ∀ k, k ≤ p → root_at (f k) π = Some (x k)).
    { intros k Hk. destruct (root_at_of_IsCursor _ _ _ (Hcur k Hk) Hπ) as [i Hi]. unfold x. by rewrite Hi. }
    assert (Hkid : ∀ k, 1 ≤ k → k ≤ p → ∃ t, kids !! (m + (k - 1)) = Some t ∧
      (∀ y, ReadAt t y π → addr_pos y = pos_extend ρ π ∧ x (k - 1) ≤ addr_idx y ∧ addr_idx y < x k) ∧
      (∀ n, x (k - 1) ≤ n → n < x k → ReadAt t (MkAddr (pos_extend ρ π) n) π) ∧ x (k - 1) ≤ x k).
    { intros k Hk1 Hkp. destruct (Hself k Hk1 Hkp) as (t & Hkt & Hvt & HJ). exists t. split; [done|].
      pose proof (Forall_lookup_1 _ _ _ _ IH Hkt) as IHt.
      destruct (IHt Hvt π ltac:(by rewrite HJ)) as (i & e & Hi & He & Hie & H1 & H2). rewrite HJ in Hi, He, H1, H2.
      simpl in *. rewrite (Hx (k - 1) ltac:(lia)) in Hi. rewrite (Hx k Hkp) in He.
      injection Hi as <-. injection He as <-. split_and!; done. }
    assert (Hmono : ∀ k, 1 ≤ k → k ≤ p → x (k - 1) ≤ x k) by (intros k ? ?; by destruct (Hkid k) as (_ & _ & _ & _ & ?)).
    assert (Hchain_read : ∀ n, x 0 ≤ n → n < x p → ReadAt (VNode r kids) (MkAddr (pos_extend ρ π) n) π).
    { intros n H1 H2. destruct (abut_mem x p Hmono n H1 H2) as (k & Hk1 & Hkp & Hn1 & Hn2).
      destruct (Hkid k Hk1 Hkp) as (t & Hkt & _ & Hr & _).
      apply (ReadAt_self r kids (m + (k - 1)) t); [lia|done|by apply Hr]. }
    assert (Hchain_in : ∀ j k y, m ≤ j → kids !! j = Some k → ReadAt k y π →
      addr_pos y = pos_extend ρ π ∧ x 0 ≤ addr_idx y ∧ addr_idx y < x p).
    { intros j k y Hj Hk Hr. assert (Hjp : j < m + p) by (rewrite <-Hlen; by eapply lookup_lt_Some).
      destruct (Hkid (S (j - m)) ltac:(lia) ltac:(lia)) as (t & Hkt & Hin & _ & _).
      replace (m + (S (j - m) - 1)) with j in Hkt by lia. rewrite Hk in Hkt. injection Hkt as <-.
      destruct (Hin y Hr) as (Hp & H1 & H2). simpl in H1, H2. rewrite Nat.sub_0_r in H1.
      pose proof (abut_mono x p Hmono 0 (j - m) ltac:(lia) ltac:(lia)).
      pose proof (abut_mono x p Hmono (S (j - m)) p ltac:(lia) ltac:(lia)). split_and!; [done|lia|lia]. }
    assert (Hep : root_at (vi_out r) π = Some (x p)) by (rewrite Hout; apply Hx; lia).
    destruct π as [|κ π'].
    - (* the root path *)
      assert (Hx0 : x 0 = S (vi_i r)).
      { pose proof (Hx 0 ltac:(lia)) as H0. rewrite Hf0, root_at_nil, tag_next_idx in H0. injection H0 as <-.
        destruct (Ht m ltac:(lia)) as (Hidx & _ & _). rewrite Hidx, Hd0. simpl. lia. }
      exists (vi_i r), (x p). split_and!; [by rewrite root_at_nil|done| | |].
      + pose proof (abut_mono x p Hmono 0 p ltac:(lia) ltac:(lia)). lia.
      + intros y Hr. apply ReadAt_node_inv in Hr as [(_ & ->)|[(j & k & π' & _ & _ & [=] & _)|(j & k & Hj & Hk & Hr)]].
        * simpl. pose proof (abut_mono x p Hmono 0 p ltac:(lia) ltac:(lia)). rewrite pos_extend_nil. split_and!; [done|lia|lia].
        * destruct (Hchain_in j k y Hj Hk Hr) as (Hp & H1 & H2). split_and!; [done|lia|lia].
      + intros n H1 H2. destruct (decide (n = vi_i r)) as [->|Hn].
        * rewrite pos_extend_nil. apply (root_read (VNode r kids)).
        * apply Hchain_read; lia.
    - (* a non-empty path [κ.π'] *)
      pose proof Hπ as Hπ'. apply PathOf_cons_inv in Hπ' as (Hinfac & τj & Htof & Hπ'').
      destruct (Ht m ltac:(lia)) as (_ & Hkeepm & Hsetm).
      assert (Hpf0 : proj (f 0) (κ :: π') = proj (d m) (κ :: π')) by (by rewrite Hf0, proj_tag_next_cons).
      destruct κ as [K' j0]. destruct (decide (K' = K ∧ 1 ≤ j0 ∧ j0 ≤ m)) as [(-> & Hj1 & Hj2)|Hno].
      + (* a factored key of this node's constructor *)
        destruct (Hfac j0 Hj1 Hj2) as (tj & Hkt & Hvt & HJ & Hτf & Hcj & E).
        destruct (Ht (j0 - 1) ltac:(lia)) as (_ & Hkeep & _).
        assert (Hc0 : cur_sub (vi_in r) !! MkKey K j0 = Some (cj j0)).
        { rewrite <-Hd0, <-Hkeep; [done|]. intros j' ? ? [= ?]. lia. }
        assert (Ein : proj (vi_in r) (MkKey K j0 :: π') = proj (cj j0) π') by (by rewrite proj_cons, Hc0).
        assert (Ef0 : proj (f 0) (MkKey K j0 :: π') = proj (g j0) π') by (by rewrite Hpf0, proj_cons, (Hsetm j0) by lia).
        (* the field's own paths, through the cursor the premise starts from *)
        assert (Hπj : PathOf DD (τf j0) π').
        { pose proof (valid_sorts _ _ Hvt) as [Hs _]. rewrite HJ in Hs. simpl in Hs.
          apply (proj_defined_iff _ _ _ Hs). rewrite <-Ein. by apply (proj_defined_iff _ _ _ (io_in_sort _ _ _ Hok)). }
        pose proof (Forall_lookup_1 _ _ _ _ IH Hkt) as IHt.
        destruct (IHt Hvt π' ltac:(by rewrite HJ)) as (i & u & Hi & Hu & Hiu & H1 & H2). rewrite HJ in Hi, Hu, H1, H2.
        simpl in Hi, Hu, H1, H2.
        assert (Hu0 : x 0 = u).
        { pose proof (Hx 0 ltac:(lia)) as H0. rewrite (root_at_proj _ _ _ _ Ef0), Hu in H0. by injection H0. }
        assert (Hpos : pos_extend (pos_child ρ (MkKey K j0)) π' = pos_extend ρ (MkKey K j0 :: π')).
        { unfold pos_child. by rewrite pos_extend_app. }
        rewrite Hpos in H1, H2.
        exists i, (x p). split_and!; [etrans; [apply (root_at_proj _ _ _ _ Ein)|exact Hi]|done| | |].
        * pose proof (abut_mono x p Hmono 0 p ltac:(lia) ltac:(lia)). lia.
        * intros y Hr. apply ReadAt_node_inv in Hr
            as [([=] & _)|[(j & k & π0 & Hj & Hk & Hpe & Hr)|(j & k & Hj & Hk & Hr)]].
          -- injection Hpe as Hjj ->. assert (j = j0 - 1) as -> by lia. rewrite Hkt in Hk. injection Hk as <-.
             destruct (H1 y Hr) as (Hp & Hy1 & Hy2).
             pose proof (abut_mono x p Hmono 0 p ltac:(lia) ltac:(lia)). split_and!; [done|lia|lia].
          -- destruct (Hchain_in j k y Hj Hk Hr) as (Hp & Hy1 & Hy2). split_and!; [done|lia|lia].
        * intros n Hn1 Hn2. destruct (decide (n < u)) as [Hn|Hn].
          -- assert (Hj0 : MkKey (vi_con r) (S (j0 - 1)) = MkKey K j0) by (unfold K; f_equal; lia).
             pose proof (ReadAt_fac r kids (j0 - 1) tj _ π' ltac:(lia) Hkt (H2 n Hn1 Hn)) as HR.
             rewrite Hj0 in HR. exact HR.
          -- apply Hchain_read; lia.
      + (* another key: the self-recursive chain alone *)
        assert (Ein : proj (vi_in r) (MkKey K' j0 :: π') = proj (f 0) (MkKey K' j0 :: π')).
        { rewrite Hpf0, !proj_cons, Hkeepm, Hd0; [done|]. intros j' Hj1 Hj2 [= -> ->]. apply Hno. done. }
        exists (x 0), (x p). split_and!; [etrans; [apply (root_at_proj _ _ _ _ Ein)|apply Hx; lia]|done| | |].
        * apply (abut_mono x p Hmono 0 p); lia.
        * intros y Hr. apply ReadAt_node_inv in Hr
            as [([=] & _)|[(j & k & π0 & Hj & Hk & Hpe & Hr)|(j & k & Hj & Hk & Hr)]].
          -- exfalso. injection Hpe as -> Hjj _. apply Hno. split_and!; [done|lia|lia].
          -- exact (Hchain_in j k y Hj Hk Hr).
        * intros n Hn1 Hn2. by apply Hchain_read.
  Qed.

  (** lem:deep-extent, its four items, both projections defined. *)
  Theorem lem_deep_extent St t ρ c τ c' π :
    WriteOnce St → Valid DD St t → vconcl t = VJ ρ c τ c' → PathOf DD τ π →
    ∃ i e, root_at c π = Some i ∧ root_at c' π = Some e ∧
      (∀ x, ReadAt t x π → addr_pos x = pos_extend ρ π ∧ i ≤ addr_idx x ∧ addr_idx x < e) ∧
      (∀ n, i ≤ n → n < e → n ∈ written_at St (pos_extend ρ π)) ∧
      (∀ n, i ≤ n → n < e → n = i ∨ ReadAt t (MkAddr (pos_extend ρ π) n) π) ∧
      (π ≠ [] → i < e → ReadAt t (MkAddr (pos_extend ρ π) i) π).
  Proof.
    intros _ Hv Hc Hπ. destruct (deep_core St t Hv π ltac:(by rewrite Hc)) as (i & e & Hi & He & _ & H1 & H2).
    rewrite Hc in Hi, He, H1, H2. simpl in *. exists i, e. split_and!; [done|done|done| | |].
    - intros n Hn1 Hn2. apply written_at_spec. exact (reads_in_addrs St t _ Hv (ReadAt_reads _ _ _ (H2 n Hn1 Hn2))).
    - intros n Hn1 Hn2. right. by apply H2.
    - intros _ Hie. by apply H2.
  Qed.
End deep.

(** lem:read-address's last clause, at a valid tree: the read is not the
    use's own root cell, the two standing at positions of different path
    length. *)
Lemma read_address_not_root {DD : Decls} St t x πa K j πb aN tN :
  Valid DD St t → UseAt t aN πa → occ t aN = Some tN → vi_con (vt_inst tN) = K → 1 ≤ j → j ≤ vi_m (vt_inst tN) →
  (∃ tj, vt_kids tN !! (j - 1) = Some tj ∧ ReadAt tj x πb) → x ≠ root_cell tN.
Proof.
  intros Hv _ Ho HK Hj1 Hj2 (tj & Htj & Hr) ->.
  pose proof (occ_valid St t aN tN Hv Ho) as HvN. destruct tN as [r kids]. simpl in HK, Hj2, Htj.
  pose proof (ReadAt_fac r kids (j - 1) tj _ πb ltac:(lia) Htj Hr) as HR.
  destruct HR as (a & t' & HU & Ho' & He). pose proof (UseAt_pos St _ a _ t' HvN HU Ho') as Hp.
  unfold root_cell in He. simpl in He. injection He as He1 _.
  apply (f_equal (λ q, length (pos_path q))) in Hp. unfold vconcl, vi_concl, pos_extend in Hp. simpl in Hp.
  rewrite He1, app_length in Hp. simpl in Hp. lia.
Qed.
