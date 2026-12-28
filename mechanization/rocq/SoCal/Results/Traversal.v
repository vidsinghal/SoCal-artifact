(** * Traversal derivations: correspondence, lem:vwf-fun, read sets

    - [VWF_iff_tree]: the rule as the document states it ([VWF]) derives a
      judgment iff some valid derivation tree concludes it; both directions.
    - [lem_vwf_fun_functional]: under [⊢data] and condition 2 of the write log, two
      valid derivations with the same position, input cursor and datatype
      are the same tree, so a derivable judgment has exactly one derivation
      and the end cursor is unique.
    - [lem_vwf_fun_extend]: a derivation valid at [S] is, unchanged, valid at
      every extension [S'] of [S] at unwritten addresses that satisfies
      condition 2.
    - def:readset: [reads] and its properties. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Cursor Results.Store Traversal.

(** ** Bookkeeping on premises *)

Lemma proj_single c κ : proj c [κ] = cur_sub c !! κ.
Proof. simpl. by destruct (cur_sub c !! κ). Qed.

Lemma length_premises r : length (premises r) = vi_m r + vi_p r.
Proof. unfold premises. by rewrite length_app, !length_fmap, !length_seq. Qed.

Lemma premises_lookup_fac r j : j < vi_m r → premises r !! j = Some (fac_premise r j).
Proof.
  intros Hj. unfold premises. rewrite lookup_app_l by (rewrite length_fmap, length_seq; lia).
  by rewrite list_lookup_fmap, lookup_seq_lt.
Qed.

Lemma premises_lookup_self r k : k < vi_p r → premises r !! (vi_m r + k) = Some (self_premise r k).
Proof.
  intros Hk. unfold premises. rewrite lookup_app_r by (rewrite length_fmap, length_seq; lia).
  rewrite length_fmap, length_seq. replace (vi_m r + k - vi_m r) with k by lia.
  by rewrite list_lookup_fmap, lookup_seq_lt.
Qed.

Lemma fac_premise_Some r j J :
  fac_premise r j = Some J ↔
  ∃ dj gj τj cj, vi_d r !! j = Some dj ∧ vi_g r !! j = Some gj ∧ vi_fields r !! j = Some τj ∧
    cur_sub dj !! MkKey (vi_con r) (S j) = Some cj ∧
    J = VJ (pos_child (vi_pos r) (MkKey (vi_con r) (S j))) cj τj gj.
Proof.
  unfold fac_premise. repeat setoid_rewrite bind_Some. split.
  - intros (dj & Hd & gj & Hg & τj & Hf & cj & Hc & HJ). injection HJ as <-.
    exists dj, gj, τj, cj. done.
  - intros (dj & gj & τj & cj & Hd & Hg & Hf & Hc & ->).
    exists dj; split; [done|]. exists gj; split; [done|]. exists τj; split; [done|].
    exists cj; split; done.
Qed.

Lemma self_premise_Some r k J :
  self_premise r k = Some J ↔
  ∃ fk fk1, vi_f r !! k = Some fk ∧ vi_f r !! S k = Some fk1 ∧ J = VJ (vi_pos r) fk (vi_ty r) fk1.
Proof.
  unfold self_premise. repeat setoid_rewrite bind_Some. split.
  - intros (fk & Hf & fk1 & Hf1 & HJ). injection HJ as <-. by exists fk, fk1.
  - intros (fk & fk1 & Hf & Hf1 & ->). exists fk; split; [done|]. exists fk1; split; done.
Qed.

Section kids.
  Context (r : vinst) (kids : list vtree)
    (Hk : ((λ t, Some (vconcl t)) <$> kids) = premises r).

  Lemma kids_length : length kids = vi_m r + vi_p r.
  Proof. rewrite <-length_premises, <-Hk. by rewrite length_fmap. Qed.

  Lemma kid_premise j t : kids !! j = Some t → premises r !! j = Some (Some (vconcl t)).
  Proof. intros Ht. by rewrite <-Hk, list_lookup_fmap, Ht. Qed.

  Lemma premise_kid j J : premises r !! j = Some (Some J) → ∃ t, kids !! j = Some t ∧ vconcl t = J.
  Proof.
    rewrite <-Hk, list_lookup_fmap. destruct (kids !! j) as [t|]; [|done]. intros [= <-]. by exists t.
  Qed.

  Lemma kid_fac j : j < vi_m r → ∃ t, kids !! j = Some t ∧ fac_premise r j = Some (vconcl t).
  Proof.
    intros Hj. destruct (kids !! j) as [t|] eqn:Ht.
    - exists t. split; [done|]. pose proof (kid_premise j t Ht) as Hp.
      rewrite premises_lookup_fac in Hp by done. by injection Hp.
    - exfalso. apply lookup_ge_None in Ht. pose proof kids_length. lia.
  Qed.

  Lemma kid_self k : k < vi_p r → ∃ t, kids !! (vi_m r + k) = Some t ∧ self_premise r k = Some (vconcl t).
  Proof.
    intros Hk'. destruct (kids !! (vi_m r + k)) as [t|] eqn:Ht.
    - exists t. split; [done|]. pose proof (kid_premise _ t Ht) as Hp.
      rewrite premises_lookup_self in Hp by done. by injection Hp.
    - exfalso. apply lookup_ge_None in Ht. pose proof kids_length. lia.
  Qed.
End kids.

Section traversal.
  Context {DD : Decls}.

  Lemma Valid_inv St r kids :
    Valid DD St (VNode r kids) ↔
    InstOK DD St r ∧ ((λ t, Some (vconcl t)) <$> kids) = premises r ∧ ∀ t, t ∈ kids → Valid DD St t.
  Proof. split; [by inversion 1|]. intros (? & ? & ?). by constructor. Qed.

  (** The end cursor of a valid derivation is a cursor of its datatype, and
      so is its input (the judgment's convention, carried by every node). *)
  Lemma Valid_sorts St t :
    Valid DD St t → IsCursor DD (vj_ty (vconcl t)) (vj_in (vconcl t)) ∧
                    IsCursor DD (vj_ty (vconcl t)) (vj_out (vconcl t)).
  Proof. destruct 1 as [r kids Hok _ _]. split; [apply Hok|apply Hok]. Qed.

  (** Every subderivation of a valid derivation is valid. *)
  Lemma Valid_subtrees St t t' : Valid DD St t → t' ∈ subtrees t → Valid DD St t'.
  Proof.
    induction 1 as [r kids Hok Hk Hval IH]; simpl. intros [->|Hin]%elem_of_cons; [by constructor|].
    apply elem_of_list_join in Hin as (l & Hin & Hl).
    apply elem_of_list_In, in_map_iff in Hl as (k & <- & Hk'%elem_of_list_In).
    by apply (IH k).
  Qed.

  (** ** lem:vwf-fun (2): stability under store extension *)

  (** The same derivation, node for node, is valid at the extension: only
      the ambient store changes, from [St] to [St']; every rule instance,
      every child, and so the end cursor, stay identical. *)
  Theorem Valid_extend St St' t :
    Extends St St' → WriteOnce St' → Valid DD St t → Valid DD St' t.
  Proof.
    intros Hext Hwo. induction 1 as [r kids Hok Hk Hval IH]. constructor; [|done|done].
    destruct Hok; split; try done. by eapply Extends_TagAt.
  Qed.

  (** ** The read set (def:readset) *)

  (** The root's tag read and the ordinary union of the children's read
      sets, the [m] factored ones and then the [p] self-recursive ones. *)
  Lemma reads_node r kids :
    reads (VNode r kids) =
      {[ MkAddr (vi_pos r) (vi_i r) ]} ∪
      ⋃ (List.map reads (take (vi_m r) kids)) ∪ ⋃ (List.map reads (drop (vi_m r) kids)).
  Proof.
    simpl. by rewrite <-(assoc_L union), <-union_list_app_L, <-map_app, take_drop.
  Qed.

  (** An address is in the read set iff it is the tag-read cell of some node
      of the derivation. A cursor entry a node only carries contributes
      nothing. *)
  Lemma elem_of_reads t a :
    a ∈ reads t ↔ ∃ t', t' ∈ subtrees t ∧ a = MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')).
  Proof.
    induction t as [r kids IH] using vtree_ind'. simpl.
    rewrite elem_of_union, elem_of_singleton, elem_of_union_list. split.
    - intros [->|(X & HX & Ha)]; [exists (VNode r kids); split; [left|done]|].
      apply elem_of_list_In, in_map_iff in HX as (k & <- & Hk%elem_of_list_In).
      rewrite Forall_forall in IH. apply (IH k Hk) in Ha as (t' & Ht' & ->).
      exists t'. split; [|done]. right. apply elem_of_list_join. exists (subtrees k).
      split; [done|]. apply elem_of_list_In, in_map_iff. exists k. split; [done|by apply elem_of_list_In].
    - intros (t' & [->|Hin]%elem_of_cons & ->); [by left|right].
      apply elem_of_list_join in Hin as (l & Hin & Hl).
      apply elem_of_list_In, in_map_iff in Hl as (k & <- & Hk%elem_of_list_In).
      exists (reads k). split; [apply elem_of_list_In, in_map_iff; exists k; split; [done|by apply elem_of_list_In]|].
      rewrite Forall_forall in IH. apply (IH k Hk). eauto.
  Qed.

  (** Every address in the read set is one the store holds, and the tag
      read there is the one the node read. *)
  Theorem reads_sound St t a :
    Valid DD St t → a ∈ reads t →
    ∃ t', t' ∈ subtrees t ∧ a = MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')) ∧
          TagAt St (addr_pos a) (addr_idx a) (vi_con (vt_inst t')).
  Proof.
    intros Hv (t' & Hin & ->)%elem_of_reads. exists t'. split_and!; [done|done|].
    pose proof (Valid_subtrees _ _ _ Hv Hin) as Hv'. destruct Hv' as [r kids Hok _ _]. apply Hok.
  Qed.

  Corollary reads_in_addrs St t a : Valid DD St t → a ∈ reads t → a ∈ addrs St.
  Proof.
    intros Hv Ha. destruct (reads_sound St t a Hv Ha) as (t' & _ & -> & _ & Hl).
    by eapply Lookup_addrs.
  Qed.

  (** Extension transport keeps the read set: it is computed from the tree
      alone, and the tree does not change. *)
  Corollary reads_extend St St' t a :
    Extends St St' → WriteOnce St' → Valid DD St t → a ∈ reads t →
    Valid DD St' t ∧ a ∈ addrs St.
  Proof.
    intros Hext Hwo Hv Ha. split; [by eapply Valid_extend|by eapply reads_in_addrs].
  Qed.

  (** ** lem:vwf-fun (1): one derivation *)

  (** The node step of the proof: two instances valid at one write-once
      store, with the same position, input cursor and datatype, whose
      children are identified pairwise whenever they share their position,
      input cursor and datatype, are the same instance, with the same
      children. Name uniqueness (item 1 of [⊢data]) is the only property of
      the declarations used. *)
  Lemma inst_unique St r1 kids1 r2 kids2 :
    NamesUnique DD →
    InstOK DD St r1 → InstOK DD St r2 →
    ((λ t, Some (vconcl t)) <$> kids1) = premises r1 →
    ((λ t, Some (vconcl t)) <$> kids2) = premises r2 →
    vi_pos r1 = vi_pos r2 → vi_in r1 = vi_in r2 → vi_ty r1 = vi_ty r2 →
    (∀ j k1 k2, kids1 !! j = Some k1 → kids2 !! j = Some k2 →
       vj_pos (vconcl k1) = vj_pos (vconcl k2) → vj_in (vconcl k1) = vj_in (vconcl k2) →
       vj_ty (vconcl k1) = vj_ty (vconcl k2) → k1 = k2) →
    r1 = r2 ∧ kids1 = kids2.
  Proof.
    intros Hnu Hok1 Hok2 Hk1 Hk2 Hpos Hin Hty IH.
    injection Hin as Hi HCF.
    (* the tag, then the constructor's field vector, then n, m and p *)
    pose proof (io_tag _ _ _ Hok1) as Ht1. pose proof (io_tag _ _ _ Hok2) as Ht2.
    rewrite Hpos, Hi in Ht1. pose proof (TagAt_functional _ _ _ _ _ Ht1 Ht2) as HK.
    pose proof (io_ctor _ _ _ Hok1) as Hc1. pose proof (io_ctor _ _ _ Hok2) as Hc2.
    rewrite Hty, HK in Hc1. destruct (InCtors_unique _ _ _ _ _ Hnu Hc1 Hc2) as [_ Hfs].
    assert (Hn : vi_n r1 = vi_n r2) by (rewrite (io_n _ _ _ Hok1), (io_n _ _ _ Hok2); congruence).
    assert (Hm : vi_m r1 = vi_m r2) by (rewrite (io_m _ _ _ Hok1), (io_m _ _ _ Hok2); congruence).
    assert (Hp : vi_p r1 = vi_p r2) by (rewrite (io_p _ _ _ Hok1), (io_p _ _ _ Hok2); congruence).
    set (m := vi_m r1). set (p := vi_p r1).
    (* one factored field: equal d_j give equal children and equal g_j *)
    assert (Hfac : ∀ j, j < m → vi_d r1 !! j = vi_d r2 !! j →
              kids1 !! j = kids2 !! j ∧ vi_g r1 !! j = vi_g r2 !! j).
    { intros j Hj Hd. destruct (kid_fac r1 kids1 Hk1 j Hj) as (t1 & Ht1' & Hp1).
      destruct (kid_fac r2 kids2 Hk2 j ltac:(unfold m in Hj; lia)) as (t2 & Ht2' & Hp2).
      apply fac_premise_Some in Hp1 as (dj & gj & τj & cj & Hd1 & Hg1 & Hf1 & Hcj & HJ1).
      apply fac_premise_Some in Hp2 as (dj' & gj' & τj' & cj' & Hd2 & Hg2 & Hf2 & Hcj' & HJ2).
      rewrite Hd in Hd1. rewrite Hd1 in Hd2. injection Hd2 as <-.
      rewrite Hfs in Hf1. rewrite Hf1 in Hf2. injection Hf2 as <-.
      rewrite HK in Hcj. rewrite Hcj in Hcj'. injection Hcj' as <-.
      assert (t1 = t2) as <-.
      { apply (IH j); [done|done| | |]; rewrite HJ1, HJ2; cbn [vj_pos vj_in vj_ty]; by rewrite ?Hpos, ?HK. }
      assert (gj = gj') as <-.
      { apply (f_equal vj_out) in HJ1, HJ2. simpl in *. congruence. }
      split; [by rewrite Ht1', Ht2'|by rewrite Hg1, Hg2]. }
    (* the d-sequence, by induction along the factored fields *)
    assert (Hd : ∀ j, j ≤ m → vi_d r1 !! j = vi_d r2 !! j).
    { induction j as [|j IHj]; intros Hj.
      - rewrite (io_d0 _ _ _ Hok1), (io_d0 _ _ _ Hok2). unfold vi_in. by rewrite Hi, HCF.
      - destruct (Hfac j ltac:(lia) (IHj ltac:(lia))) as [_ Hg].
        destruct (vi_d r1 !! j) as [dj|] eqn:Hdj.
        2:{ apply lookup_ge_None in Hdj. pose proof (io_len_d _ _ _ Hok1). unfold m in *. lia. }
        destruct (vi_g r1 !! j) as [gj|] eqn:Hgj.
        2:{ apply lookup_ge_None in Hgj. pose proof (io_len_g _ _ _ Hok1). unfold m in *. lia. }
        rewrite (io_dstep _ _ _ Hok1 j dj gj Hdj Hgj).
        rewrite (io_dstep _ _ _ Hok2 j dj gj ltac:(by rewrite <-IHj by lia) ltac:(by rewrite <-Hg)).
        by rewrite HK. }
    (* one self-recursive field: equal f_k give equal children and equal f_{k+1} *)
    assert (Hself : ∀ k, k < p → vi_f r1 !! k = vi_f r2 !! k →
              kids1 !! (m + k) = kids2 !! (m + k) ∧ vi_f r1 !! S k = vi_f r2 !! S k).
    { intros k Hk Hf. destruct (kid_self r1 kids1 Hk1 k Hk) as (t1 & Ht1' & Hp1).
      destruct (kid_self r2 kids2 Hk2 k ltac:(unfold p in Hk; lia)) as (t2 & Ht2' & Hp2).
      rewrite <-Hm in Ht2'. fold m in Ht1', Ht2'.
      apply self_premise_Some in Hp1 as (fk & fk1 & Hf1 & Hf1' & HJ1).
      apply self_premise_Some in Hp2 as (fk' & fk1' & Hf2 & Hf2' & HJ2).
      rewrite Hf in Hf1. rewrite Hf1 in Hf2. injection Hf2 as <-.
      assert (t1 = t2) as <-.
      { apply (IH (m + k)); [done|done| | |]; rewrite HJ1, HJ2; cbn [vj_pos vj_in vj_ty]; by rewrite ?Hpos, ?Hty. }
      assert (fk1 = fk1') as <-.
      { apply (f_equal vj_out) in HJ1, HJ2. simpl in *. congruence. }
      split; [by rewrite Ht1', Ht2'|by rewrite Hf1', Hf2']. }
    (* the f-sequence *)
    assert (Hf : ∀ k, k ≤ p → vi_f r1 !! k = vi_f r2 !! k).
    { induction k as [|k IHk]; intros Hk.
      - destruct (vi_d r1 !! m) as [dm|] eqn:Hdm.
        2:{ apply lookup_ge_None in Hdm. pose proof (io_len_d _ _ _ Hok1). unfold m in *. lia. }
        rewrite (io_f0 _ _ _ Hok1 dm Hdm). symmetry. apply (io_f0 _ _ _ Hok2).
        rewrite <-Hm. fold m. by rewrite <-Hd.
      - by apply Hself; [lia|apply IHk; lia]. }
    (* every list, then the records *)
    assert (Hdl : vi_d r1 = vi_d r2).
    { apply list_eq. intros j. destruct (decide (j ≤ m)); [by apply Hd|].
      rewrite !lookup_ge_None_2; [done| |]; [rewrite (io_len_d _ _ _ Hok2)|rewrite (io_len_d _ _ _ Hok1)];
        unfold m in *; lia. }
    assert (Hgl : vi_g r1 = vi_g r2).
    { apply list_eq. intros j. destruct (decide (j < m)) as [Hj|].
      - apply Hfac; [done|]. apply Hd. lia.
      - rewrite !lookup_ge_None_2; [done| |]; [rewrite (io_len_g _ _ _ Hok2)|rewrite (io_len_g _ _ _ Hok1)];
          unfold m in *; lia. }
    assert (Hfl : vi_f r1 = vi_f r2).
    { apply list_eq. intros k. destruct (decide (k ≤ p)); [by apply Hf|].
      rewrite !lookup_ge_None_2; [done| |]; [rewrite (io_len_f _ _ _ Hok2)|rewrite (io_len_f _ _ _ Hok1)];
        unfold p in *; lia. }
    assert (Hkl : kids1 = kids2).
    { apply list_eq. intros j. pose proof (kids_length r1 kids1 Hk1). pose proof (kids_length r2 kids2 Hk2).
      destruct (decide (j < m)) as [Hj|].
      - apply Hfac; [done|]. apply Hd. lia.
      - destruct (decide (j < m + p)) as [Hj|].
        + replace j with (m + (j - m)) by lia. apply Hself; [lia|]. apply Hf. lia.
        + rewrite !lookup_ge_None_2; [done| |]; unfold m, p in *; lia. }
    split; [|done].
    destruct r1, r2; simpl in *. subst. done.
  Qed.

  (** lem:vwf-fun (1), derivation identity: under [⊢data] and condition 2
      of the write log, two valid derivations at [St] with the same
      position, input cursor and datatype are the same tree. *)
  Theorem vtree_unique St t1 t2 :
    WfDecl DD → WriteOnce St →
    Valid DD St t1 → Valid DD St t2 →
    vj_pos (vconcl t1) = vj_pos (vconcl t2) → vj_in (vconcl t1) = vj_in (vconcl t2) →
    vj_ty (vconcl t1) = vj_ty (vconcl t2) → t1 = t2.
  Proof.
    intros Hwf _ Hv1. revert t2. induction Hv1 as [r1 kids1 Hok1 Hk1 Hval1 IH].
    intros t2 Hv2 Hpos Hin Hty. destruct Hv2 as [r2 kids2 Hok2 Hk2 Hval2].
    destruct (inst_unique St r1 kids1 r2 kids2 (wf_names_unique _ Hwf) Hok1 Hok2 Hk1 Hk2 Hpos Hin Hty)
      as [-> ->]; [|done].
    intros j k1 k2 H1 H2. apply IH; [by eapply elem_of_list_lookup_2|]. apply Hval2.
    by eapply elem_of_list_lookup_2.
  Qed.

  (** lem:vwf-fun (1), as the document states it: under [⊢data] and
      condition 2, two derivable instances [S ⊢^ρ_val c : τ ⇝ c1] and
      [S ⊢^ρ_val c : τ ⇝ c2] have [c1 = c2]; and a derivable instance has
      exactly one derivation: any two valid derivations concluding it are the
      same tree. *)
  Theorem lem_vwf_fun_functional St ρ c τ c1 c2 t1 t2 :
    WfDecl DD → WriteOnce St →
    Valid DD St t1 → vconcl t1 = VJ ρ c τ c1 →
    Valid DD St t2 → vconcl t2 = VJ ρ c τ c2 →
    c1 = c2 ∧ t1 = t2.
  Proof.
    intros Hwf Hwo Hv1 Hc1 Hv2 Hc2.
    assert (t1 = t2) as <- by (eapply vtree_unique; eauto; by rewrite Hc1, Hc2).
    rewrite Hc1 in Hc2. by injection Hc2.
  Qed.

  (** lem:vwf-fun (2), as the document states it, with the derivation
      kept: a derivation of [S ⊢^ρ_val c : τ ⇝ c'] is, as the same tree, a
      derivation of [S' ⊢^ρ_val c : τ ⇝ c'] when [S'] extends [S] at
      addresses [S] leaves unwritten and satisfies condition 2. [⊢data] is
      the lemma's standing hypothesis; the proof does not use it. *)
  Theorem lem_vwf_fun_extend St St' ρ c τ c' t :
    WfDecl DD → Extends St St' → WriteOnce St' →
    Valid DD St t → vconcl t = VJ ρ c τ c' →
    Valid DD St' t ∧ vconcl t = VJ ρ c τ c'.
  Proof. intros _ Hext Hwo Hv Hc. split; [by eapply Valid_extend|done]. Qed.

  (** ** Correspondence with the rule as the document states it *)

  (** Finite choice over an index range, constructively. *)
  Lemma finite_choice {A} (n : nat) (P : nat → A → Prop) :
    (∀ j, j < n → ∃ x, P j x) → ∃ l, length l = n ∧ ∀ j x, l !! j = Some x → P j x.
  Proof.
    induction n as [|n IH]; intros H.
    - exists []. split; [done|]. by intros ? ? ?.
    - destruct IH as (l & Hlen & Hl); [intros j Hj; apply H; lia|].
      destruct (H n ltac:(lia)) as [x Hx]. exists (l ++ [x]). split; [rewrite length_app; simpl; lia|].
      intros j y Hj. destruct (decide (j < n)).
      + rewrite lookup_app_l in Hj by lia. by apply Hl.
      + rewrite lookup_app_r in Hj by lia. apply list_lookup_singleton_Some in Hj as [Hj ->].
        replace j with n by lia. done.
  Qed.

  (** From a valid tree to the rule. *)
  Lemma VWF_of_tree St t :
    Valid DD St t →
    VWF DD St (vj_pos (vconcl t)) (vj_in (vconcl t)) (vj_ty (vconcl t)) (vj_out (vconcl t)).
  Proof.
    induction 1 as [r kids Hok Hk Hval IH]. simpl. unfold vi_concl, vi_in, vi_out. simpl.
    set (d := λ j, default (vi_in r) (vi_d r !! j)).
    set (g := λ j, default (vi_in r) (vi_g r !! (j - 1))).
    set (f := λ k, default (CMk 0 ∅) (vi_f r !! k)).
    set (τf := λ j, default (vi_ty r) (vi_fields r !! (j - 1))).
    set (cj := λ j, default (vi_in r) (cur_sub (d (j - 1)) !! MkKey (vi_con r) j)).
    (* the facts each factored premise gives *)
    assert (Hfac : ∀ j, 1 ≤ j → j ≤ vi_m r →
      ∃ t, kids !! (j - 1) = Some t ∧ vconcl t =
        VJ (pos_child (vi_pos r) (MkKey (vi_con r) j)) (cj j) (τf j) (g j) ∧
        vi_d r !! (j - 1) = Some (d (j - 1)) ∧ vi_g r !! (j - 1) = Some (g j) ∧
        vi_fields r !! (j - 1) = Some (τf j) ∧
        cur_sub (d (j - 1)) !! MkKey (vi_con r) j = Some (cj j)).
    { intros j Hj1 Hjm. destruct (kid_fac r kids Hk (j - 1) ltac:(lia)) as (t & Ht & Hp).
      apply fac_premise_Some in Hp as (dj & gj & τj & c & Hd & Hg & Hf & Hc & HJ).
      replace (S (j - 1)) with j in * by lia.
      exists t. unfold cj, d, g, τf. rewrite Hd, Hg, Hf. simpl. rewrite Hc. simpl. split_and!; done. }
    pose proof (io_len_d _ _ _ Hok) as Hld. pose proof (io_len_f _ _ _ Hok) as Hlf.
    apply (VWF_data DD St (vi_pos r) (vi_i r) (vi_CF r) (vi_ty r) (vi_con r) (vi_fields r)
             (vi_n r) (vi_m r) (vi_p r) d g f τf cj).
    - apply Hok.
    - apply Hok.
    - apply Hok.
    - apply Hok.
    - apply Hok.
    - unfold d. by rewrite (io_d0 _ _ _ Hok).
    - intros j Hj1 Hjm. by destruct (Hfac j Hj1 Hjm) as (t & _ & _ & _ & _ & ? & _).
    - intros j Hj1 Hjm. destruct (Hfac j Hj1 Hjm) as (t & _ & _ & _ & _ & _ & Hc).
      by rewrite proj_single.
    - intros j Hj1 Hjm. destruct (Hfac j Hj1 Hjm) as (t & Ht & HJ & _).
      specialize (IH t ltac:(by eapply elem_of_list_lookup_2)). by rewrite HJ in IH.
    - intros j Hj1 Hjm. destruct (Hfac j Hj1 Hjm) as (t & _ & _ & Hd & Hg & _).
      pose proof (io_dstep _ _ _ Hok _ _ _ Hd Hg) as Hd'. replace (S (j - 1)) with j in Hd' by lia.
      unfold d at 1. by rewrite Hd'.
    - unfold f, d. destruct (vi_d r !! vi_m r) as [dm|] eqn:Hdm.
      + by rewrite (io_f0 _ _ _ Hok dm Hdm).
      + apply lookup_ge_None in Hdm. lia.
    - intros k Hk1 Hkp. destruct (kid_self r kids Hk (k - 1) ltac:(lia)) as (t & Ht & Hp).
      apply self_premise_Some in Hp as (fk & fk1 & Hf1 & Hf2 & HJ). replace (S (k - 1)) with k in * by lia.
      specialize (IH t ltac:(by eapply elem_of_list_lookup_2)). rewrite HJ in IH.
      unfold f. by rewrite Hf1, Hf2.
    - apply Hok.
    - apply Hok.
  Qed.

  (** From the rule to a valid tree: every derivation by the rule as stated
      is represented, with the instance data the rule names. *)
  Lemma tree_of_VWF St ρ c τ c' :
    VWF DD St ρ c τ c' → ∃ t, Valid DD St t ∧ vconcl t = VJ ρ c τ c'.
  Proof.
    induction 1 as [ρ i CF τ K τs n m p d g f τf cj Htag Hctor Hn Hm Hp Hd0 Hτf Hcj _ IHfac
                    Hdstep Hf0 _ IHself Hin Hout].
    destruct (finite_choice m (λ j t, Valid DD St t ∧
      vconcl t = VJ (pos_child ρ (MkKey K (S j))) (cj (S j)) (τf (S j)) (g (S j))))
      as (facs & Hlfac & Hfacs).
    { intros j Hj. apply IHfac; lia. }
    destruct (finite_choice p (λ k t, Valid DD St t ∧ vconcl t = VJ ρ (f k) τ (f (S k))))
      as (selfs & Hlself & Hselfs).
    { intros k Hk. destruct (IHself (S k) ltac:(lia) ltac:(lia)) as (t & Ht & Hc).
      exists t. split; [done|]. by rewrite Hc, Nat.sub_succ, Nat.sub_0_r. }
    set (r := VInst ρ i CF τ K τs n m p (d <$> seq 0 (S m)) (g <$> seq 1 m) (f <$> seq 0 (S p))).
    assert (Hok : InstOK DD St r).
    { unfold r. split; cbn [vi_pos vi_i vi_CF vi_ty vi_con vi_fields vi_n vi_m vi_p vi_d vi_g vi_f].
      - done.
      - done.
      - done.
      - done.
      - done.
      - by rewrite length_fmap, length_seq.
      - by rewrite length_fmap, length_seq.
      - by rewrite length_fmap, length_seq.
      - unfold vi_in. simpl. by rewrite <-Hd0.
      - intros j dj gj Hdj Hgj. rewrite list_lookup_fmap in Hdj, Hgj.
        destruct (lt_dec j (S m)); [|by rewrite lookup_seq_ge in Hdj by lia].
        destruct (lt_dec j m); [|by rewrite lookup_seq_ge in Hgj by lia].
        rewrite lookup_seq_lt in Hdj, Hgj by lia. injection Hdj as <-. injection Hgj as <-.
        rewrite list_lookup_fmap, lookup_seq_lt by lia. cbn. f_equal.
        rewrite (Hdstep (S j)) by lia. by rewrite Nat.sub_succ, Nat.sub_0_r.
      - intros dm Hdm. rewrite list_lookup_fmap, lookup_seq_lt in Hdm by lia. injection Hdm as <-.
        rewrite list_lookup_fmap, lookup_seq_lt by lia. cbn. by rewrite Hf0.
      - done.
      - unfold vi_out. cbn [vi_f vi_p]. by rewrite list_lookup_fmap, lookup_seq_lt by lia. }
    exists (VNode r (facs ++ selfs)). split.
    - constructor; [done| |].
      + apply list_eq. intros j. rewrite list_lookup_fmap.
        destruct (decide (j < m)) as [Hj|Hj].
        * rewrite lookup_app_l, premises_lookup_fac by (simpl; lia).
          destruct (facs !! j) as [t|] eqn:Ht; [|apply lookup_ge_None in Ht; lia].
          destruct (Hfacs j t Ht) as [_ Hc].
          change ((λ t, Some (vconcl t)) <$> Some t) with (Some (Some (vconcl t))).
          rewrite Hc. f_equal. symmetry. apply fac_premise_Some.
          exists (d j), (g (S j)), (τf (S j)), (cj (S j)). unfold r. cbn [vi_d vi_g vi_fields vi_con vi_pos].
          rewrite !list_lookup_fmap, !lookup_seq_lt by lia. simpl.
          split_and!; [done|done| | |done].
          -- rewrite <-(Hτf (S j)) by lia. by rewrite Nat.sub_succ, Nat.sub_0_r.
          -- pose proof (Hcj (S j) ltac:(lia) ltac:(lia)) as Hc'. rewrite Nat.sub_succ, Nat.sub_0_r in Hc'.
             by rewrite proj_single in Hc'.
        * rewrite lookup_app_r by lia. rewrite Hlfac.
          destruct (decide (j < m + p)) as [Hj'|Hj'].
          -- assert (Hpl : premises r !! j = Some (self_premise r (j - m))).
             { replace j with (vi_m r + (j - m)) at 1 by (simpl; lia).
               apply premises_lookup_self. simpl. lia. }
             rewrite Hpl.
             destruct (selfs !! (j - m)) as [t|] eqn:Ht; [|apply lookup_ge_None in Ht; lia].
             destruct (Hselfs _ t Ht) as [_ Hc].
             change ((λ t, Some (vconcl t)) <$> Some t) with (Some (Some (vconcl t))).
             rewrite Hc. f_equal. symmetry. apply self_premise_Some.
             exists (f (j - m)), (f (S (j - m))). unfold r. cbn [vi_f vi_pos vi_ty].
             rewrite !list_lookup_fmap, !lookup_seq_lt by lia. done.
          -- rewrite lookup_ge_None_2 by lia. symmetry. apply lookup_ge_None_2.
             rewrite length_premises. simpl. lia.
      + intros t [Ht|Ht]%elem_of_app; apply elem_of_list_lookup in Ht as [j Hj].
        * by apply (Hfacs j).
        * by apply (Hselfs j).
    - unfold vconcl, vi_concl, vi_in, vi_out, r. cbn [vt_inst vi_pos vi_i vi_CF vi_ty vi_f vi_p].
      by rewrite list_lookup_fmap, lookup_seq_lt by lia.
  Qed.

  (** The correspondence, both directions: the judgment is derivable by the
      rule as the document states it iff some valid derivation tree
      concludes it. *)
  Theorem VWF_iff_tree St ρ c τ c' :
    VWF DD St ρ c τ c' ↔ ∃ t, Valid DD St t ∧ vconcl t = VJ ρ c τ c'.
  Proof.
    split; [apply tree_of_VWF|]. intros (t & Hv & Hc).
    pose proof (VWF_of_tree St t Hv) as H. by rewrite Hc in H.
  Qed.

  (** lem:vwf-fun (1), end-cursor part, read on the judgment as the
      document states it. *)
  Corollary lem_vwf_fun_functional_VWF St ρ c τ c1 c2 :
    WfDecl DD → WriteOnce St → VWF DD St ρ c τ c1 → VWF DD St ρ c τ c2 → c1 = c2.
  Proof.
    intros Hwf Hwo (t1 & Hv1 & Hc1)%VWF_iff_tree (t2 & Hv2 & Hc2)%VWF_iff_tree.
    by destruct (lem_vwf_fun_functional St ρ c τ c1 c2 t1 t2 Hwf Hwo Hv1 Hc1 Hv2 Hc2).
  Qed.

  (** lem:vwf-fun (2), read on the judgment as the document states it. *)
  Corollary lem_vwf_fun_extend_VWF St St' ρ c τ c' :
    WfDecl DD → Extends St St' → WriteOnce St' → VWF DD St ρ c τ c' → VWF DD St' ρ c τ c'.
  Proof.
    intros Hwf Hext Hwo (t & Hv & Hc)%VWF_iff_tree. apply VWF_iff_tree. exists t.
    by apply (lem_vwf_fun_extend St St' ρ c τ c' t Hwf Hext Hwo Hv Hc).
  Qed.

  (** The read set is read off the derivation; where [⊢data] and condition 2
      hold, a derivable judgment has one derivation, so its read set is
      equally a function of the judgment (def:readset's closing remark). *)
  Corollary reads_of_judgment St ρ c τ c' t1 t2 :
    WfDecl DD → WriteOnce St →
    Valid DD St t1 → vconcl t1 = VJ ρ c τ c' → Valid DD St t2 → vconcl t2 = VJ ρ c τ c' →
    reads t1 = reads t2.
  Proof.
    intros Hwf Hwo Hv1 Hc1 Hv2 Hc2.
    by destruct (lem_vwf_fun_functional St ρ c τ c' c' t1 t2 Hwf Hwo Hv1 Hc1 Hv2 Hc2) as [_ ->].
  Qed.
End traversal.
