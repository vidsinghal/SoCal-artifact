(** * Reads at a path (def:readdepth) and lem:read-address

    The Rocq counterpart of Lean's [VWF.UseAt], [VWF.ReadAt] and
    [lem_read_address] ([Results/ReadAddress.lean]), read on traversal
    trees ([vtree]), the representation the store clauses quantify over
    (swf:node-order's [subtrees], [reads]).

    - [UseAt t a π]: the node occurrence at address [a] of [t] (an [occ]
      address, children in rule order: the [m] factored premises, then the
      [p] self-recursive ones) is a use of VWF-Data whose read is at path
      [π] of [t]: the root at [ε]; a use at [π] in the premise for factored
      field [j] at [(K,j).π]; a use at [π] in a self-recursive premise
      again at [π].
    - [ReadAt t x π]: [x] is the root cell of a use at [π]: a read at [π].
      [ReadAt_reads]: every such cell is in [reads t].
    - [UseAt_pos]: at a valid tree, the use's position is the root's
      extended by [π].
    - [lem_read_address]: a read at [π_a.(K,j).π_b] lies in the factored
      field [j] premise of a use at [π_a] reading [K]; it is not that use's
      own root cell. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Store Results.Store Traversal Results.Traversal
  Results.VWFMeta.

(** The cell a node's tag premise reads. *)
Definition root_cell (t : vtree) : Addr := MkAddr (vi_pos (vt_inst t)) (vi_i (vt_inst t)).

Inductive UseAt : vtree → list nat → Path → Prop :=
  | UA_root t : UseAt t [] []
  | UA_fac r kids j k a π :
      j < vi_m r → kids !! j = Some k → UseAt k a π →
      UseAt (VNode r kids) (j :: a) (MkKey (vi_con r) (S j) :: π)
  | UA_self r kids j k a π :
      vi_m r ≤ j → kids !! j = Some k → UseAt k a π → UseAt (VNode r kids) (j :: a) π.

Definition ReadAt (t : vtree) (x : Addr) (π : Path) : Prop :=
  ∃ a t', UseAt t a π ∧ occ t a = Some t' ∧ x = root_cell t'.

Lemma UseAt_occ t a π : UseAt t a π → ∃ t', occ t a = Some t'.
Proof.
  induction 1 as [t|r kids j k a π _ Hk _ (t' & Ht')|r kids j k a π _ Hk _ (t' & Ht')]; [by eexists|..];
    exists t'; by rewrite occ_node, Hk.
Qed.

(** A read is a cell of the read set. *)
Lemma ReadAt_reads t x π : ReadAt t x π → x ∈ reads t.
Proof.
  intros (a & t' & _ & Ho & ->). apply elem_of_reads. exists t'. split; [by eapply occ_subtrees|done].
Qed.

Lemma root_read t : ReadAt t (root_cell t) [].
Proof. exists [], t. split_and!; [constructor|done|done]. Qed.

Section valid.
  Context {DD : Decls}.

  (** A use's position is the root's extended by its read path. *)
  Lemma UseAt_pos St t a π t' :
    Valid DD St t → UseAt t a π → occ t a = Some t' → vj_pos (vconcl t') = pos_extend (vj_pos (vconcl t)) π.
  Proof.
    intros Hv HU. revert t' Hv. induction HU as [t|r kids j k a π Hj Hk HU IH|r kids j k a π Hj Hk HU IH];
      intros t' Hv Ho.
    - injection Ho as <-. by rewrite pos_extend_nil.
    - rewrite occ_node, Hk in Ho. simpl in Ho.
      destruct (node_view _ _ _ Hv) as (d & g & f & τf & cj & Hok & Hlen & Hd0 & Hfac & _).
      destruct (Hfac (S j) ltac:(lia) ltac:(lia)) as (k' & Hk' & Hvk & HJ & _).
      rewrite Nat.sub_succ, Nat.sub_0_r, Hk in Hk'. injection Hk' as <-.
      rewrite (IH t' Hvk Ho), HJ. simpl. unfold pos_child. by rewrite pos_extend_app.
    - rewrite occ_node, Hk in Ho. simpl in Ho.
      destruct (node_view _ _ _ Hv) as (d & g & f & τf & cj & Hok & Hlen & Hd0 & _ & _ & Hself & _).
      assert (Hjm : j < vi_m r + vi_p r) by (rewrite <-Hlen; by eapply lookup_lt_Some).
      destruct (Hself (S (j - vi_m r)) ltac:(lia) ltac:(lia)) as (k' & Hk' & Hvk & HJ).
      replace (vi_m r + (S (j - vi_m r) - 1)) with j in Hk' by lia. rewrite Hk in Hk'. injection Hk' as <-.
      rewrite (IH t' Hvk Ho), HJ. done.
  Qed.
End valid.

(** lem:read-address. *)
Theorem lem_read_address t x πa K j πb :
  ReadAt t x (πa ++ MkKey K j :: πb) →
  ∃ aN tN, UseAt t aN πa ∧ occ t aN = Some tN ∧ vi_con (vt_inst tN) = K ∧ 1 ≤ j ∧ j ≤ vi_m (vt_inst tN) ∧
    (∃ tj, vt_kids tN !! (j - 1) = Some tj ∧ ReadAt tj x πb) ∧
    x ∈ reads tN ∧ πa ≠ πa ++ MkKey K j :: πb.
Proof.
  intros (a & t' & HU & Ho & ->). remember (πa ++ MkKey K j :: πb) as π eqn:Hπ.
  revert πa Hπ t' Ho. induction HU as [t|r kids j0 k a π Hj Hk HU IH|r kids j0 k a π Hj Hk HU IH];
    intros πa Hπ t' Ho.
  - by destruct πa.
  - rewrite occ_node, Hk in Ho. simpl in Ho. destruct πa as [|κ πa'].
    + simpl in Hπ. injection Hπ as HK Hjj Hπb. subst j πb.
      exists [], (VNode r kids). split_and!; [apply UA_root|done|exact HK|lia|simpl; lia| | |].
      * exists k. split; [simpl; by rewrite Nat.sub_0_r|]. by exists a, t'.
      * apply elem_of_reads. exists t'. split; [|done]. apply (occ_subtrees _ (j0 :: a)). by rewrite occ_node, Hk.
      * simpl. intros [=].
    + simpl in Hπ. injection Hπ as Hκ Hπ'. subst κ.
      destruct (IH πa' Hπ' t' Ho) as (aN & tN & HUN & HoN & HK & Hj1 & Hj2 & Hrj & Hr & Hne).
      exists (j0 :: aN), tN. split_and!; [eapply UA_fac; [exact Hj|exact Hk|exact HUN]|by rewrite occ_node, Hk
        |done|done|done|done|done|].
      intros Heq. apply Hne. simpl in Heq. by injection Heq.
  - rewrite occ_node, Hk in Ho. simpl in Ho.
    destruct (IH πa Hπ t' Ho) as (aN & tN & HUN & HoN & HK & Hj1 & Hj2 & Hrj & Hr & Hne).
    exists (j0 :: aN), tN. split_and!; [eapply UA_self; [exact Hj|exact Hk|exact HUN]|by rewrite occ_node, Hk
      |done|done|done|done|done|done].
Qed.
