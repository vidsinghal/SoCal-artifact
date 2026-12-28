(** * Traversal derivations by node occurrence

    The traversal trees ([vtree]) read through the addresses of
    [SoCal.Deriv]: their generic shape has the same nodes at the same
    addresses, membership in [subtrees] is exactly "occurs at some
    address" (so it identifies equal subderivations at different
    addresses, and is not node identity), validity holds at every
    occurrence, and the read set is the set of tag-read cells at the
    occurrences. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Results.Store Traversal Results.Traversal Deriv.

Lemma vt_at_rtree t p : subtree_at (vtree_rtree t) p = vtree_rtree <$> vt_at t p.
Proof.
  revert t. induction p as [|i p IH]; intros [r kids]; simpl; [done|].
  rewrite list_lookup_map_std. destruct (kids !! i); simpl; [apply IH|done].
Qed.

Lemma vt_at_app t p q : vt_at t (p ++ q) = vt_at t p ≫= λ s, vt_at s q.
Proof.
  revert t. induction p as [|i p IH]; intros t; simpl; [done|].
  destruct (vt_kids t !! i); simpl; [apply IH|done].
Qed.

(** The [j]-th child of a node, counted from [0]: the factored premises at
    [0 .. m-1], the self-recursive ones at [m .. m+p-1]. *)
Lemma vt_at_child r kids i : vt_at (VNode r kids) [i] = kids !! i.
Proof. simpl. by destruct (kids !! i). Qed.

Lemma elem_of_mjoin_map' {A B} (f : A → list B) (l : list A) y :
  y ∈ mjoin (List.map f l) ↔ ∃ x, x ∈ l ∧ y ∈ f x.
Proof.
  rewrite elem_of_list_join. split.
  - intros (ys & Hy & (x & <- & Hx)%elem_of_list_In%in_map_iff). exists x. split; [by apply elem_of_list_In|done].
  - intros (x & Hx & Hy). exists (f x). split; [done|]. apply elem_of_list_In, in_map_iff.
    exists x. split; [done|by apply elem_of_list_In].
Qed.

(** [subtrees] lists exactly the subderivations at some address: membership
    forgets the address. *)
Theorem elem_of_subtrees_addr t t' : t' ∈ subtrees t ↔ ∃ p, vt_at t p = Some t'.
Proof.
  induction t as [r kids IH] using vtree_ind'. simpl. rewrite elem_of_cons. split.
  - intros [->|Hin]; [by exists []|].
    apply elem_of_mjoin_map' in Hin as (k & Hk & Hin). rewrite Forall_forall in IH.
    apply (IH k Hk) in Hin as [p Hp]. apply elem_of_list_lookup in Hk as [i Hi].
    exists (i :: p). simpl. by rewrite Hi.
  - intros [[|i p] Hp]; simpl in Hp; [injection Hp as <-; by left|right].
    destruct (kids !! i) as [k|] eqn:Hi; [|done]. simpl in Hp.
    apply elem_of_mjoin_map'. exists k. split; [by eapply elem_of_list_lookup_2|].
    rewrite Forall_forall in IH. apply (IH k); [by eapply elem_of_list_lookup_2|]. by exists p.
Qed.

Section valid.
  Context {DD : Decls}.

  (** Every occurrence of a valid derivation is a valid derivation. *)
  Lemma Valid_at St t p t' : Valid DD St t → vt_at t p = Some t' → Valid DD St t'.
  Proof.
    intros Hv Hp. eapply Valid_subtrees; [done|]. apply elem_of_subtrees_addr. by exists p.
  Qed.

  (** The read set is the set of tag-read cells at the occurrences. *)
  Lemma elem_of_reads_addr t a :
    a ∈ reads t ↔ ∃ p t', vt_at t p = Some t' ∧ a = MkAddr (vi_pos (vt_inst t')) (vi_i (vt_inst t')).
  Proof.
    rewrite elem_of_reads. split.
    - intros (t' & Hin & ->). apply elem_of_subtrees_addr in Hin as [p Hp]. eauto.
    - intros (p & t' & Hp & ->). exists t'. split; [|done]. apply elem_of_subtrees_addr. eauto.
  Qed.
End valid.
