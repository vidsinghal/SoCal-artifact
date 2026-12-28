(** * Node occurrences in derivation trees

    def:derivation item 2: a node of a derivation is "one particular
    occurrence of a rule instance in that tree, a position in the tree, not
    a judgment: two nodes may conclude syntactically equal judgments and
    remain different nodes". This module makes that precise, generically,
    for finite trees whose nodes carry data (for derivations, a rule
    instance) and an ordered list of children:
    - a node occurrence is an address, the list of child indices followed
      from the root; [subtree_at t p] is the subderivation rooted there
      (def:derivation item 3), and [p] is a node of [t] iff it is defined;
    - two occurrences are equal iff their addresses are, whatever the
      subtrees they carry; equal subtrees at different addresses remain
      different nodes ([Examples.Deriv]);
    - relabelling a tree ([tmap]) keeps every address and the shape, so a
      transformation that changes node data but not a rule's identity keeps
      both at every address.

    The generic tree [rtree] is infrastructure: no typing judgment is
    defined here, and nothing here is claimed to correspond to the static
    rules. The bridge [vt_at] relates it to the traversal derivations of
    [SoCal.Traversal]: there, [subtrees] lists the subderivations but
    forgets where they occur; [vt_at] keeps the address. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Traversal.

(** A node address: child indices from the root, [[]] being the root. *)
Notation NodeAddr := (list nat).

(** Finite trees with data [A] at every node and ordered children. *)
Inductive rtree (A : Type) := RNode (a : A) (kids : list (rtree A)).
Arguments RNode {A} _ _.

Section rtree.
  Context {A : Type}.

  Definition rlabel (t : rtree A) : A := match t with RNode a _ => a end.
  Definition rkids (t : rtree A) : list (rtree A) := match t with RNode _ ks => ks end.

  (** Induction with a hypothesis for every child. *)
  Section ind.
    Context (P : rtree A → Prop) (Hnode : ∀ a ks, Forall P ks → P (RNode a ks)).
    Fixpoint rtree_ind' (t : rtree A) : P t :=
      match t with
      | RNode a ks =>
          Hnode a ks
            ((fix go (l : list (rtree A)) : Forall P l :=
                match l with [] => Forall_nil_2 _ | k :: l' => Forall_cons_2 _ _ _ (rtree_ind' k) (go l') end) ks)
      end.
  End ind.

  (** The subtree at an address: the subderivation rooted at that node. *)
  Fixpoint subtree_at (t : rtree A) (p : NodeAddr) : option (rtree A) :=
    match p with
    | [] => Some t
    | i :: p' => rkids t !! i ≫= λ k, subtree_at k p'
    end.

  (** [p] is a node of [t]. *)
  Definition IsNode (t : rtree A) (p : NodeAddr) : Prop := is_Some (subtree_at t p).

  (** The data at a node. *)
  Definition label_at (t : rtree A) (p : NodeAddr) : option A := rlabel <$> subtree_at t p.

  (** Root lookup. *)
  Lemma subtree_at_root t : subtree_at t [] = Some t.
  Proof. done. Qed.

  (** Child lookup: the [i]-th child, in order. *)
  Lemma subtree_at_child a ks i : subtree_at (RNode a ks) [i] = ks !! i.
  Proof. simpl. by destruct (ks !! i). Qed.

  Lemma subtree_at_cons a ks i p : subtree_at (RNode a ks) (i :: p) = ks !! i ≫= λ k, subtree_at k p.
  Proof. done. Qed.

  (** Path composition. *)
  Lemma subtree_at_app t p q : subtree_at t (p ++ q) = subtree_at t p ≫= λ s, subtree_at s q.
  Proof.
    revert t. induction p as [|i p IH]; intros t; simpl; [done|].
    destruct (rkids t !! i); simpl; [apply IH|done].
  Qed.

  (** Subtree lookup: the nodes of the subtree at [p] are the nodes of [t]
      below [p], at the composed addresses. *)
  Lemma subtree_at_sub t p s q : subtree_at t p = Some s → subtree_at s q = subtree_at t (p ++ q).
  Proof. intros Hs. by rewrite subtree_at_app, Hs. Qed.

  Lemma IsNode_root t : IsNode t [].
  Proof. by eexists. Qed.

  (** Prefixes of nodes are nodes (the tree is closed upward). *)
  Lemma IsNode_prefix t p q : IsNode t (p ++ q) → IsNode t p.
  Proof.
    unfold IsNode. rewrite subtree_at_app. destruct (subtree_at t p); [by eexists|]. by intros [].
  Qed.

  Lemma IsNode_child a ks i : IsNode (RNode a ks) [i] ↔ i < length ks.
  Proof. unfold IsNode. rewrite subtree_at_child. apply lookup_lt_is_Some. Qed.

End rtree.

(** ** Address-preserving relabelling *)

Lemma list_lookup_map_std {A B} (f : A → B) (l : list A) i : List.map f l !! i = f <$> l !! i.
Proof. revert i. induction l as [|x l IH]; intros [|i]; simpl; auto. Qed.

Section tmap.
  Context {A B : Type}.

  Fixpoint tmap (f : A → B) (t : rtree A) : rtree B :=
    match t with RNode a ks => RNode (f a) (List.map (tmap f) ks) end.

  Lemma subtree_at_tmap f t p : subtree_at (tmap f t) p = tmap f <$> subtree_at t p.
  Proof.
    revert t. induction p as [|i p IH]; intros [a ks]; simpl; [done|].
    rewrite list_lookup_map_std. destruct (ks !! i); simpl; [apply IH|done].
  Qed.

  (** Relabelling keeps every node, and maps the data at each. *)
  Lemma IsNode_tmap f t p : IsNode (tmap f t) p ↔ IsNode t p.
  Proof.
    unfold IsNode. rewrite subtree_at_tmap. destruct (subtree_at t p) as [s|]; simpl.
    - split; intros _; [by exists s|by exists (tmap f s)].
    - split; intros [? H]; done.
  Qed.

  Lemma label_at_tmap f t p : label_at (tmap f t) p = f <$> label_at t p.
  Proof.
    unfold label_at. rewrite subtree_at_tmap. destruct (subtree_at t p) as [[]|]; done.
  Qed.

  (** A transformation that keeps an observation of the node data (for
      derivations: the rule a node applies) keeps it at every address. *)
  Lemma label_at_tmap_preserves {C} (g : A → C) (g' : B → C) f t p :
    (∀ a, g' (f a) = g a) → g' <$> label_at (tmap f t) p = g <$> label_at t p.
  Proof.
    intros Hfg. rewrite label_at_tmap. destruct (label_at t p); simpl; [by rewrite Hfg|done].
  Qed.
End tmap.

(** ** Structural equivalence, up to a relation on node data

    [rtree_rel Rl t u]: the two trees have the same shape, child by child
    and in order, and related data at every node. Nothing is identified:
    the child lists have the same length, so equal children stay separate
    occurrences, and every address of one tree is an address of the other,
    with related data and related subtrees. For typing derivations [Rl] will
    be equality of rule identity and of every instance datum, allocation
    families compared pointwise; this module states only the generic part. *)

Section rel.
  Context {A B : Type} (Rl : A → B → Prop).

  Fixpoint rtree_rel (t : rtree A) (u : rtree B) {struct t} : Prop :=
    match t, u with
    | RNode a ks, RNode b ls =>
        Rl a b ∧
        (fix go (ks : list (rtree A)) (ls : list (rtree B)) : Prop :=
           match ks, ls with
           | [], [] => True
           | k :: ks', l :: ls' => rtree_rel k l ∧ go ks' ls'
           | _, _ => False
           end) ks ls
    end.

  (** The node clause: related data, and pairwise-related children in
      order. *)
  Lemma rtree_rel_node a ks b ls :
    rtree_rel (RNode a ks) (RNode b ls) ↔ Rl a b ∧ Forall2 rtree_rel ks ls.
  Proof.
    simpl. apply and_iff_compat_l. revert ls. induction ks as [|k ks IH]; intros [|l ls].
    - split; [constructor|done].
    - split; [done|intros H; inversion H].
    - split; [done|intros H; inversion H].
    - rewrite Forall2_cons, <-IH. done.
  Qed.

  Lemma rtree_rel_label t u : rtree_rel t u → Rl (rlabel t) (rlabel u).
  Proof. destruct t, u. by intros [? _]%rtree_rel_node. Qed.

  Lemma rtree_rel_kids t u : rtree_rel t u → Forall2 rtree_rel (rkids t) (rkids u).
  Proof. destruct t, u. by intros [_ ?]%rtree_rel_node. Qed.

  (** The same number of children, so no two occurrences are merged. *)
  Lemma rtree_rel_length t u : rtree_rel t u → length (rkids t) = length (rkids u).
  Proof. intros H. by eapply Forall2_length, rtree_rel_kids. Qed.

  (** The [i]-th child corresponds to the [i]-th child. *)
  Lemma rtree_rel_child t u i k :
    rtree_rel t u → rkids t !! i = Some k → ∃ l, rkids u !! i = Some l ∧ rtree_rel k l.
  Proof. intros H Hk. eapply Forall2_lookup_l; [by apply rtree_rel_kids|done]. Qed.

  Lemma rtree_rel_child_r t u i l :
    rtree_rel t u → rkids u !! i = Some l → ∃ k, rkids t !! i = Some k ∧ rtree_rel k l.
  Proof. intros H Hl. eapply Forall2_lookup_r; [by apply rtree_rel_kids|done]. Qed.

  (** Subtree lookup at every address corresponds. *)
  Lemma rtree_rel_subtree t u p s :
    rtree_rel t u → subtree_at t p = Some s → ∃ v, subtree_at u p = Some v ∧ rtree_rel s v.
  Proof.
    revert t u. induction p as [|i p IH]; intros t u H Hs; simpl in Hs.
    - injection Hs as <-. by exists u.
    - destruct (rkids t !! i) as [k|] eqn:Hk; simpl in Hs; [|done].
      destruct (rtree_rel_child t u i k H Hk) as (l & Hl & Hkl).
      simpl. rewrite Hl. simpl. by apply (IH k).
  Qed.

  Lemma rtree_rel_subtree_r t u p v :
    rtree_rel t u → subtree_at u p = Some v → ∃ s, subtree_at t p = Some s ∧ rtree_rel s v.
  Proof.
    revert t u. induction p as [|i p IH]; intros t u H Hv; simpl in Hv.
    - injection Hv as <-. by exists t.
    - destruct (rkids u !! i) as [l|] eqn:Hl; simpl in Hv; [|done].
      destruct (rtree_rel_child_r t u i l H Hl) as (k & Hk & Hkl).
      simpl. rewrite Hk. simpl. by apply (IH k l).
  Qed.

  (** The same addresses. *)
  Lemma rtree_rel_IsNode t u p : rtree_rel t u → IsNode t p ↔ IsNode u p.
  Proof.
    intros H. split.
    - intros [s Hs]. destruct (rtree_rel_subtree t u p s H Hs) as (v & Hv & _). by exists v.
    - intros [v Hv]. destruct (rtree_rel_subtree_r t u p v H Hv) as (s & Hs & _). by exists s.
  Qed.

  (** Related data at every address. *)
  Lemma rtree_rel_label_at t u p a :
    rtree_rel t u → label_at t p = Some a → ∃ b, label_at u p = Some b ∧ Rl a b.
  Proof.
    intros H Ha. unfold label_at in Ha. destruct (subtree_at t p) as [s|] eqn:Hs; [|done].
    injection Ha as <-. destruct (rtree_rel_subtree t u p s H Hs) as (v & Hv & Hsv).
    exists (rlabel v). unfold label_at. rewrite Hv. split; [done|]. by apply rtree_rel_label.
  Qed.

  Lemma rtree_rel_label_at_None t u p : rtree_rel t u → label_at t p = None ↔ label_at u p = None.
  Proof.
    intros H. unfold label_at. rewrite !fmap_None.
    pose proof (rtree_rel_IsNode t u p H) as Hn. unfold IsNode in Hn.
    destruct (subtree_at t p), (subtree_at u p); try done.
    - split; [done|]. intros _. exfalso. destruct (proj1 Hn (ltac:(by eexists))). done.
    - split; [|done]. intros _. exfalso. destruct (proj2 Hn (ltac:(by eexists))). done.
  Qed.

End rel.

(** Monotone in the data relation. *)
Lemma rtree_rel_mono {A B} (Rl Rl' : A → B → Prop) t u :
  (∀ a b, Rl a b → Rl' a b) → rtree_rel Rl t u → rtree_rel Rl' t u.
Proof.
  intros Hm. revert u. induction t as [a ks IH] using rtree_ind'; intros [b ls].
  rewrite !rtree_rel_node. intros [Hab Hk]. split; [by apply Hm|].
  revert ls Hk. induction IH as [|k ks Hk1 _ IHks]; intros ls Hl; inversion Hl; subst; constructor; auto.
Qed.

(** With equality on the data it is equality of trees. *)
Lemma rtree_rel_eq {A} (t u : rtree A) : rtree_rel eq t u ↔ t = u.
Proof.
  split; [|intros ->].
  - revert u. induction t as [a ks IH] using rtree_ind'; intros [b ls].
    rewrite rtree_rel_node. intros [-> Hk]. f_equal.
    revert ls Hk. induction IH as [|k ks Hk1 _ IHks]; intros ls Hl; inversion Hl; subst; [done|].
    f_equal; auto.
  - induction u as [a ks IH] using rtree_ind'. rewrite rtree_rel_node. split; [done|].
    induction IH; by constructor.
Qed.

(** An equivalence on data gives an equivalence on trees. *)
Lemma rtree_rel_refl {A} (Rl : A → A → Prop) t : (∀ a, Rl a a) → rtree_rel Rl t t.
Proof.
  intros Hr. induction t as [a ks IH] using rtree_ind'. rewrite rtree_rel_node. split; [done|].
  induction IH; by constructor.
Qed.

Lemma rtree_rel_flip {A B} (Rl : A → B → Prop) t u :
  rtree_rel Rl t u → rtree_rel (flip Rl) u t.
Proof.
  revert u. induction t as [a ks IH] using rtree_ind'; intros [b ls].
  rewrite !rtree_rel_node. intros [Hab Hk]. split; [done|].
  revert ls Hk. induction IH as [|k ks Hk1 _ IHks]; intros ls Hl; inversion Hl; subst; constructor; auto.
Qed.

Lemma rtree_rel_compose {A B C} (R1 : A → B → Prop) (R2 : B → C → Prop) (R3 : A → C → Prop) t u v :
  (∀ a b c, R1 a b → R2 b c → R3 a c) → rtree_rel R1 t u → rtree_rel R2 u v → rtree_rel R3 t v.
Proof.
  intros Hc. revert u v. induction t as [a ks IH] using rtree_ind'; intros [b ls] [c ms].
  rewrite !rtree_rel_node. intros [Hab Hkl] [Hbc Hlm]. split; [by eapply Hc|].
  revert ls ms Hkl Hlm. induction IH as [|k ks Hk1 _ IHks]; intros ls ms Hkl Hlm;
    inversion Hkl; subst; inversion Hlm; subst; constructor; eauto.
Qed.

#[global] Instance rtree_rel_equiv {A} (Rl : A → A → Prop) : Equivalence Rl → Equivalence (rtree_rel Rl).
Proof.
  intros [Hr Hs Ht]. split.
  - intros t. by apply rtree_rel_refl.
  - intros t u H. apply (rtree_rel_mono (flip Rl)); [intros a b; apply Hs|]. by apply rtree_rel_flip.
  - intros t u v H1 H2. eapply rtree_rel_compose; [|done|done]. intros a b c. apply Ht.
Qed.

(** A relabelling is related to its source, by the relabelling. *)
Lemma rtree_rel_tmap {A B} (f : A → B) t : rtree_rel (λ a b, b = f a) t (tmap f t).
Proof.
  induction t as [a ks IH] using rtree_ind'. cbn [tmap]. rewrite rtree_rel_node. split; [done|].
  induction IH; cbn [List.map]; by constructor.
Qed.

(** Relabellings that are pointwise related give related trees. *)
Lemma rtree_rel_tmap_tmap {A B C} (Rl : B → C → Prop) (f : A → B) (g : A → C) t :
  (∀ a, Rl (f a) (g a)) → rtree_rel Rl (tmap f t) (tmap g t).
Proof.
  intros H. induction t as [a ks IH] using rtree_ind'. cbn [tmap]. rewrite rtree_rel_node. split; [done|].
  induction IH; cbn [List.map]; by constructor.
Qed.

(** ** The traversal derivations ([vtree]), by address *)

(** The subderivation of a traversal at an address. *)
Fixpoint vt_at (t : vtree) (p : NodeAddr) : option vtree :=
  match p with [] => Some t | i :: p' => vt_kids t !! i ≫= λ k, vt_at k p' end.

(** A traversal as a generic tree of its rule instances; addresses
    agree. *)
Fixpoint vtree_rtree (t : vtree) : rtree vinst :=
  match t with VNode r kids => RNode r (List.map vtree_rtree kids) end.
