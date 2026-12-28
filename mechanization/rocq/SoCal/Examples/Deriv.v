(** * Node-occurrence examples

    A generic experiment on [rtree] (infrastructure, not a typing
    derivation): two equal children at different addresses stay two nodes;
    and a traversal derivation ([vtree]) read by address. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Traversal Results.Traversal Deriv Results.Deriv
  Examples.Foundations Examples.Traversal.

(** A root labelled [0] with two equal children labelled [1]. *)
Definition twin : rtree nat := RNode 0 [RNode 1 []; RNode 1 []].

(** The two children are equal subtrees at different addresses: two nodes,
    told apart by their addresses, not by their contents. *)
Lemma ex_twin_occurrences :
  subtree_at twin [0] = Some (RNode 1 []) ∧ subtree_at twin [1] = Some (RNode 1 []) ∧
  IsNode twin [0] ∧ IsNode twin [1] ∧ ¬ IsNode twin [2] ∧ ([0] : NodeAddr) ≠ [1].
Proof.
  split_and!; try reflexivity; try (by eexists); [|discriminate].
  intros [? H]. discriminate H.
Qed.

(** Composition: the subtree at [[1]] has its root at [[1] ++ []]. *)
Lemma ex_twin_compose : subtree_at twin ([1] ++ []) = subtree_at twin [1].
Proof. reflexivity. Qed.

(** A relabelling keeps both occurrences and maps their data. *)
Lemma ex_twin_tmap :
  label_at (tmap S twin) [0] = Some 2 ∧ label_at (tmap S twin) [1] = Some 2 ∧
  label_at (tmap S twin) [] = Some 1.
Proof. split_and!; reflexivity. Qed.

(** The traversal of [Node(MkP, Leaf, Leaf)] by address: the payload at
    [[0]], the two leaves at [[1]] and [[2]], and nothing at [[3]]. *)
Lemma ex_node_addresses :
  vt_at (node ρ0 0 0) [0] = Some (mkp ρ1 0) ∧ vt_at (node ρ0 0 0) [1] = Some (leaf ρ0 1 1) ∧
  vt_at (node ρ0 0 0) [2] = Some (leaf ρ0 2 1) ∧ vt_at (node ρ0 0 0) [3] = None.
Proof. split_and!; reflexivity. Qed.

(** ** Structural test of the proposed T-Case child layout

    Generic labels, not SoCal rule instances: this checks the layout the
    D5 design proposes, nothing about typing. A T-Case node carries its
    clause count; child [0] is the scrutinee's value derivation and children
    [1 .. n] are the clause derivations in source order. Clause-completeness
    reads the clause count, not whether the node has children: a zero-clause
    case still has its scrutinee child. *)
Inductive slabel := SCase (nclauses : nat) | SValue | SClause | SBody.

Definition case_layout_ok (t : rtree slabel) : Prop :=
  match t with RNode (SCase n) ks => length ks = S n | _ => True end.

(** Clause-complete: every case node, at any address, has at least one
    clause. *)
Definition clause_complete_struct (t : rtree slabel) : Prop :=
  ∀ p n, label_at t p = Some (SCase n) → 1 ≤ n.

Definition case0 : rtree slabel := RNode (SCase 0) [RNode SValue []].
Definition case2 : rtree slabel :=
  RNode (SCase 2) [RNode SValue []; RNode SClause [RNode SBody []]; RNode SClause [RNode SBody []]].

Lemma ex_case_layout :
  case_layout_ok case0 ∧ case_layout_ok case2 ∧
  label_at case0 [0] = Some SValue ∧ IsNode case0 [0] ∧ ¬ IsNode case0 [1] ∧
  label_at case2 [0] = Some SValue ∧ label_at case2 [1] = Some SClause ∧ label_at case2 [2] = Some SClause ∧
  subtree_at case2 [1] = subtree_at case2 [2] ∧ ([1] : NodeAddr) ≠ [2].
Proof.
  split_and!; try reflexivity; try (by eexists); [|discriminate].
  intros [? H]. discriminate H.
Qed.

(** The zero-clause case has a child (its scrutinee) and is not
    clause-complete; the two-clause case is. *)
Lemma ex_case_clause_complete : ¬ clause_complete_struct case0 ∧ clause_complete_struct case2.
Proof.
  split.
  - intros H. specialize (H [] 0 eq_refl). lia.
  - intros [|[|[|[|i]]] p] n Hl.
    + injection Hl as <-. lia.
    + destruct p as [|j p]; [discriminate|]. destruct j; [|destruct j]; simpl in Hl; try discriminate;
        destruct p; discriminate.
    + destruct p as [|j p]; [discriminate|]. destruct j as [|[|j]]; simpl in Hl; destruct p; discriminate.
    + destruct p as [|j p]; [discriminate|]. destruct j as [|[|j]]; simpl in Hl; destruct p; discriminate.
    + discriminate.
Qed.

(** ** Structural equivalence keeps equal children apart

    A generic data relation (same parity) in place of the future
    instance-data equivalence. The two equal children of [twin] correspond,
    address by address, to two children of [twin_par] that are not equal;
    no tree with one child is equivalent to [twin], so equivalence never
    merges duplicate occurrences. With equality as the data relation it is
    equality of trees. *)
Definition same_parity (a b : nat) : Prop := Nat.even a = Nat.even b.

Definition twin_par : rtree nat := RNode 2 [RNode 1 []; RNode 3 []].
Definition single : rtree nat := RNode 0 [RNode 1 []].

Lemma ex_rel_twin :
  rtree_rel same_parity twin twin_par ∧
  subtree_at twin [0] = subtree_at twin [1] ∧ subtree_at twin_par [0] ≠ subtree_at twin_par [1] ∧
  label_at twin_par [1] = Some 3 ∧
  (∀ t, rtree_rel same_parity twin t → length (rkids t) = 2) ∧
  ¬ rtree_rel same_parity twin single ∧
  ¬ rtree_rel eq twin twin_par.
Proof.
  split_and!; try reflexivity; try discriminate.
  - apply rtree_rel_node. split; [reflexivity|].
    repeat constructor; apply rtree_rel_node; split; try reflexivity; constructor.
  - intros t Ht. by rewrite <-(rtree_rel_length _ _ _ Ht).
  - intros Ht. apply rtree_rel_length in Ht. discriminate Ht.
  - intros Ht%rtree_rel_eq. discriminate Ht.
Qed.

(** Every address of [twin] is an address of a related tree, with related
    data: here the second occurrence. *)
Lemma ex_rel_address t :
  rtree_rel same_parity twin t → ∃ b, label_at t [1] = Some b ∧ Nat.even b = false.
Proof.
  intros Ht. destruct (rtree_rel_label_at _ _ _ [1] 1 Ht eq_refl) as (b & Hb & Hp).
  exists b. split; [done|]. unfold same_parity in Hp. by rewrite <-Hp.
Qed.
