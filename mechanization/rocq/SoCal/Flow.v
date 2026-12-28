(** * Consumable-value flow (def:uenv-flow)

    On a typing tree, a boundary is a node occurrence (an address) and a
    side. A node has boundaries when it concludes an expression or clause
    judgment and is not a value premise: T-App's and T-DataConstructor's
    arguments and T-Case's scrutinee have none, while a value judgment at
    the root or in an expression-premise position has both. Function and
    program judgments are outside the definition's domain and have none.
    Boundaries are told apart by address, never by the judgment or
    subtree at the address.

    [Gen] is the definition's generating relation, its four groups of
    edges literally; each edge asks both of its ends to be boundaries.
    [Flow] is the reflexive-transitive closure, restricted explicitly to
    boundaries, so the reflexive steps add no other address. [Branch] is
    a maximal chain, a finite set of boundaries given as a list.

    The rank [rank] (an Euler-tour numbering of a node's entry and exit)
    is used only to prove that [Gen] is acyclic and to bound path search;
    it does not define comparability. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Syntax Envs Deriv Results.Deriv Typing Results.Typing.

Inductive Side := SIn | SOut.

#[global] Instance Side_eq_dec : EqDecision Side.
Proof. solve_decision. Defined.

#[global] Instance RuleName_eq_dec : EqDecision RuleName.
Proof. solve_decision. Defined.

#[global] Instance Role_eq_dec : EqDecision Role.
Proof. solve_decision. Defined.

(** A boundary: an occurrence and a side. *)
Record Bnd := MkBnd { b_addr : NodeAddr; b_side : Side }.

#[global] Instance Bnd_eq_dec : EqDecision Bnd.
Proof. solve_decision. Defined.

(** The rule at an address. *)
Definition rname_at (t : rtree TLabel) (p : NodeAddr) : option RuleName :=
  (λ lab, rule_name (lrule lab)) <$> label_at t p.

(** The judgment forms the definition is stated for. *)
Definition ExpClause (J : Judg) : Prop := match J with JExp _ | JPat _ => True | _ => False end.

#[global] Instance ExpClause_dec J : Decision (ExpClause J).
Proof. destruct J; simpl; apply _. Defined.

(** The occurrence at [p] has boundaries. *)
Definition HasBnd (t : rtree TLabel) (p : NodeAddr) : Prop :=
  (∃ lab, label_at t p = Some lab ∧ ExpClause (lconcl lab)) ∧ role_at t p ≠ Some RoleValuePrem.

Definition BndIn (t : rtree TLabel) (b : Bnd) : Prop := HasBnd t (b_addr b).

(** The rules of the first group (one step), of the second group (one
    continuation or body premise), T-Let, and T-Case. *)
Definition one_step (r : RuleName) : Prop := r = NVarR ∨ r = NConcLocR ∨ r = NDataR ∨ r = NAppR.
Definition body_rule (r : RuleName) : Prop :=
  r = NLetRegionR ∨ r = NStartR ∨ r = NTagsR ∨ r = NFieldR ∨ r = NAfterR ∨ r = NPatternR.

(** The generating relation [◁]. *)
Inductive Gen (t : rtree TLabel) : Bnd → Bnd → Prop :=
  | G_step p r :
      rname_at t p = Some r → one_step r → HasBnd t p →
      Gen t (MkBnd p SIn) (MkBnd p SOut)
  | G_body_in p r :
      rname_at t p = Some r → body_rule r → HasBnd t p → HasBnd t (p ++ [0]) →
      Gen t (MkBnd p SIn) (MkBnd (p ++ [0]) SIn)
  | G_body_out p r :
      rname_at t p = Some r → body_rule r → HasBnd t p → HasBnd t (p ++ [0]) →
      Gen t (MkBnd (p ++ [0]) SOut) (MkBnd p SOut)
  | G_let_in p :
      rname_at t p = Some NLetR → HasBnd t p → HasBnd t (p ++ [0]) →
      Gen t (MkBnd p SIn) (MkBnd (p ++ [0]) SIn)
  | G_let_mid p :
      rname_at t p = Some NLetR → HasBnd t (p ++ [0]) → HasBnd t (p ++ [1]) →
      Gen t (MkBnd (p ++ [0]) SOut) (MkBnd (p ++ [1]) SIn)
  | G_let_out p :
      rname_at t p = Some NLetR → HasBnd t p → HasBnd t (p ++ [1]) →
      Gen t (MkBnd (p ++ [1]) SOut) (MkBnd p SOut)
  | G_case_in p i :
      rname_at t p = Some NCaseR → 1 ≤ i → HasBnd t p → HasBnd t (p ++ [i]) →
      Gen t (MkBnd p SIn) (MkBnd (p ++ [i]) SIn)
  | G_case_out p i :
      rname_at t p = Some NCaseR → 1 ≤ i → HasBnd t p → HasBnd t (p ++ [i]) →
      Gen t (MkBnd (p ++ [i]) SOut) (MkBnd p SOut).

(** [⪯]: the reflexive-transitive closure on boundaries. *)
Definition Flow (t : rtree TLabel) (b1 b2 : Bnd) : Prop := BndIn t b1 ∧ BndIn t b2 ∧ rtc (Gen t) b1 b2.

Definition Comparable (t : rtree TLabel) (b1 b2 : Bnd) : Prop := Flow t b1 b2 ∨ Flow t b2 b1.

(** Judgments are compared by their input boundaries. *)
Definition JComparable (t : rtree TLabel) (p q : NodeAddr) : Prop := Comparable t (MkBnd p SIn) (MkBnd q SIn).

(** A chain: a set of boundaries, pairwise comparable. A branch: a maximal
    chain. A tree has finitely many boundaries, so a set of them is given
    as a finite list (its members, in any order and multiplicity). *)
Definition Chain (t : rtree TLabel) (S : list Bnd) : Prop :=
  (∀ b, b ∈ S → BndIn t b) ∧ (∀ b1 b2, b1 ∈ S → b2 ∈ S → Comparable t b1 b2).
Definition Branch (t : rtree TLabel) (S : list Bnd) : Prop :=
  Chain t S ∧ ∀ b, BndIn t b → (∀ b', b' ∈ S → Comparable t b b') → b ∈ S.

(** ** The ranking used for acyclicity and path bounds *)

Fixpoint tsize {A} (t : rtree A) : nat :=
  match t with RNode _ ks => S (sum_list (List.map tsize ks)) end.

(** The Euler-tour entry time of the node at [p]. *)
Fixpoint enter_at {A} (t : rtree A) (p : NodeAddr) : option nat :=
  match p with
  | [] => Some 0
  | i :: p' =>
      k ← rkids t !! i; n ← enter_at k p';
      Some (1 + sum_list (List.map (λ k, 2 * tsize k) (take i (rkids t))) + n)
  end.

(** A boundary's rank: its node's entry time, or its exit time. *)
Definition rank (t : rtree TLabel) (b : Bnd) : nat :=
  match b with
  | MkBnd p SIn => default 0 (enter_at t p)
  | MkBnd p SOut => default 0 (enter_at t p) + 2 * default 1 (tsize <$> subtree_at t p) - 1
  end.
