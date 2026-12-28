(** * Layout examples: computed paths and zero cursors

    The computable constructions of [SoCal.Layout] evaluated (by the
    kernel's conversion) on the declarations of [SoCal.Examples.Foundations],
    checked against the relations; why the fuel bound matters; and why D2
    needs acyclicity. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Results.Cursor Results.Layout
  Examples.Foundations.

(** [paths(Box)], computed: [ε], [(MkBox,1)], [(MkBox,1).(Node,1)],
    [(MkBox,2)]. *)
Lemma paths_of_Box :
  paths_of DD Box = [[]; [MkKey MkBox 1]; [MkKey MkBox 1; MkKey Node 1]; [MkKey MkBox 2]].
Proof. reflexivity. Qed.

Lemma paths_of_Tree_Nat : paths_of DD Tree = [[]; [MkKey Node 1]] ∧ paths_of DD Nat = [[]].
Proof. split; reflexivity. Qed.

(** The enumeration agrees with the relation, here at a depth-two path and
    at a path through a self-recursive field. *)
Lemma paths_of_Box_spec :
  PathOf DD Box [MkKey MkBox 1; MkKey Node 1] ∧ ¬ PathOf DD Box [MkKey MkBox 1; MkKey Node 2].
Proof.
  split; rewrite <-(paths_of_spec _ _ DD_wf), paths_of_Box; by_decide.
Qed.

Lemma type_at_Box : type_at DD Box [MkKey MkBox 1; MkKey Node 1] = Some P.
Proof. reflexivity. Qed.

(** The zero cursors, computed, are the document's: [zeroCursor(Tree) =
    ⟨0⟩ (Node, 1, ⟨0⟩)], and [zeroCursor(Box)] has the zero cursor of [Tree]
    at [(MkBox, 1)]. *)
Lemma zero_cursor_values :
  zero_cursor DD Tree = cTree 0 0 ∧ zero_cursor DD Box = cBox 0 0 0 0 ∧
  zero_cursor DD Nat = CMk 0 ∅ ∧ zero_cursor DD P = cP 0.
Proof. split_and!; reflexivity. Qed.

(** The fuel matters: one step of fuel builds [Box]'s cursor one level deep
    and drops [Tree]'s own entry, which is not a zero cursor of [Box]. The
    public [zero_cursor] uses the fuel [length DD], which [PathOf_length_bound]
    proves sufficient. *)
Lemma zero_fuel_insufficient :
  zero_fuel DD 1 Box = CMk 0 {[MkKey MkBox 1 := CMk 0 ∅; MkKey MkBox 2 := CMk 0 ∅]} ∧
  ¬ IsZeroCursor DD Box (zero_fuel DD 1 Box).
Proof.
  split; [reflexivity|]. rewrite IsZeroCursor_eq_zero_cursor by apply DD_wf.
  rewrite (proj1 (proj2 zero_cursor_values)). discriminate.
Qed.

(** D2 needs acyclicity: with [data A = MkA B] and [data B = MkB A], neither
    type has a zero cursor (a cursor tree is finite, and each would need the
    other's below it). *)
Lemma no_zero_cursor_cyclic τ c :
  τ = MkTy 10 ∨ τ = MkTy 11 → ¬ IsZeroCursor DD_cycle τ c.
Proof.
  intros Hτ Hz. revert Hτ. induction Hz as [τ s fty Hdom Hty Hsub IH]. intros Hτ.
  assert (Hc : ∃ K τj, InCtors DD_cycle τ K [τj] ∧ τj ≠ τ ∧ (τj = MkTy 10 ∨ τj = MkTy 11)).
  { destruct Hτ as [-> | ->]; [exists (MkCon 10), (MkTy 11)|exists (MkCon 11), (MkTy 10)];
      (split; [by_decide|split; [done|auto]]). }
  destruct Hc as (K & τj & Hc & Hne & Hτj).
  assert (Hf : InFac DD_cycle τ (MkKey K 1)) by (exists [τj], τj; done).
  destruct (proj2 (Hdom _) Hf) as [c' Hc'].
  apply (IH _ _ Hc'). pose proof (Hty _ _ Hc') as Htf.
  destruct Htf as (τ0 & τs0 & Hc0 & Hu & _ & Hl). destruct (Hu _ _ Hc) as [_ Heq].
  rewrite <-Heq in Hl. simpl in Hl. injection Hl as <-. done.
Qed.
