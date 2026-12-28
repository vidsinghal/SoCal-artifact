(** * lem:constructor-nursery-clear: constructor removal below its destination

    The Rocq counterpart of Lean's [lem_constructor_nursery_clear]
    ([Results/DerivStructure.lean]), from T-DataConstructor's own premises
    only: no store, no well-formedness, no preservation.

    - [lem_constructor_nursery_clear]: at a T-DataConstructor building [K]
      at [L^{R.π}], with [τ = typeAt(τ_R, π)], at every path [π' ≠ ε] of
      [τ], no member of the output [N'] stands at [R.π.π'] — on [L]'s own
      atom or on any other. The statement is positional.
    - [constructor_removes_family]: what the where-clause removes is atom
      specific — the destination atom's locations at the paths of [τ] whose
      head key is another constructor's, with the destination and the chain
      links. The positional statement needs the rule's descendant premise
      as well, which restricts the input [N] at those positions to the
      destination's atom and to such paths. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Syntax Envs Results.Envs Typing Results.Typing
  Alloc Results.Alloc.

Section clear.
  Context (DD : Decls).

  (** The where-clause alone: a location on the destination's atom at a
      path of [τ] headed by another constructor's key leaves [N]. Other
      atoms at those positions are not named by it. *)
  Lemma constructor_removes_family Θ Γ Σ C A N U K l args t A' N' U' τs Ls Ls' K' j' π'' :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    PathOf DD (lty_ty t) (MkKey K' j' :: π'') → K' ≠ K →
    MkLoc (loc_atom l) (pos_extend (loc_pos l) (MkKey K' j' :: π'')) ∉ N'.
  Proof.
    intros Hr Hp HK Hx. simpl in Hr.
    destruct Hr as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HN' & _).
    apply HN' in Hx as (_ & _ & _ & Hnot). apply Hnot. by exists K', j', π''.
  Qed.

  (** lem:constructor-nursery-clear. *)
  Theorem lem_constructor_nursery_clear Θ Γ Σ C A N U K l args t A' N' U' τs Ls Ls' τ π' x :
    Rule_Data DD τs Ls Ls' (MkEJ Θ (MkTyCtx Γ Σ C) (MkAlCtx A N U) (EData K l args) t (MkAlCtx A' N' U')) →
    TyAt DD Θ (loc_pos l) τ → PathOf DD τ π' → π' ≠ [] → x ∈ N' → loc_pos x ≠ pos_extend (loc_pos l) π'.
  Proof.
    intros Hr HT Hp Hne Hx Hpos. simpl in Hr.
    destruct Hr as (_ & _ & HT' & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hbelow & _ & _ & _ & _ & _ & HN' & _).
    assert (τ = lty_ty t) as -> by (eapply TyAt_functional; eauto).
    apply HN' in Hx as (HxN & _ & _ & Hnot).
    assert (Hxe : x = MkLoc (loc_atom x) (pos_extend (loc_pos l) π')) by (destruct x; simpl in *; by subst).
    rewrite Hxe in HxN.
    destruct (Hbelow π' (loc_atom x) Hp Hne HxN) as (Hxa & K' & j' & π'' & -> & HK).
    apply Hnot. exists K', j', π''. split_and!; [done|done|]. by rewrite Hxe, Hxa.
  Qed.
End clear.
