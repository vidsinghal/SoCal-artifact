(** * Call-output cursor bounds (def:call-output-bounds)

    At a call output [L_out^{ρ_out}] of type [τ], the root index
    [i_π = M(L_out^{ρ_out})(π)] of the sub-cursor [M(L_out^{ρ_out})↓π]
    ([OutIdx]): a relation, read off a resolution of [L_out^{ρ_out}]
    ([MRes], def:mresolve) and its projection at [π] ([proj],
    def:cursor-ops). No cursor or index is chosen where resolution or
    projection is undefined. Three things are kept apart:

    - existence of the resolution and its projections at every path of
      [τ] ([OutDefined]);
    - the written-index bound at [π] ([WrittenIndexBound]): every [i_π]
      exceeds the integer [MaxIdx(ρ_out.π, S)] ([max_idx], [-1] at an
      unwritten position);
    - pending-location separation at [π] ([PendingSeparation]): no
      resolved member of [N] at [ρ_out.π] other than [L_out^{ρ_out.π}]
      has a root index at or above [i_π] (the cell a member names is
      [ρ[M(L_x)(ε)]], def:mresolve, and carries its own position,
      def:cell-address).

    Both bounds quantify over every [i_π]; under distinct key atoms there is
    at most one ([OutIdx_functional]), and [OutDefined] supplies it.

    [AllocEntry] is def:allocwf's item awf:entry with its sub-items
    (a) awf:entry-written and (b) awf:above-mark, at every position: the
    second conjunct of [AllocWF], named so that results can take it alone. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Store Syntax Envs Resolve Traversal Typing Alloc.

Section call_output.
  Context (DD : Decls) (Θ : Theta).

  (** [i_π]: the root index of [M(L_out)↓π], at some resolution of [L_out]. *)
  Definition OutIdx (M : MEnv) (lout : Loc) (π : Path) (i : nat) : Prop :=
    ∃ c c', MRes DD Θ M lout c ∧ proj c π = Some c' ∧ cur_idx c' = i.

  (** [M] resolves [L_out] and every [i_π] at a path of [τ] exists. *)
  Definition OutDefined (M : MEnv) (lout : Loc) (τ : Ty) : Prop :=
    (∃ c, MRes DD Θ M lout c) ∧ ∀ π, PathOf DD τ π → ∃ i, OutIdx M lout π i.

  (** The written-index bound at [π]: [i_π > MaxIdx(ρ_out.π, S)]. *)
  Definition WrittenIndexBound (S : Store) (M : MEnv) (lout : Loc) (π : Path) : Prop :=
    ∀ i, OutIdx M lout π i → (Z.of_nat i > max_idx S (pos_extend (loc_pos lout) π))%Z.

  (** Pending-location separation at [π]. *)
  Definition PendingSeparation (M : MEnv) (N : LocSet) (lout : Loc) (π : Path) : Prop :=
    ∀ i lx cx, OutIdx M lout π i → lx ∈ N → loc_pos lx = pos_extend (loc_pos lout) π →
      lx ≠ MkLoc (loc_atom lout) (pos_extend (loc_pos lout) π) → MRes DD Θ M lx cx → cur_idx cx < i.

  (** def:allocwf's item awf:entry, with (a) and (b), at every position. *)
  Definition AllocEntry (S : Store) (M : MEnv) (A : AEnv) (N : LocSet) : Prop :=
    ∀ R π E, Observe DD Θ A R π (OLoc E) →
      ∃ c τ, MRes DD Θ M E c ∧ TyAt DD Θ (MkPos R π) τ ∧
        (E ∉ N → EntryWritten DD S (MkPos R π) c τ) ∧
        (E ∈ N → EntryPending S (MkPos R π) c).
End call_output.
