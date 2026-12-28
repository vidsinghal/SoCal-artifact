(** * The runtime location map and location resolution

    gr:environments-menv (the formation of [M]), def:mresolve and
    def:allocpos.

    [M] is a finite map from locations to cursors ([MEnv]). Exact lookup is
    std++'s [M !! L^ρ]; resolution [M(L^{R.π})] is a separate relation: a
    stored binding at [L^{R.π₀}] resolves every descendant [L^{R.π₀.π₁}],
    [π₁ ∈ paths(typeAt(τ_R, π₀))], to its projection. Resolution picks no
    binding by default: it is defined through the existence of a stored
    prefix, and it is functional because [M]'s keys carry pairwise distinct
    atoms ([MRes_functional]). *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout Envs.

Section resolve.
  Context (DD : Decls) (Θ : Theta).

  (** gr:environments-menv, first condition: each binding's cursor is a
      cursor of the type at its key's position, [c ∈ LayoutCursor(typeAt(τ_R, π))]
      at [L^{R.π}] (so [R ∈ dom Θ] and [π ∈ paths(τ_R)]). *)
  Definition MKeysTyped (M : MEnv) : Prop :=
    ∀ l c, M !! l = Some c →
      ∃ τR τ, Θ !! pos_region (loc_pos l) = Some τR ∧ TypeAt DD τR (pos_path (loc_pos l)) τ ∧
        IsCursor DD τ c.

  (** gr:environments-menv, second condition: the keys' atoms are pairwise
      distinct, a stronger condition than distinct keys. *)
  Definition MAtomsUnique (M : MEnv) : Prop :=
    ∀ l1 l2 c1 c2, M !! l1 = Some c1 → M !! l2 = Some c2 → loc_atom l1 = loc_atom l2 → l1 = l2.

  Definition MWF (M : MEnv) : Prop := MKeysTyped M ∧ MAtomsUnique M.

  (** [M(L^{R.π}) = c] (def:mresolve): some [L^{R.π₀} ∈ dom M] has
      [π = π₀.π₁] with [π₁ ∈ paths(typeAt(τ_R, π₀))], and
      [c = M(L^{R.π₀})↓π₁]. *)
  Definition MRes (M : MEnv) (l : Loc) (c : cursor) : Prop :=
    ∃ π0 π1 τR τ0 c0,
      M !! MkLoc (loc_atom l) (MkPos (pos_region (loc_pos l)) π0) = Some c0 ∧
      pos_path (loc_pos l) = π0 ++ π1 ∧
      Θ !! pos_region (loc_pos l) = Some τR ∧ TypeAt DD τR π0 τ0 ∧ PathOf DD τ0 π1 ∧
      proj c0 π1 = Some c.

  (** [AllocatedPositions(M) = {R.π | M is defined at some L_x^{R.π}}]
      (def:allocpos). *)
  Definition AllocPos (M : MEnv) (ρ : Pos) : Prop := ∃ Lx c, MRes M (MkLoc Lx ρ) c.

  (** The allocated positions, enumerated: below each binding, every path
      of the type at its position. Exact under [⊢data] and [MKeysTyped]
      ([alloc_positions_spec]). *)
  Definition alloc_positions (M : MEnv) : list Pos :=
    map_to_list M ≫= λ lc,
      match Θ !! pos_region (loc_pos lc.1) ≫= λ τR, type_at DD τR (pos_path (loc_pos lc.1)) with
      | Some τ0 => (λ π1, MkPos (pos_region (loc_pos lc.1)) (pos_path (loc_pos lc.1) ++ π1)) <$> paths_of DD τ0
      | None => []
      end.
End resolve.
