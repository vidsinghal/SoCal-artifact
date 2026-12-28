(** * The predecessor rank of lem:creal-wellfounded

    [μ_ρ(L) = Σ_{α ∈ paths(typeAt(τ_R, π))} M(L^ρ)(α)], read on a cursor:
    [path_rank DD τ c] sums [c]'s root index over the paths of [τ], [τ] being
    the type at the position. The path set is enumerated by [paths_of],
    exact under [⊢data] ([paths_of_spec]); [remove_dups] makes the
    enumeration duplicate-free, so the sum is over the set. Any other
    duplicate-free enumeration gives the same sum ([rank_enum],
    [SoCal.Results.CrealWF]). At a path where [c] has no index the summand is
    [0]; a cursor of [τ] has one at every path of [τ] ([proj_defined_iff]),
    so this default is never read there. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Layout.

Definition path_rank (DD : Decls) (τ : Ty) (c : cursor) : nat :=
  sum_list_with (λ α, default 0 (root_at c α)) (remove_dups (paths_of DD τ)).
