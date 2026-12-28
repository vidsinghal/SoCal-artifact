(** * Relocations and a location substitution's designated sets (def:locsubst)

    def:locsubst's relocation is [IsRelocation f g MA TA MR]
    ([SoCal.CallSplit]): a map [f] on locations, a map [g] on positions,
    and the moved atoms [MA], target atoms [TA] and moved regions [MR],
    each a predicate. Its six conditions are the source's: [f] moves a
    location's position by [g] alone; [g] carries a residual path and fixes
    every position of an unmoved region; [f] fixes a location whose atom
    and region are both unmoved, keeps every unmoved atom, and sends every
    moved atom to a target atom. Nothing asks [f] or [g] to be injective,
    the three sets to be finite or minimal, or [TA] to be disjoint from
    [MA].

    A relocation acts on terms, located types, variable environments and
    location sets location by location ([lm_expr], [lm_lty], [lm_tenv],
    [lm_locset], [SoCal.CallSplit]). It has no action on constraint or
    allocation environments, and none is defined.

    This module names the sets def:locsubst designates for a location
    substitution [σ]: its distinguished atoms ([ls_MA]), its domain
    regions ([ls_MR]), and its roots' and targets' atoms ([ls_TA]); and
    [σ]'s own actions on variable environments and location sets at any
    number of roots ([ls_tenv], [ls_locset]): each binding's located type
    rewritten, and the set image. [SoCal.Results.Relocation] proves [σ]'s
    action a relocation with these sets, and these actions the
    relocation's at [ls_loc σ] and, at one root, [sl_tenv] and
    [sl_locset]. [σ]'s actions on constraint and allocation environments
    at several roots are [SoCal.LocSubstEnv]'s. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Syntax Envs Subst CallSplit.

(** [σ]'s distinguished atoms, domain regions, and target atoms (its
    roots' atoms and its targets' atoms). *)
Definition ls_MA (σ : LocSubst) (a : Atom) : Prop := a ∈ (ls_roots σ).*1.
Definition ls_MR (σ : LocSubst) (r : Region) : Prop := r ∈ (ls_roots σ).*2.
Definition ls_TA (σ : LocSubst) (a : Atom) : Prop := a ∈ (ls_roots σ).*1 ∨ ∃ t, t ∈ ls_targets σ ∧ loc_atom t = a.

(** [Γσ]: each binding's located type rewritten. [Xσ]: the set image, one
    member where [σ] identifies two. *)
Definition ls_tenv (σ : LocSubst) (Γ : TEnv) : TEnv := ls_lty σ <$> Γ.
Definition ls_locset (σ : LocSubst) (X : LocSet) : LocSet := set_map (ls_loc σ) X.
