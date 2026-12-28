(** * Environments and the allocation environment (production)

    Section "Region Typing and Static Environments" of [socal-design.tex]:
    def:region-typing-environment, def:region-typing-environment-order,
    gr:environments-core, gr:environments-regiontyped, gr:environments-ap,
    def:aenv-core, and the formation conventions stated between them.

    Representation.
    - [Θ], [Γ], [C] and [M] are finite maps ([gmap]), and [Σ], [N] and [U]
      finite sets ([gset]).
    - An allocation environment has finitely many region entries
      ([gmap Region AState]).
    - An allocation family is the document's "partial map from [paths(τ_R)]
      to [Atom]" as a function [Path → option Atom]. It may be partial and
      infinite: the expression judgment does not assume [⊢data], and with a
      [▷]-cycle a rule can produce an infinite family
      (CORRESPONDENCE.md, Representation at a glance).
    - A raw function may have entries outside [paths(τ_R)]. The source's
      requirement that it does not is the formation condition [AShape],
      asked where the source asks it and nowhere else.
    - Families, states and environments are compared pointwise ([FamEq],
      [AStateEq], [AEnvEq]) on every path, not only on valid paths, and never
      by equality of functions. A missing region, an unstarted region and a
      started family (even an empty one) stay three different states.
    - The operations of def:aenv-core are functions, defined exactly for
      arbitrary declarations by the decision procedures of [SoCal.Decide];
      [None] where the document leaves the operation undefined.
    - Finite families ([gmap]) are the executable refinement, in
      [SoCal.FinEnvs]. *)

From stdpp Require Import prelude gmap.
From SoCal Require Import Base Regions Cursors Results.Cursor Layout Results.Layout Syntax Decide.

(** ** Region typing environments (def:region-typing-environment) *)

(** [Θ = {R₁ ↦ τ₁, …}], a finite partial function from regions to types. *)
Notation Theta := (gmap Region Ty).

(** [Θ ⊑ Θ'] (def:region-typing-environment-order): [Θ'] agrees with [Θ]
    wherever [Θ] is defined. *)
Definition ThetaExt (Θ Θ' : Theta) : Prop := ∀ R τ, Θ !! R = Some τ → Θ' !! R = Some τ.

(** ** The typing context's and allocation context's maps and sets
    (gr:environments-core) *)

Notation TEnv := (gmap Var LTy).
Notation LocSet := (gset Loc).
Notation CEnv := (gmap Loc LocExpr).
Notation MEnv := (gmap Loc cursor).

(** ** Allocation families and environments (gr:environments-regiontyped, -ap) *)

(** A family: a partial function from paths to atoms. *)
Definition Family := Path → option Atom.

(** Pointwise equality of families, at every path. *)
Definition FamEq (f g : Family) : Prop := ∀ π, f π = g π.

(** An allocation state: [φ], or a family. *)
Inductive AState := Unstarted | Started (f : Family).

(** [A = {R₁ ↦ ap₁, …}], finitely many region entries. *)
Notation AEnv := (gmap Region AState).

(** Equality of states: both [φ], or both started with pointwise-equal
    families. A started family is never equal to [φ], even when empty. *)
Definition AStateEq (s1 s2 : AState) : Prop :=
  match s1, s2 with
  | Unstarted, Unstarted => True
  | Started f, Started g => FamEq f g
  | _, _ => False
  end.

(** Equality of optional values up to a relation: both missing, or both
    present and related. *)
Definition opt_rel {X} (Rel : X → X → Prop) (o1 o2 : option X) : Prop :=
  match o1, o2 with
  | None, None => True
  | Some x1, Some x2 => Rel x1 x2
  | _, _ => False
  end.

(** Equality of allocation environments: the same regions, each with an
    equal state. *)
Definition AEnvEq (A1 A2 : AEnv) : Prop := ∀ R, opt_rel AStateEq (A1 !! R) (A2 !! R).

(** What an observation [A(R.π)] can be: [φ], or a location. *)
Inductive Obs := OPhi | OLoc (l : Loc).

Section aenv.
  Context (DD : Decls) (Θ : Theta).

  (** gr:environments-ap's condition: a family stands at a region of
      [dom Θ] and is a partial map from [paths(τ_R)]: it has no entry off
      those paths. *)
  Definition AShape (A : AEnv) : Prop :=
    ∀ R f, A !! R = Some (Started f) →
      ∃ τR, Θ !! R = Some τR ∧ ∀ π L, f π = Some L → PathOf DD τR π.

  (** [A] is of its sort at [Θ]: every family stands at a region of
      [dom Θ] and is defined exactly on [paths(τ_R)]. *)
  Definition AOfSort (A : AEnv) : Prop :=
    ∀ R f, A !! R = Some (Started f) →
      ∃ τR, Θ !! R = Some τR ∧ ∀ π, is_Some (f π) ↔ PathOf DD τR π.

  (** [A(R.π) = o] (def:aenv-core): defined only at [R ∈ dom A] and
      [π ∈ paths(τ_R)], and at a family only where it is defined. *)
  Definition Observe (A : AEnv) (R : Region) (π : Path) (o : Obs) : Prop :=
    ∃ τR, Θ !! R = Some τR ∧ PathOf DD τR π ∧
      ((A !! R = Some Unstarted ∧ o = OPhi) ∨
       (∃ f L, A !! R = Some (Started f) ∧ f π = Some L ∧ o = OLoc (MkLoc L (MkPos R π)))).

  (** Agreement at a position: both observations defined and the same. *)
  Definition ObsAgree (A1 A2 : AEnv) (R : Region) (π : Path) : Prop :=
    ∃ o, Observe A1 R π o ∧ Observe A2 R π o.

  (** [Positions(A) = {R.π | R ∈ Regions(A), π ∈ paths(τ_R)}]. *)
  Definition APositions (A : AEnv) (ρ : Pos) : Prop :=
    is_Some (A !! pos_region ρ) ∧ ∃ τR, Θ !! pos_region ρ = Some τR ∧ PathOf DD τR (pos_path ρ).

  (** [A(R.π)], computed, exactly, for arbitrary declarations
      ([observe_spec]). *)
  Definition observe (A : AEnv) (R : Region) (π : Path) : option Obs :=
    τR ← Θ !! R;
    if decide (PathOf DD τR π) then
      match A !! R with
      | Some Unstarted => Some OPhi
      | Some (Started f) => (λ L, OLoc (MkLoc L (MkPos R π))) <$> f π
      | None => None
      end
    else None.

  (** ** The five operations (def:aenv-core) *)

  (** The constant family [L_const] on [paths(τ)]. *)
  Definition fam_const (τ : Ty) (L : Atom) : Family :=
    λ π, if decide (PathOf DD τ π) then Some L else None.

  (** [f[π ↦ L]]. *)
  Definition fam_point (f : Family) (π : Path) (L : Atom) : Family :=
    λ π', if decide (π' = π) then Some L else f π'.

  (** [f] overridden by [L] on [Desc(R, π)]. *)
  Definition fam_desc (τR : Ty) (π : Path) (L : Atom) (f : Family) : Family :=
    λ π', if decide (Desc DD τR π π') then Some L else f π'.

  (** 1. Region insertion [A[R ↦ φ]], at [R ∉ Regions(A)]. *)
  Definition a_insert (A : AEnv) (R : Region) : option AEnv :=
    match A !! R with None => Some (<[R := Unstarted]> A) | Some _ => None end.

  (** 2. Region removal [A \ R]. *)
  Definition a_remove (A : AEnv) (R : Region) : AEnv := delete R A.

  (** 3. Start [A[R ↦ L_const]], at [R ∈ dom Θ]. *)
  Definition a_start (A : AEnv) (R : Region) (L : Atom) : option AEnv :=
    (λ τR, <[R := Started (fam_const τR L)]> A) <$> Θ !! R.

  (** 4. Point update, at a started region and [π ∈ paths(τ_R)]; undefined
      at [φ] and at a missing entry. *)
  Definition a_point (A : AEnv) (R : Region) (π : Path) (L : Atom) : option AEnv :=
    τR ← Θ !! R;
    if decide (PathOf DD τR π) then
      match A !! R with
      | Some (Started f) => Some (<[R := Started (fam_point f π L)]> A)
      | _ => None
      end
    else None.

  (** 5. Descendant-set update, at a started region, [R ∈ dom Θ] and
      [π ∈ paths(τ_R)]; undefined at [φ] and at a missing entry. *)
  Definition a_desc (A : AEnv) (R : Region) (π : Path) (L : Atom) : option AEnv :=
    τR ← Θ !! R;
    if decide (PathOf DD τR π) then
      match A !! R with
      | Some (Started f) => Some (<[R := Started (fam_desc τR π L f)]> A)
      | _ => None
      end
    else None.
End aenv.
