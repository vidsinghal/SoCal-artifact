/-
Sections "Basic Mathematical Notation and Base Sorts" (def:base-sorts),
"Datatype and Constructor Declarations" (gr:datadecl) and "Constructor Lookup,
Field Typing, Factoring, and Datatype Well-Formedness" (def:ctors-typeoffield,
def:packs, def:wfdecl).

Every name sort is its own type over `ℕ`: countably infinite, with decidable
equality, so that a fresh name always exists beside a finite set of names.
-/
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

namespace SoCal

/-- Data constructor names `K` (def:base-sorts). -/
structure Con where
  id : ℕ
deriving DecidableEq, Repr, Hashable

/-- Datatype names `τ̃`; a type `τ` is exactly a datatype name (gr:datadecl). -/
structure Ty where
  id : ℕ
deriving DecidableEq, Repr, Hashable

/-- Term and function variables `x, y, f` (def:base-sorts). -/
structure Var where
  id : ℕ
deriving DecidableEq, Repr, Hashable

/-- Location atoms `L` (def:region-location-sorts). -/
structure Atom where
  id : ℕ
deriving DecidableEq, Repr, Hashable

/-- Region variables `R` (def:region-location-sorts). -/
structure Region where
  id : ℕ
deriving DecidableEq, Repr, Hashable

/-- A datatype declaration `data τ = K₁ τs₁ | … | Kₙ τsₙ` (gr:datadecl). The
constructors are a vector, each with its own vector of field types. -/
structure DataDecl where
  name  : Ty
  ctors : List (Con × List Ty)

/-- A program's datatype declarations `dd⃗`. -/
abbrev Decls := List DataDecl

variable (DD : Decls)

/-- `(K τs) ∈ Ctors(τ)`: the pairs declared for `τ` (def:ctors-typeoffield).
Read off every declaration naming `τ`. -/
def InCtors (τ : Ty) (K : Con) (τs : List Ty) : Prop :=
  ∃ d ∈ DD, d.name = τ ∧ (K, τs) ∈ d.ctors

/-- `TypeOfField(K, j) = τ'` (def:ctors-typeoffield): `τ'` is the `j`-th field
type (1-based) of `K` in `Ctors(τ)`, for the unique `τ` declaring `K`. Rendered
as a relation that holds only where that `τ` and its field vector are unique,
so that it is undefined, not many-valued, where the document's definite
description fails. Under `⊢data` it is a partial function
(`TypeOfField.functional`). -/
def TypeOfField (K : Con) (j : ℕ) (τ' : Ty) : Prop :=
  ∃ τ τs, InCtors DD τ K τs ∧
    (∀ τ₂ τs₂, InCtors DD τ₂ K τs₂ → τ₂ = τ ∧ τs₂ = τs) ∧
    1 ≤ j ∧ τs[j - 1]? = some τ'

/-- `τ ▷ τ'`, `τ` factors to `τ'` (def:packs): some constructor of `τ`
declares a field of type `τ'` that is not `τ` itself. -/
def Packs (τ τ' : Ty) : Prop :=
  ∃ K τs, InCtors DD τ K τs ∧ τ' ∈ τs ∧ τ' ≠ τ

/-- Datatype-declaration well-formedness `⊢data dd⃗` (def:wfdecl), its five
items in order. -/
structure WfDecl : Prop where
  /-- Item 1, name uniqueness: each datatype name is declared by at most one
  declaration, and each constructor name appears in exactly one declaration,
  exactly once there (no two constructor entries of `dd⃗` share a name). -/
  names_unique : (DD.map (·.name)).Nodup ∧ (DD.flatMap fun d => d.ctors.map Prod.fst).Nodup
  /-- Item 2, type completeness: every field type is declared. -/
  complete : ∀ d ∈ DD, ∀ K τs, (K, τs) ∈ d.ctors → ∀ τ' ∈ τs, ∃ d' ∈ DD, d'.name = τ'
  /-- Item 3, field ordering: within every constructor `K τ'₁ … τ'ₙ` of `τ`, the
  fields factoring to another datatype occupy `1..m` and the self-recursive ones
  `m+1..n`, for some boundary `m ≤ n`. -/
  ordered : ∀ d ∈ DD, ∀ K τs, (K, τs) ∈ d.ctors →
    ∃ m ≤ τs.length, (∀ j < m, ∀ h : j < τs.length, τs[j] ≠ d.name) ∧
      (∀ j, m ≤ j → ∀ h : j < τs.length, τs[j] = d.name)
  /-- Item 4, acyclicity: `▷` is acyclic. -/
  acyclic : ∀ τ, ¬ Relation.TransGen (Packs DD) τ τ
  /-- Item 5, inhabitation: every declaration declares a constructor. -/
  inhabited : ∀ d ∈ DD, d.ctors ≠ []

end SoCal
