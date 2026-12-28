/-
Section "Regions, Paths, Positions, and Located Names":
def:region-location-sorts (the name sorts are in `Base`), def:factored,
gr:paths-positions, def:cell-address.
-/
import SoCal.Base

namespace SoCal

/-- A field key `(K, j)`, the `j`-th field of constructor `K` (1-based). -/
structure Key where
  con : Con
  idx : ℕ
deriving DecidableEq, Repr, Hashable

/-- Field paths `π ::= ε | (K,j).π` (gr:paths-positions): `[]` is `ε` and
`κ :: π` is `κ.π`. -/
abbrev Path := List Key

/-- Positions `ρ ::= R.π` (gr:paths-positions). -/
structure Pos where
  region : Region
  path   : Path
deriving DecidableEq, Repr, Hashable

/-- Locations `loc ::= L^ρ` (gr:paths-positions): an atom paired with a
position. -/
structure Loc where
  atom : Atom
  pos  : Pos
deriving DecidableEq, Repr, Hashable

/-- The location `L^R`, abbreviating `L^{R.ε}`. -/
def Loc.root (L : Atom) (R : Region) : Loc := ⟨L, ⟨R, []⟩⟩

/-- `ρ.κ`: the position one key below `ρ`. -/
def Pos.child (ρ : Pos) (κ : Key) : Pos := ⟨ρ.region, ρ.path ++ [κ]⟩

/-- `ρ.π'`: the position `π'` below `ρ`. -/
def Pos.extend (ρ : Pos) (π' : Path) : Pos := ⟨ρ.region, ρ.path ++ π'⟩

/-- Cell addresses `ρ[i]` (def:cell-address): the `i`-th cell of the array at
position `ρ`. -/
structure Addr where
  pos : Pos
  idx : ℕ
deriving DecidableEq, Repr, Hashable

variable (DD : Decls)

/-- `(K, j) ∈ Fac(τ)` (def:factored): `(K τs) ∈ Ctors(τ)` and `τs_j ≠ τ`. -/
def InFac (τ : Ty) (κ : Key) : Prop :=
  ∃ τs τj, InCtors DD τ κ.con τs ∧ 1 ≤ κ.idx ∧ τs[κ.idx - 1]? = some τj ∧ τj ≠ τ

end SoCal
