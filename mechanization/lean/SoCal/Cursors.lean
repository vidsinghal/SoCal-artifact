/-
Section "Layout Cursors and Primitive Cursor Operations": gr:concrete-locations,
def:pathsof, def:typeat, def:cursor-ops, def:zerocursor. (lem:cursor-proj is
stated and proved in `SoCal.Results.CursorProj`.)

Representation. The document's cursor family `LayoutCursor(τ)` is dependent on
`τ`; here a cursor is a plain tree — a root index and, at each key, at most one
sub-cursor — and `IsCursor τ c` is the membership `c ∈ LayoutCursor(τ)`: the
sub-cursors stand exactly at the keys of `Fac(τ)`, each in
`LayoutCursor(TypeOfField(K,j))`. Sub-cursors are a function of the key, so two
cursors with the same entries are equal (by function extensionality), as in the
document. The recursions the document grounds in the acyclicity of `▷`
(`paths`, `LayoutCursor`, `zeroCursor`) are inductive predicates: the least
relation satisfying the defining equations, which needs no termination
argument; under `⊢data` they are the document's functions.
-/
import SoCal.Regions

namespace SoCal

variable (DD : Decls)

/-- `π ∈ paths(τ)` (def:pathsof): `ε`, and `(K,j).π` for each factored
position `(K,j)` of `τ` and each `π ∈ paths(TypeOfField(K,j))`. -/
inductive PathOf : Ty → Path → Prop
  | nil (τ : Ty) : PathOf τ []
  | cons (τ τj : Ty) (κ : Key) (π : Path) :
      InFac DD τ κ → TypeOfField DD κ.con κ.idx τj → PathOf τj π → PathOf τ (κ :: π)

/-- `typeAt(τ, π) = τ'` (def:typeat): `typeAt(τ, ε) = τ`, and
`typeAt(τ, (K,j).π) = typeAt(TypeOfField(K,j), π)` where `(K,j)` is a factored
position of `τ`, the side condition being part of the equation. -/
inductive TypeAt : Ty → Path → Ty → Prop
  | nil (τ : Ty) : TypeAt τ [] τ
  | cons (τ τj τ' : Ty) (κ : Key) (π : Path) :
      InFac DD τ κ → TypeOfField DD κ.con κ.idx τj → TypeAt τj π τ' → TypeAt τ (κ :: π) τ'

/-- Layout cursors (gr:concrete-locations): a root index `⟨i⟩` and the vector
of sub-cursors `(K, j, c_{K,j})`, one per key where present. -/
inductive Cursor where
  | mk (idx : ℕ) (sub : Key → Option Cursor) : Cursor

namespace Cursor

/-- The root index a cursor carries, `c(ε)`. -/
def idx : Cursor → ℕ
  | mk i _ => i

/-- The sub-cursor at a key, `c(K,j)` read as a projection. -/
def sub : Cursor → Key → Option Cursor
  | mk _ s => s

/-- `tagNext(c)` (def:cursor-ops): the root index raised by one, every other
entry carried across. -/
def tagNext : Cursor → Cursor
  | mk i s => mk (i + 1) s

/-- `c[(K,j) := g]` (def:cursor-ops): the entry at key `(K,j)` replaced by `g`. -/
def replace : Cursor → Key → Cursor → Cursor
  | mk i s, κ, g => mk i (Function.update s κ (some g))

/-- `c↓π` (def:cursor-ops): the entry `c` reaches by following `π` key by key.
Partial: defined at every `π ∈ paths(τ)` of a `c ∈ LayoutCursor(τ)`. -/
def proj : Cursor → Path → Option Cursor
  | c, [] => some c
  | mk _ s, κ :: π => (s κ).bind fun c' => proj c' π

/-- `c(π)` (def:cursor-ops): the root index `c↓π` carries. -/
def rootAt (c : Cursor) (π : Path) : Option ℕ := (c.proj π).map idx

end Cursor

/-- `c ∈ LayoutCursor(τ)` (gr:concrete-locations): one entry
`c_{K,j} ∈ LayoutCursor(TypeOfField(K,j))` at each `(K,j) ∈ Fac(τ)` and no
other key. (`fty` names the field type at each key; `TypeOfField` being
functional under `⊢data`, it is determined there.) -/
inductive IsCursor : Ty → Cursor → Prop
  | mk (τ : Ty) (i : ℕ) (s : Key → Option Cursor) (fty : Key → Ty)
      (hdom : ∀ κ, (s κ).isSome ↔ InFac DD τ κ)
      (hty : ∀ κ c', s κ = some c' → TypeOfField DD κ.con κ.idx (fty κ))
      (hsub : ∀ κ c', s κ = some c' → IsCursor (fty κ) c') :
      IsCursor τ (Cursor.mk i s)

/-- `c = zeroCursor(τ)` (def:zerocursor):
`zeroCursor(τ) = ⟨0⟩ (K, j, zeroCursor(TypeOfField(K,j)))⃗`, the vector
sending every `(K,j) ∈ Fac(τ)` to the zero cursor of its field type. -/
inductive IsZeroCursor : Ty → Cursor → Prop
  | mk (τ : Ty) (s : Key → Option Cursor) (fty : Key → Ty)
      (hdom : ∀ κ, (s κ).isSome ↔ InFac DD τ κ)
      (hty : ∀ κ c', s κ = some c' → TypeOfField DD κ.con κ.idx (fty κ))
      (hsub : ∀ κ c', s κ = some c' → IsZeroCursor (fty κ) c') :
      IsZeroCursor τ (Cursor.mk 0 s)

/-- The cell `ρ[c]` a cursor names when read at position `ρ` (def:cursor-ops):
the address at `c`'s root index, `ρ[c(ε)]`. -/
def Cursor.cell (ρ : Pos) (c : Cursor) : Addr := ⟨ρ, c.idx⟩

end SoCal
