/-
I21 (illegal: `¬ WfDecl`, hence `¬ Typable` at every bootstrap): a constructor
field of an undeclared type.

Purpose. `⊢data` (def:wfdecl), item 2 (type completeness), asks that every
field type be declared. Here `MkT`'s one field has type `Foo`, which no
declaration names. The other items hold (names are distinct, the one field is
factored so the ordering boundary is `m = 1`, `T ▷ Foo` and nothing else so
`▷` is acyclic, both declarations have a constructor); the rejection is
attributable to item 2. T-Program's premise `⊢data dd⃗` fails, so no
T-Program derivation exists.

Listing: generated on its page from `mechanization/examples/programs/I21.program.json` (types `U` = `tU`, `T` = `tT`, `Foo` = `tFoo` (undeclared);
constructors `MkU` = `kMkU`, `MkT` = `kMkT`; atom `L` = `aL`; region `R` =
`rR`). The program data are generated into `SoCal.Examples.Programs.I21`.

Classification: illegal, `¬ WfDecl P.decls` (def:wfdecl item 2), and therefore
`∀ b, ¬ Typable P b` (T-Program premise `⊢data dd⃗`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I21

namespace SoCal.Examples.Illegal.I21

open SoCal SoCal.Examples

/-- No declaration names `Foo`. -/
theorem foo_undeclared : ¬ ∃ d ∈ P.decls, d.name = tFoo := by
  simp [P, decls, tU, tT, tFoo]

theorem rejected_decls : ¬ WfDecl P.decls := fun h =>
  foo_undeclared (h.complete ⟨tT, [(kMkT, [tFoo])]⟩ (by simp [P, decls]) kMkT [tFoo]
    (by simp) tFoo (by simp))

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => rejected_decls h.wfDecl

end SoCal.Examples.Illegal.I21
