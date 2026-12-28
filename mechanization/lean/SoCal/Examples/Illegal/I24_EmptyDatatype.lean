/-
I24 (illegal: `¬ WfDecl`, hence `¬ Typable` at every bootstrap): a datatype
declaring no constructor.

Purpose. `⊢data` (def:wfdecl), item 5 (inhabitation), asks that every
declaration declare a constructor. `data Void` declares none. (The grammar
gr:datadecl allows the empty constructor vector; item 5 excludes it.) The other
items hold vacuously or trivially; T-Program's premise `⊢data dd⃗` fails.

Listing: generated on its page from `mechanization/examples/programs/I24.program.json` (types `U` = `tU`, `Void` = `tVoid`; constructor `MkU` = `kMkU`; atom
`L` = `aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I24`.

Classification: illegal, `¬ WfDecl P.decls` (def:wfdecl item 5), and therefore
`∀ b, ¬ Typable P b` (T-Program premise `⊢data dd⃗`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I24

namespace SoCal.Examples.Illegal.I24

open SoCal SoCal.Examples

def dVoid : DataDecl := ⟨tVoid, []⟩

/-- The declarations are `U`'s and `dVoid` (checked by `rfl` against the generated data). -/
theorem decls_eq : decls = [⟨tU, [(kMkU, [])]⟩, dVoid] := rfl

theorem rejected_decls : ¬ WfDecl P.decls := fun h =>
  h.inhabited dVoid (by simp [P, decls, dVoid]) rfl

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => rejected_decls h.wfDecl

end SoCal.Examples.Illegal.I24
