/-
I20 (illegal: `¬ WfDecl`, hence `¬ Typable` at every bootstrap): one
constructor name declared by two datatypes.

Purpose. `⊢data` (def:wfdecl), item 1 (name uniqueness), asks that every
constructor name appear in exactly one declaration, once. Here `MkU` is a
constructor of both `U` and `V`. The other items of `⊢data` are
meant to hold (both types are nullary, declared and inhabited); that is not
proved here, and the rejection is proved from item 1. T-Program's premise `⊢data dd⃗` then fails, so no T-Program derivation
exists, for any bootstrap data, output triple or located type.

Listing: generated on its page from `mechanization/examples/programs/I20.program.json` (constructor `MkU` = `kMkU`; types `U` = `tU`, `V` = `tV`; atom `L` =
`aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I20`.

Classification: illegal, `¬ WfDecl P.decls` (def:wfdecl item 1, second
conjunct: the constructor names of `dd⃗` are pairwise distinct), and therefore
`∀ b, ¬ Typable P b` (T-Program premise `⊢data dd⃗`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I20

namespace SoCal.Examples.Illegal.I20

open SoCal SoCal.Examples

/-- Item 1's second conjunct fails: `MkU` is listed twice among the
constructors of `dd⃗`. -/
theorem ctor_names_dup : ¬ (P.decls.flatMap fun d => d.ctors.map Prod.fst).Nodup := by
  decide

/-- The datatype names themselves are distinct (the first conjunct of item 1
holds), so the failure is the constructor-name conjunct. -/
theorem type_names_nodup : (P.decls.map (·.name)).Nodup := by decide

theorem rejected_decls : ¬ WfDecl P.decls := fun h => ctor_names_dup h.names_unique.2

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => rejected_decls h.wfDecl

end SoCal.Examples.Illegal.I20
