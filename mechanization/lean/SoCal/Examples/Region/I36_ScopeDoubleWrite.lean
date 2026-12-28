/-
I36 (illegal source program, region-allocation extension): one location
written inside a region's scope and again after it.

Listing: generated on its page from `mechanization/examples/programs/I36.program.json`
(atoms `L, L5` = `aL, aL5`; regions `R, R2` = `rR, rR2`; variables
`y, q` = `vy, vq`). The program data `main`, `P`, `b`
are generated into `SoCal.Examples.Programs.I36`, with the symbols and `decls` of `Region.Common`.

Classification: rejected by typing. Masking at T-LetRegion hides only the
scope's own region; the output pending set `N` is not masked, and the scope's
`N''` does not hold `L^R` (written inside). Proved: `rejected : ¬ Typable P
b`; the premise that fails is the continuation's T-DataConstructor's `L^ρ ∈ N` (`hN`).
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Programs.I36

set_option autoImplicit false

namespace SoCal.Examples.Illegal.I36

open SoCal SoCal.Examples.Region

/-- The main expression is `scratch`'s template inside the `let` (checked by `rfl`). -/
theorem main_eq : main = .letE vy ⟨tU, Loc.root aL rR⟩
    (scratch rR2 tNat aL5 vq (.datacon kZ (Loc.root aL5 rR2) []) (.datacon kMkU (Loc.root aL rR) []))
    (.datacon kMkU (Loc.root aL rR) []) := rfl

/-- Rejected: the second write's T-DataConstructor premise `L^R ∈ N` (`hN`)
fails. -/
theorem rejected : ¬ Typable P b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₁ with
  | tRegion _ _ _ _ _ _ _ _ _ _ _ _ _ hdom hfresh D hne hNR hUR =>
  cases D with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ hfresh' hN'' hres D =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₃ D₄ =>
  cases D₄ with
  | tData =>
  cases D₂ with
  | tData _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN =>
  simp at hN

end SoCal.Examples.Illegal.I36
