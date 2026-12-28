/-
I35 (illegal source program, region-allocation extension): an out-of-scope
use of a local region's name.

Listing: generated on its page from `mechanization/examples/programs/I35.program.json`
(atoms `L, L5` = `aL, aL5`; regions `R, R2` = `rR, rR2`; variables
`y, q` = `vy, vq`). The program data `main`, `P`, `b`
are generated into `SoCal.Examples.Programs.I35`, with the symbols and `decls` of `Region.Common`.

Classification: rejected by typing. The continuation writes `L5^R2` after
`R2`'s scope has closed; it is typed at the program's `Θ = {R ↦ U}`, where
`R2 ∉ dom Θ`. Proved: `rejected : ¬ Typable P b`; the premise that fails is
T-DataConstructor's `Θ(ρ.region) = τ_R` (`hR`) at the continuation's write.
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Programs.I35

set_option autoImplicit false

namespace SoCal.Examples.Illegal.I35

open SoCal SoCal.Examples.Region

/-- The main expression is `scratch`'s template inside the `let` (checked by `rfl`). -/
theorem main_eq : main = .letE vy ⟨tU, Loc.root aL rR⟩
    (scratch rR2 tNat aL5 vq (.datacon kZ (Loc.root aL5 rR2) []) (.datacon kMkU (Loc.root aL rR) []))
    (.datacon kZ (Loc.root aL5 rR2) []) := rfl

/-- Rejected: T-DataConstructor's `hR` fails at `Z L5^R2 []`, since
`Θ_{P;b}(R2) = none`. -/
theorem rejected : ¬ Typable P b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  rw [show programTheta P b = Θb b from programTheta_nofun _ _] at D
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₂ with
  | tData _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hK hR' =>
  simp [Θb, b, Loc.root, rR, rR2] at hR'

end SoCal.Examples.Illegal.I35
