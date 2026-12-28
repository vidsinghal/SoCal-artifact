/-
I25 (illegal: `¬ Typable` at every bootstrap, by T-Program's function-name
premise): two function declarations with the same name.

Purpose. T-Program asks that the function names of `fd⃗` be pairwise distinct
(premise `hnames`). Here two declarations are both named `f` (they differ in
their bound atoms and regions, so nothing else about them clashes). Without the
premise, `Function(f)` (def:function-lookup), a definite description, would be
undefined and no call of `f` could be typed; T-Program rejects the program
outright, whether or not `f` is called (here it is not).

Listing: generated on its page from `mechanization/examples/programs/I25.program.json` (function `f` = `vf`; types `U` = `tU`; constructor `MkU` = `kMkU`;
atoms `L` = `aL`, `L0` = `aL0`, `L1` = `aL1`; regions `R` = `rR`, `R0` = `rR0`,
`R1` = `rR1`). The program data are generated into `SoCal.Examples.Programs.I25`.

Classification: illegal, `∀ b, ¬ Typable P b`, by T-Program's premise that
the names of `fd⃗` are pairwise distinct (`ProgType.tProg`'s `hnames`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I25

namespace SoCal.Examples.Illegal.I25

open SoCal SoCal.Examples

theorem names_dup : ¬ (P.funs.map (·.name)).Nodup := by
  simp [P, fd0, fd1]

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => names_dup h.namesNodup

end SoCal.Examples.Illegal.I25
