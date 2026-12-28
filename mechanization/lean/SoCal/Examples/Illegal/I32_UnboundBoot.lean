/-
I32 (illegal runtime configuration: `∀ Θ τ, ¬ CfgWF`): a location map that does
not bind the bootstrap location.

Purpose. def:cfgwf's item cfgwf:boot asks that the location map
bind the bootstrap location `L^R` of `b`: the main expression may write at
`L^R` at any time, and D-DataConstructor reads its cursor from `M`. Below, the
store is empty and the main expression is the whole program `Z L^R []`, as in
the initial configuration of that program, but `M` binds a different atom `L2`
at `R.ε` instead of `L`. No `Θ` and no result type make it well formed.

Configuration: listing generated on its page from
`mechanization/examples/programs/I32.configuration.json` (types `Nat` = `tNat`; constructors
`Z` = `kZ`, `S` = `kS`; atoms `L` = `aL`, `L2` = `aL2`; region `R` = `rR`; cursor `⟨0⟩` = `c0`).
The source lists the bootstrap and the map's bindings separately, so `M` binds `L2^R` only. The
configuration data `DD`, `FD`, `b`, `S`, `M`, `e` are generated into `SoCal.Examples.Programs.I32`.

Classification: illegal runtime configuration, `∀ Θ τ, ¬ CfgWF DD FD Θ b S M e τ`,
by def:cfgwf's item cfgwf:boot (`M(L_b^{R_b})` defined).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I32

namespace SoCal.Examples.Illegal.I32

open SoCal SoCal.Examples

theorem boot_unbound : M (Loc.root b.L b.R) = none := by
  simp [M, b, Loc.root, aL, aL2]

theorem rejected : ∀ (Θ : Theta) (τ : Ty), ¬ CfgWF DD FD Θ b S M e τ := by
  rintro Θ τ ⟨-, -, Sg, C, A, N, U, A', N', U', lres, -, -, -, -, -, -, hboot⟩
  rw [boot_unbound] at hboot
  exact Bool.false_ne_true hboot

end SoCal.Examples.Illegal.I32
