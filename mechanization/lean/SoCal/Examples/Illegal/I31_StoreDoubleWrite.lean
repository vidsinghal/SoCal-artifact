/-
I31 (illegal runtime configuration: `∀ Θ τ, ¬ CfgWF`): a store that writes one
address twice.

Purpose. A store is a write log (gr:writelog): condition 2 asks that no address
occur in two events. The invariant `⊢inv` (def:wfinv) asks `S : WriteLog(…)`,
and `CfgWF` (def:cfgwf) asks `⊢inv`. The configuration below is the final
configuration of the one-step `Nat` program `main Z L^R []`, except that the
store has recorded a second write, of `S`, to the same address `R.ε[0]`: the
runtime analogue of writing a cell twice. No `Θ` and no result type make it
well formed, whatever the typing derivation, environments or output triple.

Configuration: listing generated on its page from
`mechanization/examples/programs/I31.configuration.json` (types `Nat` = `tNat`; constructors
`Z` = `kZ`, `S` = `kS`; atom `L` = `aL`; region `R` = `rR`; cursor `⟨0⟩` = `c0`). The
configuration data `DD`, `FD`, `b`, `S`, `M`, `e` are generated into
`SoCal.Examples.Programs.I31`; below, `ρ0` names `R.ε`, and `S_addrs` and `M_eq` pin the store's
two addresses to `ρ0[0]` and the map to `initM b c0`.

Classification: illegal runtime configuration, `∀ Θ τ, ¬ CfgWF DD FD Θ b S M e τ`,
by def:wfinv's first conjunct `S : WriteLog(AllocatedPositions(M))`,
condition 2 (write-once).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I31

namespace SoCal.Examples.Illegal.I31

open SoCal SoCal.Examples

/-- The position `R.ε` of the store's events. -/
def ρ0 : Pos := ⟨rR, []⟩

/-- Both events of `S` are at the address `ρ0[0]`. -/
theorem S_addrs : S.map Prod.fst = [⟨ρ0, 0⟩, ⟨ρ0, 0⟩] := rfl

/-- The location map is the initial one, `{L^R ↦ c0}`. -/
theorem M_eq : M = initM b c0 := rfl

theorem not_writeOnce : ¬ WriteOnce S := by
  simp [WriteOnce, S]

theorem rejected : ∀ (Θ : Theta) (τ : Ty), ¬ CfgWF DD FD Θ b S M e τ := by
  rintro Θ τ ⟨-, -, Sg, C, A, N, U, A', N', U', lres, -, -, -, -, hinv, -⟩
  exact not_writeOnce hinv.1.2

end SoCal.Examples.Illegal.I31
