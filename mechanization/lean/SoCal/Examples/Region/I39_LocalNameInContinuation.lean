/-
I39 (illegal source programs, region-allocation extension): a local region's
name used in the continuation, by `after` or by `start`.

Listings: generated on its page from `mechanization/examples/programs/I39.P1.program.json` and
`I39.P2.program.json`, one per variant (atoms `L, L5, L6` = `aL, aL5, aL6`; regions `R, R2` = `rR, rR2`;
variables `y, q` = `vy, vq`). The program data `b`, `scope`, `main1`, `P1` and `main2`, `P2` are generated
into `SoCal.Examples.Programs.I39_P1` and `I39_P2`, in this namespace, with the symbols and `decls` of
`Region.Common`; `I39_P2` checks by `rfl` that its scope and bootstrap are `scope` and `b`.

Classification: both rejected by typing. The continuation is typed at the
program's `Θ = {R ↦ U}`, where `R2 ∉ dom Θ` outside its binder. Proved:
`rejected1 : ¬ Typable P1 b` (the premise that fails is T-LetLoc-After's
`Θ(ρ.region) = τ_R`, `hR`); `rejected2 : ¬ Typable P2 b` (T-LetLoc-Start's
`Θ(R) = τ`, `hτ`).
-/
import SoCal.Examples.Region.Common
import SoCal.Examples.Programs.I39_P1
import SoCal.Examples.Programs.I39_P2

set_option autoImplicit false

namespace SoCal.Examples.Illegal.I39

open SoCal SoCal.Examples.Region

/-- The scope both variants bind to `y` is `scratch`'s template (checked by `rfl`). -/
theorem scope_eq :
    scope = scratch rR2 tNat aL5 vq (.datacon kZ (Loc.root aL5 rR2) []) (.datacon kMkU (Loc.root aL rR) []) :=
  rfl

/-- `after` in the continuation: T-LetLoc-After's `hR` fails. -/
theorem rejected1 : ¬ Typable P1 b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  rw [show programTheta P1 b = Θb b from programTheta_nofun _ _] at D
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₂ with
  | tAfter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hS hR' =>
  simp [Θb, b, Loc.root, rR, rR2] at hR'

/-- `start` in the continuation: T-LetLoc-Start's `hτ` fails. -/
theorem rejected2 : ¬ Typable P2 b := by
  rintro ⟨A', N', U', t, ⟨D⟩⟩
  rw [show programTheta P2 b = Θb b from programTheta_nofun _ _] at D
  cases D with
  | tProg τR hwf hfuns hn hl hR D hd hr =>
  cases D with
  | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₁ D₂ =>
  cases D₂ with
  | tStart _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hτ =>
  simp [Θb, b, rR, rR2] at hτ

end SoCal.Examples.Illegal.I39
