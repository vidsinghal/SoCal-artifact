/-
I04 (illegal: `¬ Typable`, at every bootstrap): a variable with no binder.

Purpose. The main expression is a variable `x` that no `let`, clause or
parameter binds. T-Var, the only rule concluding at a variable, asks
`Γ(x) = τ@L^ρ`; T-Program types the main expression at the empty typing
context `Γ = ∅`, where `Γ(x)` is undefined. The failure holds at every typing
context that does not bind `x` (`untypable`).

Listing: generated on its page from `mechanization/examples/programs/I04.program.json` (type `U` = `tU`; constructor `MkU` = `kMkU`; atom `L` = `aL`; region
`R` = `rR`; variable `x` = `vx`). The program data are generated into `SoCal.Examples.Programs.I04`.

Compare legal L01 (the same declarations and bootstrap, `main MkU L^R []`):
here the main expression is the unbound variable `x`.

Classification: illegal, `¬ Typable P b` (T-Var, premise `Γ(x) = τ@L^ρ`, at
`Γ = ∅`). Proved at every bootstrap (`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I04

namespace SoCal.Examples.Illegal.I04

open SoCal SoCal.Examples

/-- Inversion of T-Var: a variable is typed at the located type `Γ` gives it. -/
theorem var_inv {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J)
    {x : Var} (he : J.e = .val (.var x)) : J.Γ x = some J.t := by
  cases D <;> cases he
  assumption

/-- No judgment types `x` at a variable environment that does not bind `x`, at any
other environments, outputs and located type. -/
theorem untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy} (hx : Γ vx = none)
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) : False := by
  have h := var_inv D rfl
  simp [hx] at h

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable rfl D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

end SoCal.Examples.Illegal.I04
