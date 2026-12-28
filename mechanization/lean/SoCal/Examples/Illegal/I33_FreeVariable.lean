/-
I33 (illegal runtime configuration: `∀ Θ τ, ¬ CfgWF`): a term with a free
variable.

Purpose. def:cfgwf types the configuration's term under the empty typing
context `Γ = ∅`: a running program is closed, every variable having been
substituted by D-Let-Val, D-Case or D-App. Below, the term writes `S` at
`L^R` with the field `x`, which nothing binds. Every typing of
`S L^R [x]` is a T-DataConstructor node whose self-recursive field premise
types `x` by T-Var, which needs `Γ(x)` defined; `Γ = ∅`. So no `Θ`, result type,
static environments or output triple make the configuration well formed.
Replacing `x` by a location value closes the term.

Configuration: listing generated on its page from
`mechanization/examples/programs/I33.configuration.json` (types `Nat` = `tNat`; constructors
`Z` = `kZ`, `S` = `kS`; variable `x` = `vx`; atom `L` = `aL`; region `R` = `rR`; cursor `⟨0⟩` =
`c0`). The configuration data `DD`, `FD`, `b`, `S`, `M`, `e` are generated into
`SoCal.Examples.Programs.I33`; `M_eq` pins the map to `initM b c0`.

Classification: illegal runtime configuration, `∀ Θ τ, ¬ CfgWF DD FD Θ b S M e τ`,
by def:cfgwf's typing premise at `Γ = ∅` (inversion: T-DataConstructor, then
T-Var's premise `Γ(x) = τ̂`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I33

namespace SoCal.Examples.Illegal.I33

open SoCal SoCal.Examples

/-- The location map is the initial one, `{L^R ↦ c0}`. -/
theorem M_eq : M = initM b c0 := rfl

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors DD τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, DD, eq_comm, and_comm]

/-- A variable has no typing under the empty variable environment, at any `Θ`. -/
theorem no_var_typing {Θ : Theta} (J : Judg) (D : HasType DD FD Θ J) (x : Var)
    (hΓ : J.Γ = fun _ => none) (he : J.e = .val (.var x)) : False := by
  cases D with
  | tVar Γ _ _ _ _ _ y _ _ _ h => simp at hΓ he; subst hΓ; simp at h
  | _ => simp at he

theorem rejected : ∀ (Θ : Theta) (τ : Ty), ¬ CfgWF DD FD Θ b S M e τ := by
  rintro Θ τ ⟨-, -, Sg, C, A, N, U, A', N', U', lres, D, -⟩
  cases D with
  | tData _ _ _ _ _ _ K L ρ vs τ' τR τs ls ls' F hK hR hτ hn hl₀ hfac htags hafter hN hlink
      hNchain hbelow hAentry hUfac hUself hF Dfac Dself =>
    obtain ⟨rfl, ⟨h, -⟩ | ⟨-, rfl⟩⟩ := (inCtors_iff _ _ _).1 hK
    · exact absurd h (by decide)
    · have hnf : numFactored [tNat] tNat = 0 := by decide
      exact no_var_typing _ (Dself ⟨0, by simp [hnf]⟩) vx rfl (by simp [hnf])

end SoCal.Examples.Illegal.I33
