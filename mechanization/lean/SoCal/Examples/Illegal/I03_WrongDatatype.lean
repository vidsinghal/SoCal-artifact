/-
I03 (illegal: `¬ Typable`): a constructor of the wrong datatype at the
bootstrap location.

Purpose. `MkU` is a constructor of `U`, so T-DataConstructor's premise
`(K τ⃗') ∈ Ctors(τ)` fixes `τ = U`. Its premises `Θ(R) = τ_R` and
`typeAt(τ_R, ε) = τ` then ask the bootstrap region's type to be `U`, but
`Θ_{P;b}(R) = Nat`. The destination is the right location; only its type is
wrong.

Listing: generated on its page from `mechanization/examples/programs/I03.program.json` (types `U` = `tU`, `Nat` = `tNat`; constructors `MkU` = `kMkU`, `Z` =
`kZ`, `S` = `kS`; atom `L` = `aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I03`.

Compare legal L01 (`data U = MkU`, `bootstrap (R, L, U)`, the same main): here
`Nat` is declared as well and the bootstrap type is `Nat`.

Classification: illegal, `¬ Typable P b` (T-DataConstructor, premises
`(K τ⃗') ∈ Ctors(τ)`, `Θ(R) = τ_R`, `typeAt(τ_R, ε) = τ`, jointly: they force
`τ_R = U`). Proved at every bootstrap whose type is not `U` (`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I03

namespace SoCal.Examples.Illegal.I03

open SoCal SoCal.Examples

/-- `MkU` belongs to `U` only. -/
theorem inCtors_MkU (τ : Ty) (τs : List Ty) : InCtors decls τ kMkU τs ↔ τ = tU ∧ τs = [] := by
  simp [InCtors, decls, kMkU, kZ, kS, eq_comm]

/-- `Θ_{P;b'}` holds only the bootstrap pair (the program has no `letregion`
and no declarations). -/
theorem theta_eq {b' : Boot} {R : Region} {τ : Ty} (h : programTheta P b' R = some τ) :
    R = b'.R ∧ τ = b'.τ := by
  have := brel_of_programTheta h
  simpa [BRel, P, main, Expr.letregions] using this

/-- Inversion of T-DataConstructor: the constructor's declared type is the
type found at the destination's region and path. -/
theorem datacon_types {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg}
    (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val} (he : J.e = .datacon K l vs) :
    ∃ τ τs τR, InCtors DD τ K τs ∧ Θ l.pos.region = some τR ∧ TypeAt DD τR l.pos.path τ := by
  cases D with
  | tData _ _ _ _ _ _ _ _ _ _ τ τR τs _ _ _ hK hR hτ =>
    cases he
    exact ⟨τ, τs, τR, hK, hR, hτ⟩
  | _ => cases he

/-- `typeAt(τ_R, ε) = τ_R`. -/
theorem typeAt_nil {DD : Decls} {τR τ : Ty} (h : TypeAt DD τR [] τ) : τ = τR := by
  cases h; rfl

/-- No T-Program derivation exists at any bootstrap whose type is not `U`. -/
theorem rejected_all : ∀ b' : Boot, b'.τ ≠ tU → ¬ Typable P b' := by
  intro b' hτ h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  obtain ⟨τ, τs, τR, hK, hR, hat⟩ := datacon_types D rfl
  obtain ⟨rfl, -⟩ := (inCtors_MkU _ _).1 hK
  obtain ⟨-, rfl⟩ := theta_eq hR
  exact hτ (typeAt_nil hat).symm

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b (by decide)

end SoCal.Examples.Illegal.I03
