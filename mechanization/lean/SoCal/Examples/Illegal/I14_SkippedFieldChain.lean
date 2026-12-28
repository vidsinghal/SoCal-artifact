/-
I14 (illegal: `¬ Typable P b`): a constructor written without the
`advanceField` chain to its self-recursive tail.

Purpose. T-DataConstructor for `K L^ρ v⃗` with `m` factored fields asks the
field chain `C(L_j) = advanceField L_{j-1} (K,j) beyond τ_j@L^{ρ.(K,j)}` for
`1 ≤ j ≤ m` (`hfac`), and that the allocation environment reads the chain's
end, `A(ρ) = L_m` (`hAentry`). This program is L05 (`BoxField`) with the
`letloc L1^R = advanceField …` dropped: `C` holds only the bootstrap entry
`L^R ↦ start R : Box`, so no `L_1` has an `advanceField` entry.

Listing: generated on its page from `mechanization/examples/programs/I14.program.json` (types `P` = `tP`, `Box` = `tBox`; constructors `MkP` = `kMkP`,
`MkBox` = `kMkBox`; atom `L` = `aL`; region `R` = `rR`; position `R.(MkBox,1)`
= `ρF`; variable `p` = `vp`). The program data are generated into `SoCal.Examples.Programs.I14`.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type. The proof descends T-Let to the `MkBox` write and uses
T-DataConstructor's chain premise at `j = 1` (`hfac`): `C(L_1^R)` would have to
be `advanceField L^R (MkBox,1) beyond P@L^{R.(MkBox,1)}`, while the only entry
of `C` is `L^R ↦ start R : Box`. The premise `A(R) = L_1` (`hAentry`) fails as
well (`A(R) = L`) and is not used.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I14

namespace SoCal.Examples.Illegal.I14

open SoCal SoCal.Examples

/-! ### Inversion of the typing rules the rejection descends through

Each lemma reads the premises of the one rule whose conclusion has the given
subject form. The judgment is a variable, so `cases` needs no unification of
environments. -/

section inv
variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Inversion of T-Let: the two premises, with the bound expression typed at the
annotation and the body at the extended context. -/
theorem inv_let {J : Judg} (D : HasType DD FD Θ J) {x : Var} {t₁ : LTy} {e₁ e₂ : Expr}
    (he : J.e = .letE x t₁ e₁ e₂) :
    ∃ (A' : AEnv) (N' U' : LocSet),
      Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U, A', N', U', e₁, t₁⟩) ∧
      Nonempty (HasType DD FD Θ ⟨Function.update J.Γ x (some t₁), J.Sg ∪ {t₁.loc}, J.C,
        A', N', U', J.A', J.N', J.U', e₂, J.t⟩) := by
  cases D <;> simp at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact ⟨_, _, _, ⟨by assumption⟩, ⟨by assumption⟩⟩

/-- Inversion of T-DataConstructor: `(K τs) ∈ Ctors(τ)`, the located type
`τ@L^ρ`, the destination is no longer pending in the output `N'`, and the
field-chain premises `C(L_j) = advanceField L_{j-1} (K,j) beyond …`. -/
theorem inv_data {J : Judg} (D : HasType DD FD Θ J) {K : Con} {L : Atom} {ρ : Pos} {vs : List Val}
    (he : J.e = .datacon K ⟨L, ρ⟩ vs) :
    ∃ (τ : Ty) (τs : List Ty) (ls : ℕ → Atom), InCtors DD τ K τs ∧ J.t = ⟨τ, ⟨L, ρ⟩⟩ ∧
      (⟨L, ρ⟩ : Loc) ∉ J.N' ∧
      ∀ j, 1 ≤ j → j ≤ numFactored τs τ → ∀ τj, τs[j - 1]? = some τj →
        J.C ⟨ls j, ρ⟩ = some (.advField ⟨ls (j - 1), ρ⟩ K j ⟨τj, ⟨L, ρ.child ⟨K, j⟩⟩⟩) := by
  cases D <;> simp at he
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := he
  exact ⟨_, _, _, by assumption, rfl, by simp, by assumption⟩

end inv

/-- The position `R.(MkBox,1)` of `Box`'s factored field. -/
def ρF : Pos := ⟨rR, [⟨kMkBox, 1⟩]⟩

/-- The main expression, written with the field position `ρF` (checked by `rfl` against the
generated data). -/
theorem main_eq : main =
    .letE vp ⟨tP, ⟨aL, ρF⟩⟩ (.datacon kMkP ⟨aL, ρF⟩ [])
      (.datacon kMkBox (Loc.root aL rR) [.var vp]) := rfl

/-- `MkBox` is declared by `Box` alone, with the one field `P`. -/
theorem inCtors_MkBox {τ : Ty} {τs : List Ty} (h : InCtors decls τ kMkBox τs) :
    τ = tBox ∧ τs = [tP] := by
  simp [InCtors, decls, kMkP, kMkBox] at h
  exact ⟨h.1.symm, h.2⟩

/-- No T-Program derivation exists: `MkBox L^R [p]` needs an `advanceField`
entry of `C` for its one factored field, and `C` has none. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  obtain ⟨_, _, _, -, ⟨D₂⟩⟩ := inv_let D rfl
  obtain ⟨τ, τs, ls, hK, -, -, hfac⟩ :=
    inv_data D₂ (K := kMkBox) (L := aL) (ρ := ⟨rR, []⟩) (vs := [.var vp]) rfl
  obtain ⟨rfl, rfl⟩ := inCtors_MkBox hK
  have h1 := hfac 1 le_rfl (by decide) tP rfl
  simp only [bootJudg, Function.update_apply] at h1
  split_ifs at h1
  simp at h1

end SoCal.Examples.Illegal.I14
