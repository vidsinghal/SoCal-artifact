/-
I13 (illegal: `¬ Typable P b`): an `advanceField` past a field that has not
been written yet.

Purpose. `letloc L^ρ = advanceField L'^ρ (K,j) beyond τ'@L₀^{ρ.(K,j)}` skips
the `j`-th field, so T-LetLoc-Advance-Field asks that the field's location
`L₀^{ρ.(K,j)}` is in scope (`∈ Σ`) and already written (`∈ U`). This program
is L05 (`BoxField`) with the `advanceField` moved before the write of the `P`
field: at the `letloc`, `L^{R.(MkBox,1)}` is neither bound nor written.

Listing: generated on its page from `mechanization/examples/programs/I13.program.json` (types `P` = `tP`, `Box` = `tBox`; constructors `MkP` = `kMkP`,
`MkBox` = `kMkBox`; atoms `L` = `aL`, `L1` = `aL1`; region `R` = `rR`;
position `R.(MkBox,1)` = `ρF`; variable `p` = `vp`). The program data are generated into `SoCal.Examples.Programs.I13`.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type. The main expression is typed at T-Program's bootstrap components, where
`Σ = ∅` and `U = ∅`, so T-LetLoc-Advance-Field's premises
`L^{R.(MkBox,1)} ∈ Σ` (`hS`, used by the proof) and `L^{R.(MkBox,1)} ∈ U`
(`hU`) both fail.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I13

namespace SoCal.Examples.Illegal.I13

open SoCal SoCal.Examples

/-! ### Inversion of the typing rules the rejection descends through

Each lemma reads the premises of the one rule whose conclusion has the given
subject form. The judgment is a variable, so `cases` needs no unification of
environments. -/

section inv
variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

/-- Inversion of T-LetLoc-Advance-Field, two premises: `L₀^{ρ.(K,j)} ∈ Σ` and
`L₀^{ρ.(K,j)} ∈ U`, the location the annotation `τ'@L₀^{ρ.(K,j)}` names. -/
theorem inv_advField {J : Judg} (D : HasType DD FD Θ J) {l l' : Loc} {K : Con} {j : ℕ} {t' : LTy}
    {e : Expr} (he : J.e = .letloc l (.advField l' K j t') e) :
    t'.loc ∈ J.Sg ∧ t'.loc ∈ J.U := by
  cases D <;> simp at he
  obtain ⟨-, ⟨-, -, -, rfl⟩, -⟩ := he
  exact ⟨by assumption, by assumption⟩

end inv

/-- The position `R.(MkBox,1)` of `Box`'s factored field. -/
def ρF : Pos := ⟨rR, [⟨kMkBox, 1⟩]⟩

/-- The main expression, written with the field position `ρF` (checked by `rfl` against the
generated data). -/
theorem main_eq : main =
    .letloc (Loc.root aL1 rR) (.advField (Loc.root aL rR) kMkBox 1 ⟨tP, ⟨aL, ρF⟩⟩)
      (.letE vp ⟨tP, ⟨aL, ρF⟩⟩ (.datacon kMkP ⟨aL, ρF⟩ [])
        (.datacon kMkBox (Loc.root aL rR) [.var vp])) := rfl

/-- No T-Program derivation exists: the `advanceField` is the main expression's
first form, typed at `Σ = ∅`, and T-LetLoc-Advance-Field asks
`L^{R.(MkBox,1)} ∈ Σ`. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  obtain ⟨hS, -⟩ := inv_advField D rfl
  simp [bootJudg] at hS

end SoCal.Examples.Illegal.I13
