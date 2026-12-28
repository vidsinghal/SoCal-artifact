/-
I12 (illegal: `¬ Typable P b`): a `letregion` whose result stands in the region
it binds.

Purpose. T-LetRegion asks `R ≠ R'` of the result `τ@L'^{R'.π'}` of
`letregion R : τ in e`: a value located in the bound region may not escape it.
Here the inner `letregion R2 : U` builds `MkU` at `L5^{R2}` and returns it
(`q`), and the outer `let y : U@L5^{R2}` receives that value, so the
`letregion`'s result is `U@L5^{R2}`, in `R2`. The outer `let` then writes the
bootstrap location, as in L08.

Listing: generated on its page from `mechanization/examples/programs/I12.program.json` (type `U` = `tU`; constructor `MkU` = `kMkU`; atoms `L` = `aL`, `L5` =
`aL5`; regions `R` = `rR`, `R2` = `rR2`; variables `q` = `vq`, `y` = `vy`). The program data are generated into `SoCal.Examples.Programs.I12`.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type. The proof uses T-Let (the bound expression is typed at the annotation
`U@L5^{R2}`) and T-LetRegion's premise `R ≠ R'` (`hne`), which asks
`R2 ≠ R2`. A second premise also fails and is not used by the proof:
T-LetLoc-Start asks that the result location is not the location it binds
(`hres`, `U@L5^{R2}` is `L5^{R2}`'s). With `U` having no fields every location
of `R2` is `R2.ε`, bound by a `letloc` or a clause binder whose `hres`-premise
forbids returning it. (I40 exhibits a T-LetRegion instance in which `R ≠ R'`
is the only failing premise: its result is a factored field of the bound
region.) T-LetRegion reads the body at `Θ[R2 ↦ U]` with
`R2 ∉ dom Θ` and masks the outputs; the proof reads neither.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I12

namespace SoCal.Examples.Illegal.I12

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

/-- Inversion of T-LetRegion: the body premise at the extended environment
`Θ[R ↦ τ]`, the domain premise `Θ R = none` and `R ≠ R'` (the result's region
is not the bound region). The body's output allocation environment and
consumable set are the unmasked `A''` and `U'`, stated existentially, since
T-LetRegion masks them in its conclusion. -/
theorem inv_region {J : Judg} (D : HasType DD FD Θ J) {R : Region} {τ : Ty} {e : Expr}
    (he : J.e = .letregion R τ e) :
    ∃ (A'' : AEnv) (U' : LocSet),
      Nonempty (HasType DD FD (Function.update Θ R (some τ)) ⟨J.Γ, J.Sg, J.C,
        J.A.insertUnstarted R, J.N, J.U, A'', J.N', U', e, J.t⟩) ∧
      Θ R = none ∧ R ≠ J.t.loc.pos.region := by
  cases D <;> simp at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  exact ⟨_, _, ⟨by assumption⟩, by assumption, by assumption⟩

end inv

/-- No T-Program derivation exists: T-Let types `inner` at `U@L5^{R2}`, and
T-LetRegion asks the result's region `R2` to differ from the bound `R2`. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  obtain ⟨_, _, _, ⟨D₁⟩, -⟩ := inv_let D rfl
  obtain ⟨_, _, -, -, hne⟩ := inv_region D₁ rfl
  exact hne rfl

end SoCal.Examples.Illegal.I12
