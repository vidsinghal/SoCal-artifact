/-
I11 (illegal: `¬ Typable P b`): a `start` whose annotation disagrees with the
type of its region.

Purpose. This program is L08 (`LetRegion`) with the `letregion` annotation
changed from `U` to `P` (the datatype `P = MkP` is declared for it), the `start`
annotation left at `U`. T-LetRegion's annotation and result type are
independent (`HasType.tRegion` has no premise `t.ty = τ`), so the mismatch
between the annotation `P` and the result type `U` of `MkU L^R []` is allowed.
I11 is rejected for another reason: T-LetRegion reads its body at
`Θ[R2 ↦ P]`, so `Θ(R2) = P` inside the body, while `start R2 : U` asks
T-LetLoc-Start's premise `Θ(R2) = U` (`hτ` of `HasType.tStart`). `B(P; b)` has
no `letregion` family, so `R2 ∉ dom Θ_{P;b}`, and the annotation enters `Θ`
only in the body.

Listing: generated on its page from `mechanization/examples/programs/I11.program.json` (types `U` = `tU`, `P` = `tP`; constructors `MkU` = `kMkU`, `MkP` =
`kMkP`; atoms `L` = `aL`, `L5` = `aL5`; regions `R` = `rR`, `R2` = `rR2`;
variable `q` = `vq`). The program data are generated into `SoCal.Examples.Programs.I11`.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type. The proof descends T-LetRegion to T-LetLoc-Start and uses its premise
`Θ(R2) = U` (`hτ`) against `Θ_{P;b}[R2 ↦ P](R2) = P` (`start_theta_mismatch`). The
result type `U` differing from the annotation `P` is not used, and is not an
error: no premise of T-LetRegion relates the two.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I11

namespace SoCal.Examples.Illegal.I11

open SoCal SoCal.Examples

/-! ### Inversion of the typing rules the rejection descends through

Each lemma reads the premises of the one rule whose conclusion has the given
subject form. The judgment is a variable, so `cases` needs no unification of
environments. -/

section inv
variable {DD : Decls} {FD : List FunDecl} {Θ : Theta}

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

/-- Inversion of T-LetLoc-Start: the premise `Θ R = some τ` (`hτ`, the region's
type is the `start` annotation). -/
theorem inv_start {J : Judg} (D : HasType DD FD Θ J) {L : Atom} {R : Region} {τ : Ty} {e : Expr}
    (he : J.e = .letloc (Loc.root L R) (.start R τ) e) :
    Θ R = some τ := by
  cases D <;> simp [Loc.root] at he
  obtain ⟨⟨rfl, rfl⟩, ⟨-, rfl, rfl⟩, rfl⟩ := he
  assumption

end inv

/-- `B(P; b)` is the bootstrap pair only: `P` declares no functions, and a
`letregion` annotation is not a pair of `B(P; b)`; in particular `(R2, P)` is not
in `B(P; b)`. -/
theorem brel_iff {R : Region} {τ : Ty} :
    BRel P b R τ ↔ R = rR ∧ τ = tU := by
  simp [BRel, P, main, b]

theorem hcons : ConsistentAnnotations P b := by
  intro R τ₁ τ₂ h₁ h₂
  obtain ⟨rfl, rfl⟩ := brel_iff.1 h₁
  obtain ⟨-, rfl⟩ := brel_iff.1 h₂
  rfl

/-- `R2 ∉ dom Θ_{P;b}` (T-LetRegion's premise `hdom`), and at whatever `Θ` the
`letregion` is typed, its body is read at `Θ[R2 ↦ P]`, where T-LetLoc-Start's
premise `Θ(R2) = U` for `start R2 : U` fails.

`Θ_{P;b}` has no `letregion` family, so `Θ_{P;b}(R2)` is undefined; the
mismatch sits in the body's environment `Θ[R2 ↦ P]`, which T-LetRegion builds
from the annotation. -/
theorem start_theta_mismatch :
    programTheta P b rR2 = none ∧ ∀ Θ : Theta, Function.update Θ rR2 (some tP) rR2 ≠ some tU := by
  refine ⟨?_, fun Θ => by simp [tP, tU]⟩
  cases h : programTheta P b rR2 with
  | none => rfl
  | some τ =>
    have := (brel_iff.1 (brel_of_programTheta h)).1
    exact absurd this (by decide)

/-- No T-Program derivation exists: T-LetRegion reads its body at
`Θ_{P;b}[R2 ↦ P]`, where T-LetLoc-Start's premise `Θ(R2) = U` (`hτ`) fails
(`start_theta_mismatch`). The annotation `P` differing from the result type `U`
is not used (T-LetRegion allows it). -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  obtain ⟨_, _, ⟨D₁⟩, -⟩ := inv_region D rfl
  exact start_theta_mismatch.2 _ (inv_start D₁ rfl)

end SoCal.Examples.Illegal.I11
