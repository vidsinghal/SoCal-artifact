/-
I16 (illegal: `¬ Typable P b`): a call with the wrong number of locations.

Purpose. T-App asks a call `f [l⃗] v⃗` to pass one location per argument and
one for the output, `|l⃗| = |v⃗| + 1` (`hlocs`). This program is L09 (`Call`)
with the argument location `L5^{R2}` dropped from the call: one location for
one argument.

Listing: generated on its page from `mechanization/examples/programs/I16.program.json` ((type `U` = `tU`; constructor `MkU` = `kMkU`; atoms `L` = `aL`,
`L1` = `aL1`, `L0` = `aL0`, `L5` = `aL5`; regions `R` = `rR`, `R1` = `rR1`,
`R0` = `rR0`, `R2` = `rR2`; variables `x` = `vx`, `a` = `va`, `f` = `vf`). The program data are generated into `SoCal.Examples.Programs.I16`.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type. The proof descends T-LetRegion, T-LetLoc-Start and T-Let to the call,
where T-App's premise `|l⃗| = |v⃗| + 1` asks `1 = 2`. T-App's output premise
`l⃗[|v⃗|] = L'_out` (`hout`) fails as well (there is no second location) and is
not used.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I16

namespace SoCal.Examples.Illegal.I16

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

/-- Inversion of T-LetLoc-Start: the body premise; the context `Γ`, `Σ`, `U`, the
outputs and the located type are the conclusion's. -/
theorem inv_start {J : Judg} (D : HasType DD FD Θ J) {L : Atom} {R : Region} {τ : Ty} {e : Expr}
    (he : J.e = .letloc (Loc.root L R) (.start R τ) e) :
    ∃ (C : CEnv) (A : AEnv) (N : LocSet),
      Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, C, A, N, J.U, J.A', J.N', J.U', e, J.t⟩) := by
  cases D <;> simp [Loc.root] at he
  obtain ⟨⟨rfl, rfl⟩, ⟨-, rfl⟩, rfl⟩ := he
  exact ⟨_, _, _, ⟨by assumption⟩⟩

/-- Inversion of T-App: `Function(f) = (ts, x⃗, e)`, the location count, the
consistency premise, the output location `L'_out ∈ N`, and the argument
premises. -/
theorem inv_app {J : Judg} (D : HasType DD FD Θ J) {f : Var} {locs : List Loc} {vs : List Val}
    (he : J.e = .app f locs vs) :
    ∃ (ts : Scheme) (xs : List Var) (body : Expr) (lout : Loc),
      FunctionLookup FD f ts xs body ∧ locs.length = vs.length + 1 ∧
      (∀ i κ (hi : i < ts.quant.length) (hκ : κ < ts.quant.length)
        (hi' : i < locs.length) (hκ' : κ < locs.length),
        ts.quant[i].2 = ts.quant[κ].2 → locs[i].pos = locs[κ].pos) ∧
      locs[vs.length]? = some lout ∧ lout ∈ J.N ∧
      ∀ i : Fin vs.length, Nonempty (HasType DD FD Θ ⟨J.Γ, J.Sg, J.C, J.A, J.N, J.U, J.A, J.N, J.U,
        .val (vs[i]), ⟨(ts.args.getD i ts.res).ty, locs.getD i lout⟩⟩) := by
  cases D <;> simp at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  refine ⟨_, _, _, _, by assumption, by assumption, by assumption, by assumption, by assumption,
    fun i => ⟨by rename_i Dargs; exact Dargs i⟩⟩

end inv

/-- No T-Program derivation exists: the call passes one location for one
argument, and T-App asks two. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  obtain ⟨_, _, ⟨D₁⟩, -⟩ := inv_region D rfl
  obtain ⟨C, A, N, ⟨D₂⟩⟩ := inv_start D₁ rfl
  obtain ⟨_, _, _, -, ⟨D₃⟩⟩ := inv_let D₂ rfl
  obtain ⟨-, -, -, -, -, hlocs, -⟩ := inv_app D₃ rfl
  simp at hlocs

end SoCal.Examples.Illegal.I16
