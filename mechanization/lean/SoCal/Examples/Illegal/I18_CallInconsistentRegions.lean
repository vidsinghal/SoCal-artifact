/-
I18 (illegal: `¬ Typable P b`): a call that instantiates two locations of one
quantified region at different positions.

Purpose. T-App asks the call's locations to be consistent with the scheme's
regions: where the scheme quantifies two locations in one region, the call
passes two locations at one position (`hcons`). This program is L10
(`AliasArgs`) with exactly one change: the call's second location `L5^R2`
becomes `L^R`, so `g`'s `L1^R1` and `L2^R1` (both in `R1`) are instantiated at
`R2.ε` and `R.ε`. Declarations, `g`'s scheme and body, the bootstrap and the
rest of the main expression (including the arguments `[a, a]`) are L10's.

Listing: generated on its page from `mechanization/examples/programs/I18.program.json` (L10's names: type `U` = `tU`; constructor `MkU` = `kMkU`; atoms `L` =
`aL`, `L0` = `aL0`, `L1` = `aL1`, `L2` = `aL2`, `L5` = `aL5`; regions `R` =
`rR`, `R0` = `rR0`, `R1` = `rR1`, `R2` = `rR2`; variables `g` = `vf`, `x` =
`vx`, `y` = `vy`, `a` = `va`). The program data are generated into `SoCal.Examples.Programs.I18`.

Diff from L10: `mainApp`'s location list `[L5^R2, L5^R2, L^R]` becomes
`[L5^R2, L^R, L^R]`; nothing else changes.

Classification: illegal, `¬ Typable P b`, for every output triple and located
type. The proof descends T-LetRegion, T-LetLoc-Start and T-Let to the call;
`Function(g)` is `g`'s declaration (`lookup_eq`), and T-App's consistency
premise at the quantified locations `0` and `1` (both in `R1`) asks
`R2.ε = R.ε`. A second premise also fails and is not used: T-App's argument
premise for the second argument asks `a` at `U@L^R` (T-Var:
`Γ(a) = U@L^R`), while `Γ(a) = U@L5^R2`.
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I18

namespace SoCal.Examples.Illegal.I18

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

/-- `g`'s name: the program file's `g` is generated as `vg` (as in L10); `vf` is the name the
statements use. -/
def vf : Var := vg

/-- `Function(g)` in `P.funs` is `g`'s declaration. -/
theorem lookup_eq {ts : Scheme} {xs : List Var} {body : Expr}
    (h : FunctionLookup P.funs vf ts xs body) : ts = fd.scheme := by
  obtain ⟨fd', hfd, -, rfl, -⟩ := h
  simp [P] at hfd
  subst hfd
  rfl

/-- No T-Program derivation exists: `L1` and `L2` share `R1`, and the call
passes them at `R2.ε` and `R.ε`. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  obtain ⟨_, _, ⟨D₁⟩, -⟩ := inv_region D rfl
  obtain ⟨_, _, _, ⟨D₂⟩⟩ := inv_start D₁ rfl
  obtain ⟨_, _, _, -, ⟨D₃⟩⟩ := inv_let D₂ rfl
  obtain ⟨ts, xs, body, lout, hfun, -, hcons, -⟩ := inv_app D₃ rfl
  obtain rfl := lookup_eq hfun
  have hpos := hcons 0 1 (by simp [fd, scheme]) (by simp [fd, scheme]) (by simp) (by simp)
    (by simp [fd, scheme])
  simp [Loc.root, rR2, rR] at hpos

end SoCal.Examples.Illegal.I18
