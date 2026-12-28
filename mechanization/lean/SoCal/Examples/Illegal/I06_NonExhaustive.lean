/-
I06 (illegal: `¬ Typable`, at every bootstrap): a non-exhaustive `case`.

Purpose. T-Case asks every constructor of the scrutinee's type to have a
clause: `∀ (K' τ⃗') ∈ Ctors(τ''). ∃ i. K_i = K'`. The scrutinee `y` is a `Nat`,
built as `S Z`, and the `case` has only the `Z` clause, so `S` is uncovered.
Everything else is the non-vacuity witness's program `P2`
(`SoCal.Adequacy.Witness`): the same declarations, bootstrap, construction of
`S Z`, and `Z` clause; its `S` clause is dropped. The failure holds at every
environment where `y : Nat@…` (`case_untypable`).

Listing: generated from `mechanization/examples/programs/I06.program.json` on
`mechanization/examples/illegal/I06-NonExhaustive.md` (type `Nat` = `tNat`; constructors `Z` = `kZ`,
`S` = `kS`; atoms `L` = `aL`, `L1` = `aL1`; region `R` = `rR`; variables `x` = `vx`, `y` = `vy`). The
program data (`decls`, the clause vector `pats`, `main`, `P`, `b` and the symbols) is generated into
`SoCal.Examples.Programs.I06`; `main_eq` checks that `main` is the skeleton `mainWith` at `pats`.

Pairs with the witness program `P2` (`case y of Z -> y | S (z : Nat@L3^R) -> y`),
checked in Lean: `pairs_with_witness` shows `P2` is this program with the
witness's clause vector, at the same bootstrap, and `witness_typable` that
`P2` is typable.

Classification: illegal, `¬ Typable P b` (T-Case, coverage premise, at
`K' = S`). Proved for every environment (`untypable`), hence at every
bootstrap (`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Adequacy.Witness
import SoCal.Examples.Programs.I06

namespace SoCal.Examples.Illegal.I06

open SoCal SoCal.Examples

/-- The witness skeleton, with the clause vector `ps` of the final `case`. -/
def mainWith (ps : List Pat) : Expr :=
  .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS)
    (.letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) [])
      (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx])
        (.case (.var vy) ps)))

/-- The generated `main` is the skeleton at its clause vector. -/
theorem main_eq : main = mainWith pats := rfl

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, decls, eq_comm, and_comm]

/-- The witness program `P2` is this program with the witness's clause vector,
at the same bootstrap. -/
theorem pairs_with_witness :
    SoCal.Witness.P2 = ⟨decls, [], mainWith SoCal.Witness.pats2⟩ ∧ SoCal.Witness.b1 = b :=
  ⟨rfl, rfl⟩

/-- The paired legal program is typable (from the witness's T-Program
derivation). -/
theorem witness_typable : Typable SoCal.Witness.P2 SoCal.Witness.b1 := by
  obtain ⟨A', N', U', h⟩ := SoCal.Witness.hprog2
  exact ⟨A', N', U', _, h⟩

/-- Inversion of T-Var: a variable is typed at the located type `Γ` gives it. -/
theorem var_inv {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg} (D : HasType DD FD Θ J)
    {x : Var} (he : J.e = .val (.var x)) : J.Γ x = some J.t := by
  cases D <;> cases he
  assumption

/-- The coverage premise fails: `S` is a constructor of `Nat` with no clause. -/
theorem not_covered : ¬ ∀ K' τs', InCtors decls tNat K' τs' → ∃ p ∈ pats, p.con = K' := by
  intro h
  obtain ⟨p, hp, hc⟩ := h kS [tNat] ((inCtors_iff _ _ _).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  simp [pats] at hp
  subst hp
  exact absurd hc (by decide)

/-- The `case` is untypable at every environment where `y` is a `Nat`, at any
outputs and located type. -/
theorem case_untypable {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A' : AEnv} {N U N' U' : LocSet} {t : LTy} {l : Loc}
    (hy : Γ vy = some ⟨tNat, l⟩)
    (D : HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .case (.var vy) pats, t⟩) : False := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dv _ hcover =>
    have hΓ := var_inv Dv rfl
    simp only [hy] at hΓ
    cases hΓ
    exact not_covered hcover

/-- No judgment types the main expression, at any environments, outputs and
located type: the second `let` binds `y : Nat@L^R` for the `case`. -/
theorem untypable {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) : False := by
  cases D with
  | tAdvTags =>
    rename_i D
    cases D with
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ =>
      cases D₂ with
      | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ =>
        exact case_untypable (l := Loc.root aL rR) (by simp) D₂

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

end SoCal.Examples.Illegal.I06
