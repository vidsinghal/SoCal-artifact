/-
I08 (illegal: `¬ Typable`, at every bootstrap): a `case` with no clauses.

Purpose. `case y of {}` over `y : Nat`. T-Case's coverage premise
`∀ (K' τ⃗') ∈ Ctors(τ''). ∃ i. K_i = K'` fails at `Z` (and at `S`): `Nat`
declares constructors, as item 5 of `⊢data` (inhabitation) requires of every
declared type. Were the premise met at `n = 0`, the clause premises would be
vacuous and T-Case would conclude at any output triple and located type; the
document's clause-completeness (def:clause-complete) is the condition that no
such node occurs, and for a scrutinee type with a constructor coverage itself
excludes it, which is what this example exercises. (Clause-completeness is not
a premise of T-Case or T-Program; the rejection here is by coverage alone.)
Everything else is the witness program `P2` (`SoCal.Adequacy.Witness`) with its
clause vector emptied. The failure holds at every environment where
`y : Nat@…` (`case_untypable`).

Listing: generated on its page from `mechanization/examples/programs/I08.program.json` (type `Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; atoms `L` =
`aL`, `L1` = `aL1`; region `R` = `rR`; variables `x` = `vx`, `y` = `vy`). The program data are generated into `SoCal.Examples.Programs.I08`.

Pairs with the witness program `P2` (`case y of Z -> y | S (z : Nat@L3^R) -> y`),
checked in Lean: `pairs_with_witness` shows `P2` is this program with the
witness's clause vector, at the same bootstrap, and `witness_typable` that
`P2` is typable.

Classification: illegal, `¬ Typable P b` (T-Case, coverage premise, at
`K' = Z`). Proved for every environment (`untypable`), hence at every bootstrap
(`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I08
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Illegal.I08

open SoCal SoCal.Examples

/-- The witness skeleton, with the clause vector `ps` of the final `case`. -/
def mainWith (ps : List Pat) : Expr :=
  .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS)
    (.letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) [])
      (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx])
        (.case (.var vy) ps)))

/-- The main expression is the witness skeleton `mainWith` at the empty clause list (checked by
`rfl`). -/
theorem main_eq : main = mainWith [] := rfl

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

/-- The coverage premise fails at the empty clause vector: `Z` is a
constructor of `Nat`. -/
theorem not_covered : ¬ ∀ K' τs', InCtors decls tNat K' τs' → ∃ p ∈ ([] : List Pat), p.con = K' := by
  intro h
  obtain ⟨p, hp, -⟩ := h kZ [] ((inCtors_iff _ _ _).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
  simp at hp

/-- The empty `case` is untypable at every environment where `y` is a `Nat`, at
any outputs and located type. -/
theorem case_untypable {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A' : AEnv} {N U N' U' : LocSet} {t : LTy} {l : Loc}
    (hy : Γ vy = some ⟨tNat, l⟩)
    (D : HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .case (.var vy) [], t⟩) : False := by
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

end SoCal.Examples.Illegal.I08
