/-
I07 (illegal: `¬ Typable`, at every bootstrap): two clauses for one
constructor.

Purpose. T-Case asks the clauses' constructors to be pairwise distinct,
`∀ i ≠ i'. K_i ≠ K_{i'}`, so that exactly one clause matches any scrutinee
value. Here a second `Z` clause is appended to the witness program `P2`'s
exhaustive `case` (`SoCal.Adequacy.Witness`). Of T-Case's two clause-vector
premises, only distinctness fails: coverage holds (`covered`), since `Z` and
`S` both have clauses. (With the clause vector `Z -> y | Z -> y` both would
fail; the third clause is added to the witness's vector so that only
distinctness does.) The failure holds at every environment
(`case_untypable`), whatever the clause premises.

Listing: generated on its page from `mechanization/examples/programs/I07.program.json` (type `Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; atoms `L` =
`aL`, `L1` = `aL1`, `L3` = `aL3`; region `R` = `rR`; variables `x` = `vx`,
`y` = `vy`, `z` = `vz`). The program data are generated into `SoCal.Examples.Programs.I07`.

Pairs with the witness program `P2`, checked in Lean: `pairs_with_witness`
shows `P2` is this program with the clause vector `pats2` (and `pats` is
`pats2` followed by the second `Z` clause), at the same bootstrap, and
`witness_typable` that `P2` is typable.

Classification: illegal, `¬ Typable P b` (T-Case, distinct-constructors
premise). Proved for every environment (`untypable`), hence at every bootstrap
(`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I07
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Illegal.I07

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

/-- The witness skeleton, with the clause vector `ps` of the final `case`. -/
def mainWith (ps : List Pat) : Expr :=
  .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS)
    (.letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) [])
      (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx])
        (.case (.var vy) ps)))

/-- The main expression is the witness skeleton `mainWith` at `pats` (checked by `rfl`). -/
theorem main_eq : main = mainWith pats := rfl

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, decls, eq_comm, and_comm]

/-- The witness program `P2` is this program with the witness's clause vector,
which is this program's without its last (second `Z`) clause; same bootstrap. -/
theorem pairs_with_witness :
    SoCal.Witness.P2 = ⟨decls, [], mainWith SoCal.Witness.pats2⟩ ∧
      pats = SoCal.Witness.pats2 ++ [.mk kZ [] (.val (.var vy))] ∧ SoCal.Witness.b1 = b :=
  ⟨rfl, rfl, rfl⟩

/-- The paired legal program is typable (from the witness's T-Program
derivation). -/
theorem witness_typable : Typable SoCal.Witness.P2 SoCal.Witness.b1 := by
  obtain ⟨A', N', U', h⟩ := SoCal.Witness.hprog2
  exact ⟨A', N', U', _, h⟩

/-- The distinct-constructors premise fails: `Z` has two clauses. -/
theorem not_distinct : ¬ (pats.map Pat.con).Nodup := by decide

/-- The coverage premise holds: every constructor of `Nat` has a clause. -/
theorem covered : ∀ K' τs', InCtors decls tNat K' τs' → ∃ p ∈ pats, p.con = K' := by
  intro K' τs' h
  rw [inCtors_iff] at h
  rcases h with ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
  · exact ⟨_, List.mem_cons_self .., rfl⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩

/-- The `case` is untypable at every environment, output triple and located
type. -/
theorem case_untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', .case (.var vy) pats, t⟩) : False := by
  cases D with
  | tCase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd => exact not_distinct hd

/-- No judgment types the main expression, at any environments, outputs and
located type. -/
theorem untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet}
    {C : CEnv} {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType DD FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) : False := by
  cases D with
  | tAdvTags =>
    rename_i D
    cases D with
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ =>
      cases D₂ with
      | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ => exact case_untypable D₂

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

end SoCal.Examples.Illegal.I07
