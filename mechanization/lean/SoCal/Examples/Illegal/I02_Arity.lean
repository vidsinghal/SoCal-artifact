/-
I02 (illegal: `¬ Typable`, at every bootstrap): a constructor applied to the
wrong number of arguments.

Purpose. `S` declares one field (`data Nat = Z | S Nat`), so T-DataConstructor
asks `n = |v⃗| = |τ⃗'|` with `|τ⃗'| = 1`; the final write `S L^R []` passes no
argument. Everything else is the non-vacuity witness's program `P1`
(L02's program, used by `SoCal.Adequacy.Witness`), which builds `S Z`: the tag advance to `L1^R` and
the write of `Z` there are unchanged, and only the argument vector of the last
write, `[x]` there, is `[]` here. The failure holds at every environment
(`untypable`).

Listing: generated on its page from `mechanization/examples/programs/I02.program.json` (type
`Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; atoms `L` = `aL`, `L1` = `aL1`; region `R` =
`rR`; variable `x` = `vx`). The program data are generated into `SoCal.Examples.Programs.I02`,
independently of the witness; `main_eq` checks that the generated `main` is the template `mainWith`
at `[]`.

Pairs with the witness program `P1` (`main … S L^R [x]`), checked in Lean:
`pairs_with_witness` shows `P1` is this program with the argument vector
`[x]`, at the same bootstrap, and `witness_typable` that `P1` is typable.

Classification: illegal, `¬ Typable P b` (T-DataConstructor, premise
`n = |v⃗| = |τ⃗'|`). Proved for every environment (`untypable`), hence at every
bootstrap (`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I02
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Illegal.I02

open SoCal SoCal.Examples

/-- The witness skeleton, with the argument vector `vs` of the final `S` write. -/
def mainWith (vs : List Val) : Expr :=
  .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS)
    (.letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) [])
      (.datacon kS (Loc.root aL rR) vs))

/-- The generated `main` is the template at the empty argument vector. -/
theorem main_eq : main = mainWith [] := rfl

theorem inCtors_iff (τ : Ty) (K : Con) (τs : List Ty) :
    InCtors decls τ K τs ↔ τ = tNat ∧ ((K = kZ ∧ τs = []) ∨ (K = kS ∧ τs = [tNat])) := by
  simp [InCtors, decls, eq_comm, and_comm]

/-- The witness program `P1` is this program with the argument vector `[x]`,
at the same bootstrap. -/
theorem pairs_with_witness :
    SoCal.Witness.P1 = ⟨decls, [], mainWith [.var vx]⟩ ∧ SoCal.Witness.b1 = b := ⟨rfl, rfl⟩

/-- The paired legal program is typable (from the witness's T-Program
derivation). -/
theorem witness_typable : Typable SoCal.Witness.P1 SoCal.Witness.b1 := by
  obtain ⟨A', N', U', h⟩ := SoCal.Witness.hprog
  exact ⟨A', N', U', _, h⟩

/-- Inversion of T-DataConstructor: the field count matches a declared
constructor entry. -/
theorem datacon_arity {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : Judg}
    (D : HasType DD FD Θ J) {K : Con} {l : Loc} {vs : List Val} (he : J.e = .datacon K l vs) :
    ∃ τ τs, InCtors DD τ K τs ∧ vs.length = τs.length := by
  cases D with
  | tData _ _ _ _ _ _ _ _ _ _ τ _ τs _ _ _ hK _ _ hn =>
    cases he
    exact ⟨τ, τs, hK, hn⟩
  | _ => cases he

/-- `S` applied to no argument is untypable anywhere: its one declared entry
has one field. -/
theorem write_untypable {FD : List FunDecl} {Θ : Theta} {J : Judg} (D : HasType decls FD Θ J)
    (he : J.e = .datacon kS (Loc.root aL rR) []) : False := by
  obtain ⟨τ, τs, hK, hn⟩ := datacon_arity D he
  rw [inCtors_iff] at hK
  rcases hK with ⟨-, ⟨h, -⟩ | ⟨-, rfl⟩⟩
  · exact absurd h (by decide)
  · simp at hn

/-- No judgment types the main expression, at any environments, outputs and
located type. -/
theorem untypable {FD : List FunDecl} {Θ : Theta} {Γ : TEnv} {Sg : LocSet} {C : CEnv}
    {A A' : AEnv} {N U N' U' : LocSet} {t : LTy}
    (D : HasType decls FD Θ ⟨Γ, Sg, C, A, N, U, A', N', U', main, t⟩) : False := by
  cases D with
  | tAdvTags =>
    rename_i D
    cases D with
    | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ => exact write_untypable D₂ rfl

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

end SoCal.Examples.Illegal.I02
