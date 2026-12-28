/-
I10 (illegal: `¬ Typable`, at every bootstrap): a branch whose result is its
own clause binder.

Purpose. T-Pattern's premise `∀ i. L^{R.π} ≠ L'_i^{ρ_i}` forbids a branch's
result location to be one of the clause's own binder locations. Here the `S`
clause binds `z : Nat@L3^R` (the self-recursive field of `S`, placed at the
scrutinee's own position `R.ε`) and its branch returns `z`, whose located type
T-Var reads off `Γ'(z) = Nat@L3^R`: the result location is the binder's own.
The clause is untypable at every environment (`clauseS_untypable`), whatever
the other clause does, so the rejection is attributable to this premise alone.
Everything else is the witness program `P2` (`SoCal.Adequacy.Witness`), whose
`S` branch returns `y` instead of `z`.

Intent. A clause's binder atoms are scoped to the clause's own branch
(def:singlybound, "the clause's own branch"), and D-Case gives the binders
fresh atoms when the clause is selected. The `case` itself is typed at one
located type `τ̂` outside the clause; were `τ̂` a binder's own location, the
result would name an atom out of its scope, and the reduct (the branch with
its binders renamed to fresh atoms) would no longer have the `case`'s located
type. The premise keeps each result at a location that exists outside the
clause, as T-LetLoc-Start's `L'^{R'.π'} ≠ L^R` does for a `letloc` binder. A
branch therefore cannot hand back a field of the scrutinee as the `case`'s
result under the field binder's name.

Listing: generated on its page from `mechanization/examples/programs/I10.program.json` (type `Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; atoms `L` =
`aL`, `L1` = `aL1`, `L3` = `aL3`; region `R` = `rR`; variables `x` = `vx`,
`y` = `vy`, `z` = `vz`). The program data are generated into `SoCal.Examples.Programs.I10`.

Pairs with the witness program `P2` (`… | S (z : Nat@L3^R) -> y`), checked in
Lean: `pairs_with_witness` shows `P2` is this program with the witness's
clause vector, and the two vectors differ only in the `S` branch's body;
`witness_typable` shows `P2` is typable.

Classification: illegal, `¬ Typable P b` (T-Pattern, premise
`L^{R.π} ≠ L'_i^{ρ_i}`, at the `S` clause). Proved for every environment
(`untypable`), hence at every bootstrap (`rejected_all`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I10
import SoCal.Adequacy.Witness

namespace SoCal.Examples.Illegal.I10

open SoCal SoCal.Examples

def ρ0 : Pos := ⟨rR, []⟩

/-- The witness skeleton, with the clause vector `ps` of the final `case`. -/
def mainWith (ps : List Pat) : Expr :=
  .letloc (Loc.root aL1 rR) (.advTags (Loc.root aL rR) kS)
    (.letE vx ⟨tNat, Loc.root aL1 rR⟩ (.datacon kZ (Loc.root aL1 rR) [])
      (.letE vy ⟨tNat, Loc.root aL rR⟩ (.datacon kS (Loc.root aL rR) [.var vx])
        (.case (.var vy) ps)))

/-- The `S` clause, with branch body `e`. -/
def clauseSWith (e : Expr) : Pat := .mk kS [(vz, ⟨tNat, ⟨aL3, ρ0⟩⟩)] e

/-- The `S` clause is `clauseSWith` at the body `z` (checked by `rfl`). -/
theorem clauseS_eq : clauseS = clauseSWith (.val (.var vz)) := rfl

/-- The main expression is the witness skeleton `mainWith` at `pats` (checked by `rfl`). -/
theorem main_eq : main = mainWith pats := rfl

/-- The witness program `P2` is this program with the witness's clause
vector, which differs from this one only in the `S` branch's body (`y` for
`z`); same bootstrap. -/
theorem pairs_with_witness :
    SoCal.Witness.P2 = ⟨decls, [], mainWith SoCal.Witness.pats2⟩ ∧
      SoCal.Witness.pats2 = [.mk kZ [] (.val (.var vy)), clauseSWith (.val (.var vy))] ∧
      SoCal.Witness.b1 = b :=
  ⟨rfl, rfl, rfl⟩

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

/-- The `S` clause is untypable at every scrutinee type, environment, output
triple and located type: its branch's located type is `z`'s, `Nat@L3^R`, which
T-Pattern's premise `L^{R.π} ≠ L'_i^{ρ_i}` excludes. -/
theorem clauseS_untypable {DD : Decls} {FD : List FunDecl} {Θ : Theta} {J : PJudg}
    (D : PatType DD FD Θ J) (hp : J.pat = clauseS) : False := by
  cases D with
  | tPat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres D =>
    cases hp
    have h := var_inv D rfl
    simp [TEnv.extend] at h
    exact hres _ (List.mem_singleton_self _) (by rw [← h])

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
      | tLet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₂ =>
        cases D₂ with
        | tCase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dpat =>
          exact clauseS_untypable (Dpat ⟨1, by simp [pats]⟩) rfl

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected_all : ∀ b : Boot, ¬ Typable P b := by
  intro b h
  obtain ⟨_, _, _, _, _, _, ⟨D⟩⟩ := h.main
  exact untypable D

/-- No T-Program derivation exists at `b`, for any output triple and located
type. -/
theorem rejected : ¬ Typable P b := rejected_all b

end SoCal.Examples.Illegal.I10
