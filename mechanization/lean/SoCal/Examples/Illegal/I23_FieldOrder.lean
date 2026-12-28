/-
I23 (illegal: `¬ WfDecl`, hence `¬ Typable` at every bootstrap): a
self-recursive field placed before a factored one.

Purpose. `⊢data` (def:wfdecl), item 3 (field ordering), asks that within each
constructor the fields factored to another datatype come first (`1..m`) and
the self-recursive fields last (`m+1..n`). The store layout depends on it: a
factored field lives at its own child position `R.π.(K,j)`, and the
self-recursive fields follow the tag in the parent's own region position, in
order. Here `K`'s fields are `T` (self) then `P` (factored), so no boundary
`m` exists. The reordered `data T = K P T` would satisfy item 3. The other
items hold (names distinct, `P` declared, `T ▷ P` only, both inhabited);
T-Program's premise `⊢data dd⃗` fails.

Listing: generated on its page from `mechanization/examples/programs/I23.program.json` (types `T` = `tT`, `P` = `tP`; constructors `K` = `kK`, `E` = `kE`,
`MkP` = `kMkP`; atom `L` = `aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I23`.

Classification: illegal, `¬ WfDecl P.decls` (def:wfdecl item 3), and therefore
`∀ b, ¬ Typable P b` (T-Program premise `⊢data dd⃗`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I23

namespace SoCal.Examples.Illegal.I23

open SoCal SoCal.Examples

def dT : DataDecl := ⟨tT, [(kE, []), (kK, [tT, tP])]⟩

/-- The declarations are `P`'s and `dT` (checked by `rfl` against the generated data). -/
theorem decls_eq : decls = [⟨tP, [(kMkP, [])]⟩, dT] := rfl

/-- No boundary `m ≤ 2` splits `[T, P]` into factored-then-self fields of
`T`: field 1 is `T` itself, so `m = 0`; field 2 is `P ≠ T`, so `m = 2`. -/
theorem no_boundary : ¬ ∃ m ≤ [tT, tP].length,
    (∀ j < m, ∀ h : j < [tT, tP].length, [tT, tP][j] ≠ tT) ∧
    (∀ j, m ≤ j → ∀ h : j < [tT, tP].length, [tT, tP][j] = tT) := by
  rintro ⟨m, hm, h1, h2⟩
  simp only [List.length_cons, List.length_nil] at hm
  rcases Nat.lt_or_ge 0 m with h0 | h0
  · exact h1 0 h0 (by simp) rfl
  · exact absurd (h2 1 (by omega) (by simp)) (by decide)

theorem rejected_decls : ¬ WfDecl P.decls := fun h =>
  no_boundary (h.ordered dT (by simp [P, decls, dT]) kK [tT, tP] (by simp [dT]))

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => rejected_decls h.wfDecl

end SoCal.Examples.Illegal.I23
