/-
I22 (illegal: `¬ WfDecl`, hence `¬ Typable` at every bootstrap): mutually
recursive datatypes, a cycle of the factoring relation.

Purpose. `⊢data` (def:wfdecl), item 4 (acyclicity), asks that the factoring
relation `▷` (def:packs: `τ ▷ τ'` when a constructor of `τ` has a field of type
`τ' ≠ τ`) be acyclic. Here `A ▷ B` (field of `MkA`) and `B ▷ A` (field of
`MkB`), so `A ▷⁺ A`. Only self-recursion is admitted by SoCal; mutual recursion
is not. (These declarations also have no finite value, but that is not what
rejects them: item 5 only asks for a constructor, and both have one.) T-Program's
premise `⊢data dd⃗` fails.

Listing: generated on its page from `mechanization/examples/programs/I22.program.json` (types `A` = `tA`, `B` = `tB`, `U` = `tU`; constructors `MkA` = `kMkA`,
`MkB` = `kMkB`, `MkU` = `kMkU`; atom `L` = `aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I22`.

Classification: illegal, `¬ WfDecl P.decls` (def:wfdecl item 4), and therefore
`∀ b, ¬ Typable P b` (T-Program premise `⊢data dd⃗`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I22

namespace SoCal.Examples.Illegal.I22

open SoCal SoCal.Examples

theorem packs_AB : Packs P.decls tA tB :=
  ⟨kMkA, [tB], ⟨⟨tA, [(kMkA, [tB])]⟩, by simp [P, decls], rfl, by simp⟩, by simp, by decide⟩

theorem packs_BA : Packs P.decls tB tA :=
  ⟨kMkB, [tA], ⟨⟨tB, [(kMkB, [tA])]⟩, by simp [P, decls], rfl, by simp⟩, by simp, by decide⟩

/-- The cycle `A ▷ B ▷ A`. -/
theorem cycle : Relation.TransGen (Packs P.decls) tA tA :=
  .tail (.single packs_AB) packs_BA

theorem rejected_decls : ¬ WfDecl P.decls := fun h => h.acyclic tA cycle

/-- No T-Program derivation exists at any bootstrap data. -/
theorem rejected : ∀ b : Boot, ¬ Typable P b := fun _ h => rejected_decls h.wfDecl

end SoCal.Examples.Illegal.I22
