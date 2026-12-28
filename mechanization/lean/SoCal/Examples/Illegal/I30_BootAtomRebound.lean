/-
I30 (illegal: `¬ SinglyBound` and `¬ Typable`): the bootstrap atom `L` rebound by
a `letloc` in the main expression.

Purpose. The legal non-vacuity witness (`SoCal.Adequacy.Witness`, program 1)
allocates the field of `S Z` at a fresh atom `L1`:
`letloc L1^R = advanceTags L^R for S in let x : Nat@L1^R = Z L1^R [] in S L^R [x]`.
Here `L1` is replaced by the bootstrap atom `L` itself. This violates
def:singlybound, uniqueness: the binder list `atomBinders(e) ++ … ++ [L_b]`
lists `L` twice. It is also untypable, independently: every `letloc` rule
(T-LetLoc-Start, -Advance-Tags, -Advance-Field, -After) asks the bound atom to
be fresh for the six static environments (`AtomFreshEnvs`), and at T-Program's
bootstrap components `C = {L^R ↦ start R τ_R}` already names `L`. The
untypability proof (`no_letloc_boot_atom`) covers every `letloc` form at any
position of `L`, not just this one; the program is therefore rejected by both
the source hypothesis and T-Program. (Deeper in the term the same holds for
every `letloc` or clause binder of `L`: `C` only grows, so `L ∈ atoms(C)` at every
node of the derivation; this general statement is not proved here.)

Listing: generated on its page from `mechanization/examples/programs/I30.program.json` (types `Nat` = `tNat`; constructors `Z` = `kZ`, `S` = `kS`; variable
`x` = `vx`; atom `L` = `aL`; region `R` = `rR`). The program data are generated into `SoCal.Examples.Programs.I30`.

Classification: illegal, `¬ SinglyBound P.main P.funs b.L b.R`
(def:singlybound, uniqueness) and `¬ Typable P b` (the `letloc` rule's
freshness premise, at T-Program's bootstrap `C`).
-/
import SoCal.Examples.Common
import SoCal.Examples.Programs.I30

namespace SoCal.Examples.Illegal.I30

open SoCal SoCal.Examples

/-- Uniqueness fails: `L` is bound by the `letloc` and is the bootstrap atom. -/
theorem rejected_sb : ¬ SinglyBound P.main P.funs b.L b.R := by
  rintro ⟨h, -⟩
  revert h
  decide

/-- At T-Program's bootstrap components, no `letloc` binding the bootstrap atom
`L` (at any position, by any of the four location expressions) is typable, for
any `Θ`, declarations, functions, outputs and result. -/
theorem no_letloc_boot_atom {DD : Decls} {FD : List FunDecl} {Θ : Theta} {R : Region} {L : Atom}
    {A' : AEnv} {N' U' : LocSet} {ρ : Pos} {le : LocExpr} {e : Expr} {t : LTy} {τR : Ty} :
    HasType DD FD Θ (bootJudg DD Θ R L A' N' U' (.letloc ⟨L, ρ⟩ le e) t τR) → False := by
  intro D
  have hC : L ∈ CEnv.atoms (Function.update (fun _ => none) (Loc.root L R) (some (.start R τR))) :=
    ⟨Loc.root L R, .start R τR, by simp, Or.inl rfl⟩
  unfold bootJudg at D
  cases D <;> exact (by assumption : AtomFreshEnvs L _ _ _ _ _ _).2.2.1 hC

/-- No T-Program derivation exists at `b`. -/
theorem rejected : ¬ Typable P b := by
  intro h
  obtain ⟨τR, A', N', U', t, -, ⟨D⟩⟩ := h.main
  exact no_letloc_boot_atom D

end SoCal.Examples.Illegal.I30
