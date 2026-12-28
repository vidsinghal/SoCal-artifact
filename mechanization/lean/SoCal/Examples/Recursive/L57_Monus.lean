/-
L57 (legal source program): `monus`, truncated subtraction on unary numerals.

Purpose. `monus Z y = Z`, `monus (S x) Z = S (copy x)`, `monus (S x) (S y) = monus x y`. The
function cases on both arguments in nested clauses and recurses on both at once; its last clause is a
recursive call in tail position, which writes straight into the caller's output location with no
constructor around it.

Input: `x = S (S (S Z))` and `y = S Z`, built in two local regions. Expected result: `S (S Z)`.

The program is authored once, in `mechanization/examples/programs/L57.program.json`; its Lean data
(`decls`, `main`, `P`, `b` and the symbols) is generated into `SoCal.Examples.Programs.L57`, and the
listing on `mechanization/examples/legal/L57-monus.md` from the same file. This module holds only the
proofs.

Proved, for this input only, by the verified checkers of `SoCal.Examples.Exec` evaluated in the kernel:
- `checked` / `admitted`: `Admitted P b` (bounds: path depth 1 for the typing checker, zero-cursor
  depth 1, names below 5000);
- `run`: exactly 37 steps from `⟨Θ_{P;b}; ε; {L0^R0 ↦ c₀}; main⟩` to `locval(L0^R0)`; the final store
  has 9 events, no address written twice, and its events at `R0` are `resultEvents`; the traversal from
  the zero cursor at `R0.ε` reads `S (S Z)`; the final configuration is well formed;
- `safe`: `thm_type_safety` for this program.

Not proved: termination on other inputs, or `monus` as a function. The bounds and the step count were
first found by evaluating the same checkers and interpreter (a bounded search, which proves nothing);
the theorems below are the kernel's own evaluation of them, with soundness theorems into the
production judgments.
-/
import SoCal.Examples.Programs.L57
import SoCal.Examples.ClaimShapes

namespace SoCal.Examples.Recursive.L57

open SoCal SoCal.Exec SoCal.Examples

/-- The source checks, evaluated by the kernel. -/
theorem checked : Checked P b 1 1 5000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem admitted : Admitted P b := checked.admitted

/-- The events of the final store at the bootstrap region `R0`, in write order. -/
def resultEvents : Store :=
  [(⟨⟨rR0, []⟩, 2⟩, kZ), (⟨⟨rR0, []⟩, 1⟩, kS), (⟨⟨rR0, []⟩, 0⟩, kS)]

/-- The expected result, `S (S Z)`. -/
def expected : RVal := .node kS [.node kS [.node kZ []]]

/-- The run: exactly 37 steps to `locval(L0^R0)`; the final store, the result read back, and the
well-formedness of this final configuration. -/
theorem run : ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
    NSteps P.decls P.funs 37 (programTheta P b) [] (initM b (zc P b 1)) P.main Θf Sf Mf
      (.val (.locval (Loc.root aL0 rR0))) ∧
    Sf.length = 9 ∧ Sf.filter (fun e => e.1.pos.region == rR0) = resultEvents ∧ WriteOnce Sf ∧
    (∃ (c' : Cursor) (D : VWF P.decls Sf ⟨rR0, []⟩ (zc P b 1) tNat c'), D.value = expected) ∧
    Theta.Ext (programTheta P b) Θf ∧
    ∃ τ : Ty, CfgWF P.decls P.funs Θf b Sf Mf (.val (.locval (Loc.root aL0 rR0))) τ :=
  checked.result (by decide +kernel)

/-- `thm_type_safety` for this program. -/
theorem safe :
    ∃ τ : Ty, CfgWF P.decls P.funs (programTheta P b) b [] (initM b (zc P b 1)) P.main τ ∧
      ∀ {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr},
        MultiStep P.decls P.funs (programTheta P b) [] (initM b (zc P b 1)) P.main Θk Sk Mk ek →
        Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
          (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
            Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) :=
  checked.safe

/-! ### The catalog's claims

The claims of `mechanization/examples/programs/L57.claims.json`, in the shapes of
`SoCal.Examples.Claim`, read off `run` and `safe`; `SoCal.Examples.Programs.Claims` (generated)
checks them against the claims file. Admission is `admitted` itself. -/

/-- Claim `L57.execution`: exactly 37 steps to `locval(L0^R0)`; that final store has 9 events and no
address written twice, its events at `R0` are `resultEvents`, and it reads `S (S Z)` (`expected`): the
one final configuration of `run`. -/
theorem claim_execution : Claim.ExecStepsStore P b 37 9 resultEvents expected := by
  obtain ⟨Θf, Sf, Mf, hN, hl, hf, hw, ⟨c', D, hv⟩, -⟩ := run
  exact ⟨zc P b 1, checked.zeroCursor, Θf, Sf, Mf, hN, hl, hf, hw, c', D, hv⟩

/-- Claim `L57.type-safety`: `safe`. -/
theorem claim_type_safety : Claim.TypeSafety P b := ⟨zc P b 1, checked.zeroCursor, safe⟩

end SoCal.Examples.Recursive.L57
