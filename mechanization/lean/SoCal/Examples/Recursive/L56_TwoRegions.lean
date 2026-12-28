/-
L56 (legal source program): `add (sumTree t) (size t)`, results in two caller-provided regions.

Purpose. The main expression opens two local `Nat` regions, has `sumTree` write into the
first and `size` into the second, both reading the same input tree, and adds the two
results into the bootstrap location.

Intended function (informal): the payload sum plus the node count. Input: `Node 2 (Node 0
Leaf (Node 1 Leaf Leaf)) (Node 3 Leaf Leaf)`, four nodes, asymmetric. Expected result:
`10`.

Proved, for this input only:
- `admitted`: `Admitted P b`. The source-program requirements are proved in Lean, by the
  checkers of `SoCal.Examples.Exec` evaluated in the kernel (`checked`).
- `run`: a run of exactly 397 steps from `⟨Θ_{P;b}; ε; {L0^R0 ↦ c₀}; main⟩` to
  `locval(L0^R0)`. Its final store has 76 events, no address written twice, and
  the 11 events at `R0` are `resultEvents`; the traversal from the zero cursor at `R0.ε` reads the
  expected result; and this final configuration is well formed.
- `safe`: `thm_type_safety` for this program (one datatype `τ` for the initial configuration
  and every configuration reached from it).
- `expected_eq`: the expected result is the Lean reference function's value on the input
  (a check of the expected value; no proof about the program uses it).

Not proved: that every run of the program terminates, or its behaviour on other inputs.

The program is authored once, in `mechanization/examples/programs/L56.program.json`; its Lean data
(`decls`, `main`, `P`, `b`, the symbols) and its listing `listing` are generated into
`SoCal.Examples.Programs.L56`, and the listing on `mechanization/examples/legal/L56-two-regions.md`
from the same file. A `#guard` checks at build time that `P` and `b` print as `listing`, and
`main_builds_input` that the main expression builds `input`, `uses_lib` that its datatypes and
functions are `Lib`'s.
-/
import SoCal.Examples.Recursive.Lib
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L56

namespace SoCal.Examples.Recursive.L56

open SoCal SoCal.Exec SoCal.Examples SoCal.Examples.Recursive

/-- The input. -/
def input : NTree := .node 2 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 3 .leaf .leaf)

/-- The main expression builds `input` in a local region (the builder of `Lib`), then writes the
result at `L0^R0`. -/
theorem main_builds_input : main = mainTwoRegions fSumTree fSize fAdd (.tree input) := rfl

/-- The datatypes and functions are `Lib`'s, which the other recursive examples share. -/
theorem uses_lib : P.decls = [dNat, dTree] ∧ P.funs = [copyNat, add, sumTree, size] := ⟨rfl, rfl⟩

/-- The expected result. -/
def expected : ℕ := 10

theorem expected_eq : expected = input.sum + input.size := by decide

/-- The source checks, evaluated by the kernel. -/
theorem checked : Checked P b 2 3 5000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem admitted : Admitted P b := checked.admitted

/-- The events of the final store at the bootstrap region `R0`, in write order. -/
def resultEvents : Store :=
  [ev [] 10 kZ, ev [] 9 kS, ev [] 8 kS, ev [] 7 kS, ev [] 6 kS, ev [] 5 kS, ev [] 4 kS,
   ev [] 3 kS, ev [] 2 kS, ev [] 1 kS, ev [] 0 kS]

/-- The run: exactly 397 steps to `locval(L0^R0)`; the final store, the result read back, and
the well-formedness of this final configuration. -/
theorem run : ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
    NSteps P.decls P.funs 397 (programTheta P b) [] (initM b (zc P b 3)) P.main Θf Sf Mf
      (.val (.locval (rt 0 0))) ∧
    Sf.length = 76 ∧ Sf.filter (fun e => e.1.pos.region == R 0) = resultEvents ∧ WriteOnce Sf ∧
    (∃ (c' : Cursor) (D : VWF P.decls Sf ⟨R 0, []⟩ (zc P b 3) tNat c'),
      D.value = natV expected) ∧
    Theta.Ext (programTheta P b) Θf ∧
    ∃ τ : Ty, CfgWF P.decls P.funs Θf b Sf Mf (.val (.locval (rt 0 0))) τ :=
  checked.result (by decide +kernel)

/-- `thm_type_safety` for this program: for one datatype `τ`, the initial configuration is well
formed at `τ`, and every configuration reached from it extends `Θ_{P;b}`, is well formed at
`τ`, and is a value or steps. -/
theorem safe :
    ∃ τ : Ty, CfgWF P.decls P.funs (programTheta P b) b [] (initM b (zc P b 3)) P.main τ ∧
      ∀ {Θk : Theta} {Sk : Store} {Mk : MEnv} {ek : Expr},
        MultiStep P.decls P.funs (programTheta P b) [] (initM b (zc P b 3)) P.main Θk Sk Mk ek →
        Theta.Ext (programTheta P b) Θk ∧ CfgWF P.decls P.funs Θk b Sk Mk ek τ ∧
          (ek.IsVal ∨ ∃ (Θk₁ : Theta) (Sk₁ : Store) (Mk₁ : MEnv) (ek₁ : Expr),
            Theta.Ext Θk Θk₁ ∧ Nonempty (Step P.decls P.funs Θk Sk Mk ek Θk₁ Sk₁ Mk₁ ek₁)) :=
  checked.safe

#guard Pretty.program names P b == "\n".intercalate listing

/-! ### The catalog's claims

The claims of `mechanization/examples/programs/L56.claims.json`, in the shapes of
`SoCal.Examples.Claim`, read off `run` and `safe`; `SoCal.Examples.Programs.Claims` (generated)
checks them against the claims file. Admission is `admitted` itself. -/

/-- Claim `L56.execution`: exactly 397 steps to `locval(L0^R0)`; that final store has 76 events and no
address written twice, its events at `R0` are `resultEvents`, and it reads `natV expected`: the one
final configuration of `run`. -/
theorem claim_execution : Claim.ExecStepsStore P b 397 76 resultEvents (natV expected) := by
  obtain ⟨Θf, Sf, Mf, hN, hl, hf, hw, ⟨c', D, hv⟩, -⟩ := run
  exact ⟨zc P b 3, checked.zeroCursor, Θf, Sf, Mf, hN, hl, hf, hw, c', D, hv⟩

/-- Claim `L56.type-safety`: `safe`. -/
theorem claim_type_safety : Claim.TypeSafety P b := ⟨zc P b 3, checked.zeroCursor, safe⟩

end SoCal.Examples.Recursive.L56
