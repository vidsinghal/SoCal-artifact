/-
L32 (legal source program): `mirrorInc`, a mirror that also adds one to every payload.

Purpose. `mirrorInc` combines L27 and L31 in one pass: the payload through `inc`, the
subtrees swapped; the output node is written in the fully factored layout: the payload at
the output's `(Node,1)` position, then `advanceField` past it, `advanceTags` for `Node`,
the left subtree by a recursive call, `after` the left subtree, the right subtree by a
second recursive call, and the `Node` tag last.

Intended function (informal): mirror the tree and add one to every payload. Input: `Node 0
(Node 1 Leaf Leaf) Leaf`, two nodes, the root's right subtree empty. Expected result:
`Node 1 Leaf (Node 2 Leaf Leaf)`.

Proved, for this input only:
- `admitted`: `Admitted P b`. The source-program requirements are proved in Lean, by the
  checkers of `SoCal.Examples.Exec` evaluated in the kernel (`checked`).
- `run`: a run of exactly 71 steps from `⟨Θ_{P;b}; ε; {L0^R0 ↦ c₀}; main⟩` to
  `locval(L0^R0)`. Its final store has 18 events, no address written twice, and
  the 10 events at `R0` are `resultEvents`; the traversal from the zero cursor at `R0.ε` reads the
  expected result; and this final configuration is well formed.
- `safe`: `thm_type_safety` for this program (one datatype `τ` for the initial configuration
  and every configuration reached from it).
- `expected_eq`: the expected result is the Lean reference function's value on the input
  (a check of the expected value; no proof about the program uses it).

Not proved: that every run of the program terminates, or its behaviour on other inputs.

The program is authored once, in `mechanization/examples/programs/L32.program.json`; its Lean data
(`decls`, `main`, `P`, `b`, the symbols other than `Lib`'s) and its listing `listing` are generated
into `SoCal.Examples.Programs.L32`, and the listing on `mechanization/examples/legal/L32-mirror-inc.md` from the
same file. A `#guard` checks at build time that `P` and `b` print as `listing`;
`main_builds_input` checks that the main expression is `Lib`'s template at the inputs, and `uses_lib`
that the datatypes and functions are `Lib`'s.
-/
import SoCal.Examples.Recursive.Lib
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L32

namespace SoCal.Examples.Recursive.L32

open SoCal SoCal.Exec SoCal.Examples SoCal.Examples.Recursive

/-- The input. -/
def input : NTree := .node 0 (.node 1 .leaf .leaf) .leaf

/-- The main expression is `Lib`'s template at the inputs: it builds them in local regions and
writes the result at `L0^R0`. -/
theorem main_builds_input : main = mainCall fMirrorInc [.tree input] := rfl

/-- The datatypes and functions are `Lib`'s, which the other recursive examples share. -/
theorem uses_lib : P.decls = [dNat, dTree] ∧ P.funs = [copyNat, inc, mirrorInc] := ⟨rfl, rfl⟩

/-- The expected result. -/
def expected : NTree := .node 1 .leaf (.node 2 .leaf .leaf)

theorem expected_eq : expected = (input.mapP (· + 1)).mirror := by decide

/-- The source checks, evaluated by the kernel. -/
theorem checked : Checked P b 2 3 5000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem admitted : Admitted P b := checked.admitted

/-- The events of the final store at the bootstrap region `R0`, in write order. -/
def resultEvents : Store :=
  [ev pN 1 kZ, ev pN 0 kS, ev [] 1 kLeaf, ev pN 4 kZ, ev pN 3 kS, ev pN 2 kS, ev [] 3 kLeaf,
   ev [] 4 kLeaf, ev [] 2 kNode, ev [] 0 kNode]

/-- The run: exactly 71 steps to `locval(L0^R0)`; the final store, the result read back, and
the well-formedness of this final configuration. -/
theorem run : ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
    NSteps P.decls P.funs 71 (programTheta P b) [] (initM b (zc P b 3)) P.main Θf Sf Mf
      (.val (.locval (rt 0 0))) ∧
    Sf.length = 18 ∧ Sf.filter (fun e => e.1.pos.region == R 0) = resultEvents ∧ WriteOnce Sf ∧
    (∃ (c' : Cursor) (D : VWF P.decls Sf ⟨R 0, []⟩ (zc P b 3) tTree c'),
      D.value = treeV expected) ∧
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

The claims of `mechanization/examples/programs/L32.claims.json`, in the shapes of
`SoCal.Examples.Claim`, read off `run` and `safe`; `SoCal.Examples.Programs.Claims` (generated)
checks them against the claims file. Admission is `admitted` itself. -/

/-- Claim `L32.execution`: exactly 71 steps to `locval(L0^R0)`; that final store has 18 events and
no address written twice, its events at `R0` are `resultEvents`, and it reads `treeV expected`: the one
final configuration of `run`. -/
theorem claim_execution : Claim.ExecStepsStore P b 71 18 resultEvents (treeV expected) := by
  obtain ⟨Θf, Sf, Mf, hN, hl, hf, hw, ⟨c', D, hv⟩, -⟩ := run
  exact ⟨zc P b 3, checked.zeroCursor, Θf, Sf, Mf, hN, hl, hf, hw, c', D, hv⟩

/-- Claim `L32.type-safety`: `safe`. -/
theorem claim_type_safety : Claim.TypeSafety P b := ⟨zc P b 3, checked.zeroCursor, safe⟩

end SoCal.Examples.Recursive.L32
