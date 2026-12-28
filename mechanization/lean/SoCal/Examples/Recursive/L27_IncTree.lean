/-
L27 (legal source program): `incTree`, a tree map adding one to every payload.

Purpose. `incTree` maps `inc` over the payloads of a tree; the output node is written in
the fully factored layout: the payload at the output's `(Node,1)` position, then
`advanceField` past it, `advanceTags` for `Node`, the left subtree by a recursive call,
`after` the left subtree, the right subtree by a second recursive call, and the `Node` tag
last. `inc x` is `S (copyNat x)`: it reserves the tag cell with `advanceTags` and copies
its argument after it. Each `Node` clause reads its payload and subtrees through D-Case's
decomposition of the scrutinee (VWF-Data with one factored and two self-recursive fields).

Intended function (informal): add one to every payload. Input: `Node 2 (Node 0 Leaf (Node
1 Leaf Leaf)) (Node 3 Leaf Leaf)`, four nodes, asymmetric. Expected result: `Node 3 (Node
1 Leaf (Node 2 Leaf Leaf)) (Node 4 Leaf Leaf)`.

Proved, for this input only:
- `admitted`: `Admitted P b`. The source-program requirements are proved in Lean, by the
  checkers of `SoCal.Examples.Exec` evaluated in the kernel (`checked`).
- `run`: a run of exactly 167 steps from `⟨Θ_{P;b}; ε; {L0^R0 ↦ c₀}; main⟩` to
  `locval(L0^R0)`. Its final store has 42 events, no address written twice, and
  the 23 events at `R0` are `resultEvents`; the traversal from the zero cursor at `R0.ε` reads the
  expected result; and this final configuration is well formed.
- `safe`: `thm_type_safety` for this program (one datatype `τ` for the initial configuration
  and every configuration reached from it).
- `expected_eq`: the expected result is the Lean reference function's value on the input
  (a check of the expected value; no proof about the program uses it).

Not proved: that every run of the program terminates, or its behaviour on other inputs.

The program is authored once, in `mechanization/examples/programs/L27.program.json`; its Lean data
(`decls`, `main`, `P`, `b`, the symbols other than `Lib`'s) and its listing `listing` are generated
into `SoCal.Examples.Programs.L27`, and the listing on `mechanization/examples/legal/L27-inc-tree.md` from the
same file. A `#guard` checks at build time that `P` and `b` print as `listing`;
`main_builds_input` checks that the main expression is `Lib`'s template at the inputs, and `uses_lib`
that the datatypes and functions are `Lib`'s.
-/
import SoCal.Examples.Recursive.Lib
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L27

namespace SoCal.Examples.Recursive.L27

open SoCal SoCal.Exec SoCal.Examples SoCal.Examples.Recursive

/-- The input. -/
def input : NTree := .node 2 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 3 .leaf .leaf)

/-- The main expression is `Lib`'s template at the inputs: it builds them in local regions and
writes the result at `L0^R0`. -/
theorem main_builds_input : main = mainCall fIncTree [.tree input] := rfl

/-- The datatypes and functions are `Lib`'s, which the other recursive examples share. -/
theorem uses_lib : P.decls = [dNat, dTree] ∧ P.funs = [copyNat, inc, incTree] := ⟨rfl, rfl⟩

/-- The expected result. -/
def expected : NTree := .node 3 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 4 .leaf .leaf)

theorem expected_eq : expected = input.mapP (· + 1) := by decide

/-- The source checks, evaluated by the kernel. -/
theorem checked : Checked P b 2 3 5000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem admitted : Admitted P b := checked.admitted

/-- The events of the final store at the bootstrap region `R0`, in write order. -/
def resultEvents : Store :=
  [ev pN 3 kZ, ev pN 2 kS, ev pN 1 kS, ev pN 0 kS, ev pN 5 kZ, ev pN 4 kS, ev [] 2 kLeaf,
   ev pN 8 kZ, ev pN 7 kS, ev pN 6 kS, ev [] 4 kLeaf, ev [] 5 kLeaf, ev [] 3 kNode,
   ev [] 1 kNode, ev pN 13 kZ, ev pN 12 kS, ev pN 11 kS, ev pN 10 kS, ev pN 9 kS, ev [] 7 kLeaf,
   ev [] 8 kLeaf, ev [] 6 kNode, ev [] 0 kNode]

/-- The run: exactly 167 steps to `locval(L0^R0)`; the final store, the result read back, and
the well-formedness of this final configuration. -/
theorem run : ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
    NSteps P.decls P.funs 167 (programTheta P b) [] (initM b (zc P b 3)) P.main Θf Sf Mf
      (.val (.locval (rt 0 0))) ∧
    Sf.length = 42 ∧ Sf.filter (fun e => e.1.pos.region == R 0) = resultEvents ∧ WriteOnce Sf ∧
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

The claims of `mechanization/examples/programs/L27.claims.json`, in the shapes of
`SoCal.Examples.Claim`, read off `run` and `safe`; `SoCal.Examples.Programs.Claims` (generated)
checks them against the claims file. Admission is `admitted` itself. -/

/-- Claim `L27.execution`: exactly 167 steps to `locval(L0^R0)`; that final store has 42 events and
no address written twice, its events at `R0` are `resultEvents`, and it reads `treeV expected`: the one
final configuration of `run`. -/
theorem claim_execution : Claim.ExecStepsStore P b 167 42 resultEvents (treeV expected) := by
  obtain ⟨Θf, Sf, Mf, hN, hl, hf, hw, ⟨c', D, hv⟩, -⟩ := run
  exact ⟨zc P b 3, checked.zeroCursor, Θf, Sf, Mf, hN, hl, hf, hw, c', D, hv⟩

/-- Claim `L27.type-safety`: `safe`. -/
theorem claim_type_safety : Claim.TypeSafety P b := ⟨zc P b 3, checked.zeroCursor, safe⟩

end SoCal.Examples.Recursive.L27
