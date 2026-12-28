/-
L40 (legal source program): `toList`, the payloads of a tree in preorder.

Purpose. `toList (Node n l r) = Cons n (append (toList l) (toList r))`: the head is copied
at the output's `(Cons,1)` position, then the two recursive results are built in two local
regions of type `List` and appended into the tail position. `append` copies its first list
and then its second (`copyList`).

Intended function (informal): the preorder list of payloads. Input: `Node 2 (Node 0 Leaf
(Node 1 Leaf Leaf)) (Node 3 Leaf Leaf)`, four nodes, asymmetric. Expected result: `[2, 0,
1, 3]`.

Proved, for this input only:
- `admitted`: `Admitted P b`. The source-program requirements are proved in Lean, by the
  checkers of `SoCal.Examples.Exec` evaluated in the kernel (`checked`).
- `run`: a run of exactly 252 steps from `⟨Θ_{P;b}; ε; {L0^R0 ↦ c₀}; main⟩` to
  `locval(L0^R0)`. Its final store has 55 events, no address written twice, and
  the 15 events at `R0` are `resultEvents`; the traversal from the zero cursor at `R0.ε` reads the
  expected result; and this final configuration is well formed.
- `safe`: `thm_type_safety` for this program (one datatype `τ` for the initial configuration
  and every configuration reached from it).
- `expected_eq`: the expected result is the Lean reference function's value on the input
  (a check of the expected value; no proof about the program uses it).

Not proved: that every run of the program terminates, or its behaviour on other inputs.

The program is authored once, in `mechanization/examples/programs/L40.program.json`; its Lean data
(`decls`, `main`, `P`, `b`, the symbols other than `Lib`'s) and its listing `listing` are generated
into `SoCal.Examples.Programs.L40`, and the listing on `mechanization/examples/legal/L40-to-list.md` from the
same file. A `#guard` checks at build time that `P` and `b` print as `listing`;
`main_builds_input` checks that the main expression is `Lib`'s template at the inputs, and `uses_lib`
that the datatypes and functions are `Lib`'s.
-/
import SoCal.Examples.Recursive.Lib
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L40

namespace SoCal.Examples.Recursive.L40

open SoCal SoCal.Exec SoCal.Examples SoCal.Examples.Recursive

/-- The input. -/
def input : NTree := .node 2 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 3 .leaf .leaf)

/-- The main expression is `Lib`'s template at the inputs: it builds them in local regions and
writes the result at `L0^R0`. -/
theorem main_builds_input : main = mainCall fToList [.tree input] := rfl

/-- The datatypes and functions are `Lib`'s, which the other recursive examples share. -/
theorem uses_lib : P.decls = [dNat, dTree, dList] ∧ P.funs = [copyNat, copyList, append, toList] := ⟨rfl, rfl⟩

/-- The expected result. -/
def expected : List ℕ := [2, 0, 1, 3]

theorem expected_eq : expected = input.toList := by decide

/-- The source checks, evaluated by the kernel. -/
theorem checked : Checked P b 2 3 5000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem admitted : Admitted P b := checked.admitted

/-- The events of the final store at the bootstrap region `R0`, in write order. -/
def resultEvents : Store :=
  [ev pC 2 kZ, ev pC 1 kS, ev pC 0 kS, ev pC 3 kZ, ev pC 5 kZ, ev pC 4 kS, ev pC 9 kZ,
   ev pC 8 kS, ev pC 7 kS, ev pC 6 kS, ev [] 4 kNil, ev [] 3 kCons, ev [] 2 kCons, ev [] 1 kCons,
   ev [] 0 kCons]

/-- The run: exactly 252 steps to `locval(L0^R0)`; the final store, the result read back, and
the well-formedness of this final configuration. -/
theorem run : ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
    NSteps P.decls P.funs 252 (programTheta P b) [] (initM b (zc P b 3)) P.main Θf Sf Mf
      (.val (.locval (rt 0 0))) ∧
    Sf.length = 55 ∧ Sf.filter (fun e => e.1.pos.region == R 0) = resultEvents ∧ WriteOnce Sf ∧
    (∃ (c' : Cursor) (D : VWF P.decls Sf ⟨R 0, []⟩ (zc P b 3) tList c'),
      D.value = listV expected) ∧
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

The claims of `mechanization/examples/programs/L40.claims.json`, in the shapes of
`SoCal.Examples.Claim`, read off `run` and `safe`; `SoCal.Examples.Programs.Claims` (generated)
checks them against the claims file. Admission is `admitted` itself. -/

/-- Claim `L40.execution`: exactly 252 steps to `locval(L0^R0)`; that final store has 55 events and
no address written twice, its events at `R0` are `resultEvents`, and it reads `listV expected`: the one
final configuration of `run`. -/
theorem claim_execution : Claim.ExecStepsStore P b 252 55 resultEvents (listV expected) := by
  obtain ⟨Θf, Sf, Mf, hN, hl, hf, hw, ⟨c', D, hv⟩, -⟩ := run
  exact ⟨zc P b 3, checked.zeroCursor, Θf, Sf, Mf, hN, hl, hf, hw, c', D, hv⟩

/-- Claim `L40.type-safety`: `safe`. -/
theorem claim_type_safety : Claim.TypeSafety P b := ⟨zc P b 3, checked.zeroCursor, safe⟩

end SoCal.Examples.Recursive.L40
