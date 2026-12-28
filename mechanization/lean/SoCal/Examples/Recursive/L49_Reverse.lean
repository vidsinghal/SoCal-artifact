/-
L49 (legal source program): `reverse`, list reversal with an accumulator.

Purpose. `reverse xs = rev xs Nil`, with `rev Nil acc = copyList acc` and `rev (Cons h t)
acc = rev t (Cons h acc)`. The empty accumulator and each new accumulator are built in
local regions: SoCal writes a value once, so `Cons h acc` copies `acc` into the new
region.

Intended function (informal): reversal. Input: `[1, 2, 3]`. Expected result: `[3, 2, 1]`.

Proved, for this input only:
- `admitted`: `Admitted P b`. The source-program requirements are proved in Lean, by the
  checkers of `SoCal.Examples.Exec` evaluated in the kernel (`checked`).
- `run`: a run of exactly 238 steps from `⟨Θ_{P;b}; ε; {L0^R0 ↦ c₀}; main⟩` to
  `locval(L0^R0)`. Its final store has 52 events, no address written twice, and
  the 13 events at `R0` are `resultEvents`; the traversal from the zero cursor at `R0.ε` reads the
  expected result; and this final configuration is well formed.
- `safe`: `thm_type_safety` for this program (one datatype `τ` for the initial configuration
  and every configuration reached from it).
- `expected_eq`: the expected result is the Lean reference function's value on the input
  (a check of the expected value; no proof about the program uses it).

Not proved: that every run of the program terminates, or its behaviour on other inputs.

The program is authored once, in `mechanization/examples/programs/L49.program.json`; its Lean data
(`decls`, `main`, `P`, `b`, the symbols other than `Lib`'s) and its listing `listing` are generated
into `SoCal.Examples.Programs.L49`, and the listing on `mechanization/examples/legal/L49-reverse.md` from the
same file. A `#guard` checks at build time that `P` and `b` print as `listing`;
`main_builds_input` checks that the main expression is `Lib`'s template at the inputs, and `uses_lib`
that the datatypes and functions are `Lib`'s.
-/
import SoCal.Examples.Recursive.Lib
import SoCal.Examples.ClaimShapes
import SoCal.Examples.Programs.L49

namespace SoCal.Examples.Recursive.L49

open SoCal SoCal.Exec SoCal.Examples SoCal.Examples.Recursive

/-- The input. -/
def input : List ℕ := [1, 2, 3]

/-- The main expression is `Lib`'s template at the inputs: it builds them in local regions and
writes the result at `L0^R0`. -/
theorem main_builds_input : main = mainCall fReverse [.list input] := rfl

/-- The datatypes and functions are `Lib`'s, which the other recursive examples share. -/
theorem uses_lib : P.decls = [dNat, dList] ∧ P.funs = [copyNat, copyList, rev, reverse] := ⟨rfl, rfl⟩

/-- The expected result. -/
def expected : List ℕ := [3, 2, 1]

theorem expected_eq : expected = input.reverse := by decide

/-- The source checks, evaluated by the kernel. -/
theorem checked : Checked P b 2 3 5000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem admitted : Admitted P b := checked.admitted

/-- The events of the final store at the bootstrap region `R0`, in write order. -/
def resultEvents : Store :=
  [ev pC 3 kZ, ev pC 2 kS, ev pC 1 kS, ev pC 0 kS, ev pC 6 kZ, ev pC 5 kS, ev pC 4 kS,
   ev pC 8 kZ, ev pC 7 kS, ev [] 3 kNil, ev [] 2 kCons, ev [] 1 kCons, ev [] 0 kCons]

/-- The run: exactly 238 steps to `locval(L0^R0)`; the final store, the result read back, and
the well-formedness of this final configuration. -/
theorem run : ∃ (Θf : Theta) (Sf : Store) (Mf : MEnv),
    NSteps P.decls P.funs 238 (programTheta P b) [] (initM b (zc P b 3)) P.main Θf Sf Mf
      (.val (.locval (rt 0 0))) ∧
    Sf.length = 52 ∧ Sf.filter (fun e => e.1.pos.region == R 0) = resultEvents ∧ WriteOnce Sf ∧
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

The claims of `mechanization/examples/programs/L49.claims.json`, in the shapes of
`SoCal.Examples.Claim`, read off `run` and `safe`; `SoCal.Examples.Programs.Claims` (generated)
checks them against the claims file. Admission is `admitted` itself. -/

/-- Claim `L49.execution`: exactly 238 steps to `locval(L0^R0)`; that final store has 52 events and
no address written twice, its events at `R0` are `resultEvents`, and it reads `listV expected`: the one
final configuration of `run`. -/
theorem claim_execution : Claim.ExecStepsStore P b 238 52 resultEvents (listV expected) := by
  obtain ⟨Θf, Sf, Mf, hN, hl, hf, hw, ⟨c', D, hv⟩, -⟩ := run
  exact ⟨zc P b 3, checked.zeroCursor, Θf, Sf, Mf, hN, hl, hf, hw, c', D, hv⟩

/-- Claim `L49.type-safety`: `safe`. -/
theorem claim_type_safety : Claim.TypeSafety P b := ⟨zc P b 3, checked.zeroCursor, safe⟩

end SoCal.Examples.Recursive.L49
