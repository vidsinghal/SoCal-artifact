# SoCal example programs

A collection of **legal** and **illegal** SoCal programs that exercise the
document and its mechanizations. Each example has a readable listing and
explanation here, in `legal/` or `illegal/`, and a Lean encoding with proofs
in `mechanization/lean/SoCal/Examples/`. The document's own three program
examples are also encoded in Rocq.

Lean paths below without a `mechanization/` prefix (`SoCal/...`,
`Examples/...`) are relative to `mechanization/lean/`. The listings are
language-neutral program text. [`catalog.md`](catalog.md) lists every example
with its classification and Lean theorems, the coverage matrix of the typing
rules and conditions, and observations drawn from the collection.

## A short path through the examples

The commands below need the developments built (`make mech-lean`,
`make mech-rocq`; see [`../../README.md`](../../README.md)).

1. **L07, the document's tree-node example.** Listing and explanation:
   [`legal/L07-tree-node.md`](legal/L07-tree-node.md). The program writes
   `Node(MkP, Leaf, Leaf)` at the bootstrap location using all three
   advancing location forms. Proved: the program is admitted; a ten-step run (counted in
   Rocq, `tn_run_nsteps`; Lean's `run` is uncounted) reaches `locval(L^R)` with the final store
   `[(R.(Node,1)[0], MkP), (R.ε[1], Leaf), (R.ε[2], Leaf), (R.ε[0], Node)]`;
   the traversal from the zero cursor reads `Node(MkP, Leaf, Leaf)` back; and
   type safety holds at the initial and final configurations.
   - Lean, `SoCal/Examples/Legal/L07_TreeNode.lean`, theorems `admitted`,
     `run`, `final_store`, `result_reads`, `safe_initial`, `safe_final`.
     From `mechanization/lean/`:

         printf 'import SoCal.Examples.Legal.L07_TreeNode\n#check SoCal.Examples.Legal.L07.final_store\n' | lake env lean --stdin

   - Rocq, `mechanization/rocq/SoCal/Examples/TreeNode.v`, declarations
     `tn_admitted`, `tn_run`, `tn_final_store`, `tn_readback`,
     `tn_trace_safe` (type safety at every configuration of the run), and
     `tn_run_nsteps`, which states the run's length, ten steps. From
     `mechanization/rocq/`:

         printf 'From SoCal Require Import All Examples.TreeNode.\nCheck tn_final_store.\nPrint Assumptions tn_trace_safe.\n' \
           | "$(opam var --switch=socal-mech bin)/rocq" repl -Q SoCal SoCal 2>&1 | grep -v 'Fetching opaque proofs'

     Rocq prints the store's constructors by number (`con_id 0`, `1`, `2`
     are `MkP`, `Leaf`, `Node`, as `SoCal/Examples/Foundations.v` declares
     them). The last
     output line is `Closed under the global context`.
2. **I05, a rejected program** ([`illegal/I05-AfterUnwritten.md`](illegal/I05-AfterUnwritten.md)):
   an `after` over a location whose value has not been written. Lean proves
   that no T-Program derivation exists, at every bootstrap data
   (`Examples/Illegal/I05_AfterUnwritten.lean`, `rejected_tree`); Rocq proves
   the document's tree variant (`SoCal/Examples/AfterUnwritten.v`,
   `au_rejected`, `au_not_admitted`).
3. **L12, a recursive function** ([`legal/L12-copy-nat.md`](legal/L12-copy-nat.md)):
   the document's `copy` over unary numerals, a fifteen-step run with two
   calls (`Examples/Legal/L12_CopyNat.lean`; Rocq
   `SoCal/Examples/Copy.v`, `cp_run`, `cp_readback`).
4. **L31, a program checked by computation** ([`legal/L31-mirror.md`](legal/L31-mirror.md)):
   `mirror` swaps the subtrees of every node of a four-node tree. Its proofs
   (`Examples/Recursive/L31_Mirror.lean`) evaluate verified checkers in the
   kernel; see the next section.

## Proved runs and computed runs

Every legal example comes with a **proof** that one particular run exists:
`run` in each Lean file is a theorem `MultiStep … P.main …` reaching the
final configuration (for L01–L06, L08–L11 and L13–L57, also `NSteps` with
the exact number of steps: `run_steps` in the hand-proved ones, from which `run` is derived),
and Rocq's `tn_run` and `cp_run` are the same for
its two programs. Checking such a proof does not print the run.

The Lean development also contains an **executable** interpreter
(`SoCal/Examples/Exec/Run.lean`) with a soundness theorem: `k` computed steps
are `k` steps of the production relation (`run_sound`, in
`SoCal/Examples/Exec/RunSound.lean`). The recursive
examples L27–L57 are proved by evaluating it in the kernel. You can also run
it yourself. For L31, from `mechanization/lean/`:

    lake env lean --stdin <<'EOF'
    import SoCal.Examples.Recursive.L31_Mirror
    open SoCal SoCal.Exec SoCal.Examples.Recursive SoCal.Examples.Recursive.L31
    #eval stepsToValue P.decls P.funs 5000 3 1000 0 (cfg0 P b 3)
    #eval (run P.decls P.funs 5000 3 151 (cfg0 P b 3)).map fun c => (c.S.length, Pretty.expr names c.e)
    #eval (run P.decls P.funs 5000 3 151 (cfg0 P b 3)).map fun c => Checked.resultChk P b 3 38 resultEvents (treeV expected) c.S
    EOF

It prints `some 151` (the number of steps to a value, searched within 1000),
`some (38, ["locval(L0^R0)"])` (the final store's size and expression), and
`some true` (the final store holds the expected tree). The numbers `5000` and
`3` are the example's own bounds, from the type of its theorem `checked`
(`Checked P b 2 3 5000`): `5000` bounds the names its declarations use, so
fresh names are picked above it, and `3` is the depth to which the zero cursor
is computed. `#eval` runs compiled code, outside the kernel; the theorems of
the example are what the build checks.

## The collection

- **57 legal programs**, L01–L57. Each is proved admitted, and for each one a
  finite run to its value is proved, the final store is characterized and read
  back, and `thm_type_safety` is instantiated at the initial and final
  configurations. L18–L26 use regions local to a `case` clause or to a function
  body. L18–L25 also prove that the fixed-environment calculus
  (`SoCal.Legacy`) rejects them. L27–L56 are recursive functions over trees,
  lists and unary numerals (maps, transformations, reductions, predicates,
  compositions), checked with the verified checkers of `SoCal/Examples/Exec/`
  (below).
- **39 illegal programs**, I01–I39, each with a kernel-checked rejection. I09's
  file also proves that its second program, `Pout`, is admitted.
- **One premise-independence derivation**, I40: at one T-LetRegion instance,
  `R ≠ R'` is the only failing premise. It is not a rejected program.
- **Two illustrations**, X01 and X02: explanatory material with no checked
  claim.

Rocq encodes the document's three programs: L07, L12 and the tree variant of
I05 (`SoCal/Examples/TreeNode.v`, `Copy.v`, `AfterUnwritten.v` under
`mechanization/rocq/`). Its other example files mostly apply its theorems to
concrete derivations, steps and stores rather than to whole programs; the
[Rocq module list](../rocq/MODULES.md) describes them.

## What is checked, and how

- **There is no SoCal parser.** A listing and the Lean term `P : Program` (with bootstrap data
  `b : Boot`) are both generated from the example's canonical file.
  **Canonical programs** (all numbered examples, L01–L57 and I01–I39, with L19, L20, I05,
  I09, I29, I38 and I39 as two variants each, and I31–I33 as runtime configurations) are authored once, as structured data in
  [`programs/`](programs/FORMAT.md); their listing, their Lean program data and,
  for L07, L12 and I05, their Rocq program data are generated from that file (`mechanization/tools/examples.py`), and
  `make check` fails when a generated copy differs. Each of their pages has a
  generated **Checked claims** table: every claim (admission, a run with its
  result, type safety, rejection) with its expected data, whether the evidence
  is a counted run with its result, an uncounted run with its result, or a
  standalone fact, and the Lean and Rocq theorems that establish it, each
  checked in the prover build against the claim's statement shape
  (`programs/FORMAT.md`, "The claims file"). A run's events are those at the
  bootstrap region; an execution marked **whole store** (every legal example but the pilots L07 and L12) also claims
  the size of the whole final store and that no address is written twice. No numbered example's
  listing is transcribed by hand any more; only L08's parameterized probe `Probe.Q τa`, which is
  not a canonical program, is listed by hand next to its Lean definition. For L27–L56,
  canonical programs, the page listing and the Lean data's `listing` are both
  generated from the program file, and a `#guard` checks at build time that
  `SoCal/Examples/Exec/Pretty.lean` prints the Lean term as that listing. That
  comparison is a compiled test of the documentation, not a proof; no theorem
  depends on the printer.
- **Legal program** (`L..`): the Lean file proves `Admitted P b`, the complete
  list of `thm_type_safety`'s hypotheses about the program (`SoCal.Admitted`,
  `SoCal/Admission.lean`). It then instantiates `thm_type_safety` at the
  example's own zero cursor, with no hypothesis added (equivalently,
  `Admitted.safe` in `Examples/CommonSafety.lean`, or
  `TypableAt.initial`/`TypableAt.final` in `Examples/Region/Common.lean`). It
  proves a concrete reduction trace (`MultiStep`) to the expected value, and
  characterizes the final store: its events, and a traversal (`VWF`) that reads
  the intended value back. Only that one run is computed; nothing is claimed
  about termination on other inputs.
- **Legal programs L27–L57** are checked by computation. `SoCal/Examples/Exec/`
  holds computable checkers over finite representations, each with a soundness
  theorem into the production relations:
  - a typing checker (`tcE_sound`: a result yields a derivation of the expression
    judgment);
  - the admission checks (`admitted_of`: they give `Admitted P b`);
  - an interpreter (`run_sound`: `k` computed steps are `k` production steps,
    `NSteps`, which gives `MultiStep`);
  - a read-back (`readV_sound`: a `VWF` traversal with the computed value).

  Each example evaluates the checks in the kernel with `decide +kernel`, which yields
  an ordinary proof term with no `native_decide`, and instantiates the soundness
  theorems (`Exec/Harness.lean`). The run is exact: the example states its number
  of steps. `Recursive/Validation.lean` tests the checkers at build time
  (`#guard`, not proofs) against the hand-verified collection:
  - the typing checker accepts L01–L26 and rejects I01–I19, I25 and I26;
  - the interpreter's run lengths equal those of L01–L26.
- **Illegal program** (`I..`): the Lean file proves the negation of one precise
  condition. The kinds are:
  - `¬ Typable P b`: no T-Program derivation, for **every** output triple and
    located type;
  - the negation of one source hypothesis: `¬ SinglyBound …`,
    `¬ ConsistentAnnotations …`, `¬ DeclaredAnnotations …`, `¬ WfDecl …`;
  - `¬ CfgWF …` for an invalid runtime configuration, over every `Θ` and `τ`.

  The theorem names which one. Unless stated otherwise, the claim is at the
  example's own bootstrap data `b`; where it holds for every bootstrap, the
  theorem quantifies over `b`.
- **Illustration** (`X..`): explanatory material with no checked claim, such as a
  phrase the grammar cannot express. It is not counted as a proved example.

Failure to find a derivation is never used as evidence: every rejection is a
kernel-checked proof of a negation. Everything is checked by the Lean build
(`mechanization/lean/README.md`), including the axiom check (only `propext`,
`Quot.sound`, `Classical.choice`) and the source guard.

## Listing format

Listings use the document's notation in plain text:

```
data U = MkU                         -- datatype declarations
data Nat = Z | S Nat
f : forall L1^R1, L^R. Nat@L1^R1 -> Nat@L^R ;   -- function declaration
f x = e
bootstrap (R, L, Nat)                -- the bootstrap data b = (R_b, L_b, τ_b)
main e                               -- the main expression
```

Expressions:

| listing | grammar |
|---|---|
| `x`, `locval(L^ρ)` | values |
| `K L^ρ [v1, ..., vn]` | data constructor at destination `L^ρ` |
| `f [l1, ..., ln+1] [v1, ..., vn]` | application: the call's locations, then its arguments |
| `let x : τ@L^ρ = e1 in e2` | `let` |
| `letloc L^ρ = start R : τ in e` | `letloc` with the four location expressions |
| `letloc L^ρ = advanceTags L'^ρ for K in e` | |
| `letloc L^ρ = after τ@L'^ρ in e` | |
| `letloc L^ρ = advanceField L'^ρ (K,j) beyond τ@L0^ρ' in e` | |
| `letregion R : τ in e` | region introduction |
| `case v of K1 (x1 : τ@L1^ρ1, ...) -> e1 \| ...` | case, clause binders with annotations |
| `case v of K -> e \| ...` | a clause for a constructor with no fields |

Positions: `R` is `R.ε`, and `R.(K,j)` is the position below `R` at field key
`(K,j)`. Names such as `L`, `L1`, `R2` are the Lean encoding's atoms and regions,
listed per example.

## Directory layout

```
mechanization/examples/
  README.md        this file
  catalog.md       index, classification, coverage matrix, observations
  programs/        the canonical programs: <ID>.program.json, <ID>.claims.json,
                   manifest.json, FORMAT.md (L01–L57, I01–I39; I31–I33 as
                   <ID>.configuration.json)
  legal/<ID>-<name>.md
  illegal/<ID>-<name>.md     I01–I40, and the illustrations X01, X02
mechanization/lean/SoCal/Examples/
  Common.lean        typing helpers and elimination lemmas
  CommonSafety.lean  Admitted.safe, Admitted.initial (thm_type_safety instantiated)
  Legal/<ID>_<Name>.lean      L01–L17
  Illegal/<ID>_<Name>.lean    I01–I33
  Region/<ID>_<Name>.lean     L18–L26, I34–I40
  Region/Common.lean, Region/LegacyRejection.lean   their shared helpers
  Programs/<ID>.lean          generated program data of the canonical examples
  Programs/Claims.lean        generated: checks every Lean link of their claims
  ClaimShapes.lean            the statement shape of each kind of claim
  ProgramsCompat.lean         generated data = the data the proofs used before
  Recursive/L57_Monus.lean    L57, a canonical program checked with Exec/
  Recursive/<ID>_<Name>.lean  L27–L56; Recursive/Lib.lean, their function names,
                              templates and input builders (the datatype and function
                              declarations: programs/recursive.library.json, generated
                              into Programs/RecursiveLib.lean); Recursive/Validation.lean,
                              the checkers tested against L01–L26, I01–I19, I25, I26;
                              Recursive/All.lean
  Exec/               the verified checkers L27–L56 are proved with (typing,
                      admission, interpreter, read-back, harness, listing printer)
  Findings/CaseLetregion.lean      in the fixed-environment calculus, a case with two or more
                                   clauses in an admitted program has no clause that binds a region
  Findings/DeclaredLetregion.lean  a typable program can meet every other annotation condition
                                   and still declare a letregion at an undeclared datatype
```
