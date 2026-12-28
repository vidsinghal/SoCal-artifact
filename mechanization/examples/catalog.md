# Example catalog

Conventions and listing format: `README.md`. Lean: `mechanization/lean/SoCal/Examples/`;
Lean paths without a `mechanization/` prefix are relative to `mechanization/lean/`.
The admission predicate is `SoCal.Admitted` (`SoCal/Admission.lean`, the typing
judgment of the region-allocation calculus and `Θ_{P;b}`); `Examples/Common.lean` holds the typing helpers and
`Examples/CommonSafety.lean` the `thm_type_safety` instantiation (`Admitted.safe`,
`Admitted.initial`), which every legal example L01–L17 imports for its `safe_initial` /
`safe_final`. The region-allocation examples L18–L26 and I34–I39 live in
`Examples/Region/` (shared helpers in `Region/Common.lean`; they instantiate
`thm_type_safety` through `TypableAt.initial` / `TypableAt.final`, and their rejections by
the fixed-environment judgment read `Region/LegacyRejection.lean`). The recursive examples
L27–L56 live in `Examples/Recursive/`. They are checked with the verified checkers of
`Examples/Exec/`, which the kernel evaluates (`README.md`, "What is checked, and how").
Every file below is imported by `SoCal.lean` and checked by the build and the source guard: the axiom
check (only `propext`, `Quot.sound`, `Classical.choice`) and the source guard.

## Counts

| class | count | what is proved |
|---|---:|---|
| legal source programs, fully verified | **57** (L01–L17; L18–L26, region allocation; L27–L56, recursive functions; L57, a canonical recursive program) | `Admitted P b`; a concrete finite run to the expected value; the final store; a traversal reading the result back; `thm_type_safety` instantiated at the initial and final configurations. L18–L25 also prove `¬ Legacy.Admitted P b` (rejected by the fixed-environment judgment). L01–L06, L08–L11 and L13–L57 state the exact number of steps (`NSteps`, `run_steps`) in their Lean-checked execution claims (L07 and L12 count theirs in Rocq) |
| illegal programs, rejection proved | **39** (I01–I33; I34–I39, region allocation) | a kernel-checked negation, of the kind stated per row (I09's file also proves its second program `Pout` admitted, see below) |
| general theorems | 2 files (`Examples/Findings/`) | the two properties of the section "Properties established by the collection" (below): branch-local regions in the fixed-environment judgment `SoCal.Legacy`, and the independence of the `letregion` item of def:declared-annotations |
| illustrations, not checked | 2 (X01, X02) | explanatory only |

L02–L04 wrap the three programs of `SoCal/Adequacy/Witness.lean` (generated from their program files into `SoCal.Examples.Programs.Witness`, which it imports). Their typing and runs are reused, and a store read-back is added.

Every legal example is a complete source program; none is a judgment-only example.

## T-LetRegion in the collection

T-LetRegion's annotation and the type of its result are independent: `letregion R : τ in e`
may produce a value of another datatype than `τ` (L17, L24). The rule requires
`R ∉ dom Θ` (`hdom`), types its body at `Θ[R ↦ τ]` with input `A[R ↦ φ]`, requires that no
pending location at `R` survives the body (`hNR`), that every consumable location left at
`R` is a root (`hUR`) and that the result lies outside `R` (`R ≠ R'`, `hne`), and masks `R`
out of the output allocation environment and the output consumable set. `B(P;b)` has no
`letregion` family, so a `letregion`-bound region is never in `dom Θ_{P;b}`. The examples
state the consequences:

- The legal examples with a `letregion` (L08–L12, L14, L16, L17) type the body at
  `Θ2 = Θ_{P;b}[R2 ↦ τ]`. Their statements about the program's region environment
  (`brel_iff`, `theta_iff`, `regPath_iff`, `inDesc_iff`, the `IsReg`/`InDom` predicates) and
  about the final runtime environment (L08/L17 `ΘF_iff`, `final_theta`) have no entry for
  `R2` (`hΘ2_none : Θ_{P;b}(R2) = none`); the body's environment is described by
  `hΘ2 : Θ2 R2 = some τ`, `regPath2_iff` and `inDesc2_iff`.
- **I09**: `P` is rejected. The second program `Pout`
  (`case y of Z -> letregion R3 : Nat in y | S z -> y`) is **admitted**
  (`typable_out`, `admitted_out`): T-LetRegion's masked output equals its input, so both
  clauses meet at one output triple.
- **I11**: rejected by T-LetLoc-Start, which reads `Θ[R2 ↦ P](R2) = P ≠ U` in the body
  (`start_theta_mismatch`: `Θ_{P;b}(R2) = none`, and `R2 ↦ P` in every body `Θ`). The
  difference between the annotation and the result type is not itself an error (L17).
- **I12, I15–I18**: rejected through the inversion `inv_region` of T-LetRegion, stated for
  the extended `Θ` and masked outputs.
- **I29**: `P` is typable and is rejected by `DeclaredAnnotations` (the `letregion` item)
  alone; `Θ_{P;b} = {R ↦ U}` (`R2 ∉ dom Θ_{P;b}`).
- **L08 probe**: `Probe.Q τa` is typable iff `τa = Nat` (`Probe.scratch_region_typable_iff`).
  `Q Nat` is admitted (it is L17), and `Q τa` with `τa ≠ Nat` (including `U`) is rejected by
  T-LetLoc-Start (`Probe.scratch_region_rejected`); `thetaQ_R2 : Θ_{Q τa;b}(R2) = none`.
- **Region-allocation examples**: legal L18–L26 and illegal I34–I39, below. Each legal one
  is admitted and carries a finite run, the final store and `Θ`, a read-back, and
  `thm_type_safety` at the initial and final configurations. L18–L25 are also proved
  rejected by the fixed-environment judgment
  (`legacy_untypable : ¬ Legacy.Typable P b`, `legacy_rejected : ¬ Legacy.Admitted P b`);
  for L26 no such theorem is stated.

The fixed-environment judgment `SoCal.Legacy` (module `SoCal.Legacy.FixedEnv`) is the
judgment in which T-LetRegion reads one region typing environment, `Θ_{P;b}`, whose
`B(P;b)` includes a `letregion` family; its T-LetRegion also requires the result type to
equal the annotation (`hty : t.ty = τ`) and does not mask its outputs. Admission
compatibility (`admission_compat : Legacy.Admitted P b → Admitted P b`) compares the region-allocation
calculus against it.

## Legal programs

All are terminating and fully traced. L12 is recursive: only its finite trace on the given
input is proved, and general termination is not claimed. Each file's theorems include
`hcons`, `hdecl`, `hsb`, `typable`, `admitted`, `run`, `final_store`, `result_reads`,
`result_tags`, `safe_initial` and `safe_final`.

| ID | program | features | run | extra theorems |
|---|---|---|---:|---|
| L01 [unit](legal/L01-unit.md) | `MkU L^R []` | nullary constructor, the smallest program | 1 | |
| L02 [nat-sz](legal/L02-nat-sz.md) | `S Z` via `advanceTags` | self-recursive field, T-LetLoc-Advance-Tags, `let` | 4 | wraps `Witness.P1` |
| L03 [nat-case](legal/L03-nat-case.md) | build `S Z`, then `case` | case, clause binder at the scrutinee's position, D-Case | 6 | wraps `Witness.P2`; `final_menv` |
| L04 [nat-call](legal/L04-nat-call.md) | `f` (`mkZ` before the migration) called at a new location | function with no arguments, T-App, D-App | 5 | wraps `Witness.P3` |
| L05 [box-field](legal/L05-box-field.md) | `MkBox (MkP)` | factored field, `advanceField` | 4 | |
| L06 [pair-fields](legal/L06-pair-fields.md) | `MkPair MkP MkP` | two factored fields, field chain of length 2 | 7 | |
| L07 [tree-node](legal/L07-tree-node.md) | `Node MkP Leaf Leaf` | all three advancing location forms; `m = 1`, `p = 2` | 10 | **in the document** |
| L08 [letregion](legal/L08-letregion.md) | a local region with `start` | `letregion`, `start`, D-LetRegion, Θ extension | 5 | `final_theta` (final `Θ` `{R ↦ U, RF ↦ U}`); probe: `Probe.scratch_region_typable_iff`, `Probe.scratch_region_rejected` (`τa ≠ Nat`), `Probe.scratch_region_admitted` |
| L09 [call-case](legal/L09-call-case.md) | call a function that cases on its argument | call and case together, argument in a local region | 7 | `funOkF` |
| L10 [alias-args](legal/L10-alias-args.md) | `g [a, a, out] [a, a]` | aliased arguments, two formal locations in one region | 7 | `hcons_call`, `sigma_aliases` |
| L11 [param-result-region](legal/L11-param-result-region.md) | formal parameter region = formal result region | T-App consistency at one actual position; `after`; actual output region = actual parameter region | 10 | `sigma_one_region` |
| L12 [copy-nat](legal/L12-copy-nat.md) | recursive `copy` of `S Z` | recursion, Freshen at two calls, D-Case on both constructors | 15 | `funOk`, `input_reads`; **in the document** |
| L13 [shadow](legal/L13-shadow.md) | `let x … in let x … in x` | variable shadowing; substitution respects scope | 5 | `subst_outer` |
| L14 [tree-case](legal/L14-tree-case.md) | `case` over the L07 tree | VWF-Data with factored and self premises inside D-Case; clause binders at field positions | 15 | `tree_tags`, `case_binders` |
| L15 [list-cons](legal/L15-list-cons.md) | `Cons MkP Nil` | factored then self-recursive field | 7 | |
| L16 [two-calls](legal/L16-two-calls.md) | one function called twice | Freshen per call; freshness is only against the current state | 13 | `second_call_rejects_live_atom`, `second_call_may_reuse_dead_names` |
| L17 [temp-region](legal/L17-temp-region.md) | `letregion R2 : Nat` around a `Z`, result `MkU` | annotation `Nat` ≠ result type `U`; D-LetRegion at `RF ↦ Nat`; D-LetLoc-Start at `Nat`'s zero cursor; `R2` typed through the binder (`Θ2 = Θ_{P;b}[R2 ↦ Nat]`), outputs masked | 5 | `final_theta`; `P` is `L08.Probe.Q Nat` |

### Legal programs of the region-allocation extension

Lean: `mechanization/lean/SoCal/Examples/Region/`, namespaces `SoCal.Examples.Legal.L18` …
`L26`. Each file proves `typableAt`, `typable`, `admitted`, `run`, `final_store`,
`final_theta`, `result_reads`, `safe_initial` and `safe_final`; L18–L25 also prove
`legacy_untypable : ¬ Legacy.Typable P b` and `legacy_rejected : ¬ Legacy.Admitted P b`
(the fixed-environment judgment rejects them). The "legacy premise" column names the
premise of the fixed-environment judgment the rejection goes through.

| ID | program | features | run | legacy premise | extra theorems |
|---|---|---|---:|---|---|
| L18 [case-branch-region](legal/L18-case-branch-region.md) | one `case` clause opens `R2`, the other none | region in one branch; masking lets both clauses meet at T-Case's one output triple | 10 | T-Case's shared output (`typable_main_caseBindersUniform`) | |
| L19 [branch-regions-differ](legal/L19-branch-regions-differ.md) | each clause opens its own region (`R2`, `R3`) | different allocations in different branches | 10 (`L19.Z`) / 13 (`L19.S`) | T-Case's shared output, as L18 (stated for `L19.Z`) | variant `L19.S`, `SBranch.*` (the `S` clause: `admitted`, `run`, `final_store`, `final_theta`, `result_reads`, `safe_initial`, `safe_final`) |
| L20 [branch-region-types](legal/L20-branch-region-types.md) | clauses open `R2 : Nat` and `R3 : U` | branch regions of different datatypes | 10 (`L20.Z`) / 13 (`L20.S`) | T-Case's shared output, as L18 (stated for `L20.Z`) | variant `L20.S`, `SBranch.*` as L19 |
| L21 [fun-local-region](legal/L21-fun-local-region.md) | `f` opens `R3 : U` in its body | function-local allocation; body typed at `Θ_{P;b}`, `R3 ∉ dom Θ_{P;b}`; Freshen renames the binder | 6 | `LegacyRejection.typable_fun_letregion` | `funOk` (a `⊢fun` derivation of a body with a `letregion` and a `start`: a function body may open a region and start a location in it) |
| L22 [repeated-calls](legal/L22-repeated-calls.md) | L21's `f` called twice | in the computed run, the two calls allocate distinct runtime regions (a fact about that run only) | 15 | `typable_fun_letregion` | `two_calls_distinct_regions` |
| L23 [recursive-local](legal/L23-recursive-local.md) | recursive `copy` with a scratch region per call, input `S Z` | recursion with local allocation; only this finite run is proved, no general termination claim | 23 | `typable_fun_letregion` | `calls_distinct_regions`, `input_reads` |
| L24 [nested-scopes](legal/L24-nested-scopes.md) | `letregion R2 : Nat` around `letregion R3 : U` | nested scopes at two datatypes | 9 | fixed-environment `hty` (`Nat ≠ U`) | |
| L25 [caller-region-after-local](legal/L25-caller-region-after-local.md) | an inner scope writes its result into the enclosing scope's region | result outside the local region (`R ≠ R'`) after a local allocation | 9 | fixed-environment `hty` | |
| L26 [factored-temp-region](legal/L26-factored-temp-region.md) | a `Box` with a factored field in `R3 : Box` | factored field in a temporary region; the only consumable location left at `R3` is the root (roots premise), masked | 8 | none stated | `body_output_at_R3`, `masked`, `local_reads` |

### Recursive programs (L27–L56)

Lean: `mechanization/lean/SoCal/Examples/Recursive/`, namespaces
`SoCal.Examples.Recursive.L27` … `L56`, over the library `Recursive/Lib.lean` (its datatype and
function declarations are maintained in `programs/recursive.library.json`, which L27–L56 select from). The
datatypes are `Nat = Z | S Nat`, `Tree = Leaf | Node Nat Tree Tree` (payload factored),
`List = Nil | Cons Nat List` (head factored), `Bool = F | T` and
`Shape = Tip | Fork Shape Shape`. Each main expression builds its inputs in local regions
and writes the result at the bootstrap location `L0^R0`.

Each file proves:
- `checked` (the source checks, evaluated by the kernel) and `admitted`;
- `run`: exactly the stated number of steps to `locval(L0^R0)`, the final store's size,
  its events at `R0` (`resultEvents`), `WriteOnce`, a `VWF` traversal at `R0.ε` whose
  value is the expected result, and the well-formedness of that final configuration;
- `safe`: `thm_type_safety` for the program, one datatype `τ` for the initial configuration
  and every configuration reached from it;
- `expected_eq`: the expected result equals a Lean reference function on the input;
- `listing`, generated with the page's listing from the canonical program file and compared with
  the printed program by `#guard`;
- `main_builds_input`, `uses_lib`: the program is `Lib`'s template at the inputs, with `Lib`'s
  datatypes and functions;
- `claim_execution`, `claim_type_safety`: the catalog's claims (each page's **Checked claims**).

Only the one run on the given input is proved. That every run terminates, and the behaviour on
other inputs, are not claimed. No two examples compute the same function on the same input, but
several share a library template: `treeMap` (L27–L32, with different payload functions and
subtree orders), `treeFold` (L34–L39, with different leaf values and combining steps) and
`listMap` (L45).
L27–L42 and L53–L56 are recursive tree computations. The run column counts steps; the store
column gives the final store's events, total and at `R0`.

| ID | program | family | result | run | store |
|---|---|---|---|---:|---:|
| L27 [inc-tree](legal/L27-inc-tree.md) | `incTree`, a tree map adding one to every payload | tree map | `Node 3 (Node 1 Leaf (Node 2 Leaf Leaf)) (Node 4 Leaf Leaf)` | 167 | 42 / 23 |
| L28 [double-tree](legal/L28-double-tree.md) | `doubleTree`, a tree map doubling every payload | tree map | `Node 2 (Node 4 (Node 0 Leaf Leaf) Leaf) Leaf` | 112 | 29 / 16 |
| L29 [zero-tree](legal/L29-zero-tree.md) | `zeroTree`, a tree map replacing every payload by `Z` | tree map | `Node 0 (Node 0 Leaf (Node 0 Leaf Leaf)) (Node 0 Leaf Leaf)` | 113 | 32 / 13 |
| L30 [copy-tree](legal/L30-copy-tree.md) | `copyTree`, a copy of a tree | tree transformation | `Node 1 (Node 2 (Node 0 Leaf Leaf) Leaf) Leaf` | 103 | 26 / 13 |
| L31 [mirror](legal/L31-mirror.md) | `mirror`, a tree with its subtrees swapped at every node | tree transformation | `Node 2 (Node 3 Leaf Leaf) (Node 0 (Node 1 Leaf Leaf) Leaf)` | 151 | 38 / 19 |
| L32 [mirror-inc](legal/L32-mirror-inc.md) | `mirrorInc`, a mirror that also adds one to every payload | tree transformation | `Node 1 Leaf (Node 2 Leaf Leaf)` | 71 | 18 / 10 |
| L33 [shape](legal/L33-shape.md) | `shape`, the shape of a tree as a value of another datatype | tree transformation | `Fork (Fork Tip (Fork Tip Tip)) (Fork Tip Tip)` | 101 | 28 / 9 |
| L34 [size](legal/L34-size.md) | `size`, the number of nodes of a tree | tree reduction | `4` | 157 | 36 / 5 |
| L35 [leaves](legal/L35-leaves.md) | `leaves`, the number of `Leaf`s of a tree | tree reduction | `5` | 200 | 45 / 6 |
| L36 [height](legal/L36-height.md) | `height`, the height of a tree | tree reduction | `3` | 113 | 26 / 4 |
| L37 [sum-tree](legal/L37-sum-tree.md) | `sumTree`, the sum of the payloads of a tree | tree reduction | `6` | 237 | 48 / 7 |
| L38 [max-tree](legal/L38-max-tree.md) | `maxTree`, the largest payload of a tree | tree reduction | `3` | 218 | 44 / 4 |
| L39 [count-zeros](legal/L39-count-zeros.md) | `countZeros`, the number of nodes whose payload is `Z` | tree reduction | `2` | 131 | 28 / 3 |
| L40 [to-list](legal/L40-to-list.md) | `toList`, the payloads of a tree in preorder | tree reduction (conversion) | `[2, 0, 1, 3]` | 252 | 55 / 15 |
| L41 [all-zero](legal/L41-all-zero.md) | `allZero`, whether every payload of a tree is `Z` | tree predicate | `F` | 58 | 14 / 1 |
| L42 [member](legal/L42-member.md) | `member k t`, whether some payload of `t` equals `k` | tree predicate | `T` | 114 | 27 / 1 |
| L43 [even-odd](legal/L43-even-odd.md) | `even` and `odd`, mutually recursive | Nat predicate (mutual recursion) | `F` | 32 | 7 / 1 |
| L44 [eq-nat](legal/L44-eq-nat.md) | `eqNat`, equality of unary numerals | Nat predicate | `T` | 39 | 9 / 1 |
| L45 [map-succ](legal/L45-map-succ.md) | `mapSucc`, a list map adding one to every element | list map | `[1, 3, 2]` | 91 | 23 / 13 |
| L46 [append](legal/L46-append.md) | `append`, list concatenation, with an empty second list | list function | `[2, 0]` | 61 | 15 / 7 |
| L47 [length](legal/L47-length.md) | `length`, the length of a list | list reduction | `4` | 66 | 19 / 5 |
| L48 [sum-list](legal/L48-sum-list.md) | `sumList`, the sum of a list | list reduction | `6` | 174 | 37 / 7 |
| L49 [reverse](legal/L49-reverse.md) | `reverse`, list reversal with an accumulator | list function (accumulator) | `[3, 2, 1]` | 238 | 52 / 13 |
| L50 [zip-add](legal/L50-zip-add.md) | `zipAdd`, pointwise sums of two lists | list function | `[3]` | 79 | 21 / 6 |
| L51 [mul](legal/L51-mul.md) | `mul`, multiplication by repeated addition | Nat arithmetic (region allocation) | `6` | 91 | 19 / 7 |
| L52 [fib](legal/L52-fib.md) | `fib`, Fibonacci numbers with two recursive calls | Nat arithmetic (region allocation) | `5` | 236 | 41 / 6 |
| L53 [sum-inc-tree](legal/L53-sum-inc-tree.md) | `sumTree (incTree t)` | composition | `10` | 409 | 83 / 11 |
| L54 [size-mirror](legal/L54-size-mirror.md) | `size (mirror t)` | composition | `3` | 181 | 39 / 4 |
| L55 [sum-to-list](legal/L55-sum-to-list.md) | `sumList (toList t)` | composition | `6` | 383 | 77 / 7 |
| L56 [two-regions](legal/L56-two-regions.md) | `add (sumTree t) (size t)`, results in two caller-provided regions | region allocation (composition) | `10` | 397 | 76 / 11 |

Restrictions the programs respect:
- **Locations for results.** An argument is a value, so every intermediate result needs a
  location. Reductions compute recursive results into local regions.
- **Written once.** A value is written once, in its own region. A result that reuses part of
  an input copies it (`mirror` copies payloads, `append` its second list, `rev` its
  accumulator at every step).
- **Unary numerals.** `n` occupies `n + 1` cells.
- **Distinct names.** Function declarations use disjoint name ranges (def:singlybound), and
  their scheme regions are distinct (consistent annotations).

The checkers are tested against the hand-verified collection
in `Recursive/Validation.lean` (`README.md`).

### Canonical programs

All numbered examples, L01–L57 and I01–I39 (96 pages, 103 program or configuration files), are authored once in `programs/`
(`programs/FORMAT.md`; L02–L04, the adequacy witness's programs, are generated into one shared module
that `Adequacy/Witness.lean` imports; I31–I33 are runtime configurations, `<ID>.configuration.json`, each rejected by
`CfgWF` at every `Θ` and `τ`); L19 and L20 each have two program variants on one page (`L19.Z` and `L19.S`, `L20.Z` and `L20.S`: the scrutinee `Z` or `S Z`), and so do I05 (`I05.Nat`, `I05.Tree`) and I39 (`I39.P1`, `I39.P2`), both variants rejected at every bootstrap, I29 (`I29.P`, `I29.Ps`) and I38 (`I38.PBad`, `I38.PDrop`), both rejected at their program's bootstrap, and I09, whose variant `I09.P` is rejected at every bootstrap and `I09.Pout` admitted; each variant has its own program file, claims, listing and claims table; their listings and their Lean program data, and for L07, L12 and I05's `Tree` variant also their
Rocq program data, are generated from those files, and their proofs import the generated data
(`CONTRIBUTING.md`, "The example collection"). L57 was added in the canonical format only and is checked
with the verified checkers above; every other numbered example was migrated from hand-written Lean data. I40
(a premise-independence derivation, not a program) and the illustrations X01, X02 have no canonical file:
I40's theorem `hne_only` is stated on its page, and X01, X02 make no checked claim.
Each of their pages has a generated **Checked claims** table: each claim (admission, a run with its
result, type safety, or rejection) with its expected data and the Lean and Rocq theorems, each checked
in the prover build against the claim's statement shape; for a run, the table says whether each
prover's theorem is a counted run with its result, an uncounted one, or a standalone fact. The events
listed for a run are those at the bootstrap region (a projection of the final store); an execution
marked **whole store** (L01–L06, L08–L11, L13–L57) also claims the size of the whole final store and that it writes no
address twice. The second table below is generated from the claims files and links to each claim. The rest of this catalog is
maintained by hand.

| ID | program | family | result | run | store |
|---|---|---|---|---:|---:|
| L57 [monus](legal/L57-monus.md) | `monus 3 1`, truncated subtraction recursing on both arguments | Nat arithmetic (canonical) | `S (S Z)` | 37 | 9 / 3 |

<!-- claims-index:begin -->
<!-- generated by mechanization/tools/examples.py from programs/manifest.json and the claims files; do not edit -->

| ID | source | claims (provers that check them) |
|---|---|---|
| [L01](legal/L01-unit.md) | [`L01.program.json`](programs/L01.program.json) | [admission](legal/L01-unit.md#claim-l01-admission) (Lean); [execution (run with result, whole store)](legal/L01-unit.md#claim-l01-execution) (Lean); [type safety](legal/L01-unit.md#claim-l01-type-safety) (Lean) |
| [L02](legal/L02-nat-sz.md) | [`L02.program.json`](programs/L02.program.json) | [admission](legal/L02-nat-sz.md#claim-l02-admission) (Lean); [execution (run with result, whole store)](legal/L02-nat-sz.md#claim-l02-execution) (Lean); [type safety](legal/L02-nat-sz.md#claim-l02-type-safety) (Lean) |
| [L03](legal/L03-nat-case.md) | [`L03.program.json`](programs/L03.program.json) | [admission](legal/L03-nat-case.md#claim-l03-admission) (Lean); [execution (run with result, whole store)](legal/L03-nat-case.md#claim-l03-execution) (Lean); [type safety](legal/L03-nat-case.md#claim-l03-type-safety) (Lean) |
| [L04](legal/L04-nat-call.md) | [`L04.program.json`](programs/L04.program.json) | [admission](legal/L04-nat-call.md#claim-l04-admission) (Lean); [execution (run with result, whole store)](legal/L04-nat-call.md#claim-l04-execution) (Lean); [type safety](legal/L04-nat-call.md#claim-l04-type-safety) (Lean) |
| [L05](legal/L05-box-field.md) | [`L05.program.json`](programs/L05.program.json) | [admission](legal/L05-box-field.md#claim-l05-admission) (Lean); [execution (run with result, whole store)](legal/L05-box-field.md#claim-l05-execution) (Lean); [type safety](legal/L05-box-field.md#claim-l05-type-safety) (Lean) |
| [L06](legal/L06-pair-fields.md) | [`L06.program.json`](programs/L06.program.json) | [admission](legal/L06-pair-fields.md#claim-l06-admission) (Lean); [execution (run with result, whole store)](legal/L06-pair-fields.md#claim-l06-execution) (Lean); [type safety](legal/L06-pair-fields.md#claim-l06-type-safety) (Lean) |
| [L13](legal/L13-shadow.md) | [`L13.program.json`](programs/L13.program.json) | [admission](legal/L13-shadow.md#claim-l13-admission) (Lean); [execution (run with result, whole store)](legal/L13-shadow.md#claim-l13-execution) (Lean); [type safety](legal/L13-shadow.md#claim-l13-type-safety) (Lean) |
| [L07](legal/L07-tree-node.md) | [`L07.program.json`](programs/L07.program.json) | [admission](legal/L07-tree-node.md#claim-l07-admission) (Lean + Rocq); [execution (run with result)](legal/L07-tree-node.md#claim-l07-execution) (Lean + Rocq); [type safety](legal/L07-tree-node.md#claim-l07-type-safety) (Lean + Rocq) |
| [L08](legal/L08-letregion.md) | [`L08.program.json`](programs/L08.program.json) | [admission](legal/L08-letregion.md#claim-l08-admission) (Lean); [execution (run with result, whole store)](legal/L08-letregion.md#claim-l08-execution) (Lean); [type safety](legal/L08-letregion.md#claim-l08-type-safety) (Lean) |
| [L09](legal/L09-call-case.md) | [`L09.program.json`](programs/L09.program.json) | [admission](legal/L09-call-case.md#claim-l09-admission) (Lean); [execution (run with result, whole store)](legal/L09-call-case.md#claim-l09-execution) (Lean); [type safety](legal/L09-call-case.md#claim-l09-type-safety) (Lean) |
| [L10](legal/L10-alias-args.md) | [`L10.program.json`](programs/L10.program.json) | [admission](legal/L10-alias-args.md#claim-l10-admission) (Lean); [execution (run with result, whole store)](legal/L10-alias-args.md#claim-l10-execution) (Lean); [type safety](legal/L10-alias-args.md#claim-l10-type-safety) (Lean) |
| [L11](legal/L11-param-result-region.md) | [`L11.program.json`](programs/L11.program.json) | [admission](legal/L11-param-result-region.md#claim-l11-admission) (Lean); [execution (run with result, whole store)](legal/L11-param-result-region.md#claim-l11-execution) (Lean); [type safety](legal/L11-param-result-region.md#claim-l11-type-safety) (Lean) |
| [L16](legal/L16-two-calls.md) | [`L16.program.json`](programs/L16.program.json) | [admission](legal/L16-two-calls.md#claim-l16-admission) (Lean); [execution (run with result, whole store)](legal/L16-two-calls.md#claim-l16-execution) (Lean); [type safety](legal/L16-two-calls.md#claim-l16-type-safety) (Lean) |
| [L12](legal/L12-copy-nat.md) | [`L12.program.json`](programs/L12.program.json) | [admission](legal/L12-copy-nat.md#claim-l12-admission) (Lean + Rocq); [execution (run with result)](legal/L12-copy-nat.md#claim-l12-execution) (Lean + Rocq); [type safety](legal/L12-copy-nat.md#claim-l12-type-safety) (Lean + Rocq) |
| [I05](illegal/I05-AfterUnwritten.md) variant [`Nat`](illegal/I05-AfterUnwritten.md#listing-i05-nat) | [`I05.Nat.program.json`](programs/I05.Nat.program.json) | [rejection](illegal/I05-AfterUnwritten.md#claim-i05-nat-rejection) (Lean) |
| [I05](illegal/I05-AfterUnwritten.md) variant [`Tree`](illegal/I05-AfterUnwritten.md#listing-i05-tree) | [`I05.Tree.program.json`](programs/I05.Tree.program.json) | [rejection](illegal/I05-AfterUnwritten.md#claim-i05-tree-rejection) (Lean + Rocq) |
| [L57](legal/L57-monus.md) | [`L57.program.json`](programs/L57.program.json) | [admission](legal/L57-monus.md#claim-l57-admission) (Lean); [execution (run with result, whole store)](legal/L57-monus.md#claim-l57-execution) (Lean); [type safety](legal/L57-monus.md#claim-l57-type-safety) (Lean) |
| [L14](legal/L14-tree-case.md) | [`L14.program.json`](programs/L14.program.json) | [admission](legal/L14-tree-case.md#claim-l14-admission) (Lean); [execution (run with result, whole store)](legal/L14-tree-case.md#claim-l14-execution) (Lean); [type safety](legal/L14-tree-case.md#claim-l14-type-safety) (Lean) |
| [L17](legal/L17-temp-region.md) | [`L17.program.json`](programs/L17.program.json) | [admission](legal/L17-temp-region.md#claim-l17-admission) (Lean); [execution (run with result, whole store)](legal/L17-temp-region.md#claim-l17-execution) (Lean); [type safety](legal/L17-temp-region.md#claim-l17-type-safety) (Lean) |
| [L18](legal/L18-case-branch-region.md) | [`L18.program.json`](programs/L18.program.json) | [admission](legal/L18-case-branch-region.md#claim-l18-admission) (Lean); [execution (run with result, whole store)](legal/L18-case-branch-region.md#claim-l18-execution) (Lean); [type safety](legal/L18-case-branch-region.md#claim-l18-type-safety) (Lean) |
| [L19](legal/L19-branch-regions-differ.md) variant [`Z`](legal/L19-branch-regions-differ.md#listing-l19-z) | [`L19.Z.program.json`](programs/L19.Z.program.json) | [admission](legal/L19-branch-regions-differ.md#claim-l19-z-admission) (Lean); [execution (run with result, whole store)](legal/L19-branch-regions-differ.md#claim-l19-z-execution) (Lean); [type safety](legal/L19-branch-regions-differ.md#claim-l19-z-type-safety) (Lean) |
| [L19](legal/L19-branch-regions-differ.md) variant [`S`](legal/L19-branch-regions-differ.md#listing-l19-s) | [`L19.S.program.json`](programs/L19.S.program.json) | [admission](legal/L19-branch-regions-differ.md#claim-l19-s-admission) (Lean); [execution (run with result, whole store)](legal/L19-branch-regions-differ.md#claim-l19-s-execution) (Lean); [type safety](legal/L19-branch-regions-differ.md#claim-l19-s-type-safety) (Lean) |
| [L20](legal/L20-branch-region-types.md) variant [`Z`](legal/L20-branch-region-types.md#listing-l20-z) | [`L20.Z.program.json`](programs/L20.Z.program.json) | [admission](legal/L20-branch-region-types.md#claim-l20-z-admission) (Lean); [execution (run with result, whole store)](legal/L20-branch-region-types.md#claim-l20-z-execution) (Lean); [type safety](legal/L20-branch-region-types.md#claim-l20-z-type-safety) (Lean) |
| [L20](legal/L20-branch-region-types.md) variant [`S`](legal/L20-branch-region-types.md#listing-l20-s) | [`L20.S.program.json`](programs/L20.S.program.json) | [admission](legal/L20-branch-region-types.md#claim-l20-s-admission) (Lean); [execution (run with result, whole store)](legal/L20-branch-region-types.md#claim-l20-s-execution) (Lean); [type safety](legal/L20-branch-region-types.md#claim-l20-s-type-safety) (Lean) |
| [L23](legal/L23-recursive-local.md) | [`L23.program.json`](programs/L23.program.json) | [admission](legal/L23-recursive-local.md#claim-l23-admission) (Lean); [execution (run with result, whole store)](legal/L23-recursive-local.md#claim-l23-execution) (Lean); [type safety](legal/L23-recursive-local.md#claim-l23-type-safety) (Lean) |
| [L25](legal/L25-caller-region-after-local.md) | [`L25.program.json`](programs/L25.program.json) | [admission](legal/L25-caller-region-after-local.md#claim-l25-admission) (Lean); [execution (run with result, whole store)](legal/L25-caller-region-after-local.md#claim-l25-execution) (Lean); [type safety](legal/L25-caller-region-after-local.md#claim-l25-type-safety) (Lean) |
| [L15](legal/L15-list-cons.md) | [`L15.program.json`](programs/L15.program.json) | [admission](legal/L15-list-cons.md#claim-l15-admission) (Lean); [execution (run with result, whole store)](legal/L15-list-cons.md#claim-l15-execution) (Lean); [type safety](legal/L15-list-cons.md#claim-l15-type-safety) (Lean) |
| [L21](legal/L21-fun-local-region.md) | [`L21.program.json`](programs/L21.program.json) | [admission](legal/L21-fun-local-region.md#claim-l21-admission) (Lean); [execution (run with result, whole store)](legal/L21-fun-local-region.md#claim-l21-execution) (Lean); [type safety](legal/L21-fun-local-region.md#claim-l21-type-safety) (Lean) |
| [L22](legal/L22-repeated-calls.md) | [`L22.program.json`](programs/L22.program.json) | [admission](legal/L22-repeated-calls.md#claim-l22-admission) (Lean); [execution (run with result, whole store)](legal/L22-repeated-calls.md#claim-l22-execution) (Lean); [type safety](legal/L22-repeated-calls.md#claim-l22-type-safety) (Lean) |
| [L24](legal/L24-nested-scopes.md) | [`L24.program.json`](programs/L24.program.json) | [admission](legal/L24-nested-scopes.md#claim-l24-admission) (Lean); [execution (run with result, whole store)](legal/L24-nested-scopes.md#claim-l24-execution) (Lean); [type safety](legal/L24-nested-scopes.md#claim-l24-type-safety) (Lean) |
| [L26](legal/L26-factored-temp-region.md) | [`L26.program.json`](programs/L26.program.json) | [admission](legal/L26-factored-temp-region.md#claim-l26-admission) (Lean); [execution (run with result, whole store)](legal/L26-factored-temp-region.md#claim-l26-execution) (Lean); [type safety](legal/L26-factored-temp-region.md#claim-l26-type-safety) (Lean) |
| [L27](legal/L27-inc-tree.md) | [`L27.program.json`](programs/L27.program.json) | [admission](legal/L27-inc-tree.md#claim-l27-admission) (Lean); [execution (run with result, whole store)](legal/L27-inc-tree.md#claim-l27-execution) (Lean); [type safety](legal/L27-inc-tree.md#claim-l27-type-safety) (Lean) |
| [L28](legal/L28-double-tree.md) | [`L28.program.json`](programs/L28.program.json) | [admission](legal/L28-double-tree.md#claim-l28-admission) (Lean); [execution (run with result, whole store)](legal/L28-double-tree.md#claim-l28-execution) (Lean); [type safety](legal/L28-double-tree.md#claim-l28-type-safety) (Lean) |
| [L29](legal/L29-zero-tree.md) | [`L29.program.json`](programs/L29.program.json) | [admission](legal/L29-zero-tree.md#claim-l29-admission) (Lean); [execution (run with result, whole store)](legal/L29-zero-tree.md#claim-l29-execution) (Lean); [type safety](legal/L29-zero-tree.md#claim-l29-type-safety) (Lean) |
| [L30](legal/L30-copy-tree.md) | [`L30.program.json`](programs/L30.program.json) | [admission](legal/L30-copy-tree.md#claim-l30-admission) (Lean); [execution (run with result, whole store)](legal/L30-copy-tree.md#claim-l30-execution) (Lean); [type safety](legal/L30-copy-tree.md#claim-l30-type-safety) (Lean) |
| [L31](legal/L31-mirror.md) | [`L31.program.json`](programs/L31.program.json) | [admission](legal/L31-mirror.md#claim-l31-admission) (Lean); [execution (run with result, whole store)](legal/L31-mirror.md#claim-l31-execution) (Lean); [type safety](legal/L31-mirror.md#claim-l31-type-safety) (Lean) |
| [L32](legal/L32-mirror-inc.md) | [`L32.program.json`](programs/L32.program.json) | [admission](legal/L32-mirror-inc.md#claim-l32-admission) (Lean); [execution (run with result, whole store)](legal/L32-mirror-inc.md#claim-l32-execution) (Lean); [type safety](legal/L32-mirror-inc.md#claim-l32-type-safety) (Lean) |
| [L33](legal/L33-shape.md) | [`L33.program.json`](programs/L33.program.json) | [admission](legal/L33-shape.md#claim-l33-admission) (Lean); [execution (run with result, whole store)](legal/L33-shape.md#claim-l33-execution) (Lean); [type safety](legal/L33-shape.md#claim-l33-type-safety) (Lean) |
| [L34](legal/L34-size.md) | [`L34.program.json`](programs/L34.program.json) | [admission](legal/L34-size.md#claim-l34-admission) (Lean); [execution (run with result, whole store)](legal/L34-size.md#claim-l34-execution) (Lean); [type safety](legal/L34-size.md#claim-l34-type-safety) (Lean) |
| [L35](legal/L35-leaves.md) | [`L35.program.json`](programs/L35.program.json) | [admission](legal/L35-leaves.md#claim-l35-admission) (Lean); [execution (run with result, whole store)](legal/L35-leaves.md#claim-l35-execution) (Lean); [type safety](legal/L35-leaves.md#claim-l35-type-safety) (Lean) |
| [L36](legal/L36-height.md) | [`L36.program.json`](programs/L36.program.json) | [admission](legal/L36-height.md#claim-l36-admission) (Lean); [execution (run with result, whole store)](legal/L36-height.md#claim-l36-execution) (Lean); [type safety](legal/L36-height.md#claim-l36-type-safety) (Lean) |
| [L37](legal/L37-sum-tree.md) | [`L37.program.json`](programs/L37.program.json) | [admission](legal/L37-sum-tree.md#claim-l37-admission) (Lean); [execution (run with result, whole store)](legal/L37-sum-tree.md#claim-l37-execution) (Lean); [type safety](legal/L37-sum-tree.md#claim-l37-type-safety) (Lean) |
| [L38](legal/L38-max-tree.md) | [`L38.program.json`](programs/L38.program.json) | [admission](legal/L38-max-tree.md#claim-l38-admission) (Lean); [execution (run with result, whole store)](legal/L38-max-tree.md#claim-l38-execution) (Lean); [type safety](legal/L38-max-tree.md#claim-l38-type-safety) (Lean) |
| [L39](legal/L39-count-zeros.md) | [`L39.program.json`](programs/L39.program.json) | [admission](legal/L39-count-zeros.md#claim-l39-admission) (Lean); [execution (run with result, whole store)](legal/L39-count-zeros.md#claim-l39-execution) (Lean); [type safety](legal/L39-count-zeros.md#claim-l39-type-safety) (Lean) |
| [L40](legal/L40-to-list.md) | [`L40.program.json`](programs/L40.program.json) | [admission](legal/L40-to-list.md#claim-l40-admission) (Lean); [execution (run with result, whole store)](legal/L40-to-list.md#claim-l40-execution) (Lean); [type safety](legal/L40-to-list.md#claim-l40-type-safety) (Lean) |
| [L41](legal/L41-all-zero.md) | [`L41.program.json`](programs/L41.program.json) | [admission](legal/L41-all-zero.md#claim-l41-admission) (Lean); [execution (run with result, whole store)](legal/L41-all-zero.md#claim-l41-execution) (Lean); [type safety](legal/L41-all-zero.md#claim-l41-type-safety) (Lean) |
| [L42](legal/L42-member.md) | [`L42.program.json`](programs/L42.program.json) | [admission](legal/L42-member.md#claim-l42-admission) (Lean); [execution (run with result, whole store)](legal/L42-member.md#claim-l42-execution) (Lean); [type safety](legal/L42-member.md#claim-l42-type-safety) (Lean) |
| [L43](legal/L43-even-odd.md) | [`L43.program.json`](programs/L43.program.json) | [admission](legal/L43-even-odd.md#claim-l43-admission) (Lean); [execution (run with result, whole store)](legal/L43-even-odd.md#claim-l43-execution) (Lean); [type safety](legal/L43-even-odd.md#claim-l43-type-safety) (Lean) |
| [L44](legal/L44-eq-nat.md) | [`L44.program.json`](programs/L44.program.json) | [admission](legal/L44-eq-nat.md#claim-l44-admission) (Lean); [execution (run with result, whole store)](legal/L44-eq-nat.md#claim-l44-execution) (Lean); [type safety](legal/L44-eq-nat.md#claim-l44-type-safety) (Lean) |
| [L45](legal/L45-map-succ.md) | [`L45.program.json`](programs/L45.program.json) | [admission](legal/L45-map-succ.md#claim-l45-admission) (Lean); [execution (run with result, whole store)](legal/L45-map-succ.md#claim-l45-execution) (Lean); [type safety](legal/L45-map-succ.md#claim-l45-type-safety) (Lean) |
| [L46](legal/L46-append.md) | [`L46.program.json`](programs/L46.program.json) | [admission](legal/L46-append.md#claim-l46-admission) (Lean); [execution (run with result, whole store)](legal/L46-append.md#claim-l46-execution) (Lean); [type safety](legal/L46-append.md#claim-l46-type-safety) (Lean) |
| [L47](legal/L47-length.md) | [`L47.program.json`](programs/L47.program.json) | [admission](legal/L47-length.md#claim-l47-admission) (Lean); [execution (run with result, whole store)](legal/L47-length.md#claim-l47-execution) (Lean); [type safety](legal/L47-length.md#claim-l47-type-safety) (Lean) |
| [L48](legal/L48-sum-list.md) | [`L48.program.json`](programs/L48.program.json) | [admission](legal/L48-sum-list.md#claim-l48-admission) (Lean); [execution (run with result, whole store)](legal/L48-sum-list.md#claim-l48-execution) (Lean); [type safety](legal/L48-sum-list.md#claim-l48-type-safety) (Lean) |
| [L49](legal/L49-reverse.md) | [`L49.program.json`](programs/L49.program.json) | [admission](legal/L49-reverse.md#claim-l49-admission) (Lean); [execution (run with result, whole store)](legal/L49-reverse.md#claim-l49-execution) (Lean); [type safety](legal/L49-reverse.md#claim-l49-type-safety) (Lean) |
| [L50](legal/L50-zip-add.md) | [`L50.program.json`](programs/L50.program.json) | [admission](legal/L50-zip-add.md#claim-l50-admission) (Lean); [execution (run with result, whole store)](legal/L50-zip-add.md#claim-l50-execution) (Lean); [type safety](legal/L50-zip-add.md#claim-l50-type-safety) (Lean) |
| [L51](legal/L51-mul.md) | [`L51.program.json`](programs/L51.program.json) | [admission](legal/L51-mul.md#claim-l51-admission) (Lean); [execution (run with result, whole store)](legal/L51-mul.md#claim-l51-execution) (Lean); [type safety](legal/L51-mul.md#claim-l51-type-safety) (Lean) |
| [L52](legal/L52-fib.md) | [`L52.program.json`](programs/L52.program.json) | [admission](legal/L52-fib.md#claim-l52-admission) (Lean); [execution (run with result, whole store)](legal/L52-fib.md#claim-l52-execution) (Lean); [type safety](legal/L52-fib.md#claim-l52-type-safety) (Lean) |
| [L53](legal/L53-sum-inc-tree.md) | [`L53.program.json`](programs/L53.program.json) | [admission](legal/L53-sum-inc-tree.md#claim-l53-admission) (Lean); [execution (run with result, whole store)](legal/L53-sum-inc-tree.md#claim-l53-execution) (Lean); [type safety](legal/L53-sum-inc-tree.md#claim-l53-type-safety) (Lean) |
| [L54](legal/L54-size-mirror.md) | [`L54.program.json`](programs/L54.program.json) | [admission](legal/L54-size-mirror.md#claim-l54-admission) (Lean); [execution (run with result, whole store)](legal/L54-size-mirror.md#claim-l54-execution) (Lean); [type safety](legal/L54-size-mirror.md#claim-l54-type-safety) (Lean) |
| [L55](legal/L55-sum-to-list.md) | [`L55.program.json`](programs/L55.program.json) | [admission](legal/L55-sum-to-list.md#claim-l55-admission) (Lean); [execution (run with result, whole store)](legal/L55-sum-to-list.md#claim-l55-execution) (Lean); [type safety](legal/L55-sum-to-list.md#claim-l55-type-safety) (Lean) |
| [L56](legal/L56-two-regions.md) | [`L56.program.json`](programs/L56.program.json) | [admission](legal/L56-two-regions.md#claim-l56-admission) (Lean); [execution (run with result, whole store)](legal/L56-two-regions.md#claim-l56-execution) (Lean); [type safety](legal/L56-two-regions.md#claim-l56-type-safety) (Lean) |
| [I06](illegal/I06-NonExhaustive.md) | [`I06.program.json`](programs/I06.program.json) | [rejection](illegal/I06-NonExhaustive.md#claim-i06-rejection) (Lean) |
| [I01](illegal/I01-DoubleWrite.md) | [`I01.program.json`](programs/I01.program.json) | [rejection](illegal/I01-DoubleWrite.md#claim-i01-rejection) (Lean) |
| [I02](illegal/I02-Arity.md) | [`I02.program.json`](programs/I02.program.json) | [rejection](illegal/I02-Arity.md#claim-i02-rejection) (Lean) |
| [I03](illegal/I03-WrongDatatype.md) | [`I03.program.json`](programs/I03.program.json) | [rejection at bootstrap types other than `U`](illegal/I03-WrongDatatype.md#claim-i03-rejection) (Lean) |
| [I04](illegal/I04-UnboundVar.md) | [`I04.program.json`](programs/I04.program.json) | [rejection](illegal/I04-UnboundVar.md#claim-i04-rejection) (Lean) |
| [I07](illegal/I07-DuplicateClause.md) | [`I07.program.json`](programs/I07.program.json) | [rejection](illegal/I07-DuplicateClause.md#claim-i07-rejection) (Lean) |
| [I08](illegal/I08-EmptyCase.md) | [`I08.program.json`](programs/I08.program.json) | [rejection](illegal/I08-EmptyCase.md#claim-i08-rejection) (Lean) |
| [I09](illegal/I09-BranchMismatch.md) variant [`P`](illegal/I09-BranchMismatch.md#listing-i09-p) | [`I09.P.program.json`](programs/I09.P.program.json) | [rejection](illegal/I09-BranchMismatch.md#claim-i09-p-rejection) (Lean) |
| [I09](illegal/I09-BranchMismatch.md) variant [`Pout`](illegal/I09-BranchMismatch.md#listing-i09-pout) | [`I09.Pout.program.json`](programs/I09.Pout.program.json) | [admission](illegal/I09-BranchMismatch.md#claim-i09-pout-admission) (Lean) |
| [I10](illegal/I10-BranchBinderResult.md) | [`I10.program.json`](programs/I10.program.json) | [rejection](illegal/I10-BranchBinderResult.md#claim-i10-rejection) (Lean) |
| [I20](illegal/I20-DupConstructor.md) | [`I20.program.json`](programs/I20.program.json) | [rejection](illegal/I20-DupConstructor.md#claim-i20-rejection) (Lean) |
| [I21](illegal/I21-UndeclaredField.md) | [`I21.program.json`](programs/I21.program.json) | [rejection](illegal/I21-UndeclaredField.md#claim-i21-rejection) (Lean) |
| [I22](illegal/I22-CyclicFactoring.md) | [`I22.program.json`](programs/I22.program.json) | [rejection](illegal/I22-CyclicFactoring.md#claim-i22-rejection) (Lean) |
| [I23](illegal/I23-FieldOrder.md) | [`I23.program.json`](programs/I23.program.json) | [rejection](illegal/I23-FieldOrder.md#claim-i23-rejection) (Lean) |
| [I24](illegal/I24-EmptyDatatype.md) | [`I24.program.json`](programs/I24.program.json) | [rejection](illegal/I24-EmptyDatatype.md#claim-i24-rejection) (Lean) |
| [I25](illegal/I25-DupFunctionName.md) | [`I25.program.json`](programs/I25.program.json) | [rejection](illegal/I25-DupFunctionName.md#claim-i25-rejection) (Lean) |
| [I26](illegal/I26-SourceLocval.md) | [`I26.program.json`](programs/I26.program.json) | [rejection](illegal/I26-SourceLocval.md#claim-i26-rejection) (Lean) |
| [I11](illegal/I11-LetRegionTypeMismatch.md) | [`I11.program.json`](programs/I11.program.json) | [rejection](illegal/I11-LetRegionTypeMismatch.md#claim-i11-rejection) (Lean) |
| [I12](illegal/I12-LetRegionEscape.md) | [`I12.program.json`](programs/I12.program.json) | [rejection](illegal/I12-LetRegionEscape.md#claim-i12-rejection) (Lean) |
| [I13](illegal/I13-FieldBeforeWrite.md) | [`I13.program.json`](programs/I13.program.json) | [rejection](illegal/I13-FieldBeforeWrite.md#claim-i13-rejection) (Lean) |
| [I14](illegal/I14-SkippedFieldChain.md) | [`I14.program.json`](programs/I14.program.json) | [rejection](illegal/I14-SkippedFieldChain.md#claim-i14-rejection) (Lean) |
| [I15](illegal/I15-CallArgType.md) | [`I15.program.json`](programs/I15.program.json) | [rejection](illegal/I15-CallArgType.md#claim-i15-rejection) (Lean) |
| [I16](illegal/I16-CallArity.md) | [`I16.program.json`](programs/I16.program.json) | [rejection](illegal/I16-CallArity.md#claim-i16-rejection) (Lean) |
| [I17](illegal/I17-CallOutputWritten.md) | [`I17.program.json`](programs/I17.program.json) | [rejection](illegal/I17-CallOutputWritten.md#claim-i17-rejection) (Lean) |
| [I18](illegal/I18-CallInconsistentRegions.md) | [`I18.program.json`](programs/I18.program.json) | [rejection](illegal/I18-CallInconsistentRegions.md#claim-i18-rejection) (Lean) |
| [I19](illegal/I19-FunBodyIllTyped.md) | [`I19.program.json`](programs/I19.program.json) | [rejection](illegal/I19-FunBodyIllTyped.md#claim-i19-rejection) (Lean) |
| [I28](illegal/I28-SchemeRegionTwoTypes.md) | [`I28.program.json`](programs/I28.program.json) | [rejection](illegal/I28-SchemeRegionTwoTypes.md#claim-i28-rejection) (Lean) |
| [I27](illegal/I27-BinderReuseAcrossBranches.md) | [`I27.program.json`](programs/I27.program.json) | [rejection](illegal/I27-BinderReuseAcrossBranches.md#claim-i27-rejection) (Lean) |
| [I29](illegal/I29-UndeclaredAnnotation.md) variant [`P`](illegal/I29-UndeclaredAnnotation.md#listing-i29-p) | [`I29.P.program.json`](programs/I29.P.program.json) | [rejection](illegal/I29-UndeclaredAnnotation.md#claim-i29-p-rejection) (Lean) |
| [I29](illegal/I29-UndeclaredAnnotation.md) variant [`Ps`](illegal/I29-UndeclaredAnnotation.md#listing-i29-ps) | [`I29.Ps.program.json`](programs/I29.Ps.program.json) | [rejection](illegal/I29-UndeclaredAnnotation.md#claim-i29-ps-rejection) (Lean) |
| [I30](illegal/I30-BootAtomRebound.md) | [`I30.program.json`](programs/I30.program.json) | [rejection `not-singly-bound`](illegal/I30-BootAtomRebound.md#claim-i30-rejection-not-singly-bound) (Lean); [rejection `not-typable`](illegal/I30-BootAtomRebound.md#claim-i30-rejection-not-typable) (Lean) |
| [I31](illegal/I31-StoreDoubleWrite.md) | [`I31.configuration.json`](programs/I31.configuration.json) | [rejection](illegal/I31-StoreDoubleWrite.md#claim-i31-rejection) (Lean) |
| [I32](illegal/I32-UnboundBoot.md) | [`I32.configuration.json`](programs/I32.configuration.json) | [rejection](illegal/I32-UnboundBoot.md#claim-i32-rejection) (Lean) |
| [I33](illegal/I33-FreeVariable.md) | [`I33.configuration.json`](programs/I33.configuration.json) | [rejection](illegal/I33-FreeVariable.md#claim-i33-rejection) (Lean) |
| [I34](illegal/I34-RegionEscape.md) | [`I34.program.json`](programs/I34.program.json) | [rejection](illegal/I34-RegionEscape.md#claim-i34-rejection) (Lean) |
| [I35](illegal/I35-OutOfScopeUse.md) | [`I35.program.json`](programs/I35.program.json) | [rejection](illegal/I35-OutOfScopeUse.md#claim-i35-rejection) (Lean) |
| [I36](illegal/I36-ScopeDoubleWrite.md) | [`I36.program.json`](programs/I36.program.json) | [rejection](illegal/I36-ScopeDoubleWrite.md#claim-i36-rejection) (Lean) |
| [I37](illegal/I37-LocalPending.md) | [`I37.program.json`](programs/I37.program.json) | [rejection](illegal/I37-LocalPending.md#claim-i37-rejection) (Lean) |
| [I38](illegal/I38-NonRootRetained.md) variant [`PBad`](illegal/I38-NonRootRetained.md#listing-i38-pbad) | [`I38.PBad.program.json`](programs/I38.PBad.program.json) | [rejection](illegal/I38-NonRootRetained.md#claim-i38-pbad-rejection) (Lean) |
| [I38](illegal/I38-NonRootRetained.md) variant [`PDrop`](illegal/I38-NonRootRetained.md#listing-i38-pdrop) | [`I38.PDrop.program.json`](programs/I38.PDrop.program.json) | [rejection](illegal/I38-NonRootRetained.md#claim-i38-pdrop-rejection) (Lean) |
| [I39](illegal/I39-LocalNameInContinuation.md) variant [`P1`](illegal/I39-LocalNameInContinuation.md#listing-i39-p1) | [`I39.P1.program.json`](programs/I39.P1.program.json) | [rejection](illegal/I39-LocalNameInContinuation.md#claim-i39-p1-rejection) (Lean) |
| [I39](illegal/I39-LocalNameInContinuation.md) variant [`P2`](illegal/I39-LocalNameInContinuation.md#listing-i39-p2) | [`I39.P2.program.json`](programs/I39.P2.program.json) | [rejection](illegal/I39-LocalNameInContinuation.md#claim-i39-p2-rejection) (Lean) |
<!-- claims-index:end -->

## Illegal programs

Kinds:

- **T**: `¬ Typable P b`, for every output triple and located type.
- **D**: `¬ WfDecl P.decls`, together with `∀ b, ¬ Typable P b`.
- **H**: failure of one additional source hypothesis of `thm_type_safety`.
- **C**: `∀ Θ τ, ¬ CfgWF …`, an invalid runtime configuration.

"∀b" means the rejection is proved for every bootstrap; otherwise it is at the example's own
`b`. "pairs" names the legal program it differs from. I34–I39 are in `Examples/Region/` (namespaces `SoCal.Examples.Illegal.I34` …
`I39`), against the typing judgment of the region-allocation calculus.

| ID | kind | rejected because (rule and premise) | pairs | theorems |
|---|---|---|---|---|
| I01 [DoubleWrite](illegal/I01-DoubleWrite.md) | T, ∀b | second write: T-DataConstructor, `L^ρ ∈ N` | L01 | `rejected`, `rejected_all` |
| I02 [Arity](illegal/I02-Arity.md) | T, ∀b | T-DataConstructor, `n = \|v\| = \|τ'\|` | L02 | `pairs_with_witness` |
| I03 [WrongDatatype](illegal/I03-WrongDatatype.md) | T (every b with `τ_b ≠ U`; nothing claimed at `τ_b = U`) | T-DataConstructor, `τ = typeAt(τ_R, π)` | | `rejected_all` (conditional), `rejected` (at `b`) |
| I04 [UnboundVar](illegal/I04-UnboundVar.md) | T, ∀b | T-Var, `Γ(x)` undefined at `Γ = ∅` | | |
| I05 [AfterUnwritten](illegal/I05-AfterUnwritten.md) | T | T-LetLoc-After, `L' ∈ Σ, ∈ U, ∉ N`; variants `Nat` (proof uses `∈ U`) and `Tree` (proof uses `∈ Σ`; **in the document**) | L07 | `rejected_all` (`Nat`, ∀b), `rejected_tree` (`Tree`, ∀b) |
| I06 [NonExhaustive](illegal/I06-NonExhaustive.md) | T, ∀b | T-Case coverage | L03 | |
| I07 [DuplicateClause](illegal/I07-DuplicateClause.md) | T, ∀b | T-Case distinct constructors (coverage holds) | L03 | |
| I08 [EmptyCase](illegal/I08-EmptyCase.md) | T, ∀b | T-Case coverage (inhabitation) | L03 | |
| I09 [BranchMismatch](illegal/I09-BranchMismatch.md) | T, ∀b (variant `P`); variant `Pout` **admitted** at `b` | T-Case: clauses share one located type (`P`). `Pout` (shared output triple) is admitted; no run is claimed | | `rejected_all`, `rejected` (`P`); `admitted_out`, `typable_out` (`Pout`) |
| I10 [BranchBinderResult](illegal/I10-BranchBinderResult.md) | T, ∀b | T-Pattern, result location ≠ binder location | L03 | |
| I11 [LetRegionTypeMismatch](illegal/I11-LetRegionTypeMismatch.md) | T | T-LetLoc-Start's `Θ(R2) = U` against the body's `Θ[R2 ↦ P](R2) = P` (`Θ_{P;b}(R2)` undefined; the annotation/result mismatch alone is allowed) | L08 | `start_theta_mismatch` |
| I12 [LetRegionEscape](illegal/I12-LetRegionEscape.md) | T | T-LetRegion `R ≠ R'` | | |
| I13 [FieldBeforeWrite](illegal/I13-FieldBeforeWrite.md) | T | T-LetLoc-Advance-Field, `L_0^{ρ.(K,j)} ∈ Σ` (`hS`; `∈ U` fails too, not used) | L05 | |
| I14 [SkippedFieldChain](illegal/I14-SkippedFieldChain.md) | T | T-DataConstructor, `C(L_1) = advanceField …` | L05 | |
| I15 [CallArgType](illegal/I15-CallArgType.md) | T | T-App argument premise | L09 (scheme changed) | |
| I16 [CallArity](illegal/I16-CallArity.md) | T | T-App, `\|locs\| = n + 1` | L09 | |
| I17 [CallOutputWritten](illegal/I17-CallOutputWritten.md) | T | T-App, `L'_out ∈ N` | L09 | |
| I18 [CallInconsistentRegions](illegal/I18-CallInconsistentRegions.md) | T | T-App consistency premise (the argument premise also fails; stated, not used by the proof) | L10 (one location) | |
| I19 [FunBodyIllTyped](illegal/I19-FunBodyIllTyped.md) | T (via `Typable.funOk`) | T-FunctionDef, no body derivation | L09 | `body_untypable`, `no_funOk` |
| I20 [DupConstructor](illegal/I20-DupConstructor.md) | D | ⊢data item 1 | | |
| I21 [UndeclaredField](illegal/I21-UndeclaredField.md) | D | ⊢data item 2 | | |
| I22 [CyclicFactoring](illegal/I22-CyclicFactoring.md) | D | ⊢data item 4 | | `cycle` |
| I23 [FieldOrder](illegal/I23-FieldOrder.md) | D | ⊢data item 3 | | |
| I24 [EmptyDatatype](illegal/I24-EmptyDatatype.md) | D | ⊢data item 5 | | |
| I25 [DupFunctionName](illegal/I25-DupFunctionName.md) | T, ∀b | T-Program, distinct function names | | |
| I26 [SourceLocval](illegal/I26-SourceLocval.md) | T, ∀b | T-Program, no location value in the source; every other premise holds | | `other_premises` |
| I27 [BinderReuseAcrossBranches](illegal/I27-BinderReuseAcrossBranches.md) | H | typable, but `¬ SinglyBound` (uniqueness) | | `claim_rejection` (`NotSinglyBoundOnly`), `typable`, `only_singlybound`, `initial_not_wf` |
| I28 [SchemeRegionTwoTypes](illegal/I28-SchemeRegionTwoTypes.md) | H | typable and singly bound, but `¬ ConsistentAnnotations` | | `only_consistent`, `initial_not_wf` |
| I29 [UndeclaredAnnotation](illegal/I29-UndeclaredAnnotation.md) | H | `¬ DeclaredAnnotations`: `P` is typable and fails the `letregion` item alone (`R2 ∉ dom Θ_{P;b}`); companion `Ps` fails the scheme item alone | | `claim_rejection`, `claim_rejection_s` (`UndeclaredOnly`, variants `P`, `Ps`), `typable`, `only_declared`, `only_declared_s`, `initial_not_wf_s` |
| I30 [BootAtomRebound](illegal/I30-BootAtomRebound.md) | H, T | `¬ SinglyBound`, and untypable by freshness against the bootstrap `C` | L02 | `rejected_sb` (`NotSinglyBound`), `rejected` (`¬ Typable P b`), `no_letloc_boot_atom` |
| I31 [StoreDoubleWrite](illegal/I31-StoreDoubleWrite.md) | C | write-log condition (no address twice) | | |
| I32 [UnboundBoot](illegal/I32-UnboundBoot.md) | C | cfgwf:boot | | |
| I33 [FreeVariable](illegal/I33-FreeVariable.md) | C | T-Var at `Γ = ∅` inside `CfgWF` | | `no_var_typing` |
| I34 [RegionEscape](illegal/I34-RegionEscape.md) | T | the `letregion`'s result `Z L5^R2 []` lies in its own region: the proof contradicts T-LetRegion's `R ≠ R'` (`hne`); for the main expression at every `FD`, every `Θ` and every components | L24 | `rejected` (at `b`); `no_derivation` (the main expression, every `Θ`) |
| I35 [OutOfScopeUse](illegal/I35-OutOfScopeUse.md) | T | the continuation writes `L5^R2` after `R2`'s scope closed: T-DataConstructor's `Θ(ρ.region) = τ_R` (`hR`), `R2 ∉ dom Θ` | | `rejected` |
| I36 [ScopeDoubleWrite](illegal/I36-ScopeDoubleWrite.md) | T | `L^R` written inside a scope and again after it (masking does not touch `N`): the continuation's T-DataConstructor's `L^ρ ∈ N` (`hN`) | L25 | `rejected` |
| I37 [LocalPending](illegal/I37-LocalPending.md) | T | a local region's location started and never written: T-LetLoc-Start's `L5^R2 ∉ N''` (`hN''`), inside the body; for the main expression at every `FD`, every `Θ` and every components | L24 | `rejected` (at `b`); `no_derivation` (the main expression, every `Θ`) |
| I38 [NonRootRetained](illegal/I38-NonRootRetained.md) | T | a non-root consumable location left at `R3`: T-LetRegion's roots premise (`hUR`) alone, every other premise shown to hold | L26 | variant `PBad`: `bad_rejected` (the rejection), with `body_bad_typed`, `bad_only_roots`, `bad_masked` (facts about its body and T-LetRegion's premises); variant `PDrop`: `drop_rejected` (rejected already by T-LetLoc-Start's `hN''`) |
| I39 [LocalNameInContinuation](illegal/I39-LocalNameInContinuation.md) | T | a local region's name used after its scope: T-LetLoc-After's `hR` (`P1`), T-LetLoc-Start's `Θ(R) = τ` (`hτ`, `P2`) | | `rejected1` (variant `P1`), `rejected2` (variant `P2`) |
| I40 [HneOnly](illegal/I40-HneOnly.md) | premise independence (not a program) | at one T-LetRegion instance only `R ≠ R'` fails; the result is a factored field in the local region | L26 | `hne_only` |
| X01 [CaseNonValueScrutinee](illegal/X01-CaseNonValueScrutinee.md) | illustration | outside the grammar | | none |
| X02 [GibbonSumList](illegal/X02-GibbonSumList.md) | illustration | integers and arithmetic are not SoCal | | none |

## Properties established by the collection

| property | evidence | the formalism document |
|---|---|---|
| In the fixed-environment judgment `SoCal.Legacy`, no admitted program has a `letregion` in any clause of a `case` with two or more clauses: a consequence of T-Case's shared output `A'`, of region keys that no rule of that judgment removes, and of binder uniqueness. The property fails in the region-allocation calculus, where T-LetRegion masks its region out of the outputs | `Findings/CaseLetregion.lean`, over `Legacy.HasType` and `Legacy.Admitted`: `case_letregion_all_clauses`, `case_letregion_restriction`, `admitted_main_caseRegionFree`; the program `Pbad` (`rejected : ¬ Legacy.Admitted Pbad b`) and its admitted counterpart (`paired_admitted : Legacy.Admitted P2 b`). Counter-witnesses in the region-allocation calculus: L18 (also L19, L20) and I09's `admitted_out` | *Patterns and Case* states that branch-local regions are admitted (L18–L20); a `letregion` above a `case` whose clauses use its region differently is rejected, stated as a reading of T-Case's shared output, not as a proved result |
| Item da:letregion of def:declared-annotations is independent of the other conditions: I29's `P` is consistent, singly bound and typable and meets da:start, da:scheme and da:bootstrap, but declares a `letregion` at an undeclared datatype. Item da:start is implied by typability and da:scheme | `Findings/DeclaredLetregion.lean`: `letregion_item_independent`, `starts_declared_of_typable` (through `discharged_and_starts_declared`), `declaredAnnotations_iff_of_typable`, `result_declared`. The auxiliary `starts_declared` assumes that the subject's `letregion` annotations are declared; without that hypothesis it is false (`OldStarts.starts_declared_old_false`) | the declared-annotations prose (three families of `B(P;b)`; da:letregion independent; da:start implied) |
| A temporary region may hold a datatype other than that of the enclosing expression's result | L17, L08 `Probe.scratch_region_admitted` | |
| T-LetRegion's `R ≠ R'` is independent of its other premises: at one T-LetRegion instance every other premise holds and the result lies in the local region (a factored field; annotation `Box`, result `P`) | I40 `hne_only` | |
| A letloc that binds the bootstrap atom is untypable at top level by freshness, besides violating SinglyBound | I30 `no_letloc_boot_atom` | |
| No location of a `letregion`-bound region remains in the program's output `U'`: T-LetRegion masks `R` out of its output, and `hUR` allows only roots at `R` before masking | L26 `masked`; I38 (the roots premise rejects a non-root) | |
| Freshen asks freshness against the current state only; a second call may reuse a dead name | L16 `second_call_rejects_live_atom`, `second_call_may_reuse_dead_names` | |

No example shows a mismatch between the Lean encoding and the document's rules.

## Coverage matrix

| feature | legal | illegal |
|---|---|---|
| nullary datatype | L01, L08–L11, L17 | I01, I03, I20 |
| recursive datatype (self field) | L02, L03, L12–L17 | I02, I05–I10 |
| one factored field | L05, L07, L14, L15 | I13, I14 |
| several fields (factored and self) | L06, L07, L14, L15 | I14 (chain premise) |
| nested construction | L06, L07, L12, L14, L15 | |
| traversal (VWF) in `after` / `advanceField` / D-Case | L05–L07, L11, L14 (fields), L03, L09, L12 | |
| `let`, sequencing, shadowing | all; L13 | I01, I04 |
| case: binders, coverage, distinctness, branch compatibility | L03, L09, L10, L12, L14, I09 `Pout` (admitted) | I06–I10, `Findings/CaseLetregion.lean` (fixed-environment judgment) |
| function declarations, calls, instantiation | L04, L09–L12, L16, L21–L23 | I15–I19, I25, I28 |
| recursive functions | L12, L23, L27–L56 | |
| mutual recursion | L43 | |
| recursive tree maps and transformations (factored payload written through `advanceField`) | L27–L33 | |
| recursive reductions through local regions | L34–L40, L48, L51–L56 | |
| `case` on a factored clause binder, or on a result computed into a local region | L39, L41, L42 | |
| Booleans as a declared datatype | L41–L44 | |
| compositions of recursive functions in one program | L53–L56 | |
| region introduction, `start` | L08, L09, L11, L12, L14, L16, L17, L18–L26 | I11, I12, I29, I34–I39, `Findings/CaseLetregion.lean` (fixed-environment judgment) |
| temporary region of another datatype than the result | L17, L08 probe (`τa = Nat`), L20, L21, L24–L26 | I11 (start annotation ≠ region type) |
| region allocation in `case` branches | L18, L19, L20, I09 `Pout` | |
| region allocation in function bodies, repeated and recursive calls | L21, L22, L23 | |
| nested scopes, results outside a local region | L24, L25 | I34 |
| scope masking and T-LetRegion's premises on the body's output (`hNR`, `hUR`) | L26 (roots only, masked) | I35, I39 (name outside its scope), I36 (`N` not masked), I37 (pending local location), I38 (roots premise), I40 (`R ≠ R'` independent) |
| `advanceTags` / `after` / `advanceField` | L02, L07, L12, L15 / L07, L11 / L05–L07, L15 | I05 / I13, I14 |
| complete, pending, consumable locations | L05–L07, L11, L14 | I01, I05, I13, I17 |
| freshness, binding, scope, substitution | L12, L13, L16 | I27, I30 |
| shared actual regions, aliased arguments | L10, L11 | I18 |
| formal parameter region = result region | L11 | |
| empty vectors, boundary cases | L01, L04 (no arguments), L16 (reused dead names) | I08, I16, I24 |
| declarations (⊢data) | all | I20–I24 |
| source hypotheses of type safety | all (`Admitted`) | I25–I30 |
| runtime configurations | final configurations of all runs | I31–I33 |

Not covered: a `letregion` above a `case` whose clauses use its region differently (expected
rejected, not proved). Mutual recursion (L43) and trees of height three (every tree input of
L27–L42 and L53–L56 except those of L32 and L41, which have height two) are covered by the
recursive programs. A finite collection does not validate the calculus: each example
establishes only the facts its Lean theorems state.

## In the document

The formalism document's Examples section (`sec:examples`):

- L07;
- I05's tree variant;
- L12.
- the region-allocation examples (L18–L26, I34–I39) are summarized in the section's opening
  paragraph, without a fragment of their own.

*Patterns and Case* states that branch-local regions are admitted (L18–L20), and that a
`letregion` above a `case` whose clauses use its region differently is rejected, as a
reading of T-Case's shared output.
