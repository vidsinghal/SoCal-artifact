# SoCal mechanization in Lean

A Lean 4 development that encodes the SoCal document's definitions and rules
and proves its results: progress, preservation, type safety, equivariance
under name permutations, and every supporting lemma. It also encodes and
checks the 57 legal and 39 illegal example programs of
[`../examples/`](../examples/README.md), and proves one result beyond the
document: admission compatibility with an earlier fixed-environment calculus
(`SoCal.admission_compat`, `SoCal/Region/Compat.lean`).

To find the Lean statement of a paper result, see
[`../README.md`](../README.md#from-a-paper-label-to-the-mechanized-statement).

## Toolchain

| component | version | pinned by |
|---|---|---|
| Lean | 4.34.1 | `lean-toolchain` |
| Mathlib | `v4.34.1` | `lakefile.toml`, `lake-manifest.json` |

Install [elan](https://github.com/leanprover/elan), Lean's toolchain manager,
for example with

    curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none

elan reads `lean-toolchain` and downloads Lean 4.34.1 the first time a
command runs in this directory. git is also needed: `lake` clones Mathlib and
its dependencies.

## Checking the development

From the repository root:

    make mech-lean

This runs four commands in `mechanization/lean/`:

    lake exe cache get                          # 1. download Mathlib's prebuilt files
    lake build SoCal SoCalCheck                 # 2. compile; then the axiom check
    python3 tools/check-no-admits.py --self-test
    python3 tools/check-no-admits.py            # 3. the source guard

The Makefile finds `lake` on `PATH` or in `~/.elan/bin`. To run the commands
yourself, put `~/.elan/bin` on `PATH`.

**Compilation and full verification.** `lake build SoCal` compiles every
module; Lean's kernel checks each definition and proof as it is compiled, so a
false proof fails here. Compilation alone does not show what the proofs rest
on: a proof may use `sorry` (with a warning) or an added axiom. The remaining
steps establish that:

- **`SoCalCheck`** (the second target of step 2) visits every declaration of
  every `SoCal` module and requires the axioms it depends on, transitively,
  to be among Lean's standard `propext`, `Quot.sound` and
  `Classical.choice`. `sorry`, `native_decide` and any declared `axiom` all
  fail it.
- **`tools/check-no-admits.py`** is the source-level guard. It fails on any
  token that assumes a result or bypasses the kernel (`sorry`, `admit`,
  `axiom`, `native_decide`, `implemented_by`, …) outside comments and
  strings, and on any module under `SoCal/` that `SoCal.lean` does not
  import, directly or transitively (the axiom check sees only imported
  modules). `--self-test` exercises it.

The build prints linter and deprecation warnings; they are expected. A
successful check ends with:

    info: SoCalCheck.lean:34:0: socal axiom check: 26656 declarations, only [propext, Quot.sound, Classical.choice]
    Build completed successfully (1333 jobs).
    check-no-admits self-test: ok
    check-no-admits: 495 files clean

The kernel checks the Lean statements and proofs. Whether a Lean statement
says what the document's statement says was established by reading them side
by side; [`CORRESPONDENCE.md`](CORRESPONDENCE.md) records it.

## Time, memory and disk

These are measurements from one machine, taken on 2026-12-06 and 2026-12-07:
Linux x86_64, a 12th-generation Intel Core i7-12700K (20 hardware threads),
91 GB of RAM, in a fresh clone with a newly installed elan. The machine was
shared: the build ran in a memory-limited control group (about 9 GB) while
other jobs ran. Other machines will differ.

| run | conditions | wall time | peak memory of one process |
|---|---|---|---|
| installing elan | the installer only; Lean itself is downloaded by the next step | 1 s | |
| first `make mech-lean` | nothing cached: downloads Lean 4.34.1, clones Mathlib, downloads its prebuilt files, compiles the development, runs the checks | 15 min 44 s | 4.2 GB |
| `make mech-lean` again | nothing changed: nothing recompiles; `lake` replays the stored messages of compilation and of the axiom check, whose inputs are unchanged; the source guard runs again | 45 s | 0.9 GB |
| `make mech-lean` again, offline | network namespace with only loopback; as the previous row, and `lake exe cache get` reports "No files to download" | 17 s | |
| `make mech-lean` after comment edits in 12 modules, in the working tree | those modules and their dependents recompile; `lake exe cache get` 79 s, `lake build` 8 min 21 s | 9 min 42 s | |

After the first run, `.lake/` holds 8.6 GB (Mathlib's sources and build files
and the development's build), and elan's directory 3.0 GB. Lean was not tested
on macOS or Windows.

**Network.** The first `make mech-lean` needs network access: elan downloads
Lean, and `lake` clones Mathlib and downloads its prebuilt files. After that,
in the already-built checkout, `make mech-lean` and the commands in the next
section ran with the network disabled (the offline row above); rebuilding the
development without network was not tested. To re-run the axiom check from scratch
rather than replaying it, delete `.lake/build` (the development's build only;
Mathlib in `.lake/packages` is kept) and run `make mech-lean` again; that
recompiles the development. This route was not tested.

## Inspecting a statement

With the development built, from this directory:

    printf 'import SoCal\n#check @SoCal.thm_type_safety\n#print axioms SoCal.thm_type_safety\n' | lake env lean --stdin

`SoCal/Index.lean` lists every result of the document under its label, with
the theorems that state it; the build fails if one of the names is missing.
With the environment variable `SOCAL_INDEX_PRINT` set,
`lake env lean SoCal/Index.lean` prints every entry's full statement, source
range and the definitions the statement reads.

## Main results

The main theorems and where they are, in both developments, are listed in
[`../README.md`](../README.md#the-main-results-in-both-developments). Lean also
proves admission compatibility (`SoCal.admission_compat`,
`SoCal/Region/Compat.lean`), which is not in the document. All names are in the
namespace `SoCal`.

## Common problems

- **`lake: command not found`.** elan's installer adds `~/.elan/bin` to
  `PATH` in your shell profile; open a new shell, or run
  `export PATH="$HOME/.elan/bin:$PATH"`.
- **`lake exe cache get` fails during the first run** (no network, a proxy,
  or a mismatched Mathlib revision). Without the cache, `lake build` compiles
  Mathlib from source, which takes much longer (not timed here). Check network access and rerun; do not edit
  `lake-manifest.json`.
- **`Lean exited with code 139`** (a crash of Lean itself, not a failed proof). It
  was seen once on the tested machine and did not recur. Run `make mech-lean`
  again; it continues from the modules already built.
- **The build runs out of memory.** `lake` compiles as many modules at once
  as the machine has hardware threads, and this version has no option to
  lower that. Machines with less memory than the one measured above were not
  tested.
- **`check-no-admits: … not imported`.** A new module under `SoCal/` must be
  imported from `SoCal.lean` (see [`../../CONTRIBUTING.md`](../../CONTRIBUTING.md)).

## Layout

Paths are relative to this directory, `mechanization/lean/`.

| path | what it is |
|---|---|
| `SoCal.lean` | Imports the whole development. |
| `SoCalCheck.lean` | The axiom check. |
| `SoCal/*.lean` | The encoding: syntax, names, regions, environments, cursors, the store, the static and dynamic semantics, configuration well-formedness, the reduct package and the admission predicate. |
| `SoCal/Results/` | One module (or a few) per result of the document. |
| `SoCal/Skeleton/` | Preservation's induction over evaluation contexts, and the statements of its case lemmas. |
| `SoCal/Perm/` | Name permutations and equivariance. |
| `SoCal/Region/` | Admission compatibility and the lemmas it needs. |
| `SoCal/Legacy/` | The fixed-environment typing judgment that admission compatibility compares against, in which T-LetRegion reads one region typing environment. The examples rejected there also use it. |
| `SoCal/Adequacy/` | Theorems certifying representation choices (closed-value substitution, finiteness of environments); they are not results of the document. |
| `SoCal/Findings/` | Kernel-checked counterexamples to literal or alternative readings of some statements, showing why those statements are worded as they are. |
| `SoCal/Examples/Programs/` | Generated by `../tools/examples.py` from `../examples/programs/`, and nothing else: `RecursiveLib.lean` (the shared declarations of the recursive examples, which `Recursive/Lib.lean` imports), the program data of the canonical examples (all of L01–L57 and I01–I39; for I31–I33 runtime-configuration data; one module per variant for L19, L20, I05, I09, I29, I38, I39; L02–L04 in one shared module, `Witness.lean`, namespace `SoCal.Witness`, which `Adequacy/Witness.lean` imports) and `Claims.lean`, which checks every Lean link of their claims against the claim shapes of `SoCal/Examples/ClaimShapes.lean`. Do not edit. `SoCal/Examples/ProgramsCompat.lean` proves the generated data equal to the hand-written data the proofs used before (for the pilot migrations L07, L12 and I05; the later ones were compared once, in scratch fixtures outside the repository). |
| `SoCal/Examples/RawBinding.lean` | Raw-term examples for binding and reduction: lexical binder opening under shadowing, the definedness premises of D-App, D-Case and D-Let-Val, and capture-avoiding value substitution in the three namespaces. |
| `SoCal/Examples/` | The Lean encodings of the example programs ([`../examples/README.md`](../examples/README.md)). `SoCal/Examples/Exec/` holds the verified checkers the recursive examples L27–L56 are proved with: a typing checker, the admission checks, an interpreter and a read-back. Each checker computes over finite representations and has a soundness theorem into the production judgments; the kernel evaluates it with `decide +kernel`. |
| `SoCal/Index.lean` | Every result of the document under its label, with its theorems. |
| `CORRESPONDENCE.md` | How each grammar unit, rule, definition and result of the document is encoded, with the representation choices and the readings that apply. |
| `tools/check-no-admits.py` | The source guard. |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | The pinned toolchain and dependencies. |
