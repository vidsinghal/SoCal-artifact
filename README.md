# SoCal: a typed calculus for traversing serialized trees

SoCal is a typed functional calculus for programs that read and write
algebraic data directly in a serialized, **fully factored** layout: a value's
constructor tags sit in one array, each field whose type is another datatype
gets an array of its own, and recursive fields follow their parent's tag in
the same array. Types are *located*: they say where each value is stored.
The type system tracks, through a program, which locations are still to be
written, which are complete, and which complete values are available to read.
SoCal descends from the LoCal location calculus (Vollmer et al., "LoCal: A
Language for Programs Operating on Serialized Data", PLDI 2019).

This repository is the artifact for the SoCal part of Vidush Singhal's PhD
dissertation at Purdue University, *Compiler Techniques for Optimizing the
Layout of Irregular Recursive Datatypes*;
[`DISSERTATION.md`](DISSERTATION.md) maps its results to the theorems here.

This repository contains:

- **the formal development**, a LaTeX document (`socal-design.tex` and
  `main-fragments/`; PDF: `build/socal-design.pdf` once built, and
  `socal-design.pdf` in the public release). It defines the syntax,
  the static and dynamic semantics over an abstract store, and configuration
  well-formedness, and it proves progress, preservation and type safety on
  paper;
- **two independent mechanizations** of that document, in
  [Lean 4](mechanization/lean/README.md) and in
  [Rocq](mechanization/rocq/README.md). Each one states and proves every
  result of the document;
- **an example collection** of 57 legal and 39 illegal programs, each with a
  proof that it is admitted or rejected, plus one derivation and two
  illustrations ([`mechanization/examples/`](mechanization/examples/README.md)).

## What is verified

| paper claim | Lean (`mechanization/lean/`) | Rocq (`mechanization/rocq/`) |
|---|---|---|
| **Progress** (thm:progress): a well-formed configuration is a value or takes a step | `SoCal.thm_progress`, `SoCal/Results/Progress.lean` | `thm_progress`, `SoCal/Results/Progress.v` |
| **Preservation** (thm:preservation): a step from a well-formed configuration reaches a well-formed configuration at the same datatype | `SoCal.thm_preservation`, `SoCal/Skeleton/Core.lean` | `thm_preservation`, `SoCal/Results/CfgPreservation.v` |
| **Type safety** (thm:type-safety): every configuration that a run of an *admitted* program (well typed, with annotations that name declared datatypes and give each region one datatype, no location or region name bound twice, and each such name used only within its binder's scope) reaches is well formed and is a value or takes a step | `SoCal.thm_type_safety`, `SoCal/Results/InitialCfg.lean` | `thm_type_safety`, `SoCal/Results/TypeSafety.v` |
| **Example** (the paper's tree-node example, Section "Examples"): the program writes `Node(MkP, Leaf, Leaf)` in ten steps (the count is checked in Rocq; Lean's run is uncounted) | `SoCal.Examples.Legal.L07.run`, `.final_store`, `.result_reads`; `SoCal/Examples/Legal/L07_TreeNode.lean` | `tn_run_nsteps` (exactly ten steps), `tn_final_store`, `tn_readback`; `SoCal/Examples/TreeNode.v` |

**How each claim is checked.** `make mech-lean` and `make mech-rocq` build
the developments, and the build fails if any declaration is missing or any
proof is incomplete. They then confirm what the proofs rest on:

- **Lean.** Every declaration of every `SoCal` module may depend only on
  Lean's three standard axioms, `propext`, `Quot.sound` and
  `Classical.choice`. No `sorry`, `axiom` or `native_decide` occurs.
- **Rocq.** No axioms at all: every declaration is "Closed under the global
  context", and `rocqchk` re-checks the compiled files and reports
  `Axioms: <none>`.

Lean and Rocq check their respective formal statements. The correspondence
guides map paper labels to those statements and explain how each development
represents the paper's definitions. Start with the
[mechanization guide](mechanization/README.md) to find a result in either prover.

## Getting started

**Requirements at a glance.** Linux on x86_64 is the tested platform. Disk:
about 12 GB for Lean (Mathlib and the build in `mechanization/lean/.lake/`,
8.6 GB, plus 3.0 GB for the Lean toolchain) and about 1.5 GB for Rocq (the opam
switch, 1.3 GB, and the build). Memory: the largest single process measured
was 4.4 GB, in either development. Network: needed for first-time setup only
(see the table below).

All commands run from the repository root unless a step says otherwise.

**What was tested, and with which network.** Every command below was run on one
machine: Linux x86_64, Intel Core i7-12700K (20 hardware threads), 91 GB of
RAM, shared with other jobs and with each build confined to a memory limit of
about 8–12 GB. Setup ran in a fresh clone with a fresh opam root and a fresh
elan installation. "Offline" means the commands ran in a network namespace with
only the loopback interface, after setup, in that already-built clone.

| command | network | result on the tested machine |
|---|---|---|
| `make` (checks and PDF) | online, fresh clone; offline | passed; 12 s from scratch; offline the checks ran and `latexmk` found the PDF up to date |
| Rocq setup: `opam init --bare`, `opam switch create`, `opam repo add`, `opam install --deps-only` ([Rocq README](mechanization/rocq/README.md#installing-the-toolchain)) | online | passed; 4 min 14 s |
| `make mech-rocq` | online, fresh clone; offline, nothing to recompile | passed; first run 1 h 27 min; offline 54 min, all six steps |
| Lean setup: the elan installer ([Lean README](mechanization/lean/README.md#toolchain)) | online | passed; 1 s (Lean itself is fetched by the next command) |
| `make mech-lean` | online, fresh clone (fetches Lean, Mathlib and Mathlib's prebuilt files); offline, nothing to recompile | passed; first run 15 min 44 s; offline 17 s (`lake exe cache get` reports "No files to download") |
| the inspection commands of step 5 and of the mechanization and example guides | online and offline | passed |

Use the documented Linux setup with network access to install the toolchains
and Mathlib. The offline measurements are for a checkout that has already
been built.

### Quick smoke test

Needs only `make`, Python 3 and git, no network, and takes seconds. From the
repository root:

    make check
    python3 mechanization/lean/tools/check-no-admits.py

Success: both commands exit with status 0, and the second prints
`check-no-admits: 495 files clean`. This checks the document's structure, that
the generated example files match their sources, and that no Lean file contains
an unproved step. It does not check the proofs: steps 2 and 3 below do.

### 1. The PDF

Needs TeX Live with `latexmk` and `pdflatex`, and Python 3 (tested with TeX
Live 2025, latexmk 4.87 and Python 3.14.4; older versions were not tested). No
network. It took 12 s on the tested machine.

    make

This runs the document checks (`make check`), then writes
`build/socal-design.pdf`.

### 2. The Lean development

Needs [elan](https://github.com/leanprover/elan), git, and network access the
first time (the Lean toolchain, Mathlib's sources, and about 450 MB of
Mathlib's prebuilt files). Details and timings:
[`mechanization/lean/README.md`](mechanization/lean/README.md).

    make mech-lean

Success: the build reports `socal axiom check: … declarations, only [propext,
Quot.sound, Classical.choice]`, then `Build completed successfully`, and the
source guard reports every file clean. The exact expected output is in the
[Lean README](mechanization/lean/README.md#checking-the-development).

### 3. The Rocq development

Needs opam and network access once, to create the pinned opam switch
`socal-mech` (OCaml 5.3.0, Rocq 9.1.1, std++ 1.12.0); the commands are in
[`mechanization/rocq/README.md`](mechanization/rocq/README.md#installing-the-toolchain).
Then:

    make mech-rocq

This compiles one module at a time. On the tested machine the full run took
1 h 27 min the first time (with four parallel compile jobs) and about an hour
when nothing needed recompiling, because the assumption report (about 50
minutes there) runs in full every time. To compile in parallel, run
`make -jN mech-rocq` only if about 4.5 GB of memory per job is free (for
example `-j4` needs about 18 GB); do not pass `-j` to `make mech`, which would
then build Lean and Rocq at the same time.

Success: every declaration is reported "closed under the global context
(allowed axioms: none)", and `rocqchk`'s context summary reports
`* Axioms: <none>`. The exact expected output is in the
[Rocq README](mechanization/rocq/README.md#checking-the-development).

`make mech` runs both developments.

### 4. The dissertation's results

[`DISSERTATION.md`](DISSERTATION.md) lists every SoCal theorem, lemma and
corollary stated in the dissertation, with the Lean and Rocq theorems that
prove it. Steps 2 and 3 check them all. This artifact has no benchmarks: the
dissertation's compiler and performance figures and tables are not part of it.

### 5. Look at one example

The paper's tree-node example builds `Node(MkP, Leaf, Leaf)`. Its listing and
explanation are in
[`mechanization/examples/legal/L07-tree-node.md`](mechanization/examples/legal/L07-tree-node.md).
After `make mech-lean`, print the type of its run and check what the result
depends on:

    cd mechanization/lean
    printf 'import SoCal.Examples.Legal.L07_TreeNode\n#check SoCal.Examples.Legal.L07.run\n#check SoCal.Examples.Legal.L07.final_store\n#print axioms SoCal.Examples.Legal.L07.safe_final\n' | lake env lean --stdin

The last line of output is
`'SoCal.Examples.Legal.L07.safe_final' depends on axioms: [propext, Classical.choice, Quot.sound]`.
The examples guide shows the same example in Rocq, and how to *execute* a
program with the Lean development's verified interpreter:
[`mechanization/examples/README.md`](mechanization/examples/README.md#a-short-path-through-the-examples).

## How the repository is organized

Everything below is reachable from this file; the linked guides hold the
details (formats, troubleshooting, build-lock and gate procedures).

### The paper

| path | contents |
|---|---|
| `socal-design.tex` | The document's section structure and the prose around its units, with one `\input{main-fragments/...}%` line per unit. |
| `main-fragments/` | **The authoritative source of each unit**, one `.tex` file per unit: `grammar/`, `rules/static/`, `rules/dynamic/`, `definitions/`, `results/` (each proof is a `<statement>.proof.tex` beside its statement) and `prose/` (worked examples, remarks). Every unit carries a LaTeX label such as `thm:preservation` or `def:cfgwf`. |
| `socal-macros.tex`, `defs.tex`, `refs.bib` | The notation macros and the bibliography. |
| `descriptive-surface.lock.json` | The baseline of the descriptive-surface check (`tools/describes-check.py`): a digest of every statement that a paragraph elsewhere restates. Changed only through `describes-check.py --accept` ([CONTRIBUTING](CONTRIBUTING.md#the-descriptive-surface-lock)). |
| `tools/sweep-pairs.json` | The object pairs the same check sweeps for (a reading list, never a failure); edited by hand. |
| `build/socal-design.pdf` | The PDF, written by `make`. The public release also has a copy at the top level, `socal-design.pdf`. |

### The mechanizations

| path | contents |
|---|---|
| `mechanization/lean/` | Lean 4 with Mathlib. `SoCal/` holds the definitions (syntax, static and dynamic semantics, configuration well-formedness) and the proofs (most results in `SoCal/Results/`, the preservation proof's skeleton in `SoCal/Skeleton/`); `SoCal.lean` imports every module; `SoCalCheck.lean` is the axiom check. [Guide](mechanization/lean/README.md). |
| `mechanization/rocq/` | Rocq 9.1 with std++. `SoCal/` holds the definitions and supporting lemmas, `SoCal/Results/` the results; `_RocqProject` lists the files, `SoCal/All.v` requires them, `Check/Assumptions.v` is the assumption-report entry point. [Guide](mechanization/rocq/README.md), [module list](mechanization/rocq/MODULES.md). |
| `mechanization/lean/SoCal/Index.lean`, `mechanization/rocq/SoCal/Index.v` | **The label index**: every result of the document under its LaTeX label, with the declarations that state it. |
| `mechanization/lean/CORRESPONDENCE.md`, `mechanization/rocq/CORRESPONDENCE.md` | One row per unit of the document: which declaration states it, and every representation choice. The Rocq file's milestone history is in `mechanization/rocq/CORRESPONDENCE-HISTORY.md`. |
| `mechanization/DEPENDENCIES.md` | A map of the document's LaTeX cross-references: which results and definitions each result's statement and proof cite. Generated. |

**From a LaTeX label to a theorem.** A result is stated under its label
with `:` and `-` replaced by `_` (`thm:preservation` is `thm_preservation`).
Look it up in either index, then read its correspondence row:

    grep -n '"thm:preservation"' mechanization/lean/SoCal/Index.lean
    grep -n -A5 '(\*\*.*thm:preservation' mechanization/rocq/SoCal/Index.v

The [mechanization guide](mechanization/README.md#from-a-paper-label-to-the-mechanized-statement)
explains the exceptions, how to print a statement, and how to go back from a
declaration to the paper.

### The examples

Each example program is authored once, as structured data, and both its
listing and the provers' program data are generated from that one file. The
proofs about a program stay hand-written, in each prover separately.

| path | contents | who writes it |
|---|---|---|
| `mechanization/examples/programs/<ID>.program.json` | the program: symbols, datatype and function declarations, bootstrap data, main expression (format `socal-program/1`); I31–I33 are runtime configurations instead, `<ID>.configuration.json` | you |
| `mechanization/examples/programs/<ID>.claims.json` | what the example is expected to show (admitted with a run and its result, or rejected by a named predicate) and the Lean and Rocq theorems that establish it | you |
| `mechanization/examples/programs/manifest.json` | for each example: its files, its page, and which parts of the program each prover names | you |
| `mechanization/examples/programs/recursive.library.json` | datatype and function declarations shared by the recursive examples L27–L56 | you |
| `mechanization/examples/programs/FORMAT.md` | the formats of the files above | you |
| `mechanization/examples/legal/`, `illegal/`, `catalog.md` | one page per example and the catalog; on each page the **listing** and **checked-claims** blocks, and the catalog's claims index, are generated, the prose around them is not | you and the generator |
| `mechanization/lean/SoCal/Examples/Programs/`, `mechanization/rocq/SoCal/Examples/Programs/` | the generated program data (one module per program, except `Witness.lean`, which holds L02–L04, and `RecursiveLib.lean`, the shared library) and `Claims.lean` / `Claims.v`, which check every claim's theorem against the claim's statement | the generator only |
| `mechanization/lean/SoCal/Examples/` (outside `Programs/`) | the Lean proofs: one hand-written module per example (`Legal/`, `Illegal/`, `Region/`, `Recursive/`) importing its generated data, and their shared pieces (`ClaimShapes.lean`, the claim statement shapes; `Common.lean`; the verified interpreter `Exec/`). L02–L04 reuse the adequacy witness's proofs in `SoCal/Adequacy/Witness.lean` | you |
| `mechanization/rocq/SoCal/Examples/` | Rocq's worked instances of the document's lemmas ([module list](mechanization/rocq/MODULES.md)), among them the proofs of the three shared examples (`TreeNode.v`, `Copy.v`, `AfterUnwritten.v` for L07, L12, I05) and `ClaimShapes.v` | you |

The [examples guide](mechanization/examples/README.md) explains the collection
and what each claim kind establishes; the [catalog](mechanization/examples/catalog.md)
lists every example.

### Edited, generated and disposable files

| kind | files | how they change |
|---|---|---|
| edited by hand | the paper sources, the mechanization sources and proofs, the example inputs (`programs/*.json`, `manifest.json`), the prose of example pages, the guides, `tools/` | by you; checked by `make check` and the provers |
| generated, checked in | the example `Programs/` modules, the listing and claims blocks of example pages and the catalog's claims index (`mechanization/tools/examples.py --write`); `mechanization/DEPENDENCIES.md` (`mechanization/tools/deps.py --md`); `mechanization/rocq/Check/Assumptions.v` below its marker (`rocq-check.py entry --write`); `descriptive-surface.lock.json` (`describes-check.py --accept`) | only by their tool; a read-only check fails when one differs from what its sources give (`make check` for the first two, `make mech-rocq` for `Assumptions.v`, `make enforce` for the lock) |
| disposable, ignored by git | `build/`, `mechanization/lean/.lake/`, `mechanization/rocq/build/`, Rocq's compiled files beside the sources (`*.vo`, `*.glob`, …) and its generated `Makefile.rocq` | rebuilt by `make`, `make mech-lean`, `make mech-rocq`; `make clean` removes `build/`, `make -C mechanization/rocq clean` Rocq's compiled files |

## One example from source to checked claim: L07

L07 is the paper's tree-node example, and one of the three examples both
provers check (with L12 and I05's `Tree` variant).

1. **Source.** [`programs/L07.program.json`](mechanization/examples/programs/L07.program.json)
   declares `data P = MkP` and `data Tree = Leaf | Node P Tree Tree`, the
   bootstrap `(R, L, Tree)`, and the main expression as nested JSON.
   [`programs/L07.claims.json`](mechanization/examples/programs/L07.claims.json)
   states three claims (admission; an execution of 10 steps to the result
   `Node(MkP, Leaf, Leaf)` with its store; type safety), each naming its
   Lean and its Rocq theorem. The manifest entry says that Lean's data go to
   `Programs/L07.lean` and Rocq's to `Programs/L07.v`, and which parts each
   prover names (Rocq names the subterms `e1`–`e7` its proofs use).
2. **Listing.** The generator writes the program's listing, and a table of
   the checked claims, into the page
   [`legal/L07-tree-node.md`](mechanization/examples/legal/L07-tree-node.md).
3. **Generated data.** [`mechanization/lean/SoCal/Examples/Programs/L07.lean`](mechanization/lean/SoCal/Examples/Programs/L07.lean)
   defines `decls`, `main`, `P` and `b` in `SoCal.Examples.Legal.L07`;
   [`mechanization/rocq/SoCal/Examples/Programs/L07.v`](mechanization/rocq/SoCal/Examples/Programs/L07.v) defines `DDt`,
   `e1`–`e7`, `prog_node` and `tn_boot`. Both come from the same file, so the
   two provers reason about the same program.
4. **Proofs.** Separate and hand-written in each prover:
   [`mechanization/lean/SoCal/Examples/Legal/L07_TreeNode.lean`](mechanization/lean/SoCal/Examples/Legal/L07_TreeNode.lean) (`admitted`,
   `run`, `claim_execution`, `claim_type_safety`) and
   [`mechanization/rocq/SoCal/Examples/TreeNode.v`](mechanization/rocq/SoCal/Examples/TreeNode.v) (`tn_is_admitted`,
   `tn_claim_execution`, which counts the 10 steps, `tn_claim_type_safety`).
5. **Claim checks.** The generator also writes
   [`mechanization/lean/SoCal/Examples/Programs/Claims.lean`](mechanization/lean/SoCal/Examples/Programs/Claims.lean) and
   [`mechanization/rocq/SoCal/Examples/Programs/Claims.v`](mechanization/rocq/SoCal/Examples/Programs/Claims.v), one check per claim,
   for example `example : SoCal.Examples.Claim.Admission SoCal.Examples.Legal.L07.P SoCal.Examples.Legal.L07.b := @SoCal.Examples.Legal.L07.admitted`. The
   generator only writes these statements; the provers check them when they
   build, so a theorem about another program, another result or another
   store fails the build.

After editing an example's source or claims:

    python3 mechanization/tools/examples.py --write   # regenerate data, listings, claim checks
    make check-examples                               # read-only: drift and orphan checks
    make mech-lean                                    # or make mech-rocq, or make mech

The [contributor guide](CONTRIBUTING.md#the-example-collection) covers adding
an example, renaming its parts, and removing one.

## Tools

All run from the repository root. `make check` runs every read-only check
and the tools' tests; `make enforce` runs the descriptive-surface check in
failing mode.

| tool | reads | writes | how you run it |
|---|---|---|---|
| `mechanization/tools/examples.py` | the example inputs (`examples/programs/`), the example pages, and (for the link and orphan checks) the prover sources it names and their registrations | with `--write`: the generated `Programs/` modules, the page blocks, the catalog index. `--check` writes nothing and fails on drift or on an orphaned output (a generated file, page block or source no manifest entry accounts for) | `python3 mechanization/tools/examples.py --write` after an edit; `make check-examples` (self-test and `--check`) |
| `mechanization/tools/deps.py` | the LaTeX cross-references (`\ref`, `\cref`, `\Cref`, `\autoref`) of `main-fragments/` and `socal-design.tex` | with `--md`: `mechanization/DEPENDENCIES.md`. `--check` writes nothing | `python3 mechanization/tools/deps.py --md mechanization/DEPENDENCIES.md` after changing a cross-reference; `make check-deps` |
| `tools/check-fragments.py`, `tools/describes-check.py`, `tools/arity-check.py`, `tools/math-check.py` | the document | nothing, except `describes-check.py --accept`, which updates the lock | `make check`; `make enforce`. What each one checks: [CONTRIBUTING](CONTRIBUTING.md#document-checks) |
| `tools/socal_tex.py` | — | — | shared helper of the document checks (assembles the document from its fragments); not run directly |
| `tools/test_formalism_tools.py` | temporary fixtures | nothing in the repository | `make test` (part of `make check`) |
| `tools/export-public.sh` | one committed revision | the working tree and index of the public artifact repository's clone (it never commits or pushes) | `tools/export-public.sh DEST` ([CONTRIBUTING](CONTRIBUTING.md#publishing-a-release)) |
| `tools/pre-commit` | the staged paths | nothing | the tracked script; `make install-hooks` copies it to `.git/hooks/pre-commit`, and the installed copy does not follow later edits, so reinstall after it changes. It runs the checks and builds the staged paths need ([CONTRIBUTING](CONTRIBUTING.md#the-pre-commit-gate)) |
| `mechanization/lean/tools/check-no-admits.py` | the Lean sources | nothing | part of `make mech-lean` ([Lean guide](mechanization/lean/README.md#checking-the-development)) |
| `mechanization/rocq/tools/rocq-check.py` | the Rocq sources, the toolchain, the compiled files | `entry --write`: `Check/Assumptions.v`, from `SoCal/Index.v` | its checks run in `make mech-rocq` ([Rocq guide](mechanization/rocq/README.md#checking-the-development)); after changing `SoCal/Index.v`, `python3 mechanization/rocq/tools/rocq-check.py entry --write` ([CONTRIBUTING](CONTRIBUTING.md#changing-a-mechanization)) |

## Where to go next

| to | read |
|---|---|
| find the mechanized statement of a paper result | [`mechanization/README.md`](mechanization/README.md) |
| build, check and troubleshoot one development | [`mechanization/lean/README.md`](mechanization/lean/README.md), [`mechanization/rocq/README.md`](mechanization/rocq/README.md) |
| browse the example programs | [`mechanization/examples/README.md`](mechanization/examples/README.md), [`catalog.md`](mechanization/examples/catalog.md) |
| the example file formats | [`mechanization/examples/programs/FORMAT.md`](mechanization/examples/programs/FORMAT.md) |
| edit the document, the proofs or the checks | [`CONTRIBUTING.md`](CONTRIBUTING.md) |

## License

Copyright 2026 Vidush Singhal.

- **Code** is under the [Apache License 2.0](LICENSE): `mechanization/` except
  its Markdown files, `tools/` and `Makefile`.
- **The document and other prose** are under
  [CC BY 4.0](LICENSE-CC-BY-4.0): `main-fragments/`, `socal-design.tex`,
  `socal-macros.tex`, `defs.tex`, `refs.bib`, `socal-design.pdf`, and all
  Markdown files.

Two short excerpts are other people's work and keep their own terms: the
Gibbon program quoted in
[X02](mechanization/examples/illegal/X02-GibbonSumList.md), and the
`\overharpoon` macro in `socal-design.tex`, adapted from a
[TeX StackExchange answer](https://tex.stackexchange.com/a/304624) (CC BY-SA
3.0). Lean, Mathlib, Rocq and std++ are downloaded during setup under their own
licenses and are not included here.

## How to cite

[`CITATION.cff`](CITATION.cff) holds the citation metadata; GitHub shows it
under "Cite this repository".

> Vidush Singhal. *SoCal: A Typed Calculus for Traversing Serialized Algebraic
> Datatypes in a Fully Factored Representation (Formal Development and
> Mechanizations)*, version 1.0.0. 2026. Zenodo. The DOI is on this
> version's Zenodo record.

Changes between releases are in [`CHANGELOG.md`](CHANGELOG.md).
