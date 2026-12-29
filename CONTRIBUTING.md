# Working on SoCal-Formalism

This guide is for changing the document, the mechanizations, or the checks.
To build and verify the artifact, start with [`README.md`](README.md).

## Repository layout

| path | what it is | edited by hand? |
|---|---|---|
| `main-fragments/` | **The authoritative source of the document.** One `.tex` file per unit: `grammar/`, `rules/static/`, `rules/dynamic/`, `definitions/`, `results/` (lemmas, theorems, corollaries; each proof is its own `<statement>.proof.tex` beside its statement), `prose/` (worked examples, remarks and section introductions). | **yes**: fixes, improvements and repairs happen here |
| `socal-design.tex` | The document: section structure and the prose around the units, with one `\input{main-fragments/...}%` line per unit. | **yes**: the surrounding text |
| `socal-macros.tex`, `defs.tex` | Notation macros. | yes, with care |
| `refs.bib` | The bibliography (natbib, `plainnat`). | yes |
| `descriptive-surface.lock.json` | The baseline of `tools/describes-check.py`. | only through `tools/describes-check.py --accept` |
| `tools/sweep-pairs.json` | The object pairs `tools/describes-check.py` sweeps for (its Check D, a reading list). | yes |
| `tools/` | The document checks and the pre-commit gate. | yes |
| `mechanization/` | The Lean and Rocq developments, the shared example listings and the dependency map ([`mechanization/README.md`](mechanization/README.md)). | yes |
| `build/` | Build output (ignored by git). | no |

## Editing the document

To edit a unit, change its file in `main-fragments/`, or the text around it in
`socal-design.tex`. To add a unit, create the file under `main-fragments/` and
put `\input{main-fragments/<dir>/<name>}%` on a line of its own in
`socal-design.tex`. The trailing `%` matters: the fragment's own final newline
supplies the line end, so the assembled text is exactly the document as one
file (`tools/socal_tex.py`).

The supplementary-material copy omits the abstract, the introduction and the
conclusion. Build it with

    latexmk -outdir=build/supplement -pdf -usepretex='\def\socalsupplement{}' socal-design.tex

which writes `build/supplement/socal-design.pdf`.

## Make targets

Run from the repository root.

    make              # the checks (make check), then build/socal-design.pdf
    make check        # every document check and the tools' tests, no LaTeX (with check-deps and check-examples)
    make enforce      # the descriptive-surface check in failing mode
    make cont         # rebuild the PDF continuously (latexmk -pvc)
    make clean        # remove build/
    make mech         # both mechanizations and their checks
    make mech-lean    # the Lean development (mechanization/lean/README.md)
    make mech-rocq    # the Rocq development (mechanization/rocq/README.md)
    make install-hooks  # install tools/pre-commit as the git pre-commit hook

## Document checks

| tool | purpose |
|---|---|
| `tools/socal_tex.py` | Shared TeX plumbing: comment masking, environment scan, and `assemble()`, which expands the fragment inputs back into one text. Every whole-document check reads the formalism through it. |
| `tools/check-fragments.py` | Structural gate: every input resolves, no fragment is orphaned or input twice, fragments do not nest and are self-contained. |
| `tools/describes-check.py` | Descriptive-surface check: fails when a statement changes while a paragraph that restates it does not, and checks declared counts. The annotations it reads are explained at the top of `socal-design.tex`. `--help` lists the modes. |
| `tools/arity-check.py` | Judgment-macro arity guard: a judgment macro called with too few arguments, and a grouped-context argument that is not exactly a context symbol (`\ngTyCtx`, `\ngAlCtx`, with primes or a subscript) or one `\ngTup{..}{..}{..}`, such as one wrapped in extra braces or followed by more material. The region typing environment argument of the judgments with Θ (`\ngJT`, `\ngJPT`, `\ngJFunT`, `\ngJProgT`, `\ngJLongT`) must be a `\Theta` form. In `socal-design.tex` and `main-fragments/`, every typing judgment is written with its Θ: the Θ-less macros kept in `socal-macros.tex` for the paper (`\ngJ`, `\ngJP`, `\ngJProg`, `\ngJHead`, `\ngJLong`) and a hand-written `\tcfun` or `\vdash_{\mathit{prog}}` instance are rejected there. Likewise every reduction is written between configurations: `\ngCfg{Θ}{S}{M}{e}` and the eight-argument transitions `\ngStepCfg`, `\ngStepCfgB`, `\ngStepCfgStar` (and their `...Long` forms), whose arguments 1 and 5 must be `\Theta` forms; the forms with Θ outside the configurations (`\ngStepW`, `\ngStepWB`, `\ngStepWStar`, kept for the paper), a hand-written `\langle \Theta…` or `\langle \STOR…` configuration, and a `\ngCfg` followed by a reduction arrow are rejected there. |
| `tools/math-check.py` | Inline-math integrity: an odd `$` count in a paragraph, empty inline math, or prose read as math. |
| `tools/test_formalism_tools.py` | Tests for the tools above, on temporary fixtures. |

### The descriptive-surface lock

`descriptive-surface.lock.json` records a digest of every statement that a
paragraph elsewhere restates (a `% DESCRIBES:` annotation). When you change
such a statement, `make check` reports the paragraphs that describe it, and
`make enforce` fails until the lock is updated. Read each reported paragraph,
correct it if it no longer matches the statement, and only then run

    python3 tools/describes-check.py --accept --dry-run   # review the lock changes
    python3 tools/describes-check.py --accept             # write them

`--accept` is refused while an annotation error stands. Never edit the lock by
hand.

## The pre-commit gate

`make install-hooks` installs `tools/pre-commit` as `.git/hooks/pre-commit`.
The installed hook is a copy, so it does not follow later changes to the
tracked script. After pulling or making a change to `tools/pre-commit`, refresh
it from the repository root:

    make install-hooks
    cmp tools/pre-commit .git/hooks/pre-commit   # silent when the installed copy is current

The gate runs:

- `make check-deps`, the dependency map's read-only drift check, first, when
  `mechanization/DEPENDENCIES.md` or `mechanization/tools/deps.py` is staged
  and no document source is (otherwise the `make` below includes it, so it
  runs once);
- `make check-examples`, the example generator's self-test and read-only drift
  and orphan checks, first, when an example input or page
  (`mechanization/examples/`), `mechanization/tools/examples.py` or a generated
  `Programs/` module is staged and no document source is (otherwise the `make`
  below includes it);
- `make mech-lean` when only `mechanization/lean/` is staged under
  `mechanization/`, `make mech-rocq` when only `mechanization/rocq/` is, and
  `make mech` when both are or when another file under `mechanization/` is
  (the example listings, `mechanization/README.md`, the dependency map and its
  tool);
- `make` when anything under `main-fragments/`, `socal-design.tex`,
  `socal-macros.tex`, `defs.tex`, `refs.bib`, the `Makefile`, `tools/` or
  `descriptive-surface.lock.json` is staged. Before that build it refuses the
  commit if the lock has unstaged changes, since the check reads the working
  tree's lock.

Any failing step aborts the commit. Do not bypass it with `--no-verify`.

## Changing a mechanization

Name a paper-facing declaration after its label. The headers of
`mechanization/lean/SoCal/Index.lean` and `mechanization/rocq/SoCal/Index.v`
state the convention in full and list the exceptions.

When you add or rename a paper-facing declaration:

- **Lean.** Add the module to the imports of `SoCal.lean` (directly or
  transitively; `tools/check-no-admits.py` fails on a module that is not
  imported), list the theorem under its label with `index_entry` in
  `SoCal/Index.lean`, and update the row of `CORRESPONDENCE.md`.
- **Rocq.** List the file in `_RocqProject` and require it from `SoCal/All.v`
  (directly or transitively), list the declaration with `Check` under its
  label in `SoCal/Index.v` (`Check name.` or `Check @name.`; `Check (term).`
  is a term query and names no declaration), regenerate the assumption entry
  point from the repository root,

      python3 mechanization/rocq/tools/rocq-check.py entry --write

  and update `CORRESPONDENCE.md`: its results table and the coverage table at
  the end. Edit `SoCal/Index.v`, not `Check/Assumptions.v`: below its marker
  line that file is generated, and above the marker only its header comment
  and `Require` imports are written by hand (add an import there when the index
  imports a module that `SoCal.All` does not export); the checks reject any
  other sentence there. `rocq-check.py entry` (without
  `--write`) reports drift without changing anything. `tools/rocq-check.py
  sources` fails if the entry point is not exactly what the index gives, if
  the index uses an unsupported `Check` form or another query command, or if the coverage table's implemented
  labels differ from those `SoCal/Index.v` indexes. A new reading (a recorded representation
  choice or interpretation) goes at the end of
  `CORRESPONDENCE-HISTORY.md` with the next number and an anchor
  `<a id="reading-N"></a>`; link it from the row that relies on it, and keep any
  explanation a reader needs to interpret the row in `CORRESPONDENCE.md`.
- **Both.** Comments name the paper's label (`thm:preservation`,
  `def:cfgwf`, `T-Let`), not a section number.

## The dependency map

`mechanization/DEPENDENCIES.md` is a map of the document's LaTeX
cross-references, generated by `mechanization/tools/deps.py`. A result depends
on a definition or another result when its statement or proof cites a label
that unit owns with `\ref`, `\cref`, `\Cref` or `\autoref` (for thm:progress and
thm:preservation, also the proof prose in `socal-design.tex`). Typing and
reduction rules, cited by name, are not tracked. The map also lists each
result's proof length in lines. It says nothing about the Lean or Rocq
developments.

Regenerate it whenever you add, remove or change such a citation, add or
remove a result or definition, or change a proof's length, from the repository
root:

    python3 mechanization/tools/deps.py --md mechanization/DEPENDENCIES.md

`make check-deps` (part of `make check`, and so of `make`; the pre-commit gate
runs it whenever the map, its generator or a document source is staged) compares the checked-in map with the generator's output
without writing anything, and on a difference prints the first changed lines
and the command above. Do not edit the map by hand.

## The example collection

**Canonical programs.** All numbered examples, L01–L57 and I01–I39 (L19, L20, I05, I09, I29, I38, I39 as two
variants each; I40 is a derivation and X01, X02 are illustrations, with no program) are authored once, in `mechanization/examples/programs/<ID>.program.json` (the format:
[`mechanization/examples/programs/FORMAT.md`](mechanization/examples/programs/FORMAT.md)). An example
with several programs on one page (L19, L20, I38, I39) has one file per variant, `<ID>.<Variant>.program.json`
(`L19.Z`, `L19.S`), each with its own claims, generated module and page blocks (FORMAT.md, "Variants").
The programs of the adequacy witness (L02–L04) generate into one shared module,
`Programs/Witness.lean` (namespace `SoCal.Witness`), which `SoCal/Adequacy/Witness.lean` imports; the
manifest's `modules` lists them, and removing one of their entries is an error (FORMAT.md, "Shared modules").
A runtime configuration (I31–I33) is authored as `<ID>.configuration.json` instead, with its store,
location map and term (FORMAT.md, "Runtime configurations").
Edit that file, and its `<ID>.claims.json` (a variant's: `<ID>.<Variant>.claims.json`) if the
expected result changes, then
regenerate from the repository root:

    python3 mechanization/tools/examples.py --write

This rewrites the example's Lean program data
(`mechanization/lean/SoCal/Examples/Programs/<ID>.lean`), its Rocq program data
where it has one (`mechanization/rocq/SoCal/Examples/Programs/<ID>.v`), the
claim checks of all examples (`Programs/Claims.lean`, `Programs/Claims.v`), the
listing and claims blocks of its page, and the claims index in
`mechanization/examples/catalog.md`. Do not edit those outputs by hand: `make
check-examples` (part of `make check`, and run by the pre-commit gate when any of
these files is staged) changes nothing and fails, naming that command, when they
differ from the sources. The proofs stay in the examples' own modules
(`Legal/L07_TreeNode.lean`, `Examples/TreeNode.v`, …), which import the generated
data. Every canonical example except L07, L12 and I05's `Tree` variant is Lean-only; the generated data of L27–L56 also
holds its `listing` (manifest key `listing`), which the module's `#guard` compares
with Lean's printer. L27–L56 select their datatype and function declarations from the
shared library `mechanization/examples/programs/recursive.library.json`, the only
copy of each; it is generated into `SoCal/Examples/Programs/RecursiveLib.lean` under
the names `Recursive/Lib.lean` always exported (`tNat`, `dNat`, `copyNat`, …), which
Lib imports, so the statements of the proofs name the same constants as before.

**Adding a declaration to a library, or a program that uses one.** Add the
declaration (and any new symbols it uses) to the library file, with a `doc`; in a
program, put `{"library": "recursive", "function": "f"}` (or `"datatype"`) in the
`functions` (`datatypes`) list where the declaration belongs, and list in the
program's own symbols only what its main expression uses beyond the selected
declarations' symbols. Regenerate and build. Editing a shared declaration makes the
library module and the page listing of every program that selects it stale (and that
program's Lean `listing`, where the manifest keeps one), so `--check` lists them all;
the Lean program data itself refers to the declaration by name and changes only
through the library module, so build Lean to recheck the proofs. In
`Recursive/Lib.lean`, a new library function also gets its name number (`fName`) and
an entry in `names_agree` (which lists every library function), and a declaration
that a template describes keeps its `rfl` pin (`size_eq`, …; `leaves_eq` and
`countZeros_eq` also spell out parts of the body), which must follow an edit of it.

A proof module for a new recursive example follows an existing one (`Recursive/L51_Mul.lean`):
the namespace the manifest gives the data, `open SoCal SoCal.Exec SoCal.Examples
SoCal.Examples.Recursive`, and `Checked P b n d 5000` from `SoCal/Examples/Exec/`, whose last
argument bounds every name id of the declarations (raise it if a library id reaches it).
It needs no registration in `SoCal.lean`: the generated `Programs/Claims.lean`, which
`SoCal.lean` imports, imports every module a claim links to. See `programs/FORMAT.md`,
"Libraries".

**Claims and their evidence.** Each claim in `<ID>.claims.json` (admission, an
execution: a run with its final store and the value read back from that same
store, type safety, or a rejection; or a standalone run or read-back) names, per prover, the module and the fully qualified declaration
that establishes it, and the declarations it is read off (`from`). The generated
`Programs/Claims` modules check every link in the prover builds: the name must
resolve exactly in that module, and the theorem's statement must be the claim's
shape (Lean `SoCal.Examples.Claim`, Rocq `SoCal.Examples.ClaimShapes`) applied to
the generated program and the claim's data, so a theorem about another program,
value or store fails. Where a module's results are stated differently, the module
proves the claim in its shape from them (`claim_execution`, `tn_claim_execution`,
…; I28's `claim_rejection` in the shape `InconsistentOnly`). Claim a rejection at the scope its theorem
proves: `fixed` (`UntypableAt P b`: I11–I19, I34–I39 and I30's typing rejection) for `¬ Typable P b`
at the program's bootstrap; `every` (`UntypableEvery P`: I01, I02, I04, both I05 variants, I06, I07, I08,
I09.P, I10, I25, I26) only for a theorem over all bootstraps; `except-type` (`UntypableUnlessType P τ`:
I03) for a theorem over every bootstrap whose type is not `τ`. Link a fixed-bootstrap specialization as
supporting evidence. A rejection of the datatype declarations
(`¬ WfDecl`, I20–I24) is claimed as `ill-formed-datatypes` with bootstrap `none`, about the declaration list
alone; its program-level consequence is supporting evidence. An admission condition that fails while the
other three hold is claimed in its isolation shape (`InconsistentOnly`, `NotSinglyBoundOnly`,
`UndeclaredOnly`: I28, I27, I29), a bare failed condition in `NotSinglyBound` (I30); a runtime configuration rejected
by def:cfgwf at every `Θ` and `τ` as `ill-formed-configuration` (`IllFormedConfig`, I31–I33); a program rejected on
several grounds has one claim per ground (`<ID>.rejection-<predicate>`). When a page shows a run together with its result, claim an `execution`, whose
shape has one final configuration carrying the run (counted where that prover
counts it), the store condition and the read-back: a separate `run` and
`read-back` theorem can each check while concerning different executions.
`--check` also checks that each linked name is declared in its module's source,
which catches a misspelling before a build. Illustrations (other facts a page
points to; the page's **Supporting evidence**) are listed apart from claims and only resolved; their
`shows` text states the scope of each (an intermediate step, a fact about another possible pick).

**Removing an example.** Delete its manifest entry; `--check` (and `--write`)
then lists every output it leaves behind: its files in the two `Programs/`
directories (the generator owns these directories; nothing hand-written belongs
there), their registrations in `_RocqProject`, `All.v` and `SoCal.lean`, and its
listing and claims blocks. Nothing is deleted for you: remove each with `git rm`
or by deleting the block, as the message says, and the proof module that imported
the data.

To add a canonical example, write its program and claims files, add its entry to
`mechanization/examples/programs/manifest.json` (where its outputs go and which
parts of the program each prover names), add the listing and claims markers to
its page, write the proof module with a theorem per claim, regenerate, and build;
L57 (`Recursive/L57_Monus.lean`) is the smallest template, using the verified
checkers of `SoCal/Examples/Exec/`.

What is generated, and what the author maintains: the listing, the claims table
of each page and the catalog's claims index are generated; the prose of each page
(names, the run step by step, what is proved and how), the proofs and the claims
files are written by hand. An intentional change to L07, L12 or I05 also breaks,
on purpose, the equalities that pin the pilot programs
(`SoCal/Examples/ProgramsCompat` in both developments, Rocq's `tn_main_eq` and
`au_main_swap`): update them with the proofs. The later migrations (every other numbered example but L57, which was written in the canonical
format) were compared with the hand-written data by a temporary fixture that is not kept; their
remaining pins are the templates their proofs or statements use (`main_eq`, `body_eq`, `inner_eq`,
`boot_eq`, … where a module keeps a template, as in L08, L13, L15, L17, I02, I06; and
`main_builds_input`, `uses_lib` in each of L27–L56). The manifest names prover
definitions by position in the program (`main/cont/cont`); give each such export
its expected form (`["e3", "main/cont/cont", "letloc"]`), so that the generator
refuses a position that now names a different construct.

Every numbered example's listing is generated. The only hand-written listings left are L08's
parameterized probe `Probe.Q τa` (not a canonical program; its `Nat` instance is checked equal to
L17's generated program) and the pages of I40 (a derivation) and X01, X02 (illustrations). For the
recursive examples L27–L56 the listing is also generated into the Lean data, and each module's `#guard` checks that `SoCal/Examples/Exec/Pretty.lean`
prints the program as it. `mechanization/examples/catalog.md` lists
every example with its classification and Lean theorems; add a row for a new
example.

## Publishing a release

The public artifact repository holds snapshots of this repository plus the
built PDF, normally one commit per release. To prepare the next one:

1. Set the version in `CITATION.cff`, `README.md` ("How to cite") and
   `CHANGELOG.md`, and commit.
2. Run `tools/export-public.sh DEST`, where `DEST` is a clean clone of the
   public repository. It stages the snapshot and stops.
3. Review `git -C DEST diff --cached --stat`, commit and push it, then create
   the GitHub release. Zenodo archives the release's source ZIP, which is why
   the PDF is committed there.
