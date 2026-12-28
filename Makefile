# SoCal-Formalism: build and check the standalone formalism.
#
#   make                  build build/socal-design.pdf (runs the checks first)
#   make check            every check and test, no LaTeX (including check-deps, check-examples)
#   make enforce          the descriptive-surface check in failing mode
#   make cont             continuous rebuild
#   make clean
#   make mech             build both mechanizations and run their checks
#                         (mechanization/README.md): mech-lean and mech-rocq
#   make mech-lean        the Lean development (mechanization/lean/)
#   make mech-rocq        the Rocq development (mechanization/rocq/)
#   make install-hooks    install tools/pre-commit as the git pre-commit gate
#
# The authoritative source is main-fragments/ (one file per unit) plus the
# surrounding text in socal-design.tex. See README.md.

LATEXMK = max_print_line=2000 latexmk -Werror -outdir=build -pdf -file-line-error -interaction=nonstopmode
PYTHON  = python3

all: socal-design

socal-design: check
	$(LATEXMK) socal-design.tex

cont:
	$(LATEXMK) -pvc socal-design.tex

# Judgment-macro arity guard: a judgment macro called with too few arguments
# is completed by TeX from the following text, silently. It also checks the
# shape of each grouped-context argument, which the macros cannot see.
check-arity:
	$(PYTHON) tools/arity-check.py --self-test
	$(PYTHON) tools/arity-check.py

# Structure of the factored document: every input resolves, no fragment is
# orphaned or input twice, fragments are self-contained and do not nest.
check-fragments:
	$(PYTHON) tools/check-fragments.py

# The descriptive-surface check (a statement changed while a site describing
# it did not), over the assembled document.
check-describes:
	$(PYTHON) tools/describes-check.py --self-test
	$(PYTHON) tools/describes-check.py --report

# Inline-math integrity: an odd `$` count in a paragraph, empty math, or prose
# read as math (the damage a shell's `$NAME` expansion leaves).
check-math:
	$(PYTHON) tools/math-check.py --self-test
	$(PYTHON) tools/math-check.py

# The dependency map mechanization/DEPENDENCIES.md must be what its generator
# gives from the document's \ref graph (read-only; regenerate with
# `python3 mechanization/tools/deps.py --md mechanization/DEPENDENCIES.md`).
check-deps:
	$(PYTHON) mechanization/tools/deps.py --check mechanization/DEPENDENCIES.md

# The canonical example programs (mechanization/examples/programs/): the generator's self-test;
# the Lean and Rocq program data and claim checks, and the listing and claims blocks it writes, must
# be what the sources give, and no output it once wrote may be left behind (read-only; regenerate
# with `python3 mechanization/tools/examples.py --write`).
check-examples:
	$(PYTHON) mechanization/tools/examples.py --self-test
	$(PYTHON) mechanization/tools/examples.py --check

enforce:
	$(PYTHON) tools/describes-check.py --enforce

test:
	$(PYTHON) tools/test_formalism_tools.py

check: test check-arity check-fragments check-math check-describes check-deps check-examples

clean:
	rm -rf build

# The Lean mechanization (mechanization/lean/): fetch the pinned Mathlib build
# cache, build the development, then fail on any sorry, admit, axiom outside
# Lean's three standard axioms, or trust extension: the kernel-level axiom check
# (SoCalCheck) and the source-level guard (check-no-admits.py).
LAKE = $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
LEAN_DIR = mechanization/lean

mech-lean:
	cd $(LEAN_DIR) && $(LAKE) exe cache get
	cd $(LEAN_DIR) && $(LAKE) build SoCal SoCalCheck
	$(PYTHON) $(LEAN_DIR)/tools/check-no-admits.py --self-test
	$(PYTHON) $(LEAN_DIR)/tools/check-no-admits.py

# The Rocq mechanization (mechanization/rocq/, mechanization/rocq/README.md).
# The toolchain is the opam switch ROCQ_SWITCH (Rocq 9.1.1, std++ 1.12.0); set
# ROCQ_BIN to a directory holding `rocq` and `rocqchk` to use another
# installation of the same versions. In order: the checker's self-tests, the
# pinned versions, the source guard and module inventory, compilation of every
# module, the per-declaration assumption report, and the independent kernel
# re-check (rocqchk) with its context summary.
ROCQ_DIR = mechanization/rocq
ROCQ_SWITCH ?= socal-mech
ROCQ_BIN ?= $(shell opam var --switch=$(ROCQ_SWITCH) bin 2>/dev/null)
ROCQ_CHECK = $(PYTHON) $(ROCQ_DIR)/tools/rocq-check.py --rocq-bin "$(ROCQ_BIN)"

mech-rocq:
	$(ROCQ_CHECK) --self-test
	$(ROCQ_CHECK) toolchain
	$(ROCQ_CHECK) sources
	$(MAKE) -C $(ROCQ_DIR) ROCQ_BIN="$(ROCQ_BIN)"
	$(ROCQ_CHECK) assumptions
	$(ROCQ_CHECK) kernel

mech: mech-lean mech-rocq

install-hooks:
	install -m 755 tools/pre-commit .git/hooks/pre-commit

.PHONY: all socal-design cont check-arity check-fragments check-math check-describes check-deps check-examples enforce test check clean mech mech-lean mech-rocq install-hooks
