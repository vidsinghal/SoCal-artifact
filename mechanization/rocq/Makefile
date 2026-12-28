# Build the Rocq development (README.md). From the repository root,
# `make mech-rocq` runs this build together with the checks; here, `make`
# compiles every module listed in _RocqProject.
#
# ROCQ_BIN is the directory holding `rocq` (default: the opam switch
# ROCQ_SWITCH, socal-mech). The build makefile, Makefile.rocq, is generated
# from _RocqProject by `rocq makefile` (it must sit in this directory).

ROCQ_SWITCH ?= socal-mech
ROCQ_BIN ?= $(shell opam var --switch=$(ROCQ_SWITCH) bin 2>/dev/null)
ROCQ = $(if $(ROCQ_BIN),$(ROCQ_BIN)/rocq,rocq)

all: Makefile.rocq
	$(MAKE) -f Makefile.rocq COQBIN="$(if $(ROCQ_BIN),$(ROCQ_BIN)/,)"

Makefile.rocq: _RocqProject
	$(ROCQ) makefile -docroot SoCal -f _RocqProject -o Makefile.rocq

clean:
	find SoCal Check \( -name '*.vo' -o -name '*.vok' -o -name '*.vos' -o -name '*.glob' \
	  -o -name '.*.aux' \) -delete
	rm -rf Makefile.rocq Makefile.rocq.conf .Makefile.rocq.d .lia.cache build

.PHONY: all clean
