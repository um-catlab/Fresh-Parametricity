# Build for src/. The toolchain is pinned in ../fresh-parametricity.opam; create it once,
# in the repository root, with
#   opam switch create . --deps-only -y
# Then `make -C src` (1) generates the syntax from each .sig with Autosubst, and
# (2) compiles everything listed in _RocqProject; Rocq works out the order.
#   Language/   syntax, typing, operational semantics and contextual equivalence of L and L_OSum
#   Wrapper/    the translation from L to L_OSum, the wrapper, and wrapped ⟺ literal
#   Realizers/  the untyped realizers: syntax, steps, execution, observation and unwinding
#   Model/      the PER model of L: ⊤⊤, semantic types, erasure, fundamental lemma,
#               soundness of the equational theory
#   Logic/      the logic over L: syntax, formation and derivations
#   TODO/       the last step to contextual equivalence in L_OSum, with the name library

SYNTAX := Language/FP_syntax.v Realizers/UC_syntax.v Wrapper/Mode_syntax.v

all: $(SYNTAX) Makefile.rocq
	$(MAKE) -f Makefile.rocq

%_syntax.v: %.sig
	autosubst -s urocq -v ge813 -no-static -f -o $@ $<

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

clean:
	if [ -f Makefile.rocq ]; then $(MAKE) -f Makefile.rocq clean; fi
	rm -f $(SYNTAX) Makefile.rocq Makefile.rocq.conf

.PHONY: all clean
