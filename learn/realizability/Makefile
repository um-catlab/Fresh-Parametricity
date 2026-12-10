# Build for learn/realizability. Toolchain: ../../fresh-parametricity.opam (see the README).
# make (1) generates the syntax from each .sig with Autosubst, then (2) compiles
# everything listed in _RocqProject; Rocq works out the order.

SYNTAX := PCBPV.v UCBPV.v

all: $(SYNTAX) Makefile.rocq
	$(MAKE) -f Makefile.rocq

%.v: %.sig
	autosubst -s urocq -v ge813 -no-static -f -o $@ $<

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

clean:
	if [ -f Makefile.rocq ]; then $(MAKE) -f Makefile.rocq clean; fi
	rm -f $(SYNTAX) Makefile.rocq Makefile.rocq.conf

.PHONY: all clean
