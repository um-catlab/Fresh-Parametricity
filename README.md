# Fresh Parametricity
Notes [here](https://publish.obsidian.md/2025/).

## Rocq proof of wrapped contextual equivalence

If PL proves two well-typed computations equal, every closing FPL context at their translated interface gives the same observations on their wrapped translations.
[Theorem statement](src/Revive/FreshParam/Codex/Roadmap.v) · [Proof](src/Revive/FreshParam/Codex/Abstraction/Conservativity/Transfer.v.in) · [Guide](src/Revive/FreshParam/Codex/README.md)

The build uses Rocq 9.3.0, rocq-stdlib 9.2.0, Iris 4.5.0, std++ 1.13.0, Python 3, GNU Make, `patch`, and the Autosubst 2 generator from `coq-autosubst-ocaml` 1.1+8.20.

### Setup

With [opam](https://opam.ocaml.org/doc/Install.html) 2.x installed and initialized, create one switch for the proofs:

```sh
opam switch create rocq-9.3 ocaml-base-compiler.4.14.2 \
  --repos=default,rocq-released=https://rocq-prover.org/opam/released
opam install --switch=rocq-9.3 rocq-core.9.3.0 rocq-stdlib.9.2.0 rocq-iris.4.5.0 rocq-stdpp.1.13.0
```

The generator needs Coq 8.20, so it goes in a second switch:

```sh
opam switch create autosubst ocaml-base-compiler.4.14.2 --no-switch \
  --repos=default,rocq-released=https://rocq-prover.org/opam/released
opam install --switch=autosubst coq-autosubst-ocaml.1.1+8.20
```

Use `coq-autosubst-ocaml`, not `rocq-autosubst-ocaml`. The Rocq 9 package renamed the `-s ucoq` option that the build passes.

### Build

From the repository root, run the following to build the theorem, its value corollaries, and a representation-independence example, then recheck them with the Rocq kernel.

```sh
eval $(opam env --switch=rocq-9.3 --set-switch)
export AUTOSUBST="$(opam var --switch=autosubst bin)/autosubst"
python3 src/Revive/FreshParam/Codex/Abstraction/Conservativity/check.py --kernel-check
```

Set `JOBS` to run more `make` jobs in parallel; the default is 2. If `AUTOSUBST` is unset, the script looks for `autosubst` on `PATH`, then at `~/.local/bin/autosubst`.
