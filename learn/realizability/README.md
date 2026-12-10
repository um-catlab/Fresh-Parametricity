# Realizability

A realizability model of polymorphic CBPV with a proof that the equational theory is sound.

# Notes

Compare to Pitts top top closed relations model

From the repository root, once the toolchain switch exists (see `src/README.md`), build with

```sh
opam exec --switch=. -- make -C learn/realizability
```

`make` generates `PCBPV.v` and `UCBPV.v` from their signatures with Autosubst, then compiles everything listed in `_RocqProject`. Rocq works out the order and writes each `.vo` next to its `.v`; `make clean` removes them.

Open `Denotation.v` in VS Rocq; it reads `_RocqProject`.

The runtime files `core.v` and `unscoped.v` come from [Autosubst 1.1+8.20](https://github.com/uds-psl/autosubst-ocaml/tree/d363f98386ac60df1c8d180011e991cd61aa9df5/share/coq-autosubst-ocaml), with the scope annotation in `unscoped.v` updated for Rocq 9.3. Their license is in `LICENSE.autosubst`.
