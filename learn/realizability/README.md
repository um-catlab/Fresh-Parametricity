# Realizability

A realizability model of polymorphic CBPV with a proof that the equational theory is sound.

# Notes

Compare to Pitts top top closed relations model

From the repository root, check the development with

```sh
opam exec --switch=rocq-9.3 -- make -C learn/realizability check
```

The build calls `autosubst` from `PATH`. To use another binary, pass `AUTOSUBST=/path/to/autosubst`.

Open `Denotation.v` in VS Rocq. The local `_CoqProject` points to the compiled modules.

The runtime files in `autosubst/` come from [Autosubst 1.1+8.20](https://github.com/uds-psl/autosubst-ocaml/tree/d363f98386ac60df1c8d180011e991cd61aa9df5/share/coq-autosubst-ocaml), with the scope annotation in `unscoped.v` updated for Rocq 9.3.
