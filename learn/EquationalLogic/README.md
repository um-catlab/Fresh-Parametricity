# Equational Logic

A realizability model of polymorphic CBPV with a proof that the equational theory is sound.

This is a snapshot of `learn/realizability`, extended with a higher-order logic over the language.

# Layout

| directory | contents |
|---|---|
| `syntax/` | `Syntax.sig` (the language and the logic), `Untyped.sig` (untyped realizers), and the Autosubst runtime |
| `Language/` | typing, substitution shorthands, scoping, operational semantics, erasure |
| `Model/` | PERs, type denotations, trackers, semantic type substitution, the fundamental lemma |
| `EqTheory/` | the equational theory and its soundness |
| `LogicDeep/` | the logic as a deep embedding: typing, conversion and derivations |
| `LogicShallow/` | the logic as an interface over a semantic domain: generic derived rules, the relational interpretation, identity extension as a law, and the PER model as an instance |

# Notes

Compare to Pitts top top closed relations model

From the repository root, once the toolchain switch exists (see `src/README.md`), build with

```sh
opam exec --switch=. -- make -C learn/EquationalLogic
```

`make` generates `syntax/Syntax.v` and `syntax/Untyped.v` from their signatures with Autosubst, then compiles everything listed in `_RocqProject`. Rocq works out the order and writes each `.vo` next to its `.v`; `make clean` removes them.

Modules are named by directory, for example `From Model Require Import Types`. The modules `core`, `unscoped`, `Syntax` and `Untyped` live in `syntax/` and sit at the top level. Open `Model/Types.v` in VS Rocq; it reads `_RocqProject`.

The runtime files `syntax/core.v` and `syntax/unscoped.v` come from [Autosubst 1.1+8.20](https://github.com/uds-psl/autosubst-ocaml/tree/d363f98386ac60df1c8d180011e991cd61aa9df5/share/coq-autosubst-ocaml), with the scope annotation in `unscoped.v` updated for Rocq 9.3. Their license is in `LICENSE.autosubst`.
