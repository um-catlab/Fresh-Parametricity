# src

The direct transfer, rebuilt in stages: a derivation in the logic
gives contextual equivalence in L_OSum.

| directory | contents |
|---|---|
| `Language/` | syntax (`FP.sig`), notation (`Notation.v`), typing, the equational theory of L (`EqTheory.v`), operational semantics, safety and contextual equivalence of L and L_OSum |
| `Wrapper/` | the translation from L to L_OSum, the wrapper, and wrapped ⟺ literal, closed and open |
| `Wrapper2/` | in progress: the same theorem with the simulation split into an allocation relation and an η relation (see its README) |
| `Realizers/` | the untyped realizers (`UC.sig`): steps with catch, abort and choose; execution and ∼; unwinding |
| `Model/` | the PER model of L: ⊤⊤, semantic types, erasure, compatibility lemmas, the fundamental lemma, and soundness of the equational theory; the model of the logic, identity extension, and soundness of the logic (`LogicSound.v`) |
| `Logic/` | the logic over L: syntax, formation, substitution and derivations (soundness is in `Model/`) |
| `Examples/` | proofs in the logic: support for derivations (`Tactics.v`), and representation independence for a flipper (`Flipper.v`) |
| `Emit/`, `Ground/` | placeholders for the interpretation of L_OSum and the ground characterization |
| `autosubst/` | the Autosubst support library (`core.v`, `unscoped.v`), used as is |

## Building

The toolchain is pinned in `../fresh-parametricity.opam`: OCaml 4.14.2, Rocq 9.0.1,
rocq-stdlib 9.1.0 and Autosubst (`rocq-autosubst-ocaml` 1.1+9.0). Create its switch once,
in the repository root:

```bash
opam switch create . --deps-only -y
```

Then build:

```bash
opam exec --switch=. -- make -C src
```

`make -C src` does two things:

1. Runs Autosubst on each signature, writing `Language/FP_syntax.v`,
   `Realizers/UC_syntax.v` and `Wrapper/Mode_syntax.v` next to their `.sig`. These are
   generated, never edited, and not committed.
2. Writes `Makefile.rocq` from `_RocqProject` with `rocq makefile`, and runs it. Rocq
   computes the dependency order; each `.vo` is written next to its `.v`.

`make -C src clean` removes compiled files and the generated syntax.

To add a file, list it in `_RocqProject`. Logical names are `Revive.FreshParam.<Dir>`; the
support library sits at the empty prefix, so `Require Import core unscoped.` finds it.
`Wrapper/Modes.v` exports `FP_syntax` after `Mode_syntax`, so `asimpl` means FP's
wherever modes are in scope.
