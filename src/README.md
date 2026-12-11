# src

The direct transfer, rebuilt in stages: a derivation in the logic
gives contextual equivalence in L_OSum.

Design facts and open decisions (why realizers and not Kripke, the route, what to change next)
are in [Decisions.md](Decisions.md). Add to it whenever something is found.

| directory | contents |
|---|---|
| `Language/` | syntax (`FP.sig`), notation (`Notation.v`), typing, the equational theory of L (`EqTheory.v`), operational semantics, safety and contextual equivalence of L and L_OSum, the types of the name library with the translation of L_OSum types into L (`ToL.v`), and the translation of typed L_OSum terms and contexts into L with a free `alloc` (`ToLTerm.v`, `ToLCtx.v`) |
| `Wrapper/` | the translation from L to L_OSum, the wrapper, and wrapped ⟺ literal, closed and open |
| `Wrapper2/` | in progress: the same theorem with the simulation split into an allocation relation and an η relation (see its README) |
| `Realizers/` | the untyped realizers (`UC.sig`): steps with catch, abort and choose; execution and ∼; unwinding |
| `Model/` | the PER model of L: ⊤⊤, semantic types, erasure, compatibility lemmas, the fundamental lemma, congruence for L contexts, and soundness of the equational theory; the model of the logic, identity extension, and soundness of the logic (`LogicSound.v`); L_OSum contexts through their translation into L with a free `alloc` (`LogicOSum.v`) |
| `Logic/` | the logic over L: syntax, formation, substitution and derivations (soundness is in `Model/`) |
| `TODO/` | the last step, to contextual equivalence in L_OSum: what a name library must provide and why that suffices (proved), and building one in `TODO/Replay/` (alloc, its PER proof, reflection and completeness, all proved) |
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
