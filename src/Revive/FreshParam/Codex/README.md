# Does PL equality survive fresh type application?

Work through the proof in the [interactive discussion handout](Tutorial.html) or its [editable Markdown version](Tutorial.md). Begin with a single Boolean seal. Sections 5–8 construct the model test and prove why it transfers an observation.

**Yes. PL-provable equality transfers to contextual equivalence of the existing wrapped translations in every well-typed FPL closing context.** The result is `Transfer.wrapped : Roadmap.wrapped_transfer`. It uses the repository's PL derivations, fresh type application, wrapper and FPL contextual equivalence. Rocq reports the theorem closed under the global context. [Checked proof](Abstraction/Conservativity/Transfer.v.in) · [Statement](Roadmap.v) · [Starting definitions](Definitions.md)

## The statement

Fix a well-formed PL context Γ, a PL computation type B, and two source programs Γ ⊢ M, N : B. Let PL prove equality of their thunks, with empty logical-variable and formula contexts. Free term, value-type and computation-type variables are allowed. The project defines the open wrapper `WG` on computations. Rocq proves

```text
Γ ⨾ [] ⨾ [] ⊩ PEqC B M N
  ⟹  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
```

An FPL client may introduce type binders, allocate cases, seal arbitrary payloads and recover them on matching a case. Its closed observation distinguishes each Boolean and error. Equivalence also ensures agreement on the absence of a finite outcome. There is no bound on allocations, successful openings or reentrant uses of a higher-order payload.

The two sides of the following equivalence quantify over **all** well-typed FPL closing contexts, at their respective interfaces.

```text
map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B
    iff
        Γ ⊢FPL M ≅ N : B
```

Thus in the proof for the literal terms, C is an FPL context whose hole expects Γ ⊢ B. In the wrapped conclusion the client is an FPL context whose hole expects map trV Γ ⊢ trC B. In both cases plugging the hole gives a closed FPL computation of type Obs. The test in the PL model interprets the resulting FPL code.

The proof constructs adapters in both directions. At a value universal the adapter supplies or discards a case according to the interface. It also adapts free variables. Hoisting a closure over the binders between a context's root and its hole lets these adapters transport contextual equivalence for open terms. It therefore suffices to prove the implication with the literal source terms at their original interface, which is `Transfer.literal`. [Open characterization](Bridge/OpenCharacterization.v) · [Proof of both implications from PL derivability](Abstraction/Conservativity/Transfer.v.in)

“Literal” means the original syntax M at B, using the inclusion of PL programs into FPL. The archived ξ counterexample uses `trc M` at `trC B`, where the client can pass an explicit case argument. The wrapper guards this new argument when the translated type is exposed. [ξ example](Tests/XiAudit.v) · [Translation](../Translate.v)

## Why every finite observation transfers

Write `P ⇓ o` for native FPL evaluation of a closed computation of type Obs to true, false or error. Write `test(s,P) ⇓ o` for evaluation of its interpretation in a model of PL with a fixed finite sequence of bits s. The checked characterization is

```text
For every closed well-typed P and each o,
    P ⇓ o   iff   there exists s with certified(s) and test(s,P) ⇓ o.
```

Here `certified(s)` is a predicate on the bits alone. It records which allocation an interaction refers to and checks that the two halves of a successful opening meet at the same native inspection. The bits supply choices. The interpreted program supplies the payload, executes the chosen branch and produces the answer. The same bits may run against any program. Different runs may require different witnesses. [Ground characterization](Abstraction/Conservativity/Transfer.v.in) · [Public certificate](Abstraction/Conservativity/TwinCommands.v)

For a concrete example, allocate one Boolean case, seal b with it, immediately open the seal with the same case, and halt with the recovered value. One fixed sequence of three commands works for both choices of b. The first command enters the allocation, the second saves the continuation that halts with the recovered Boolean, and the third sends the payload to it. With exactly the same bits the test returns true on the first program and false on the second. The native program performs one allocation and one opening. [Checked two-outcome example](Abstraction/Conservativity/SealTest.v.in)

1. **Completeness.** In a native match of a case at X, a producer supplied a value of type X and a consumer has a continuation expecting X. The model can retain the value and revisit the consumer, or retain the continuation and revisit the producer. Both operations take place through methods introduced at the original allocation of X. The induction follows one occurrence of a name through a finite native run. After a successful match that occurrence comes from either the substituted payload or the continuation and its stack. Keep that half and reconstruct the other from an earlier allocation. The recursive obligation concerns a strictly shorter native prefix. This is why a nested seal, or a returned higher-order value that opens another seal, needs no special case. [Occurrence induction](Logic/Pull/Routing.v) · [Native coverage](Logic/Pull/Completeness.v) · [Realization by model tests](Logic/Pull/TwinRealization.v.in)
2. **Reflection.** For a certified sequence, an answer produced by the model test is an actual native answer. The proof recovers a native play from the test, then uses determinism at each certified inspection to justify combining its two halves. Reflection prevents a putative test from succeeding on every program just by reading an answer off its script. [Recovery of a play](Logic/Pull/TwinAdequacy.v.in) · [Reflection to native evaluation](Logic/Pull/Bidirectional.v)
3. **Transport.** Suppose C[M] returns true. Completeness gives a certified s witnessing this fact. PL soundness gives related interpretations of M and N. The interpretation of the *same* FPL context C preserves that relation, so its two closed computations agree for every fixed s. Use the particular witness from C[M] to obtain `test(s,C[N]) ⇓ true`. Reflection gives `C[N] ⇓ true`. Exchanging M and N proves the converse. The identical argument applies to false and error. [Context and source equality proofs](Operational/OneHit/LiteralTransfer.v.in) · [Assembly for the unrestricted model](Abstraction/Conservativity/Link.v.in)

The test is semantic. The model interprets a typed control operator and a binary choice directed by the script. It validates the source proof rules including identity extension and the admissibility conditions for recursion. An ordinary PL program need not express those operations. The theorem concludes contextual equivalence. The prelim's §5 additionally asks for an FPL *derivation* of the wrapped equality. That proof-translation question remains open here. [Typed generator](Logic/Pull/Twin.v.in) · [Model and build](Abstraction/Conservativity/check.py)

## Representation independence

Consider the package type ∃X. X × U(X → Obs). The first implementation stores true and its method halts with the Boolean it receives. The second stores (true,false) and its method halts with the first projection of the pair it receives. In PL choose R(x,y) exactly when y = (x,false). The initial states satisfy R, and the methods return equal observations on any R-related inputs. Identity extension at the polymorphic client gives a PL derivation of package equality. Applying the unrestricted theorem shows that every FPL client agrees on their wrapped translations, including one that seals a value it got from a package and opens it later. [Source derivation and wrapped result](Abstraction/Conservativity/Example.v.in)

For a value equation `PEq A V W`, the repository observes a value through the computation `ret A V`. The open value corollary gives contextual equivalence of the wrapped returns at the translated type of F A. [Value corollaries](Abstraction/Conservativity/Values.v.in)

## Positive results

| Hypothesis | Checked conclusion |
| --- | --- |
| PL proves equality of two closed canonical packages at ∃X. X × U(X → Obs). The private state and the observer are arbitrary well-typed PL implementations. | Every native context agrees on the wrapped packages, including clients that recover payloads. [Object transfer](Abstraction/Object.v) |
| Packages at a Church existential ∃X. D[X] have fields related by a target representation invariant in each direction. | Every native context agrees on their wrapped translations. The two field-invariant premises are explicit for general D. [Representation independence](Representation.v) |
| PL proves an equation at any open interface. A client can allocate, inject, and compare tags arbitrarily often. Its successful tests discard the payload. | The client agrees on the wrapped programs. The precise syntactic hypothesis is `tag_observer`. [Tag-inspection transfer](Tags/Boundary.v) |
| PL proves an equation at any open interface. A native context around the **literal** terms reaches an observation after exactly one successful opening and no other openings. | The other term reaches that observation with exactly the same opening count, in both directions. The recovered payload can have any type. [One-opening theorem and build](Operational/OneHit/README.md) |
| PL proves an equation at any open interface. A native context around the **wrapped** terms reaches an observation before its first opening attempt. | The other wrapped term reaches that observation before its first opening attempt. [Zero-opening theorem](Operational/NoMatch/Open.v) |

## Which proposed proofs fail?

* **Obliviousness.** The current predicate accepts a function that passes the same fresh case twice to a polymorphic query. The query compares the two cases. It returns true on that function and false on its wrapper. Both programs are closed and well typed. This refutes the implication from obliviousness to wrapper identity in step 11. [Counterexample](Oblivious.v)
* **The unwrapped ξ example.** Universal η under a lambda is PL-provable. The archived probe produces opposite Booleans on its two bare translations. On these same programs the full wrapper gives contextual equivalence in every native client. [Current-source recheck](Tests/XiAudit.v)
* **The frozen binary proof.** The archived target rules derive equality of `halt true` and `halt false`. A separate audit specializes the proposed goodness lemma at `F X` and `X = Case Bool`. An admissible experiment compares using one allocated name twice with allocating twice. Goodness would imply equality of opposite Boolean observations. The archive also changes premises of some source rules. [Derivations and archive build modes](ScratchAudit/README.md)
* **The universal dictionary.** A pair modeled on Devriese, Patrignani and Piessens is equivalent in every PL *program context*, and a native client separates its wrapped translations. A model of the actual PL rules with control proves that PL cannot derive the pair's equality. This explains how the failure of full abstraction coexists with transfer of provable equalities. [Source contexts](Pure/Contexts.v) · [Native separator](Operational/ChurchDictionary.v) · [Nonderivability](Operational/Control/Countermodel.v.in)
* **Separating implication.** For the current persistent Iris assertion that two names carry relation R, ordinary implication and separating implication are equivalent. Fresh allocation itself extends the world and registers R. An exclusive capability would require changing how a case may be copied or used. [Capability laws](Nominal/Capability.v)

## Earlier proof attempts

All 46 current PL rules also have a checked interpretation in a Kripke model. Every native closing context factors uniformly through a source program with a single abstract dynamic type D and a Church-encoded generator at ∀X. F(Dictionary X D). The native generator satisfies the binary Iris relation. Treating the two generated methods as already available in one fixed partial equivalence relation fails even for Boolean payloads. [PL soundness](Kripke/Sound.v) · [Context factorization](Bridge/AlgebraContexts.v) · [Binary generator theorem](Bridge/GeneratorRelation.v) · [Fixed-relation obstruction](Logic/Worlds/Materialized.v)

A key of type Case OSum can seal an already sealed package carrying that same key. Two native matches succeed. Rocq proves that retaining one pending receiver per key can miss the answer. In the unrestricted proof, the dual possibility of retaining the producer's value gives the induction in the completeness argument above. [Single-receiver impossibility](Logic/Pull/SelfSeal.v) · [Inherited receiver example](Logic/Pull/SelfHistory.v) · [Unrestricted coverage](Logic/Pull/Completeness.v)

## Reproducing the checks

From the repository root, with Rocq 9.3.0, the project's Iris dependencies, and Autosubst installed, this command builds the unrestricted theorem from sources in an empty temporary directory and rechecks its compiled dependencies with the standalone Rocq checker.

```sh
JOBS=4 python3 src/Revive/FreshParam/Codex/Abstraction/Conservativity/check.py --kernel-check
```

The default targets include the value corollaries and the representation-independence example. To keep the generated Rocq sources and proof objects for interactive inspection, add `--build-dir /tmp/fresh-param-inspect` with an empty or new directory. To check the three-command Boolean example on its own, append `Revive/FreshParam/Codex/Abstraction/Conservativity/SealTest.vo` to the command.

The build puts the auxiliary model in its own namespace. It shares the original PL derivation, FPL evaluator, contextual equivalence and translation with the ordinary development. The following command checks the ordinary development in a source-only temporary copy. It accepts named modules for a shorter build.

```sh
src/Revive/FreshParam/Codex/check.sh
```

The following shorter build checks the characterization, the ξ example, the failed lemma and the principal positive wrapped results.

```sh
src/Revive/FreshParam/Codex/check.sh Roadmap Tests/XiAudit Oblivious Abstraction/Object Tags/Boundary
```

The alternative realizer models and archive audits have separate source-only builds and require Autosubst. These commands check the literal one-opening theorem, the dictionary nonderivability result, and the frozen calculus respectively.

```sh
d=src/Revive/FreshParam/Codex
"$d/Operational/Scripted/check.sh" "$d"/Operational/OneHit/*.v.in
"$d/Operational/Control/check.sh"
"$d/ScratchAudit/check.sh" --hmain
"$d/ScratchAudit/check.sh" --strict
```

No axiom was added to the reported theorems, and no change to the source rules, translation or wrapper is needed for them. The alternative models extend the semantic realizer machine in temporary build trees. The additional hypotheses for each restricted theorem are given above. [Research log](Research-log.md)
