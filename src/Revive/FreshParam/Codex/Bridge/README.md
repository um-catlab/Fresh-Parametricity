# The boundary theorem

At any well-formed PL interface, `TTOpen.wrapped_contextual` checks that both directions of the open parametric stack relation on `trc M` and `trc N` imply contextual equivalence of the current `WG` translations. The computation relation tests complete elimination stacks at a Boolean observation. An abstract computation variable ranges over arbitrary relations on stacks. At a source value universal the supplied runtime tags are chosen independently of each other and of the semantic relation on payloads. The wrapping code forgets the caller's tag and allocates a fresh pair whose saved invariant can be the chosen relation.

`Observation.OE` tracks a bound on the registered right-hand names. A physical right execution can contain additional unregistered names. This gives left-only, right-only and paired allocation rules. The paired rule explicitly registers an arbitrary invariant. The single-sided rules justify ignoring the allocation introduced by translating a source beta or eta equation.

`TTCompat` proves the fundamental theorems for raw target terms and translated source terms. `TTSubst` proves type substitution including instantiation at an arbitrary computation type. `TTSound` proves adequacy in every typed target context, with the actual halting and error observations. `TTWrapper` handles both directions of differential wrapping. `TTOpen` handles all open substitutions. `TTEquations.wrapped_betaV` and `TTEquations.wrapped_etaV` discharge the semantic premise for every instance of the value-universal beta and eta law. `TTCongruence.fresh_contextual` allows a two-direction proof to be used inside any well-typed source program context, followed by wrapping at the outer interface. This outer contextual relation satisfies symmetry, transitivity and source congruence.

The remaining positive obligation is to turn a PL equality derivation into the two stack simulations or a contextual equivalence by a different argument. The two fundamental theorems prove self-relatedness of typed code. Arbitrary higher-order logical predicates, Leibniz substitution, identity extension and fixpoint induction are additional requirements of a model of PL proofs. In particular, the heterogeneous simulation need not compose as an ordinary equivalence relation inside a single Iris heap correspondence.

The earlier `Extensional`, `Boundary`, `Wrapper`, `Open` files check a conversion using terminal relations at computation variables. The abstract-coercion example in the sibling development explains the need for the stack-based version. `Uniform` and `Client` discharge both the actual PL and actual FPL judgments in two particular higher-order instances.

## First hourly review, 23:53 Eastern

The two universal beta/eta equations and the general boundary/adequacy results came from explicit proof obligations. Changing the representation of computation variables and leaving room for private garbage each enabled a previously missing law while retaining target adequacy and typing compatibility. These were structural repairs. Continuing to add isolated equational laws would have diminishing value. I am turning to a representation of computation types which gives every abstract computation an algebra for passing a fresh-name supply. `Supply.no_uniform_action` checks the necessity of recording that extra structure even for an update of a one-bit supply.

## Reproduction

From the repository root run

```sh
src/Revive/FreshParam/Codex/check.sh Bridge/TTOpen Bridge/TTEquations Bridge/TTCongruence Bridge/Supply Bridge/Uniform Bridge/Client
```

These named theorems report closed assumptions under Rocq 9.1. The two-direction semantic premise of `wrapped_contextual` is explicit.

## A single-universe test and its limitations

`Encode` compiles native FPL into the pure, untyped CBPV realizers of the existing PL soundness proof. Every thunk accepts its application stack and a private supply of case names. The compiler encodes names as structural integers and compiles the target equality test into a terminating CBPV search. `Run.single_step` simulates each target step. `Run.reflect` reflects any terminal run of typed ground code back into FPL. Consequently `Run.compare` reflects and preserves the actual Boolean and error observations for every closed, typed target test.

`RealizerTest.representable_transfer` reduces the desired theorem to the following sufficient condition. For every closing target test there is one realizer of the source observation-function type whose observations on *every* source program agree with the compiled target test on the wrapped translation. The model in this condition is the existing impredicative PL model. `VisibleSupply` shows why merely passing the integer supply to arbitrary realizers fails. A realizer that reads the supply distinguishes an instance of value-type beta which the actual wrapper preserves.

`Observers.observer_typed` constructs source-PER representatives for arbitrary target callbacks with any curried sequence of public Bool/product inputs and final result Obs. `ObserverClients.uniform_callbacks` proves their operational meaning in every PL ground client whose free variables are such callbacks, including polymorphic and recursive clients. Each representative uses the initial heap of the supplied foreign function. Additional private allocations before reaching a callback preserve the result by injective name replay. `RepresentedObservers.represented_observer` instantiates the sufficient condition for the higher-order target test which supplies such a callback to an arbitrary wrapped source implementation. These results report closed assumptions.

```sh
src/Revive/FreshParam/Codex/check.sh Bridge/RealizerTest Bridge/VisibleSupply Bridge/RepresentedObservers
```

## Second hourly review, 00:53 Eastern

The supply compiler has led to an explicit source-model witness for a class of genuinely higher-order tests. The proof uses a uniform first-interaction characterization of the source client and injective replay of the target's private heap. It avoids an interpreter assumption and any classical choice of a finite truth table. Extending that characterization one data constructor at a time would sidestep the central question: callbacks receiving private values can reenter the source and share names. I am stopping the fragment extension here.

The next approach factors all target syntax through one parametric-typed dictionary generator. The source logic can quantify over an abstract dynamic value type D. An injection is represented by a thunk returning D, and a case token for X is represented by a pair of an injection method and an optional projection. The only new assumption in the intermediate program is a generator with type ∀X. F(Dictionary X D). Instantiating D with the target open sum and generating a unique token implements this algebra natively. Ordinary typed mutable references also motivate it: a fresh private cell can connect the writer and reader for a given X. This is a different mathematical reduction from passing an exposed numerical supply through raw untyped functions. Its principal obligations are a general typed factorization, operational correspondence, and interpretation of the generator and garbage collection in a model of the actual PL rules. [Devriese, Patrignani and Piessens, §3.2](https://squera.github.io/pdf/poly-seal-no-j.pdf) · [MLton's universal type](https://www.mlton.org/UniversalType.html)

## Factoring the target through one generator

`AlgebraContexts.context_factorization` checks a uniform compilation of *every* closing FPL context, at any interface including open ones. It chooses its test before the hole program or its elaboration. Linking any elaboration produces a program typed by the original PL syntax. Its only extra free variable has the generator type, with one abstract value type D. `AbstractAlgebra.abstract_program` checks the typing, including both type-variable binders. `NativeAlgebra` implements the generator with FPL allocation. `AlgebraSimulation` simulates every raw native step by a nonempty path and reflects finite ground observations. Installing the native generator preserves and reflects the three observations for each instantiation of the compiled context. `AlgebraAdequacy.single_generator_factorization` gives the statement directly for closed ground programs. These results report closed assumptions. No proof of PL soundness for this particular generator is assumed or supplied by the compilation.

```sh
src/Revive/FreshParam/Codex/check.sh Bridge/AlgebraContexts
```

## A boundary around the literal source term

`Literal.wrapped_is_boundary` proves that at *every* PL computation type B, a closed term's current wrapped translation is contextually equivalent to the literal source term behind one FPL context. The context depends only on B. It creates a fresh case when it calls an explicit-case universal and discards incoming public case arguments. It contains no matching or injection instructions. `Literal.literal_suffices` therefore reduces the closed wrapped theorem to preservation of PL-provable equality by the *literal* inclusion of source terms in FPL. All value and computation universals are included, as are recursive programs and arbitrary native observations.

`OpenAdapters.wrapped_is_open_boundary` gives the corresponding explicit open term, `boundary_program false Γ B M`. It converts each free value at its type and converts the final computation in the other direction. It contains exactly the supplied literal term under its renamings and type-directed boundary code. `OpenAdapters.native_relation_suffices` shows that the two native stack simulations of the literal M and N at Γ, B suffice for the wrapped conclusion. This conditional statement does not identify those simulations with all PL proofs. For closed terms, the weaker premise of literal native contextual equivalence already suffices.

`Mixed.raw_translated` relates every typed literal term to its translation in both asymmetric directions. In a mixed pair, only one program accepts an extra case argument at a value universal. `MixedConversion.adapter_conversion` makes conversions among the native, protected, public and two asymmetric presentations uniform. `Adapters.old_wrapper` identifies the public-to-public conversion with the repository's existing W, by equality of terms.

`GeneratorRelation.native_generator` checks the fixed operational generator at its abstract PL type inside the native Iris stack model. The open-sum relation interprets D and each value universal still permits a completely arbitrary relation on X. Combining the compiler and assertion-logic soundness requires the latter's Leibniz, identity-extension and admissibility rules.

```sh
src/Revive/FreshParam/Codex/check.sh Bridge/Literal Bridge/OpenAdapters Bridge/GeneratorRelation
```

## Third hourly review, 01:53 Eastern

Two independent reductions now cover arbitrary polymorphic, higher-order interfaces. The first isolates all target instructions in one generator. The second identifies the protected boundary with adapters around literal source code. The latter uses one relational law for five presentations of a universal, including two heterogeneous presentations, rather than individual repair lemmas for source equalities. The same law suggests a converse by converting a mixed pair first to itself and then to the literal presentation. The remaining issues are the ordinary eta expansion on one side, and moving a closed source program outside an arbitrary context while preserving captured term and type variables. I judge this approach structurally motivated and will check the converse before adding any fragment results.

`Characterization.closed_characterization` adds the converse at every closed-term PL interface, including interfaces with free type variables. The two wrapped translations are FPL-contextually equivalent if and only if the two **literal PL terms viewed in FPL** are FPL-contextually equivalent. Neither side refers to source contextual equivalence or asserts derivability. For arbitrary open interfaces, `Reentry.ordinary_reentry` proves the retraction itself: adapting the wrapped program back to its original interface yields a term contextually equivalent to M. Both results report closed assumptions.

```sh
src/Revive/FreshParam/Codex/check.sh Bridge/Characterization
```

`OpenCharacterization.wrapped_iff_literal` extends the equivalence to arbitrary open interfaces. Suppose Γ and B are PL types and both programs have typing Γ ⊢ M,N : B. Then their wrapped translations are FPL-contextually equivalent at tr Γ, tr B exactly when their literal embeddings are FPL-contextually equivalent at Γ,B. Both sides permit all native FPL contexts, including contexts whose type and term binders capture variables in the hole. The proof abstracts exactly the binders on the path from each test's root to its hole, then reopens the closure under the boundary adapters. Theorem assumptions are closed.

```sh
src/Revive/FreshParam/Codex/check.sh Bridge/OpenCharacterization
```
