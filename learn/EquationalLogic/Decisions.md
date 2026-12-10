# Decision Log

🔴 Not in progress · 🟡 In progress · 🟢 Implemented

## D1 — The computational PER for the F type

🟢 Implemented

**Decision.** The computational PER for `F` uses operational reduction. If `R` is the PER for `A`, then `M` and `N` are related at `F A` when

```text
exists V W, M ↦* URet V /\ N ↦* URet W /\ R V W
```

Here `↦*` is zero or more steps. [Types.v](Model/Types.v) · [OpSem.v](Language/OpSem.v)

The equality version would be

```text
exists V W, M = URet V /\ N = URet W /\ R V W
```

In the setoid version, `=` means equality up to the β rules. That version lives in `learn/realizability/SetoidVersion`.

**Rationale.** We want to look at what `M` and `N` return. For example, `force (thunk (ret V))` takes one step to `ret V`, so we use `V` in the PER.

## D2 — A value context is not a VPER

🟢 Implemented

**Decision.** A value context `Γ = A₀, …, Aₙ₋₁` is not denoted as one VPER. There is no product `⟦1⟧ × ⟦A₀⟧ × ⋯ × ⟦Aₙ₋₁⟧`. Instead, `⟦Γ⟧ρ` is a PER on closing substitutions, related pointwise:

```text
⟦Γ⟧ρ σ τ  :=  forall i A, nth_error Γ i = Some A -> ⟦A⟧ρ (σ i) (τ i)
```

A term in context `Γ` is interpreted by substituting into its erasure, so `erase V` tracks `⟦V⟧`. [Types.v](Model/Types.v) (`den_Ctx`) · [Trackers.v](Model/Trackers.v) (`eraseCl_vl`, `eraseCl_cm`) · [Fundamental.v](Model/Fundamental.v)

**Rationale.** Values cannot take a pair apart: there are no complex values, and `RecProd` is a computation. So a map out of a product VPER `⟦Γ⟧ → ⟦A⟧` would need a computation as its tracker. With substitutions, the term is its own tracker.

The categorical reading is Levy's locally indexed one. Contexts form a category: morphisms are substitutions, composition is substitution, and products are concatenation. Computation types are indexed over it. Slop's PL model (`FreshParam/Fundamental.v`, `Grel`) does the same.

## D3 — Terms denote PER morphisms

🟢 Implemented

**Decision.** A judgment denotes a PER on trackers, and a term denotes a tracker related to itself:

```text
[[Θ;Γ ⊢ A]] := ⋂ (ρ : [[Θ]]). [[Γ]]ρ ⇒ [[A]]ρ       den_vj Γ A := All (fun ρ => Arr (den_Ctx ρ Γ) (den_vty ρ A))
[[Θ;Γ ⊢ B]] := ⋂ (ρ : [[Θ]]). [[Γ]]ρ ⇒ [[B]]ρ       den_cj Γ B := All (fun ρ => Arr (den_Ctx ρ Γ) (den_cty ρ B))

[[Θ;Γ ⊢ V : A]] : Dom [[Θ;Γ ⊢ A]]      tracker eraseCl_vl V = γ ↦ er(V)[γ]
[[Θ;Γ ⊢ M : B]] : Dom [[Θ;Γ ⊢ B]]      tracker eraseCl_cm M = γ ↦ er(M)[γ]
```

The fundamental lemma is stated with these PERs:

```text
fundamental :  (Γ ⊢v V : A → den_vj Γ A (eraseCl_vl V) (eraseCl_vl V))
            ∧  (Γ ⊢c M : B → den_cj Γ B (eraseCl_cm M) (eraseCl_cm M))
```

Three constructions on PERs do all the work. `Arr G R` is the exponential: `f ~ g` when `G x y → R (f x) (g y)`. `All P` is the intersection of a family. `Dom P` is the set of self-related elements. A morphism is an element of `Dom`, and two morphisms are equal when they are related. [PER.v](Model/PER.v) (`Arr`, `All`, `Dom`) · [Types.v](Model/Types.v) (`den_vj`, `den_cj`) · [Fundamental.v](Model/Fundamental.v) (`den_vtm`, `den_ctm`)

**Rationale.** `eraseCl_vl` / `eraseCl_cm` are only the raw trackers. They mention no PER. `fundamental` says each tracker is related to itself, so its two halves are the proof halves of `den_vtm` and `den_ctm`. `Arr` takes any pair of PERs, so a computation judgment targets the CPER `[[B]]ρ` directly. It does not go through `U[[B]]ρ` and a thunked tracker.

The quantifier over ρ is an intersection, not a product `(ρ : [[Θ]]) → …`. A product would let the tracker depend on ρ. The intersection fixes one tracker, which is the same move `[[∀X.B]]` makes, and it puts parametricity in the type.

𝓛 soundness then reads `Γ ⊢v V ≡ W : A → den_vj Γ A (eraseCl_vl V) (eraseCl_vl W)`, and likewise for computations.


## D4 — The equational theory of 𝓛

🟡 In progress (rules defined; soundness not yet proved)

**Decision.** The theory is a pair of mutually inductive judgments over typed terms:

```text
Γ ⊢v V ≡ W : A        Γ ⊢c M ≡ N : B
```

The rules are equivalence, congruence for every term former, and these axioms. [EqTheory.v](EqTheory/EqTheory.v) (`veq`, `ceq`, `eq_mut`)

```text
β   BetaU  BetaLam  BetaTV  BetaF  BetaProd
η   EtaU  EtaUnit  EtaArr  EtaTV  EtaF  EtaProd
bind  BindAssoc  BindLam  BindTLamV
```

Each axiom types the pieces of its left-hand side. That both sides are well typed is a lemma to prove, not a premise.

**Rationale.** The rules follow the paper's object-language rules, cut down to this fragment: it has no Bool, `fix`, error, `∀𝒳` or `Obs`. The fragment has `F`, which the paper does not, so it gets β and η. Levy's commuting conversions for bind are added because `EtaF` alone does not derive them. `Bind M N` applied to `V` should be derivable from `BindLam` and `EtaArr`. `EtaUnit` and `EtaProd` are equations here, where the paper's logic has the rule `SurjPair`.

## D5 — A higher-order logic over 𝓛

🟡 In progress (syntax, typing, conversion and derivations defined; denotation in the PER model defined in [LogicDenotation.v](LogicDeep/LogicDenotation.v); soundness not started)

**Decision.** A Plotkin–Abadi style higher-order logic whose only primitive propositions are equality, implication and ∀. [Syntax.sig](syntax/Syntax.sig) (`lty`, `ltm`) · [LogicTyping.v](LogicDeep/LogicTyping.v) (`ltyped`)

```text
τ ::= Prop | A → τ | τ → σ
e ::= p | λx:A. e | e V | λp:τ. e | e e' | V =_A W | φ ⇒ ψ | ∀x:A. φ | ∀p:τ. φ | ∀X. φ
```

The other connectives (⊥, ⊤, ¬, ∧, ∨, ⇔, ∃) are defined from `∀p:Prop`. Computations enter as thunks: `M =_B N := thunk M =_{U B} thunk N`.

**Rationale.** This is the notes' parametricity logic cut down to the fragment: no `∀𝒳` and no `Adm`. The logic shares one signature with the language so that Autosubst generates substitution of values and types into logical terms.

## D6 — Conversion of logical terms is a typed judgment

🟢 Implemented ([LogicRules.v](LogicDeep/LogicRules.v) `lconv`; soundness not yet proved)

**Decision.** Conversion is a judgment with types, not a relation on raw terms:

```text
Γ ; Δ ⊢l e ≡ e' : τ
```

Its rules are reflexivity, symmetry, transitivity, one congruence rule per logical term former, and two β rules:

```text
Γ;Δ ⊢l (λx:A. e) V ≡ e[V/x] : τ          Γ;Δ ⊢l (λp:τ. e) e' ≡ e[e'/p] : σ
```

As for derivations (D5), the judgment presupposes that both sides have type τ, and each rule keeps this true from its conclusion up to its premises. The only term that disappears is the middle term of transitivity, so `LC_Trans` carries the only typing premise. Recovering a premise's type from the conclusion's uses uniqueness of logical types: in `LC_AppV`, for example, the `A` in `e : A → τ` is fixed by `e`'s annotations. `D_Conv` takes `Γ;Δ ⊢l φ ≡ ψ : Prop`, plus a typing premise for φ, which disappears.

**Rationale.** The first version defined `lconv` as the reflexive, symmetric and transitive closure of a one-step relation `lstep` on raw terms, so a chain from φ to ψ can pass through ill-typed terms, such as `(λp:τ. ψ) e'` with `e'` of the wrong type. A typed model gives those no meaning. Keeping `lconv` sound would need confluence and subject reduction, and subject reduction needs typing substitution lemmas for values that we don't have. In the typed judgment every term in a derivation is well typed whenever its two ends are, so soundness is a direct induction: the β cases are the semantic substitution lemmas, and the other cases are immediate. Both βs are allowed. This is how judgmental equality is presented in typed λ-calculi, and it is the notes' `lconv_typed`.

**Compared with Slop.** Slop keeps conversion untyped and drops β for `λp:τ`. Its model interprets raw terms: `den e s` is defined for every term at every sort, using `skof`, `cast` and `dflt`. Value β preserves sorts (`skof_lstep`), so the untyped `lconv` is sound there. Logical β does not: `(λp:τ. e) e'` with `e'` of the wrong sort means `dflt`, while `e[e'/p]` means something else. Slop's model is untyped because `ltyped` lives in `Prop`, and a `Prop` derivation cannot be eliminated to build a meaning in `Type`.

**Model typing: option 1 chosen.** `ltyped` now lives in `Type`, and the denotation `den` in [LogicDenotation.v](LogicDeep/LogicDenotation.v) recurses on typing derivations. In the `∀X` clause, Δ is shifted, and the logical environment is converted with `coe`/`uncoe`, defined by recursion on τ, so no equality proof is transported. Variable lookup transports along `Some τ0 = Some τ` once. Coherence across derivations is not yet proved. The options were:

1. `ltyped` in `Type`: interpret derivations, then prove that two derivations of a term have the same meaning. Logical annotations fix the type, and values are interpreted by erasure, so this should be easy.
2. Interpret raw terms at sorts, as Slop does. Sorts ignore value types, so type substitution and the `∀X` case need no conversion between carriers. The β premises guarantee the cast case never fires.

Option 1 meets a carrier mismatch wherever types move: the `∀X` clause of the definition, where Δ is shifted, and the soundness of `D_AllTI` and `D_AllTE`. A coercion defined by recursion on τ handles the definition, and a heterogeneous relation `hrel τ τ'` handles the lemmas, with no `eq_rect`.
3. A relational interpretation `den e τ d`, plus a lemma that it is functional.

## D7 — Shallow quantifiers range over the model, not over syntax

🟢 Implemented ([LogicShallow/](LogicShallow/README.md); in the PER instance, IdExt ⇒ is proved only for types whose ∀s are all positive, because ⇒ at `A → B` needs ⇐ at `A`)

**Decision.** In the shallow logic, `∀x:A`, `∀X` and `∀R` range over the instance's own domain: its values, its types and relations between them, which are realizers and PERs in the PER model. The interface gets abstract carriers `Val`, `Comp` and `Ty`, plus the operations `relC` needs (`force`, application, type application, `ret`), and 𝓛 syntax enters through an interpretation map. This replaces decision 3 of [LogicShallow/README.md](LogicShallow/README.md), where they range over closed 𝓛 values and types. Leibniz still needs a respect side condition.

**Rationale.** With syntactic quantifiers, identity extension splits as follows in the PER instance, where `pEq A V W := [[A]] (er V) (er W)`:

- **⇐** (`V =_A W ⇒ relV A id V W`). Fine in principle. It is an abstraction theorem for 𝓛 terms: a binary logical relation over syntax with syntactic relations at type variables, by induction on typing, then closure under `pEq`. It needs no edges in the model. One catch: `relC` at `F A` asks for a returned *syntactic* value, so it needs typed evaluation with subject reduction.
- **⇒** (`relV A id V W ⇒ V =_A W`). There is a gap wherever `[[–]]` quantifies over more than syntax:
  - At `∀X. B`, `relC id` gives `f[A] = g[A]` only for closed 𝓛 types `A`, but `[[∀X. B]]` is the intersection over every PER. Closing this needs a genericity lemma. A plausible proof: every PER has a countable quotient, so it is isomorphic to a definable one (sums of `Unit`, the empty `U(∀X. F X)`, a Church-style infinite type), and we transport along the isomorphism by parametricity of `f` and `g`. That step uses relations between an arbitrary PER and a definable one, i.e. edges, so the syntactic choice does not avoid Level 2.
  - At `A → B`, `relC id` gives `f V = g V` only for syntactic `V`, but `[[A → B]]` quantifies over every realizer in `[[A]]`. This holds only if every realizer is PER-equivalent to the erasure of a syntactic value: an open definability question for the untyped realizers.

Quantifying over the model removes both gaps. ⇒ then holds at `∀` by definition (instantiate with `R := P`). At `A → B` it does not: using the relational hypothesis needs `relV A v w`, which is ⇐ at the argument type. So ⇒ and ⇐ are proved together, with polarity (`per_idext_mut` in [PERModel.v](LogicShallow/PERModel.v)): ⇒ for types whose ∀s are all positive, ⇐ for types whose ∀s are all negative. ⇐ at a positive ∀ is the Level-2 obligation (edges, ∀ as a parametric limit), as for the deep logic, and full identity extension needs it in both directions. Slop's model also quantifies over realizers (`uv`) and `VPER`s.
