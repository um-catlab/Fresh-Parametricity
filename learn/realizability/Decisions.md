# Decision Log

🔴 Not in progress · 🟡 In progress · 🟢 Implemented

## D1 — The computational PER for the F type

🟢 Implemented

**Decision.** The computational PER for `F` uses operational reduction. If `R` is the PER for `A`, then `M` and `N` are related at `F A` when

```text
exists V W, M ↦* URet V /\ N ↦* URet W /\ R V W
```

Here `↦*` is zero or more steps. [Denotation.v](Denotation.v) · [OpSem.v](OpSem.v)

The equality version would be

```text
exists V W, M = URet V /\ N = URet W /\ R V W
```

In the setoid version, `=` means equality up to the β rules. [SetoidVersion.v](SetoidVersion/SetoidVersion.v)

**Rationale.** We want to look at what `M` and `N` return. For example, `force (thunk (ret V))` takes one step to `ret V`, so we use `V` in the PER.

## D2 — A value context is not a VPER

🟢 Implemented

**Decision.** A value context `Γ = A₀, …, Aₙ₋₁` is not denoted as one VPER. There is no product `⟦1⟧ × ⟦A₀⟧ × ⋯ × ⟦Aₙ₋₁⟧`. Instead, `⟦Γ⟧ρ` is a PER on closing substitutions, related pointwise:

```text
⟦Γ⟧ρ σ τ  :=  forall i A, nth_error Γ i = Some A -> ⟦A⟧ρ (σ i) (τ i)
```

A term in context `Γ` is interpreted by substituting into its erasure, so `erase V` tracks `⟦V⟧`. [Denotation.v](Denotation.v) (`den_Ctx`, `eraseCl_vl`, `eraseCl_cm`) · [Fundamental.v](Fundamental.v)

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

Three constructions on PERs do all the work. `Arr G R` is the exponential: `f ~ g` when `G x y → R (f x) (g y)`. `All P` is the intersection of a family. `Dom P` is the set of self-related elements. A morphism is an element of `Dom`, and two morphisms are equal when they are related. [PER.v](PER.v) (`Arr`, `All`, `Dom`) · [Denotation.v](Denotation.v) (`den_vj`, `den_cj`) · [Fundamental.v](Fundamental.v) (`den_vtm`, `den_ctm`)

**Rationale.** `eraseCl_vl` / `eraseCl_cm` are only the raw trackers. They mention no PER. `fundamental` says each tracker is related to itself, so its two halves are the proof halves of `den_vtm` and `den_ctm`. `Arr` takes any pair of PERs, so a computation judgment targets the CPER `[[B]]ρ` directly. It does not go through `U[[B]]ρ` and a thunked tracker.

The quantifier over ρ is an intersection, not a product `(ρ : [[Θ]]) → …`. A product would let the tracker depend on ρ. The intersection fixes one tracker, which is the same move `[[∀X.B]]` makes, and it puts parametricity in the type.

𝓛 soundness then reads `Γ ⊢v V ≡ W : A → den_vj Γ A (eraseCl_vl V) (eraseCl_vl W)`, and likewise for computations.


## D4 — The equational theory of 𝓛

🟡 In progress (rules defined; soundness not yet proved)

**Decision.** The theory is a pair of mutually inductive judgments over typed terms:

```text
Γ ⊢v V ≡ W : A        Γ ⊢c M ≡ N : B
```

The rules are equivalence, congruence for every term former, and these axioms. [EqTheory.v](EqTheory.v) (`veq`, `ceq`, `eq_mut`)

```text
β   BetaU  BetaLam  BetaTV  BetaF  BetaProd
η   EtaU  EtaUnit  EtaArr  EtaTV  EtaF  EtaProd
bind  BindAssoc  BindLam  BindTLamV
```

Each axiom types the pieces of its left-hand side. That both sides are well typed is a lemma to prove, not a premise.

**Rationale.** The rules follow the paper's object-language rules, cut down to this fragment: it has no Bool, `fix`, error, `∀𝒳` or `Obs`. The fragment has `F`, which the paper does not, so it gets β and η. Levy's commuting conversions for bind are added because `EtaF` alone does not derive them. `Bind M N` applied to `V` should be derivable from `BindLam` and `EtaArr`. `EtaUnit` and `EtaProd` are equations here, where the paper's logic has the rule `SurjPair`.
