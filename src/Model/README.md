# Model

The PER model of L over the realizers.

- `TT.v`: ⊤⊤-closure of relations on computations, its version relative to two PERs, and closure under anti-reduction, ℧ and fixpoints.
- `Model.v`: semantic types. VPER/CPER, relational environments, and the relational type operators for variables, Bool, Obs, U, ×, →, ∀X, ∀X̲. `denV`/`denC` give each type of L its denotation, written ⟦A⟧ᵛ ρ and ⟦B̲⟧ᶜ ρ for the relations and ⟦A⟧ᵛᵖ η and ⟦B̲⟧ᶜᵖ η for the PERs. ⟦Obs⟧ is (halt b ↔ halt b)^⊤⊤, with no lifting through an evaluator.
- `SemSubst.v`: the denotation commutes with renaming and substitution of types, including ⟦B̲[A/X]⟧ρ = ⟦B̲⟧(ρ, X ↦ ⟦A⟧ρ).
- `Erase.v`: type erasure ⌊-⌋ into the realizers. It commutes with substitution and simulates L's steps by pure steps, so a closed program of type Obs and its erasure have the same outcome on every script.
- `Fundamental.v`: semantic equivalence Γ ⊨ M ≈ N : B̲, meaning ⟦B̲⟧ρ(γM, γ′N) for well-formed ρ and related γ, γ′, with Γ ⊨ M : B̲ its diagonal. One compatibility lemma per typing rule, each for two terms at once; the fundamental lemma Γ ⊢ M : B̲ ⟹ Γ ⊨ ⌊M⌋ : B̲ cites them.
- `EqSound.v`: soundness of the equational theory of L, Γ ⊢ M ≡ N : B̲ ⟹ Γ ⊨ ⌊M⌋ ≈ ⌊N⌋ : B̲. Congruence cites the compatibility lemmas; symmetry, transitivity, β, μ, η and ℧ each have their own lemma.

Still to come: the interpretation of the logic, and its soundness.
