# Model

The PER model of L over the realizers.

- `TT.v`: ⊤⊤-closure of relations on computations, its version relative to two PERs, and closure under expansion, ℧ and fixpoints.
- `Model.v`: semantic types. VPER/CPER, relational environments, and the relational type operators for variables, Bool, Obs, U, ×, →, ∀X, ∀X̲. `denV`/`denC` give each type of L its denotation, written ⟦A⟧ᵛ ρ and ⟦B̲⟧ᶜ ρ for the relations and ⟦A⟧ᵛᵖ η and ⟦B̲⟧ᶜᵖ η for the PERs. ⟦Obs⟧ is (halt b ↔ halt b)^⊤⊤, with no lifting through an evaluator.
- `SemSubst.v`: the denotation commutes with renaming and substitution of types, including ⟦B̲[A/X]⟧ρ = ⟦B̲⟧(ρ, X ↦ ⟦A⟧ρ).
- `Erase.v`: type erasure ⌊-⌋ into the realizers. It commutes with substitution and simulates L's steps by pure steps, so a closed program of type Obs and its erasure have the same outcome on every script.
- `Fundamental.v`: Γ ⊢ M : B̲ implies ⟦B̲⟧ρ(γ⌊M⌋, γ′⌊M⌋) for well-formed ρ and related γ, γ′.

Still to come: the interpretation of the logic, and soundness.
