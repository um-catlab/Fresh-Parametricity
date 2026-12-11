# Model

The PER model of L over the realizers.

- `TT.v`: ⊤⊤-closure of relations on computations, its version relative to two PERs, and closure under anti-reduction, ℧ and fixpoints.
- `Model.v`: semantic types. VPER/CPER, relational environments, and the relational type operators for variables, Bool, Obs, U, ×, →, ∀X, ∀X̲. `denV`/`denC` give each type of L its denotation, written ⟦A⟧ᵛ ρ and ⟦B̲⟧ᶜ ρ for the relations and ⟦A⟧ᵛᵖ η and ⟦B̲⟧ᶜᵖ η for the PERs. ⟦Obs⟧ is (halt b ↔ halt b)^⊤⊤, with no lifting through an evaluator.
- `SemSubst.v`: the denotation commutes with renaming and substitution of types, including ⟦B̲[A/X]⟧ρ = ⟦B̲⟧(ρ, X ↦ ⟦A⟧ρ).
- `Erase.v`: type erasure ⌊-⌋ into the realizers. It commutes with substitution and simulates L's steps by pure steps, so a closed program of type Obs and its erasure have the same outcome on every script.
- `Compile.v`: the compilation ⌊-⌋⁺ of L_OSum into the realizers, given a name library (a realizer for `alloc` and one for each run-time case name). Each L_OSum construct becomes the erasure of its library code (`injU`, `newU`, `recOSumU`). Programs go through the typed translation instead (below); the compilation is kept for `TODO/Replay/`, whose states hold run-time case names.
- `AllocOk.v`: what the model asks of a library: `alloc_ok` (alloc is closed and in the PER of `Alloc`) and `lib_ok` (also each run-time case name σₙ, in the PER of `Dict ⦇Σ(n)⦈`). Also `models_closed` and `compat_bind`, used by `TODO/Replay/Good.v`.
- `ToLErase.v`: erasing the typed translation of an L_OSum term (`Language/ToLTerm.v`), with alloc's variable read as the library's alloc, gives its compilation (`erase_toL`, one lemma each for inj, new and rec_OSum). So a closed program is related to another in the model when the erasures of their translations are, in the context `alloc : Alloc`, and alloc is good (`models_compile`).
- `Congruence.v`: typed L contexts preserve semantic equivalence (`ctx_congruence_L`), one compatibility lemma per context rule; and weakening (`models_renC`).
- `Fundamental.v`: semantic equivalence Γ ⊨ M ≈ N : B̲, meaning ⟦B̲⟧ρ(γM, γ′N) for well-formed ρ and related γ, γ′, with Γ ⊨ M : B̲ its diagonal. One compatibility lemma per typing rule, each for two terms at once; the fundamental lemma Γ ⊢ M : B̲ ⟹ Γ ⊨ ⌊M⌋ : B̲ cites them.
- `EqSound.v`: soundness of the equational theory of L, Γ ⊢ M ≡ N : B̲ ⟹ Γ ⊨ ⌊M⌋ ≈ ⌊N⌋ : B̲. Congruence cites the compatibility lemmas; symmetry, transitivity, β, μ, η and ℧ each have their own lemma.


The model of the logic (`Logic/`) and its soundness:

- `Domains.v`: the relation of a type only looks at the domains of its two PERs, so restricting an environment's relations to those domains changes nothing there; and a closed relation is closed under reduction as well as anti-reduction.
- `LogicDen.v`: the meaning of a well-formed logical term, by recursion on its formation, in environments η (a PER for each type variable), γ (a realizer value for each value variable) and δ (a meaning for each logical variable). V =_A W means ⟦A⟧ᵛᵖη relates the erasures; ∀X and ∀X̲ range over all PERs; Adm_{B̲,B̲'}(R) means R, read on thunks and restricted to the PERs of B̲ and B̲', is closed relative to them (`adm`). `lper τ η` is equality of meanings.
- `LogicResp.v`: the logical fundamental lemma, one compatibility lemma per formation rule: related environments give related meanings.
- `LogicCoherence.v`: two formations of the same term have related meanings (`den_irr` for propositions).
- `LogicSubst.v`: semantic substitution and weakening for the four sorts of variable, and the instances the rules use.
- `LogicConv.v`: convertible terms have related meanings, one lemma per conversion rule.
- `LogicConnectives.v`: the encoded connectives (⊥, ⊤, ∧, ∨, ¬, ⟺, ∃, R V W, CompRel) mean what they encode.
- `LogicIdExt.v`: the logic's relational interpretation of a type means the model's relation at the environment of relations it denotes (`rel_corr`, one lemma per type former). Consequences: identity extension (`idext_V`, `idext_C`) and the semantic content of CompRel (`compRel_relC`).
- `LogicSound.v`: validity of a judgment, one soundness lemma per derivation rule (`sound_` and the rule), and soundness `deriv_sound : Γ ⨾ Δ ⨾ Φ ⊩ φ → valid Γ Δ Φ φ`, which cites them. `Print Assumptions deriv_sound` is closed. Then `deriv_models`: an equation the logic proves with no hypotheses gives semantic equivalence, `Γ ⊨c ⌊M⌋ ≈ ⌊N⌋ : B`.
- `LogicOSum.v`: from the logic to L_OSum contexts. If the logic proves `M =ᶜ[B̲] N` (no hypotheses), then for every L_OSum context `C : Γ ⊢ B̲ ⇝ ⊢ Obs` and every library good for the empty heap, `⌊C[M]⌋⁺` and `⌊C[N]⌋⁺` are related at Obs (`deriv_ctx`, `deriv_ctx_obs`). L_OSum is L plus a free `alloc`: C translates to an L context with alloc free (`Language/ToLCtx.v`), and the proof is L's own model, `deriv_models`, `ctx_congruence_L` and `models_compile`. Only the library's type matters here; that it behaves like L_OSum's names is adequacy, in `TODO/`.
