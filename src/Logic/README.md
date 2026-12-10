# Logic

The Plotkin–Abadi logic over L, as a higher-order logic. Its constructors are in
`Language/FP.sig`.

| file | contents |
|---|---|
| `Syntax.v` | binders and instantiation, derived connectives (⊥, ∧, ∨, ∃, ⟺), notation, `Rel`/`CRel`, `M =_B̲ N`, `CompRel` |
| `Typing.v` | formation `Γ ⨾ Δ ⊢ₗ e : τ` and typed β-conversion `Γ ⨾ Δ ⊢ₗ e ≡ e' : τ` of logical terms |
| `TypingSubst.v` | formation is stable under renaming and substitution; the instances and weakenings the rules use; inversion of formation; uniqueness of logical types |
| `Derivations.v` | the relational interpretation of types (`relV`/`relC`), and derivations `Γ ⨾ Δ ⨾ Φ ⊩ φ`; `D_EqV`/`D_EqC` import the equational theory of L from `Language/EqTheory.v` |
| `RelFormation.v` | formation of `relV A ρ` and `relC B̲ ρ`, built by recursion on the type so that their meaning computes |

Soundness in the PER model is `Model/LogicSound.v` (`deriv_sound`).
