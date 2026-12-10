# Logic

The Plotkin–Abadi logic over L, as a higher-order logic. Its constructors are in
`Language/FP.sig`.

| file | contents |
|---|---|
| `Syntax.v` | binders and instantiation, derived connectives (⊥, ∧, ∨, ∃, ⟺), notation, `Rel`/`CRel`, `M =_B̲ N`, `CompRel` |
| `Typing.v` | formation `Γ ⨾ Δ ⊢ₗ e : τ` and β-conversion of logical terms |
| `Derivations.v` | the relational interpretation of types (`relV`/`relC`), and derivations `Γ ⨾ Δ ⨾ Φ ⊩ φ`; `D_EqV`/`D_EqC` import the equational theory of L from `Language/EqTheory.v` |

Soundness is not started.
