# Examples

Proofs in the logic of `Logic/`.

| file | contents |
|---|---|
| `Tactics.v` | support for derivations: β-normalization of formulas through typed conversion (`rConvB`, `rConvF`); rules for the encoded connectives ⊥, ∧, ∨, ⟺; symmetry of equality and rewriting the arguments of a relation, by Leibniz substitution; reduction in L as equations of the theory (`steps_eq`), and so a computation relation checked after reducing both sides (`dRelSteps`); tactics for typing, formation and reduction of concrete terms |
| `Flipper.v` | representation independence for a flipper. Two implementations of `Flip := ∀Y̲. U K_Y̲ → Y̲`, one storing the state and one its negation, are equal: `flipper : [] ⨾ [] ⨾ [] ⊩ flip₁ =_Flip flip₂`. The proof uses identity extension, then instantiates the client's abstract type with the relation {(true, false), (false, true)}. `flipper_model` carries the theorem to the PER model by soundness |

Both theorems rest on no axioms (`Print Assumptions`).
