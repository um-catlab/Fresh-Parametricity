# The wrapped equality question

Let Γ be a well-formed PL value context and let Γ ⊢ M,N : B be source computations. The question is whether a derivation of equality of their thunks implies that every target client observes the same outcome from the wrapped translations.

## Programs and observations

PL is a polymorphic call-by-push-value language. A value type is a variable X, a Boolean, a product, or a thunk type U B. A computation type is a variable C, the observation type Obs, a function A → B, a universal over a value type, or a universal over a computation type. A thunk suspends a computation and forcing it runs it. Error can occur at any computation type. The current sources include general recursion. The return type F A used in examples abbreviates ∀C. U(A → C) → C. A return calls its continuation with a value of type A. [Syntax](../FP.sig) and [derived forms](../Derived.v).

FPL adds Case A and OSum. An allocation creates a new name σ of type Case A. Injection with σ stores a payload of type A in OSum. Matching with σ recovers that payload exactly when the stored name equals σ. Two calls to new at the same A create distinct names. A configuration stores the types of all names allocated so far. Starting from an empty store, a closed computation of type Obs can halt with either Boolean, raise error, or run forever. Contextual equivalence quantifies over all well-typed closing program contexts of result type Obs. They can duplicate a thunk and force it more than once. [Operational semantics](../OpSem.v) and [contextual equivalence](../CtxEquiv.v).

## The premise

A source proof lives in higher-order logic. In the current notation its conclusion is

```
Γ ⨾ [] ⨾ [] ⊩ PEqC B M N.
```

Here PEqC means equality at U B of thunk M and thunk N. Identity extension identifies equality at each type with the relational interpretation of that type under equality for its free variables. In particular, at ∀X.B this entails relatedness at *two* instantiations for *every* relation on those value types. At a computation universal the chosen relation must relate error to error and satisfy the admissibility guard. PL adequacy turns a source proof into agreement of observations by source contexts. The target has extra closing contexts, and adequacy alone only quantifies over the source ones. [PL rules](../PLLogic.v) and [PL adequacy](../Adequacy.v).

## The boundary at one universal

Write ⟦−⟧ for the translation. The defining clauses at a value universal, in named notation, are

```
⟦∀X.B⟧      = ∀X. Case X → ⟦B⟧
⟦ΛX.M⟧      = ΛX. λσ:Case X. ⟦M⟧
⟦M[A]⟧      = new σ:Case ⟦A⟧ in ⟦M⟧[⟦A⟧] σ
W[∀X.B](e)  = ΛX. λs:Case X. W[B](new σ:Case X in e[X] σ)
```

A translated PL abstraction does not inspect its case argument. An arbitrary target implementation of the translated type can inspect it. The wrapper therefore supplies a private case at each guarded application. At A → B it wraps the input at A and the result at B. At U B it wraps under the thunk. The open boundary WG wraps the supplied free variables as well. A computation universal has no case argument. [Current translation](../Translate.v).

## What counts as a result

The target conclusion compares WG Γ B (trc M) and WG Γ B (trc N) in context map trV Γ at trC B. Proving it requires the same target observations in every typed context. The failed identity for arbitrary oblivious target terms invalidates the roadmap's proposed intermediate lemma. The checked transfer theorem instead uses an exact characterization of native observations by tests in a model of PL. [Main theorem](Abstraction/Conservativity/Transfer.v.in)

A representation-independence proof chooses a relation R between two implementations' private state types. It shows that initial states are R-related and the public operations take R-related arguments to related observations or results. The client sees an existential package, encoded here as ∀C. U(∀X. D[X] → C) → C. A fresh application supplies the two hidden representations and the invariant R to a related client. This isolates which part of the argument concerns implementations and which part must cover *arbitrary* intensional clients. [Checked package theorem](Representation.v).

The prelim uses the wrapper of Neis, Dreyer and Rossberg as its starting point. Their positive result starts from a parametric logical relation. The example of Devriese, Patrignani and Piessens starts from indistinguishability by source programs. These are distinct possible premises. For the Church dictionary in the present calculus, the source-contextual premise holds and the PL-derivability premise fails. [Neis, Dreyer and Rossberg](https://www.cambridge.org/core/journals/journal-of-functional-programming/article/nonparametric-parametricity/C81A547CCE117F612341364FB10FDEEF), [Devriese, Patrignani and Piessens](https://squera.github.io/pdf/poly-seal-no-j.pdf), [source equivalence](Pure/Contexts.v) and [PL countermodel](Operational/Control/Countermodel.v.in).
