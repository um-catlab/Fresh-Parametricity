# Observations before the first dynamic match

`Open.open_wrapped_zero` proves the full roadmap statement restricted to outcomes observed before either a successful or a failed dynamic match. For every well-formed open interface Γ ⊢ B, a current PL derivation of M = N implies
```
∀ typed FPL closing contexts C, ∀ o ∈ {halt true, halt false, error},
  C[WG Γ B (trc M)] reaches o with zero matches
    ↔ C[WG Γ B (trc N)] reaches o with zero matches.
```
Both executions may allocate arbitrarily. The statement tracks exact zero-cost observations on each side individually. `Wrapped.wrapped_zero_contextual` has the stronger premise-independent formulation for empty Γ: ordinary source contextual equivalence suffices there. For the literal inclusion, `Contexts.literal_zero` accepts ordinary source contextual equivalence even with free term variables.

The truncation in `Machine.v` replaces every dynamic match with divergence. Its native version keeps all other operations. Its PL version erases dynamic types, seals, and names to booleans and implements allocation by one ordinary beta step. Before the first match the simulations take exactly one operational step for each original step. A positive match cost traps the truncated program in a strict stack around a diverging fixpoint. The reverse implication uses progress of the original typed observation. A truncated one-hole context may discard its hole, in which case it denotes one fixed program for all fillings.

For open wrapped computations, binary compatibility of the pure truncations is stable under renaming, value substitution, and both directions of the definable type adapter. The existing PL soundness theorem places each provable equality in the binary pure relation. The native equivalence to its literal boundary is applied through a native truncation, which keeps the zero-match observation sensitive to cost even though ordinary contextual equivalence alone does not track it.

From the repository root, run
```sh
src/Revive/FreshParam/Codex/check.sh Operational/NoMatch/Open Operational/NoMatch/Wrapped
```
Both top-level proofs print `Closed under the global context`. Their dependencies use the current working-tree sources.
