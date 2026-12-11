# Realizers

The untyped realizer language the model is built over: untyped CBPV with error, fixpoints
and their approximants, and three effects used later to interpret L_OSum.

- `UC.sig`: the syntax. Values `x | true | false | (v, v) | zero | succ v | thunk m`; computations
  `force v | λx. m | m v | rec_𝔹 | rec_× | rec_ℕ | halt v | ℧ | fix x. m | fixₙ x. m | catch k. m | abort m | choose m m`.
  The natural numbers are data for the name library (`TODO/Replay/`); L programs never use them.
- `Steps.v`: pure steps ⤳; stacks and `plug`; the escape of a stack; scripts (lists of
  bits); effect steps (`catch` captures the stack, `abort` drops it, `choose` reads one bit
  of the script, taking the left branch when it is exhausted); and the configuration step
  ⟪s ∣ m⟫ ⟶ ⟪s′ ∣ m′⟫, which is deterministic.
- `Execution.v`: `execution n s m T` and `observes s m T`; observational equivalence ∼
  (same observation on every script); ⤳*; and the lemmas the model needs about ℧, fix₀,
  catch, abort and escapes.
- `Unwind.v`: an observation reached with `fix` is reached with some approximant `fixₙ`,
  and conversely (`unwind_fix`, `unwind_fixN`), by forward and backward simulation.
