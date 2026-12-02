# One successful dynamic opening

`Exact.literal_exact_opening` proves an exact observation theorem for the literal inclusion of PL in FPL. Let two computations have a PL-provable equation at a PL interface, possibly open in term, value-type and computation-type variables. In every closing native context, the first filling reaches a given Boolean or error after exactly one successful dynamic case and no other dynamic cases iff the second filling does. Either run may allocate any number of cases. The recovered payload has arbitrary type, including function, thunk and polymorphic types.

Run from the repository root with Rocq 9.3.0.

```sh
src/Revive/FreshParam/Codex/Operational/Scripted/check.sh src/Revive/FreshParam/Codex/Operational/OneHit/*.v.in
```

The script builds from source in a private directory, using the current PL syntax and proof rules. It interprets those rules in the separately checked Scripted model. The semantic realizer language has continuations and observes computations relative to a finite sequence of Boolean choices. Neither operation is a new PL term or proof rule. The main theorem prints closed under the global context.

The type interpretation sends a native case of payload type X to an encoder and decoder at X. An open sum becomes a suspended encoding into a Boolean handle. `Once.admissible_generator` types one impredicative allocator at every X. The flow in a selected successful execution is as follows.

1. Allocate inert keys until the chosen native allocation. At that allocation, capture its client continuation and pass a marked encoder. The original successful case identifies the chosen allocation uniquely.
2. On the first pass, the marked encoder receives the original payload at X. It resumes its saved client with a dictionary whose decoder closes over that payload. No equality test, operation on X, or representation for X is required.
3. Replay the intervening allocations. This time the encoder returns the handle and the matching decoder delivers the captured X. The continuation can execute the recovered payload freely. Copies of keys in such a payload can come from either pass. The hypothesis on the remaining run keeps those copies from being opened again.

`Realization.realize` produces a finite choice sequence for every such terminating native run. `Reflection.reflect` proves that any other typed native program accepted by that sequence reaches the same outcome, with at most one successful opening. A separate sequence containing only inert allocations characterizes executions with no openings. Determinism then gives the exact one-opening theorem.

`TypedInterface` validates the allocator, delayed injection and optional projection in the binary interpretation of PL types. `LiteralTransfer` lifts this to arbitrary higher-order native contexts and uses the original PL soundness proof at the literal hole. The theorem covers executions with precisely the stated dynamic trace. General executions with further opens remain outside this result.
