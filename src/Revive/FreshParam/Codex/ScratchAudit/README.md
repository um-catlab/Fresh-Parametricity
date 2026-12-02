# Audit of the frozen target logic

The archived target proof system derives `halt true = halt false` using just unrestricted admissibility and fixpoint induction. Take the equality relation at observations and precompose its two sides with the constant programs `halt true` and `halt false`. The binary precomposition rule declares the resulting constant relation admissible. Identity preserves that relation, so fixpoint induction proves it at the two fixed points. The archival unary equation rule gives an independent proof. The finite observation takes zero operational steps on both sides. The current source PL has neither archival precomposition rule. See `Constant.v.in`.

There are two further derivations of incorrect ground equations in `NewRel.v.in`. A computation returns a freshly allocated case. Forcing it once and testing the returned name against itself gives true. Forcing it twice and comparing the names gives false. The archival relational-allocation rule proves that the two observations are equal. A separate proof uses target identity extension at the OSum-free type `F (Case Bool)`.

## The proposed wrapper goodness lemma

At the source type `F X`, instantiate `X` at the target type `Case Bool` with its equality PER. Import `newF Bool` using the actual type-specialized `Wc`. Claude's proposed self-goodness formula for this import is `Good.good`. Its Church answer quantifier tests every admissible answer relation. Choose `F (Case Bool)` on both sides, ordinary equality for the endpoint PERs, and the mixed relation asserting equality of the once and twice observations. The continuation returning its input name is related to itself at these arguments. Consequently goodness implies a proof of an observationally false ground equation. `Good.v.in` checks the exact archival formula, its PER, relation saturation and restricted admissibility premises, its two elimination steps, and its operational counterexample.

The independent current-source development `Operational/Approximants.v` proves continuity of this mixed relation along the actual finite unfoldings of FPL fixpoints and proves that it contains the two divergent computations. `Operational/FreshStacks.v` proves the Church property of the same import when each answer relation is closed under elimination stacks at all future heaps, for the specified equality interpretation on names. It also proves that the nonlinear answer observation fails this stack-closure condition.

## Reproduction

From the repository root use any of the following commands.

```sh
src/Revive/FreshParam/Codex/ScratchAudit/check.sh
src/Revive/FreshParam/Codex/ScratchAudit/check.sh --hmain
src/Revive/FreshParam/Codex/ScratchAudit/check.sh --restricted
src/Revive/FreshParam/Codex/ScratchAudit/check.sh --strict
src/Revive/FreshParam/Codex/ScratchAudit/check.sh --stacks
src/Revive/FreshParam/Codex/check.sh Operational/Approximants Operational/FreshStacks
```

The default rebuilds both constant and name audits against the unmodified archived FPL rules. The `--hmain` build adds the complete archived binary proof translation. The remaining three switches build that translation in smaller calculi.

| Switch | Target rules in the private build | Additional check |
| --- | --- | --- |
| `--restricted` | Delete target identity extension, target computation-relation closure and relational allocation. | The constant collapse and the conditional failure of wrapper goodness. |
| `--strict` | Additionally guard binary precomposition, unary precomposition and unary equations. Each input subject must occur at the head of an elimination stack, allowing preceding fresh binders. Argument values may mention that input again. | The once/twice counterexample to wrapper goodness still applies. |
| `--stacks` | Additionally require every supplied argument value to be free of the tested input. | All uses of these three target rules in the binary translation and its imported support proofs satisfy the stronger guard. |

The last check establishes a dependency bound on `HMain.sound`. A full interpretation of the remaining target axioms and a proof of arbitrary imported-term goodness are separate obligations. The source `PLLogic.v` used by all five scripts is Claude's frozen version. In particular it adds formation or typing premises to substitution, congruence rules and fixpoint induction. Its induction theorem does not by itself apply to every derivation accepted by the current source `PLLogic.v`.

Each build uses a fresh temporary tree. The archived FPL syntax is regenerated from the `fresh-param-steps1-7` signature including `PRCase`. The target operational semantics, syntax helpers, typing and safety files are copied from the current project. The default archive location is `~/dev/umich/research/FROZENSTORAGE`. Set `FROZENSTORAGE` to use a different archive root. No new axiom is declared in the audits.
