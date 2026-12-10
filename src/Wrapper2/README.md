# Wrapper2: the wrapped translation, with the simulation split in two

A rewrite of `Wrapper/` with the same theorem and a simpler proof. It reuses `Wrapper/Translate.v`
(the translation ⟦−⟧ and the wrapper W), `Wrapper/Adapters.v` (up, down) and `Wrapper/Modes.v`.
It replaces `Relation`, `Subst`, `Step`, `Adequacy`, `AdapterRel`, `WrappedLiteral` and `Open/`.

## The idea

The theorem says W⟦M⟧ ≅ W⟦N⟧ iff M ≅ N in 𝓛_OSum. Its proof needs two facts:

- (A) W⟦M⟧ ≅ up M
- (B) down (up P) ≅ P

`Wrapper/` proves both with one relation ▷, "the left is the right plus junk". Two kinds of junk
are mixed in it: dead case allocations and η-expansions. A step index bounds the junk.

The two kinds of junk come from different places:

- **Dead allocations.** ⟦ΛX. M⟧ = ΛX. λσ. ⟦M⟧ never uses σ, and ⟦M[A]⟧ = new σ. ⟦M⟧[A] σ
  allocates a fresh case for every instantiation. A dead case is allocated, passed once to a
  λσ that drops it, and never seen again. W and up are the same adapter except at a value
  universal, where W allocates such a dead case. So (A) needs only this kind of junk.
- **η-expansions.** down ∘ up η-expands at every arrow, thunk, product and universal. Only (B)
  needs these.

Erasing the dead allocations from down (up P) gives adaptC Source Source B (adaptC Source Source B P).
That is P η-expanded twice, with no case names. So (B) splits:

    down (up P)  ≅  adapt_SS (adapt_SS P)  ≅  P
              (allocation)              (η, twice)

## The two relations

| | allocation relation `Alloc.v` | η relation (to write) |
|---|---|---|
| junk | `new` of a dead case; `λσ` that drops it; application to it | η-expansions and their β-redexes |
| names | the left allocates extra names: π maps right names to left ones | both sides allocate the same names, so names are related when equal |
| modes | needed: `Pend κ` marks where the left takes a dead case | not needed: the relation is untyped, typing is assumed |
| bound on junk | none: every junk step makes the term smaller | a step index, because η-junk inside a value can be copied before it runs |
| used for | ⟦M⟧ ⊒ M, the adapters, (A), first half of (B) | adapt_SS P ≅ P, and β-redexes in `Open/` |

Each relation has its own simulation lemma and adequacy theorem.

## Why the allocation relation needs no index

Every junk step shrinks the left term:

- new σ. L ↦ L[σₖ/σ] replaces a variable by a name, both of size 1, and removes the `new`.
- (λσ. L) d ↦ L removes the λ, the application and d.

Real steps can make the term larger, which is fine: the measure only has to go down on junk
steps. So "the left takes finitely many junk steps between real steps" is proved by induction
on `csize`, the size of the left term (type annotations not counted).

## Files

- `Alloc.v`: the allocation relation, term size, and the size facts for the junk steps.
