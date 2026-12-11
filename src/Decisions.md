# Decision Log

🔴 Not started · 🟡 In progress · 🟢 Done

Design facts about `src/`, recorded as they are found, so they are not rediscovered. Earlier
decisions, about 𝓛 and the first attempt at 𝓛_OSum, are in `learn/Jump/Decisions.md`.

## D1 — No Kripke model of 𝓛_OSum: it cannot validate the logic

🟢 Settled (`learn/Jump`, D10 there)

**Fact.** The logic over 𝓛 has identity extension (`Model/LogicIdExt.v`). No model with identity
extension whose `F` says "the computation returns a value" is adequate for 𝓛_OSum. Let
`K := thunk (ΛX. λf. x ← force f; y ← force f; ret (x, y))` and
`K' := thunk (ΛX. λf. x ← force f; ret (x, x))`.
Every such model equates them. 𝓛_OSum separates them with an `f` that allocates a fresh name
(`learn/Jump/LogicShallow/NoIE.v`: `full_transfer_false`, `term_model_not_IE`). So a Kripke or
step-indexed model of 𝓛_OSum, as in `learn/Jump` Stage A, is not a route to the theorem.

**Why the realizer model is not caught.** `F` is Church-encoded (`F A = ∀X̲. U(A → X̲) → X̲`), and
realizers can read the script. Take an `f` that reads one script entry to choose between two
values a and b that the relation does not connect. On the same script, `K f` reads two entries
and returns `(a, b)`, while `K' f` reads one and returns `(a, a)`. Those are not related, so the
model does not equate K and K', and neither can the logic. This is the repair `learn/Jump` D10
names: a continuation-style `F`. It is also why F must stay Church-encoded. The K/K' argument
for the realizer model is reasoning, not yet checked in Rocq.

## D2 — The route: compile to realizers, with names as a library

🟢 Done: `Print Assumptions logic_ctx_equiv` is closed

**Fact.** Fresh names cannot be primitive in a heap-free parametric model, because comparing
names is a universal type. They become a library inside the realizers: `alloc`, plus a set of
certified scripts that say what happens at each match. Replay re-runs from an allocation to fake
the comparison. Adequacy needs both directions:

- `complete`: `P ⇓ o ⟹ ∃ s ∈ 𝒞. ⟦P⟧ ⇓ₛ ô`. This is proved (`TODO/Replay/Complete.v`).
- `reflect`: `s ∈ 𝒞 ∧ ⟦P⟧ ⇓ₛ ô ⟹ P ⇓ o`. This is proved.

**The chain, for `logic_ctx_equiv` (`TODO/Construct.v`):**

1. `deriv_sound`: the logic is sound in the PER model.
2. `fundamental`: 𝓛 terms are in the model.
3. `deriv_models`: from 1 and 2, `Γ ⊩ M = N` gives `Γ ⊨ ⌊M⌋ ≈ ⌊N⌋ : B`.
4. `toL_ctx_exists`, `toL_ctx_typed`, `plug_toL`, `toL_L`: an 𝓛_OSum context C translates to an
   𝓛 context C' with `alloc` free, and C[M] to C'[M] for 𝓛 terms M (D4).
5. `ctx_congruence_L`: 𝓛 contexts preserve ≈.
6. `models_compile`: erasing the translation with the library's `alloc` is compiling, and a
   good `alloc` is in the PER of `Alloc`.
7. `deriv_ctx_obs`, `obs_per_obsEq`: so `⟦C[M]⟧` and `⟦C[N]⟧` agree on every script.
8. `transfer` (`TODO/Library.v`): `complete`, then `reflect`, gives `C[M] ⇓ o ⟹ C[N] ⇓ o`.
9. `deriv_ctx_equiv`: this holds for any library, and `logic_ctx_equiv` uses the one in `TODO/Replay/`.

## D3 — The type translation, and terms compiled straight to realizers

🟢 Done (`Language/ToL.v`, `Model/Compile.v`)

**Fact.** `⦇Case A⦈ = Dict ⦇A⦈`, `⦇OSum⦈ = U (F Tag)`, and every other type former maps to
itself. The library types are:

    Tag    := U (F 1)
    Opt A  := F (A + 1)
    Dict A := U (A → F Tag) × U (Tag → Opt A)
    Alloc  := U (∀X. F (Dict X))

`F 1` and `F (A + 1)` are Church-encoded. Terms are not translated into 𝓛. They compile
straight into untyped realizers:

- `new` calls `alloc`;
- `inj` runs the name's `send`;
- `rec_OSum` runs the tag through the name's `recv`;
- the runtime name `σₙ` becomes the library's dictionary for n.

Programs now reach the realizers through the typed translation of D4, whose erasure is this
compilation. `Compile.v` stays for Replay's states, which hold run-time names.

## D4 — Translating 𝓛_OSum into typed 𝓛 needs derivations, not terms

🟢 Done (`Language/ToLTerm.v`, `Language/ToLCtx.v`, `Model/ToLErase.v`, `Model/Congruence.v`,
`Model/LogicOSum.v`). `FundamentalOSum.v`, `CompileCompat.v` and `comp_erase` are gone; see
**Outcome** at the end.

**Fact.** Compiling through a typed 𝓛 term would replace `FundamentalOSum.v`, `comp_erase` and much
of `CompileCompat.v` with the 𝓛 fundamental lemma plus `alloc_good`. But `RecOSum s V M N` carries
no types, and its 𝓛 term needs two:

- the payload type A, for `λx:A. M`;
- the branch type B̲, because `recv` returns `Opt A = ∀X̲. U(A → X̲) → U X̲ → X̲`, and X̲ must be
  instantiated at B̲.

They cannot be recovered from the term, because some forms, such as `Err`, have any type.

**Decision.** Do not annotate `RecOSum` in `FP.sig`, which is shared syntax. Translate derivations
instead. Typing is a `Prop`, so write the translation as a relation `Σ;Γ ⊢ M ⇝ M' : B`, with one
rule per typing rule, and prove three lemmas:

- every typed term has a translation;
- every translation is well typed, `⦇Γ⦈, alloc : Alloc ⊢𝓛 M' : ⦇B⦈`;
- `⌊M'⌋ = ⟦M⟧` for any translation, since erasure drops the types.

Runtime names `σₙ` are not 𝓛 terms. They occur only in intermediate states inside `Replay/`,
which keeps compiling them to dictionaries.

**Only two forms need types from the derivation:**

- `new A. M` becomes `force alloc [⦇A⦈] [B̲] (λd. M')`, and the bind needs B̲, the type of M;
- the match needs A for `λx : ⦇A⦈` and B̲, both for the bind on V and to instantiate `Opt`.

Every other form translates to itself.

**Not typing in `Set` with coherence.** Typing is not unique: `Err` and `thunk Err` have every type.
So two derivations of one judgment can choose different types in the middle, for example in
`App Err (thunk Err)`, and their translations differ in annotations. Coherence can then only mean
equality after erasure, which the relation's third lemma already states. Moving `Typing.v` to `Set`
would also touch every proof that inverts or inducts on typing.

**Contexts need translating too.** `ctx_congruence` (`FundamentalOSum.v`) relates `C[M]` and
`C[N]` with one compatibility case per context former, and the `new`, `inj` and `rec` cases use
`CompileCompat.v`. Translating terms alone only re-derives `fundamental_OSum`, and
`CompileCompat.v` stays for contexts. Deleting both also needs:

- a translation of contexts, about 26 rules like `cctx_typed`;
- a plugging lemma, `C ⇝ C'` and `M ⇝ M'` give `C[M] ⇝ C'[M']`;
- a congruence lemma for 𝓛 contexts over `alloc` in the model, which does not exist yet.

**Payoff is small.** It replaces about 220 lines: `FundamentalOSum.v` (122 lines, which already reuses
𝓛's compatibility lemmas), most of `CompileCompat.v` (94 lines) and `comp_erase`. In their place
comes a translation relation with its three lemmas, which is likely as large. `Compile.v` stays,
for Replay's states with runtime names. It does not touch the library (`complete`, `reflect`). The
gain is the framing: "𝓛_OSum is 𝓛 plus a free `alloc`, and `alloc` is in the model". Do it only if
the write-up wants that framing.

**Same root.** A bind on Church-encoded F needs the type of its result. That is why the Univ
worktree (D7) added a result type to `TAppV`.

**Outcome.** "𝓛_OSum is 𝓛 plus a free `alloc : Alloc`" is now the proof:

- `Language/ToLTerm.v`: the relation `Γ ⊢ M ⇝[ξ] M' : B`, one rule per typing rule, with
  `toL_exists`, `toL_typed` (one named lemma per library form: `T_InjT`, `T_NewT`, `T_MatchT`)
  and `toL_L` (an 𝓛 term translates to itself, renamed).
- `Language/ToLCtx.v`: the context relation, one rule per context typing rule, with `plug_toL`,
  `toL_ctx_exists` and `toL_ctx_typed`.
- `Model/ToLErase.v`: `erase_toL`, the erasure of a translation, with `alloc` read as the
  library's, is the compilation; then `models_compile`.
- `Model/Congruence.v`: `ctx_congruence_L`, typed 𝓛 contexts preserve ≈.
- `Model/AllocOk.v`: `alloc_ok`, `lib_ok`, `closed_uv`, `models_closed` and `compat_bind`, moved from
  the deleted files for `TODO/Library.v` and `TODO/Replay/Good.v`.

**The translation is relative to a renaming ξ.** In the term rules for `inj` and `rec_OSum`, V, M
and N sit under new binders (snd, rcv, t), so their translations would have to be renamed
afterwards. Then a hole inside them sits under a renaming, and `C[M] ⇝ C'[M']` fails. Instead each
part is translated at the shifted renaming its position needs: variable n goes to ξ n, and `alloc`
is variable ξ (length Γ). With ξ = id, M' lives in `⦇Γ⦈ ++ [Alloc]` as planned. Plugging is then
exact, and the hole of a translated context sits at a renaming ξh of `⦇Γ⦈ ++ [Alloc]` that the
context determines. `deriv_ctx` fills it with M renamed by ξh (`toL_L`), and the model weakens
`deriv_models` into it (`models_renC`). Erasure is stated the same way: σ ∘ ξ agrees with τ on Γ
and sends `alloc` to the library's (`agree`).

**Size.** As predicted, the new route is larger than what it replaced: about 1,000 new lines
(`ToLTerm.v` 377, `ToLCtx.v` 374, `ToLErase.v` 146, `Congruence.v` 62, `AllocOk.v` 38;
`LogicOSum.v` grew from 42 to 66) against 216 removed (`FundamentalOSum.v` 122, `CompileCompat.v`
94) and `comp_erase`. Most of the new lines are the two relations' rules and the 26 context cases.

## D5 — Scripts are lists of commands, read by `ask`

🔴 Not started. `complete` was proved without it, against the bit-encoded scripts

**Problem.** The realizer reads a script one bit at a time with `choose`. So `Script.v` encodes
each command in unary with numbered kinds (`bits`). Kinds 1 to 4 say which method reads the rest,
and 5 to 7 are the receiver's sub-kinds. Most of the label lemmas only walk through this
encoding.

**Decision.** Change the realizer's operational semantics:

- a script is `list cmd`, with the command type in `Realizers/`;
- `ask { create p ⇒ … | miss s r ⇒ … | deliver s r ⇒ … | pull s r p ⇒ … | push s p ⇒ … | take s ⇒ … }`
  takes the next command and runs its branch with the labels bound;
- an empty script is stuck;
- `ifeq m n M N` compares labels.

Putting the protocol into the realizer is fine: the realizer language exists only for this proof.

**Soundness is unaffected.** The model only quantifies over scripts and never reads one
(`Model/TT.v`, `Model/Erase.v`), and erased 𝓛 never contains `ask`. The changes are mechanical:

- `UC.sig`: `ask` and `ifeq` replace `choose`;
- `Steps.v`: `ES_Ask` replaces `ES_Choose`;
- `Execution.v`: `ask_observes` replaces `choose_observes`;
- `Unwind.v`: the congruence cases.

**Gain.** `Labels.v` goes, and about 600 of Replay's 2,560 lines with it. `encode` disappears, so
`s = encode cs` becomes `s = cs`. Ruling out a wrong command becomes one step.

## D6 — Completeness: track one occurrence

🟢 Done (2026-12-10): `TODO/Replay/Complete.v` and `Occurrences.v`, about 1300 lines

**Fact.** Follow Slop's `Codex/Logic/Pull/Routing.v` (`advance`, `cover`). The proof goes by
induction on the target tick, and it keeps the copy of one chosen occurrence of a name.

At a match on one name, freeze the side that holds the tracked occurrence. Revisit the other
side's allocation with `push` or `pull`. Replay to the same tick by the induction hypothesis,
then join with `deliver` or `take`. A nested rewind can go back before the revisited allocation,
but it keeps its own frozen side, so the tracked copy survives.

**Needed.** Occurrences and their ancestors for copy-labelled terms, which Slop gets from its
charts. The per-command lemmas in `State.v` and `Ticks.v` are iffs, so they also work forward.

**What the proof turned out to need.**
- Occurrences are positions in the native term: `enumerate` numbers each case name, and a
  copy-labelled term is `paintC M g`. No separate chart datatype is needed.
- The copy revisited is the frozen side's own copy (`push`: the sender's, `pull`: the
  receiver's), not the other side's. It does not matter which: every copy of a name was made at
  the same native allocation, and just after it every occurrence of the name comes from it
  (`born_key`). So the other side's occurrence at the match descends from the new copy.
- The protocol's point is a function of the native position (`pt`), so the tick checks of
  `deliver` and `take` hold by construction.
- The realizer table cannot be built as the script is, because compiled dictionaries refer to
  the table. Record notes (native terms) instead, and build the table at the end (`build`).
- `classic_at_name` and `classic_at_match` are constructive, so no axiom enters.

## D7 — L + Univ is a separate, independent approach

🔴 Not separated yet

**Decision.** The L + Univ approach shares no files or syntax with this one. Univ is primitive
there, with its own step rules.

**Current state.** The worktree `.claude/worktrees/l-plus-univ-a5c8a0`, on branch
`claude/l-plus-univ-a5c8a0`, does not do this:

- it defines Univ by linking to 𝓛_OSum's run-time forms;
- its results are stated through 𝓛_OSum (`ctx_equiv_OSum_U`);
- it edits about 24 shared files, including `TAppV` in `Language/FP.sig` (see D4).

None of that touched this checkout.

## D8 — Bookkeeping that can go

🔴 Not started

- Erasure (`erc`) and compilation (`compC`) are two functions, which is why step 4 of D2 exists.
  Define erasure as compilation restricted to 𝓛, or get it from D4.
- "Related in the PER at Obs" and "agree on every script" are two definitions joined by
  `obs_per_obsEq`. Keep one.

## D9 — How simple can the realizer side be?

🔴 Proposal; the reasoning is not checked in Rocq

**Forced by the model.** A parametric model cannot contain a universal type. So:

- **No native names.** Names with an equality test would make `alloc` a universal type.
- **No payload inside the tag.** `Tag = U(F 1)`, and the model relates any two tags that both
  finish. So `recv` would have to return related payloads for unrelated v and v'.
- **No payload from the script.** The model covers every script, including ones that hand over a
  junk value, and junk is not related to itself at an arbitrary relation.

So a payload can only reach a receiver by re-running from an allocation. Copies, saved items and
the jump back to the allocation (`catch`/`escape`) are essential.

**What can be simplified.**

1. Read whole commands with `ask` (D5).
2. Make the label test a primitive, `ifeq`.
3. Use four commands by symmetry: `create`, `miss`, `replay side` (push and pull) and
   `meet side` (deliver and take). A saved payload is already a thunk (`single v`), the same
   shape as a saved receiver. Slop's `rewind` and `rendezvous` are already written this way,
   with a flag for which side is saved.
4. Keep `catch`/`escape`: they are generic.

**Avoid** making `alloc` a primitive with its own step rules. Its PER proof (`Good.v`) is short
because the library is code built from compatibility lemmas.

**Readability, not a language change.** Write the library with named variables and convert to
de Bruijn indices mechanically.

## D10 — The hole sees only 𝓛-typed variables

🔴 Gap; a weakening lemma for ≅ is not proved

**Fact.** `ctx_equiv` (`Language/CtxEquiv.v`) quantifies over contexts whose hole sees exactly Γ,
and `logic_ctx_equiv` needs Γ to consist of 𝓛 types. So a context that puts the hole under a binder
of non-𝓛 type is not covered as written. Examples are `new x. … [·] …` and `λx : Case A. … [·] …`.
The same restriction holds for ≅ in 𝓛.

**Why it is not a real weakening.** M does not use x. The context `(λh. C[force h x⃗]) (thunk (λx⃗. [·]))`,
whose hole sees exactly Γ, has the same outcomes as C with M weakened. The same goes for type binders
around the hole.

**Needed.** A lemma that ≅ is preserved by weakening the hole's context, proved by this thunk-lifting
and a step lemma for the β and force steps it adds.

**D9 addendum: what Slop does with commands.**

- Slop's replay machine (`Codex/Logic/Pull/Bidirectional.v`) has the same six moves as ours:
  `generate`, `miss`, `pull`, `push`, `take` and `deliver`. Its completeness (`Routing.v`, `Completeness.v`)
  is proved for this machine.
- `Codex/Logic/Pull/Commands.v` has a four-packet script language: `create`, `mismatch`,
  `replay` and `catch`. There a copy keeps a list of saved receivers, and there is no saved payload.
  It is still bit-encoded. I have not checked how it relates to the six-move completeness.
- `Codex/Logic/Pull/SelfSeal.v` proves that keeping one saved receiver per copy can miss the answer:
  a case can seal an already sealed copy of its own key. Slop's README says the completeness
  induction needs both directions: keep the payload and revisit the receiver, or keep the receiver
  and revisit the sender.
- So the safe simplification is the symmetric merge above (`replay side`, `meet side`), not
  dropping a direction.

**D9 correction (same day).** `push s p` revisits the sender copy s's own allocation, and `pull s r p`
the receiver copy r's own allocation: always the saved side's allocation. The two sides are symmetric
in the proof (Slop's `hold` flag) but not in the mechanics:

- a payload is a value, while a receiver is a continuation, which needs a `catch`;
- `push` is read by `send` and `pull` by `recv`;
- `pull` checks both labels;
- `deliver` continues the current receiver, while `take` drops the current continuation and jumps into
  the saved receiver;
- after `take` the clock moves on from the saved tick.

So merging into `replay side` / `meet side` gains nothing in the code. Keep separate commands, and
share proof structure only where it is natural. The four-command suggestion above is withdrawn.

**Proposed names.**

| now | proposed |
|---|---|
| `create` | `alloc` |
| `miss` | `differ` |
| `push` | `save_payload` |
| `deliver` | `use_payload` |
| `pull` | `save_receiver` |
| `take` | `use_receiver` |

**D5 revision (2026-12-10): the label check goes into the reading step.**

Replace `choose` with three reading instructions, one per role:
- `on_alloc`;
- `as_sender v {save_payload p | use_receiver | pass}`, which checks the s slot against v and leaves
  receiver commands on the script (`pass`);
- `as_receiver v {differ | use_payload | save_receiver p}`, which checks the r slot.

A wrong label or an empty script is stuck, so there is no outcome.

Consequences:
- `ifeq`, `Ω`-on-mismatch, `chk`, `readLabel` and `Labels.v` all go.
- `run` takes the new dictionary's number as an argument instead of reading it.
- The tag no longer checks anything. It stays at type `Tag = U(F 1)`, so the type translation
  is unchanged.

Why `as_sender` must not consume receiver commands: the sender runs first at a match, and can
hand back only a `Tag`, so it cannot pass the command's numbers on to the receiver.
