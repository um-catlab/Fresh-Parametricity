# TODO/Replay: a name library

A value of `library` (`TODO/Library.v`): a realizer for `alloc`, the certified scripts, and
three facts: `alloc`, its PER proof, reflection and completeness. No admits.

| file | what | admits |
|---|---|---|
| `Effects.v` | semantic typing of `choose` and `catch` | none |
| `Labels.v` | labels as numbers on the script: `chk`, `tag`, `readLabel`, with their behaviour and their PERs | none |
| `Code.v` | `alloc` as realizer code | none |
| `Good.v` | `alloc_good`: `alloc` is in the PER of `Alloc` | none |
| `Script.v` | commands, their bits, and certified scripts | none |
| `Run.v` | the machine as a function; compiled example programs run on certified scripts | none |
| `Methods.v` | what `send`, `recv`, a saved receiver, `run` and `alloc` do on each command's bits | none |
| `Match.v` | what a compiled match and a compiled allocation do on each command | none |
| `Lies.v` | the wrong kind of command, or an exhausted script, loops | none |
| `Follow.v` | the compiled program follows every native step that touches no name | none |
| `Copies.v` | native terms that name copies; erasing copies commutes with steps | none |
| `State.v` | each command on a compiled copy-labelled state, in native terms; the table of copies is closed | none |
| `Ticks.v` | one match per tick; each kind of move extends the native run | none |
| `Reflect.v` | reflection, given that each command keeps an invariant | none |
| `Invariant.v` | the invariant; quiet steps, the start and each command keep it; reflection | none |
| `Occurrences.v` | each occurrence of a name gets its own position; a copy-labelled term is a painting of the native one | none |
| `Complete.v` | completeness: the script built by following the native run, keeping one occurrence's copy | none |
| `Instance.v` | the library | none |

## The protocol

The protocol follows Slop's Codex (`Abstraction/Conservativity/TwinCommands.v`).

A name is simulated by its **copies**. The first copy is made at its allocation, and each
revisit of the allocation makes another. A copy has a label, read from the script, and
holds at most one saved item: a payload, or a receiver waiting for a payload.

A match `case inj σ v of τ x ⇒ M | _ ⇒ N` compiles to `send v` on σ's copy, then `recv` on
τ's copy, with the tag the send returns. The script says which command happens:

| command | what the code does |
|---|---|
| `create p` | allocation: a new name, whose first copy is `p` |
| `miss s r` | the sender's tag checks `s`, the receiver checks `r`; run `N` |
| `deliver s r` | as for miss, then the receiver's saved payload goes to `M` |
| `pull s r p` | save this receiver (its stack and `M`), then go back to just after the allocation; the new copy `p` holds the receiver |
| `push s p` | save the payload, then go back to just after the allocation; the new copy `p` holds the payload |
| `take s` | the sender's copy `s` holds a waiting receiver: jump to it with the payload |

The code checks each label the script names against a tag, and loops when the script
lies. Every command starts with a one, so an exhausted script (which reads zeros) starts
none and loops.

**Certified scripts** (`Script.v`) follow public rules about the script alone, never a
program. The state is a point (`tick` = matches so far, `supply` = names so far) and a
registry of copies. A saved item records the point where it was saved, and may be used
only at the same tick. A deterministic run has one match per tick, so the saved item is
used at the match where it was saved. That is why each saved payload reaches the right
receiver.

**Checked on examples** (`Run.v`). Each example runs a compiled program on a certified
script and gets the native answer:
- a payload delivered through `push`/`deliver`;
- a receiver saved through `pull`/`take`;
- a miss between two names;
- a payload that carries a name, then a match on that name (`ex_carry`). The second match
  pushes back to the carried name's allocation, and the replay allocates the outer name
  again;
- one name in two matches in a row (`ex_twice`). Pushing at the second match revisits the
  allocation, and the replayed first match cannot use the payload saved for the second.
  So the script pulls at the first match and takes: the saved receiver comes from the visit
  where the name's copy carries the second payload.

A lying script loops.

## The pieces so far

**Each command, natively** (`State.v`). A run uses one table of copies: copy `k` records its
saved items and where it was made (the stack and the rest of the program at its
allocation). A realizer state is a copy-labelled native term compiled against that table.
On that reading, each command is a native move:

| command | the state after it |
|---|---|
| `create c` | the native allocation step, with copy `c` (`state_create_copy`) |
| `miss a b` | the match falls through (`state_miss`) |
| `deliver a b` | the match succeeds with the payload copy `b` carries (`state_deliver`) |
| `push a c` | the native state just after the sender's allocation, with copy `c` (`state_push_native`) |
| `pull a b c` | the native state just after the receiver's allocation, with copy `c` (`state_pull_native`) |
| `take a` | the saved receiver's match succeeds, with this payload (`state_take_native`) |

Each lemma also says the script must name the copies the match uses. On any other script
the program loops.

**Between commands** (`Follow.v`, `Copies.v`). A native run splits into quiet stretches,
which touch no name, and name steps (`first_name`). The compiled program follows a quiet
stretch step for step (`quiet_comp`). Erasing copies (`mapC f`, with `f` sending a copy to
its name) commutes with quiet steps and with matches (`map_step`, `map_back`, `map_match`,
`map_nomatch`). A match between two copies of one name is a match.

**On the native run** (`Ticks.v`). A run of the native program, counted in matches, has
one match per tick (`one_match_per_tick`): two runs from one state, with the same number
of matches made and both at a match, are at the same match. Each kind of realizer move
extends the native run, copies erased:

| move | the native run | lemma |
|---|---|---|
| quiet stretch | same tick, and the realizer observes the same | `state_quiet` |
| `create`, or the revisit of a `push` or `pull` | the allocation step, from the allocation's place on the run | `run_alloc` |
| `miss` | one match more; it falls through | `run_miss` |
| `deliver` | one match more; it succeeds with a payload that erases to the native one | `run_deliver` |
| `take` | the saved match at this tick is the current one; it succeeds with the current payload | `run_take` |

**Reflection, up to the commands** (`Reflect.v`). `reflect_inv` is the induction: on the
script's length, then the realizer's step count, then the number of type applications. A
quiet step is followed (`comp_sim`, `map_reflect`, `progress` for the erased state); a
terminal is the native outcome (`state_outcome`). The command step is a hypothesis,
`command`, over an invariant `Extra` left open; `reflect_start` starts the induction at
the program itself. `Lies.v` and `state_alloc_only_create`, `state_match_no_create`,
`state_*_exhausted` rule out the wrong kind of command and an exhausted script.

**The invariant** (`Invariant.v`). `Extra s D f M` says:
- `s = encode cs` with `follows (State a d) cs`;
- `M` names only copies below `|d|` (`belowC`), and `D k` is empty for `k ≥ |d|`;
- `mapC f M` is on the native run at tick `tick a`, with `supply a` names allocated;
- each copy `k` in `d`: `f k = supply (born k)`; its allocation `nplug H0 (New A0 M0)` is
  on the run at `born k`, with `chere (D k) = compH H0` and `cbody (D k) = compC M0`;
- a payload saved at `u`: `cpay (D k) = single (compV W)`, and the match at tick `u` on
  the run has a sender of `k`'s name and a payload that erases like `W`;
- a receiver saved at `u`: `cwait (D k)` is the saved stack and branch of the match at
  tick `u`, whose receiver has `k`'s name.

`extra_step` is the quiet step and `extra_start` the program itself. `commands_proved` is
the command step, one lemma per rule of `Script.v`:

| command | lemma | how |
|---|---|---|
| `create` | `command_create` | new copy at the allocation (`state_create_copy`, `run_alloc`) |
| `miss` | `command_miss` | copies of different names (`state_miss`, `run_miss`) |
| `deliver` | `command_deliver` | the payload saved at this tick (`same_match`, `run_deliver`) |
| `take` | `command_take` | the receiver saved at this tick (`same_match`, `run_take`) |
| `push` | `command_push` | save the payload, revisit the sender's allocation as a new copy |
| `pull` | `command_pull` | save the receiver, revisit the receiver's allocation as a new copy |

`same_match` is `one_match_per_tick` and `nplug_inj`: a saved match and the current one at
the same tick are the same native match. `match_shape` reads from the typing of the erased
state that a match is between two copies. A new entry is closed because the state is
scoped (`state_sc`, `comp_sc`); old entries carry over by `keep_old`.

## Completeness

`complete_proved` (`Complete.v`) builds a certified script by following the native run. It
follows Slop's `Codex/Logic/Pull/Routing.v` (`advance`, `cover`).

**Positions and occurrences.** The native run is fixed as positions `0 … len`
(`steps_walk`). At each position the occurrences of names are numbered (`enumerate`,
`Occurrences.v`), so a realizer state at position `n` is `rs n g = paintC (term n) g`: the
native term with copy `g j` at occurrence `j`. Each native step says where each occurrence
of the next position came from (`chart_next`, `wired`): an occurrence of the position
before, or the allocation just made. That gives every occurrence its ancestors
(`ancestor`). The protocol's point is a function of the position (`pt`).

**The statement.** `advance b`: from any position `a ≤ b`, with a table `bk` and copies `f`
that are valid there, there is a script stretch to position `b` (`endpoint`) after which
the one chosen occurrence `j` of `b` has the copy its ancestor had at `a`. An `endpoint`
says the stretch obeys the protocol (`walk_to`), the table only grows, every copy in it
was made at some allocation (`archive`), and the realizer goes from `rs a f` to `rs b g`
(`reach`).

**The proof** (`cover`) is by induction on `b`. Get to `b` keeping `j`'s predecessor, then
one step (`step_case`):
- a step that touches no name: the compiled program follows it (`step_quiet`);
- an allocation: `create` (`step_new`);
- a match of different names: `miss` (`step_miss`);
- a match of one name (`step_hit`): `j` came from the payload or from the receiver.
  Freeze that side (`prepare`): save it in a new copy of the frozen side's own copy's
  allocation (`push` for the payload, `pull` for the receiver). That goes back to just
  after the name's allocation `u`. Every copy of a name was made at the same native
  allocation, and at `u + 1` all occurrences of the name come from it (`born_key`), so the
  other side's occurrence at the match descends from the new copy. Replay to the match by
  the induction hypothesis, keeping that occurrence. There the saved side meets it
  (`rendezvous`: `deliver` or `take`), and `j` keeps its first copy.

**The table.** Compiled dictionaries refer to the table itself, so the construction
records notes instead (`note`: the native stack and body of the allocation, and what is
kept), and the table is built from them at the end (`build`, `good_exists`). Each note
names only older copies, which makes the recursion well founded.
