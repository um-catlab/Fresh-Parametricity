# Fresh Parametricity
Notes [here](https://publish.obsidian.md/2025/).

## Rocq proof of wrapped contextual equivalence

If PL proves two well-typed computations equal, every closing FPL context at their translated interface gives the same observations on their wrapped translations.
[Theorem statement](src/Revive/FreshParam/Codex/Roadmap.v) · [Proof](src/Revive/FreshParam/Codex/Abstraction/Conservativity/Transfer.v.in) · [Guide](src/Revive/FreshParam/Codex/README.md)

From the repository root, run the following to build the theorem, its value corollaries, and a representation-independence example, then recheck them with the Rocq kernel.

```sh
python3 src/Revive/FreshParam/Codex/Abstraction/Conservativity/check.py --kernel-check
```

The build uses Rocq 9.3.0, rocq-stdlib 9.2.0, Iris 4.5.0, std++ 1.13.0, GNU Make, `patch`, and the Autosubst 2 generator. Set `AUTOSUBST` to the generator's executable path if it is installed outside `~/.local/bin/autosubst`.
