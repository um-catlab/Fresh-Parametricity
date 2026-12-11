# TODO

The last step, from the model to contextual equivalence in L_OSum. No admits.

- `Library.v`: what a name library must provide, and why that is enough. No admits.
  - A library (`library`) is a realizer for `alloc` and a set of certified scripts, fixed
    before any program. It must satisfy three things:
    - `alloc_good`: `alloc` is closed and in the PER of `Alloc`;
    - `complete`: every outcome of a closed L_OSum program is observed from its
      compilation on some certified script;
    - `reflect`: an outcome observed on a certified script is an outcome of the program.
  - `deriv_ctx_equiv`: for any library, a logic proof of `M =ᶜ[B̲] N` gives `Γ ⊢L_OSum M ≅ N : B̲`.
    `Print Assumptions deriv_ctx_equiv` is closed.
- `Replay/`: a name library, after the protocol of Slop's Codex. Its `alloc` and the PER
  proof are done, and so is reflection: each certified command keeps an invariant
  (`Replay/Invariant.v`), and so is completeness: a script built by following the native
  run (`Replay/Complete.v`). See `Replay/README.md`.
- `Construct.v`: `logic_ctx_equiv`, the end result: a logic proof of `M =ᶜ[B̲] N` gives
  `Γ ⊢L_OSum M ≅ N : B̲`, using the library from `Replay/`. `Print Assumptions
  logic_ctx_equiv` is closed.
