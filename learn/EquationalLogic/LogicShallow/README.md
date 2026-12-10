# LogicShallow

The logic of `LogicDeep/` as an interface. A model is an instance of the interface, and a theorem is a proof that is generic over all instances. Quantifiers and relations range over the instance's own semantic domain, not over 𝓛 syntax ([D7](../Decisions.md)). 𝓛 syntax enters through an interpretation. Binders, substitution, typing of logical terms and β are Rocq's own.

## Files

| file | contents |
|---|---|
| `Interface.v` | the class `ParamLogic`: the logic, the semantic domain, its operations, the interpretation of 𝓛, and the laws |
| `Derived.v` | ⊥, ⊤, ¬, ∧, ∨, ⇔, ∃ as impredicative encodings, with their rules; `pIn`, `Resp` and Leibniz for respectful predicates; computation equations and closed equations |
| `RelInterp.v` | `relV`, `relC` by recursion on types over the semantic domain; `idEnv`; rules for `pExIn`, `pAllIn`; the class `ParamLogicIE`, which adds identity extension as a law |
| `PERModel.v` | the PER model as an instance `PERLogic`, and identity extension in it for the types where it holds without edges |
| `Examples.v` | generic proofs: `and_comm`, `beta_force`, `ret_cong`, and the free theorem `free_theorem_id` (semantic) and `free_theorem_id_syntax` in any instance of `ParamLogicIE` |

`Print Assumptions` for `PERLogic`, `per_idext_fwd`, `per_idext_bwd`, `free_theorem_id` and `free_theorem_id_syntax`: closed under the global context.

## The interface

| group | fields |
|---|---|
| logic | `PROP`, `entails` (`Φ ⊩ φ`), `pPure`, `pImp` (`⇒`), `pAll {T}` |
| domain | `Val`, `Comp`, `Ty`, `CTy`; `pEq : Ty → Val → Val → PROP`, `pEqC : CTy → Comp → Comp → PROP` |
| operations | `vpair`, `vinl`, `vinr`, `cforce`, `capp`, `ctapp : Comp → Ty → Comp`, `cret` |
| interpretation | `tyV`, `tyC : (nat → Ty) → … → …`; `vI`, `cI : (nat → Ty) → (nat → Val) → … → …` |

| laws | |
|---|---|
| structural | `l_hyp`, `l_weaken` |
| logic | `l_imp_intro`, `l_imp_elim`, `l_all_intro`, `l_all_elim`, `l_pure_intro`, `l_pure_elim` |
| equality | `l_eq_sym`, `l_eq_trans`, `l_eqC_sym`, `l_eqC_trans`, `l_ret_resp` |
| types | `ty_var : tyV η (var_vty i) = η i` |
| terms | `l_fund` (a typed value maps related environments to related values), `l_eq_ax` (the equational theory, over related environments), `cI_force`, `cI_app`, `cI_tapp`, `cI_ret` (the interpretation commutes with the eliminators) |

`∀x:A` is `pAllIn (tyV η A)`: over `v : Val` with `pIn T v := pEq T v v`. `∀X` is `pAll` over `Ty`, and relations are `Val → Val → PROP`.

## Decisions

1. **Sequents carry a list of hypotheses,** as in `LogicDeep/`. Weakening is a law: it is not derivable from the others in a shallow embedding.
2. **Leibniz is derived for respectful predicates.** A Rocq function `P : Val → PROP` can inspect the instance's values, so Leibniz holds only for predicates that respect `pEq` (`Resp T P`, Derived.v). Respect is closed under ⇒, ∀, ∧, ∨ and ∃, and holds for equations with a fixed side (`resp_eq_l`, `resp_eq_r`).
3. **Computation equations enter as equations of thunks,** derived from `l_eq_ax` through `E_CongThunk` (`l_eq_ax_c`).
4. **Quantifiers range over the instance's domain** (D7). In the PER instance, `Val` is closed realizers, `Ty` is `VPER`, `pEq T` is `T`, and the interpretation is `den_vty`, `den_cty` and erase-and-close. `ctapp` ignores its type, since type application is erased.
5. **Relational interpretation.** A relation environment gives each type variable a left `Ty`, a right `Ty` and a relation. `relC (F A)` says both computations equal a `cret` of related values; the language is total. `relC (∀X. B)` quantifies over relations that respect equality on both sides (`RespRel`).
6. **Identity extension in the PER instance** (`per_idext_mut`). ⇒ at `∀` holds by definition, since `[[∀X. B]]` is the intersection over all PERs. But ⇒ at `A → B` needs ⇐ at the argument type `A`, and ⇐ at `∀` needs edges. So the PER instance proves ⇒ for types whose ∀s are all positive (`per_idext_fwd`, `okV true A`) and ⇐ for types whose ∀s are all negative (`per_idext_bwd`, `okV false A`). Both hold for ∀-free types. `PERLogic` is not an instance of `ParamLogicIE`.
7. **No `bi` instance.** Iris is installed in the `rocq-9.3` switch, but a `bi` instance needs an OFE on `PROP` and the full BI mixin (separating conjunction, wand, persistently, later), so it is not cheap. Recursion would add `Adm` and Scott induction as further laws, not `▷` and Löb.
