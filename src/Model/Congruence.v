(* Typed L contexts preserve semantic equivalence:
     Γ ⊨ ⌊M⌋ ≈ ⌊N⌋ : B̲,   L ∣ Γ ⊢ B̲ ⇝c C : Γ' ⊢ B̲'   ⟹   Γ' ⊨ ⌊C[M]⌋ ≈ ⌊C[N]⌋ : B̲'
   by induction on the context, one compatibility lemma of Fundamental.v per rule. The part
   that holds the hole uses the induction hypothesis; every other part is a term of L,
   related to itself by the fundamental lemma.
   Also here: semantic equivalence is preserved by weakening. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import CtxEquiv.
From Revive.FreshParam.Model Require Export Fundamental.
Import ListNotations.

(* ---------- Weakening ---------- *)

(* renaming into a context that has the same type at each renamed variable *)
Lemma ctxRel_ren ρ Γ Δ ξ γ γ' :
  (forall x A, nth_error Γ x = Some A -> nth_error Δ (ξ x) = Some A) ->
  ⟦ Δ ⟧ ρ γ γ' -> ⟦ Γ ⟧ ρ (funcomp γ ξ) (funcomp γ' ξ).
Proof. intros Hξ H x A E. apply H, Hξ, E. Qed.

Lemma models_renC Γ Δ ξ M N B :
  (forall x A, nth_error Γ x = Some A -> nth_error Δ (ξ x) = Some A) ->
  Γ ⊨c M ≈ N : B -> Δ ⊨c ren_uc ξ M ≈ ren_uc ξ N : B.
Proof.
  intros Hξ H ρ γ γ' Hρ HG. rewrite !renSubst_uc. exact (H _ _ _ Hρ (ctxRel_ren _ _ _ _ _ _ Hξ HG)).
Qed.

(* ---------- Contexts ---------- *)

Theorem ctx_congruence_L Γ B M N :
  Γ ⊨c erc M ≈ erc N : B ->
  (forall C Γ' B', L ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> Γ' ⊨c erc (cplug C M) ≈ erc (cplug C N) : B') /\
  (forall C Γ' A', L ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' -> Γ' ⊨v erv (vplug C M) ≈ erv (vplug C N) : A').
Proof.
  intros HMN. apply ctx_typed_ind; intros; try discriminate;
    (* the context's other parts: from typing to semantic typing *)
    repeat match goal with
    | T : L ∣ [] ∣ _ ⊢v _ : _ |- _ => pose proof (proj1 fundamental _ _ _ _ T); clear T
    | T : L ∣ [] ∣ _ ⊢c _ : _ |- _ => pose proof (proj2 fundamental _ _ _ _ T); clear T
    end;
    cbn [cplug vplug erc erv] in *.
  - (* hole *) exact HMN.
  - (* force *) apply compat_force; assumption.
  - (* λ *) apply compat_lam; assumption.
  - (* app, left *) eapply compat_app; eassumption.
  - (* app, right *) eapply compat_app; eassumption.
  - (* ΛX *) apply compat_tlamV; assumption.
  - (* M[A] *) apply compat_tappV; assumption.
  - (* ΛX̲ *) apply compat_tlamC; assumption.
  - (* M[B̲] *) apply compat_tappC; assumption.
  - (* rec_𝔹, scrutinee *) apply compat_recB; assumption.
  - (* rec_𝔹, first branch *) apply compat_recB; assumption.
  - (* rec_𝔹, second branch *) apply compat_recB; assumption.
  - (* rec_×, scrutinee *) eapply compat_recProd; eassumption.
  - (* rec_×, body *) eapply compat_recProd; eassumption.
  - (* halt *) apply compat_halt; assumption.
  - (* fix *) apply compat_fix; assumption.
  - (* pair, left *) apply compat_pair; assumption.
  - (* pair, right *) apply compat_pair; assumption.
  - (* thunk *) apply compat_thunk; assumption.
Qed.
