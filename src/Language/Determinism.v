(* The small-step semantics of OpSem.v is deterministic. *)

From Stdlib Require Import List.
From Revive.FreshParam.Language Require Import OpSem.
Import ListNotations.

Lemma step_det Σ M Σ1 M1 :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ -> forall Σ2 M2, ⟨Σ ∣ M⟩ ↦ ⟨Σ2 ∣ M2⟩ -> Σ1 = Σ2 /\ M1 = M2.
Proof.
  induction 1; intros Σ2 M2 H2; inversion H2; subst;
    try (split; reflexivity);
    try congruence;
    try match goal with H : ⟨_ ∣ _⟩ ↦ ⟨_ ∣ _⟩ |- _ => inversion H; fail end;
    try (destruct (IHstep _ _ ltac:(eassumption)) as [-> ->]; split; reflexivity).
Qed.
