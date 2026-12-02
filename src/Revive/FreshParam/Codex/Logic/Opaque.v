(* An opaque source variable can be passed around but is never an eliminand.
   Hence source progress at Obs holds with such variables free in the term. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Safety.
Import ListNotations.

Definition opaque_context (Γ : list vty) :=
  forall i A, nth_error Γ i = Some A -> exists X, A = var_vty X.

Lemma opaque_nil : opaque_context [].
Proof. intros [|i] A E; discriminate. Qed.

Local Ltac opaque_var :=
  match goal with
  | HE : nth_error ?G ?i = Some ?A, H : opaque_context ?G |- _ =>
      destruct (H i A HE) as [? E]; discriminate
  end.

Lemma opaque_bool Γ S V : opaque_context Γ -> PL ∣ S ∣ Γ ⊢v V : TBool -> V = VTru \/ V = VFls.
Proof. intros H HT. inversion HT; subst; auto; opaque_var. Qed.
Lemma opaque_thunk Γ S V B : opaque_context Γ -> PL ∣ S ∣ Γ ⊢v V : TU B ->
  exists m, V = VThunk m.
Proof. intros H HT. inversion HT; subst; eauto; opaque_var. Qed.
Lemma opaque_pair Γ S V A A' : opaque_context Γ -> PL ∣ S ∣ Γ ⊢v V : TProd A A' ->
  exists x y, V = VPair x y.
Proof. intros H HT. inversion HT; subst; eauto; opaque_var. Qed.

Lemma opaque_terminal_obs Γ S M : PL ∣ S ∣ Γ ⊢c M : TObs -> terminal M ->
  (exists b, M = Halt b) \/ M = Err.
Proof. intros H Ht. inversion Ht; subst; try (inversion H; fail); eauto. Qed.

Theorem opaque_progress S Γ M B :
  PL ∣ S ∣ Γ ⊢c M : B -> opaque_context Γ ->
  terminal M \/ exists S' M', step S M S' M'.
Proof.
  intros T. induction T; intros HG; try discriminate;
    try solve [left; constructor];
    repeat match goal with IH : opaque_context ?G -> (terminal _ \/ _), H : opaque_context ?G |- _ =>
      specialize (IH H)
    end; right;
    repeat match goal with
    | IH : terminal ?M \/ _, HM : _ ∣ _ ∣ _ ⊢c ?M : _ |- _ =>
        destruct IH as [Ht | [? [? ?]]];
        [inversion Ht; subst; try (inversion HM; fail) | eexists _, _; constructor; eassumption]
    | Hv : PL ∣ _ ∣ _ ⊢v ?V : TU _ |- _ => destruct (opaque_thunk _ _ _ _ HG Hv) as [? ->]; clear Hv
    | Hv : PL ∣ _ ∣ _ ⊢v ?V : TBool |- _ => destruct (opaque_bool _ _ _ HG Hv) as [-> | ->]; clear Hv
    | Hv : PL ∣ _ ∣ _ ⊢v ?V : TProd _ _ |- _ => destruct (opaque_pair _ _ _ _ _ HG Hv) as [? [? ->]]; clear Hv
    end; try (eexists _, _; constructor; fail).
Qed.
