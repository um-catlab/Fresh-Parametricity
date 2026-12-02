(* A contextual observation principle for Obs. The computation under the hole
   can be duplicated in a thunk or under fix. Each reachable active instance
   occupies the entire evaluation position: every nonempty evaluation stack
   requires an arrow or a universal type at its head. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
Import ListNotations.

From Revive.FreshParam.Codex.Logic Require Marked.

Definition result_cm (o : option vl) : cm :=
  match o with Some b => Halt b | None => Err end.
Definition ground_outcome (S : list vty) (M : cm) (o : option vl) : Prop :=
  exists S', ⟨S ∣ M⟩ ↦* ⟨S' ∣ result_cm o⟩.

Lemma ground_active_type P Q m a b :
  Marked.active (Halt VTru) P Q m a b ->
  forall S B, FPL ∣ S ∣ [] ⊢c m : B -> B = TObs.
Proof.
  induction 1; intros S B0 HT; inversion HT; subst; try reflexivity;
  match goal with H : FPL ∣ _ ∣ [] ⊢c _ : _ |- _ =>
    specialize (IHactive _ _ H); discriminate
  end.
Qed.

Lemma context_match P Q :
  (forall tv tc g tv' tc' g' S o,
    ground_outcome S (subst_cm tv tc g P) o ->
    ground_outcome S (subst_cm tv' tc' g' Q) o) ->
  forall Γ C o, ctx_typed FPL C Γ TObs ->
    ground_outcome [] (cplug C P) o -> ground_outcome [] (cplug C Q) o.
Proof.
  intros H Γ C o HC.
  eapply (Marked.context_match (Halt VTru) P Q); [ | |exact HC].
  - intros S m a b obs Ha HT Hl. destruct Ha; [eapply H; eassumption |..];
    inversion HT; subst;
    match goal with Hx : Marked.active _ _ _ ?m _ _, Ht : FPL ∣ _ ∣ [] ⊢c ?m : _ |- _ =>
      discriminate (ground_active_type _ _ _ _ _ Hx _ _ Ht)
    end.
  - constructor. constructor.
Qed.

Theorem ground_context Γ P Q :
  FPL ∣ [] ∣ Γ ⊢c P : TObs -> FPL ∣ [] ∣ Γ ⊢c Q : TObs ->
  (forall tv tc g tv' tc' g' S o,
    ground_outcome S (subst_cm tv tc g P) o <->
    ground_outcome S (subst_cm tv' tc' g' Q) o) ->
  Γ ⊢FPL P ≅ Q : TObs.
Proof.
  intros HP HQ Hunif. split; [exact HP | split; [exact HQ |]].
  intros C HC.
  assert (Ho : forall o, ground_outcome [] (cplug C P) o <-> ground_outcome [] (cplug C Q) o).
  { intros o. split; apply context_match with (Γ := Γ); try exact HC.
    - intros. eapply Hunif; eassumption.
    - intros. eapply Hunif; eassumption. }
  split; [intros b; apply (Ho (Some b)) | apply (Ho None)].
Qed.

Print Assumptions ground_context.
