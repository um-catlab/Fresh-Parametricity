(* The two statements connected by the open-interface characterization.
   Transfer.literal and Transfer.wrapped prove them in the joint model build. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLLogic Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import OpenCharacterization.
Import ListNotations.

Definition wrapped_transfer : Prop :=
  forall Γ B M N,
    Forall (fun A => plV A = true) Γ -> plC B = true ->
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
    map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.

Definition literal_conservativity : Prop :=
  forall Γ B M N,
    Forall (fun A => plV A = true) Γ -> plC B = true ->
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
    Γ ⊢FPL M ≅ N : B.

Theorem roadmap_iff_conservativity : wrapped_transfer <-> literal_conservativity.
Proof.
  split; intros H Γ B M N HΓ HB HM HN D;
    specialize (H Γ B M N HΓ HB HM HN D);
    apply (wrapped_iff_literal Γ B M N HΓ HB HM HN); exact H.
Qed.
Print Assumptions roadmap_iff_conservativity.
