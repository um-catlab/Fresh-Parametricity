From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Scoping Typing.
From Model Require Import PER Types Trackers.
From LogicDeep Require Import LogicTyping LogicRules LogicDenotation LogicFundamental LogicCoherence.
Import ListNotations.

(* Validity of a sequent in the PER model.

     Γ ; Δ ; Φ ⊨ φ

   For every typing of the hypotheses Φ and of φ, and all environments that
   respect the types (each γ i in [[Γ i]]ρ, each δ n respecting equality at
   Δ n), if every hypothesis holds then φ holds. Under the notes convention
   the sequent is presupposed well formed, so validity quantifies over
   typings rather than asking for them; by coherence the choice of typing
   does not matter. *)

Inductive ltypedL (Γ : list vty) (Δ : list lty) : list ltm -> Type :=
| LT_nil : ltypedL Γ Δ []
| LT_cons φ Φ : Γ ; Δ ⊢l φ : LProp -> ltypedL Γ Δ Φ -> ltypedL Γ Δ (φ :: Φ).

Fixpoint denL {Γ Δ Φ} (HΦ : ltypedL Γ Δ Φ) (ρ : tyenv) (γ : ClosingSub) (δ : lenv Δ) : Prop :=
  match HΦ with
  | LT_nil _ _ => True
  | LT_cons _ _ _ _ Hφ HΦ => den Hφ ρ γ δ /\ denL HΦ ρ γ δ
  end.

Definition valid (Γ : list vty) (Δ : list lty) (Φ : list ltm) (φ : ltm) : Prop :=
  forall (HΦ : ltypedL Γ Δ Φ) (Hφ : Γ ; Δ ⊢l φ : LProp) ρ γ δ,
    den_Ctx' ρ Γ γ γ -> lenv_rel ρ Δ δ δ ->
    denL HΦ ρ γ δ -> den Hφ ρ γ δ.

Notation "Γ ; Δ ; Φ ⊨ φ" := (valid Γ Δ Φ φ)
  (at level 70, Δ at next level, Φ at next level, φ at next level).

(* The typing in den does not matter (coherence, at Prop). *)
Lemma den_irr Γ Δ φ (H H' : Γ ; Δ ⊢l φ : LProp) ρ γ δ :
  den_Ctx' ρ Γ γ γ -> lenv_rel ρ Δ δ δ -> den H ρ γ δ <-> den H' ρ γ δ.
Proof. intros Hγ Hδ. exact (lcoherence _ _ _ _ H H' ρ γ γ δ δ Hγ Hδ). Qed.

(* A hypothesis holds whenever all hypotheses do, whichever typing it has. *)
Lemma denL_In Γ Δ Φ (HΦ : ltypedL Γ Δ Φ) φ (Hφ : Γ ; Δ ⊢l φ : LProp) ρ γ δ :
  den_Ctx' ρ Γ γ γ -> lenv_rel ρ Δ δ δ ->
  In φ Φ -> denL HΦ ρ γ δ -> den Hφ ρ γ δ.
Proof.
  intros Hγ Hδ. induction HΦ as [| ψ Φ Hψ HΦ IH]; cbn; [contradiction |].
  intros [-> | Hin] [Kψ KΦ].
  - exact (proj1 (den_irr _ _ _ Hψ Hφ ρ γ δ Hγ Hδ) Kψ).
  - exact (IH Hin KΦ).
Qed.

(* Example: the hypothesis rule is valid. *)
Lemma valid_hyp Γ Δ Φ φ : In φ Φ -> Γ ; Δ ; Φ ⊨ φ.
Proof. intros Hin HΦ Hφ ρ γ δ Hγ Hδ K. exact (denL_In _ _ _ HΦ φ Hφ ρ γ δ Hγ Hδ Hin K). Qed.
