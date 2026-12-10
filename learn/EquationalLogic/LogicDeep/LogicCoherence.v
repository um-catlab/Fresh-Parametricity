From Stdlib Require Import List Eqdep_dec PeanoNat.
Require Import core unscoped Syntax.
From Language Require Import Scoping Typing.
From Model Require Import PER Types Trackers Fundamental.
From LogicDeep Require Import LogicTyping LogicDenotation LogicFundamental.
Import ListNotations.

(* Coherence: two typing derivations of the same logical term have related
   denotations. A derivation of Γ ; Δ ⊢l e : τ is determined by e up to
   its Prop parts (value typing, nth_error proofs), which den ignores, and
   the types carried by L_AppV and L_AppL, which are unique. *)

(* ---- Decidable equality, for UIP without axioms -------------------- *)

Fixpoint vty_eq_dec (A B : vty) {struct A} : {A = B} + {A <> B}
with cty_eq_dec (A B : cty) {struct A} : {A = B} + {A <> B}.
Proof. all: decide equality; apply Nat.eq_dec. Defined.

Definition lty_eq_dec (τ σ : lty) : {τ = σ} + {τ <> σ}.
Proof. decide equality; apply vty_eq_dec. Defined.

Definition olty_eq_dec (x y : option lty) : {x = y} + {x <> y}.
Proof. decide equality; apply lty_eq_dec. Defined.

(* ---- Uniqueness of logical types ----------------------------------- *)

Lemma ltyped_unique Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) :
  forall τ', Γ ; Δ ⊢l e : τ' -> τ' = τ.
Proof.
  induction H; intros τ' H'; inversion H'; subst; try reflexivity.
  - congruence.
  - f_equal. eauto.
  - match goal with K : _ ; _ ⊢l e : LArrV _ τ' |- _ =>
      specialize (IHltyped _ K); congruence end.
  - f_equal. eauto.
  - match goal with K : _ ; _ ⊢l e : LArrL _ τ' |- _ =>
      specialize (IHltyped1 _ K); congruence end.
Qed.

(* ---- Coherence ----------------------------------------------------- *)

(* The second derivation's indices are generalized with equations, so it
   can be destructed. dcast transports its denotation back along them. *)
Definition dcast {Δ Δ' τ τ'} (EΔ : Δ' = Δ) (Eτ : τ' = τ)
    (F : tyenv -> ClosingSub -> lenv Δ' -> carrier τ') :
    tyenv -> ClosingSub -> lenv Δ -> carrier τ :=
  match EΔ in _ = D return tyenv -> ClosingSub -> lenv D -> carrier τ with
  | eq_refl =>
      match Eτ in _ = t return tyenv -> ClosingSub -> lenv Δ' -> carrier t with
      | eq_refl => F
      end
  end.

Ltac uip E := let U := fresh in pose proof (UIP_dec lty_eq_dec E eq_refl) as U; subst E.

Lemma lcoherence_gen Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) :
  forall Γ' Δ' e' τ' (H' : Γ' ; Δ' ⊢l e' : τ')
    (EΓ : Γ' = Γ) (EΔ : Δ' = Δ) (Ee : e' = e) (Eτ : τ' = τ),
    lrel Γ Δ τ (den H) (dcast EΔ Eτ (den H')).
Proof.
  induction H as
    [ Γ Δ n τ Hn
    | Γ Δ A e τ He IH
    | Γ Δ e V A τ He IH HV
    | Γ Δ τ e σ He IH
    | Γ Δ e e' τ σ He IH He' IH'
    | Γ Δ A V W HV HW
    | Γ Δ φ ψ Hφ IHφ Hψ IHψ
    | Γ Δ A φ Hφ IH
    | Γ Δ τ φ Hφ IH
    | Γ Δ φ Hφ IH ];
    intros Γ' Δ' e2 τ' H';
    destruct H' as
    [ Γ0 Δ0 n0 τ0 Hn0
    | Γ0 Δ0 A0 e0 τ0 He0
    | Γ0 Δ0 e0 V0 A0 τ0 He0 HV0
    | Γ0 Δ0 τ0 e0 σ0 He0
    | Γ0 Δ0 e0 e0' τ0 σ0 He0 He0'
    | Γ0 Δ0 A0 V0 W0 HV0 HW0
    | Γ0 Δ0 φ0 ψ0 Hφ0 Hψ0
    | Γ0 Δ0 A0 φ0 Hφ0
    | Γ0 Δ0 τ0 φ0 Hφ0
    | Γ0 Δ0 φ0 Hφ0 ];
    intros EΓ EΔ Ee Eτ; try discriminate Ee;
    injection Ee; intros; subst Γ0 Δ0; subst; cbn [dcast].
  - (* variable *)
    replace Hn0 with Hn by apply (UIP_dec olty_eq_dec). apply lcompat_var.
  - (* λx:A *)
    injection Eτ; intros; subst. uip Eτ. cbn [dcast].
    apply lcompat_lamV. exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl).
  - (* e V *)
    pose proof (ltyped_unique _ _ _ _ He _ He0) as U. injection U; intros; subst.
    apply lcompat_appV.
    + exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl).
    + exact (proj1 fundamental _ _ _ HV).
  - (* λp:τ *)
    injection Eτ; intros; subst. uip Eτ. cbn [dcast].
    apply lcompat_lamL. exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl).
  - (* e e' *)
    pose proof (ltyped_unique _ _ _ _ He _ He0) as U. injection U; intros; subst.
    apply lcompat_appL.
    + exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl).
    + exact (IH' _ _ _ _ He0' eq_refl eq_refl eq_refl eq_refl).
  - (* V =_A W *)
    uip Eτ. cbn [dcast]. apply lcompat_eq; apply (proj1 fundamental); assumption.
  - (* φ ⇒ ψ *)
    uip Eτ. cbn [dcast]. apply lcompat_imp.
    + exact (IHφ _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
    + exact (IHψ _ _ _ _ Hψ0 eq_refl eq_refl eq_refl eq_refl).
  - (* ∀x:A *)
    uip Eτ. cbn [dcast]. apply lcompat_allV.
    exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
  - (* ∀p:τ *)
    uip Eτ. cbn [dcast]. apply lcompat_allL.
    exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
  - (* ∀X *)
    uip Eτ. cbn [dcast]. apply lcompat_allT.
    exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
Qed.

Theorem lcoherence Γ Δ e τ (H H' : Γ ; Δ ⊢l e : τ) :
  lrel Γ Δ τ (den H) (den H').
Proof. exact (lcoherence_gen Γ Δ e τ H Γ Δ e τ H' eq_refl eq_refl eq_refl eq_refl). Qed.
