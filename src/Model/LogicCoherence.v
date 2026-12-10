(* Coherence: two formation derivations of the same logical term have related meanings.
   A derivation of Γ ⨾ Δ ⊢ₗ e : τ is fixed by e up to its Prop parts (typing of values,
   ∈ L, nth_error), which the meaning ignores, and the types carried by application, which
   are unique (ltyped_unique, Logic/TypingSubst.v). *)

From Stdlib Require Import List Eqdep_dec PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export LogicResp.
Import ListNotations.

(* ---------- Decidable equality, for UIP without axioms ---------- *)

Fixpoint vty_eq_dec (A B : vty) {struct A} : {A = B} + {A <> B}
with cty_eq_dec (A B : cty) {struct A} : {A = B} + {A <> B}.
Proof. all: decide equality; apply Nat.eq_dec. Defined.

Definition lty_eq_dec (τ σ : lty) : {τ = σ} + {τ <> σ}.
Proof. decide equality; apply vty_eq_dec. Defined.

(* ---------- Coherence ---------- *)

(* the second derivation's type is generalized with an equation; dcast transports back *)
Definition dcast {τ τ'} (E : τ' = τ) (F : lsem τ') : lsem τ :=
  match E in _ = t return lsem t with eq_refl => F end.

Ltac uip E := let Hu := fresh in pose proof (UIP_dec lty_eq_dec E eq_refl) as Hu; subst E.

Lemma lcoherence_gen Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  forall Γ' Δ' e' τ' (H' : Γ' ⨾ Δ' ⊢ₗ e' : τ') (EΓ : Γ' = Γ) (EΔ : Δ' = Δ) (Ee : e' = e) (Eτ : τ' = τ),
    lrel Γ Δ τ (den H) (dcast Eτ (den H')).
Proof.
  induction H as
    [ Γ Δ n τ Hn
    | Γ Δ A e τ ok He IH
    | Γ Δ A e V τ He IH HV
    | Γ Δ τ e σ ok He IH
    | Γ Δ τ σ e e' He IH He' IH'
    | Γ Δ A V W HV HW
    | Γ Δ φ ψ Hφ IHφ Hψ IHψ
    | Γ Δ A φ ok Hφ IH
    | Γ Δ τ φ ok Hφ IH
    | Γ Δ φ Hφ IH
    | Γ Δ φ Hφ IH
    | Γ Δ B B' R ok1 ok2 HR IH ];
    intros Γ' Δ' e2 τ' H';
    destruct H' as
    [ Γ0 Δ0 n0 τ0 Hn0
    | Γ0 Δ0 A0 e0 τ0 ok0 He0
    | Γ0 Δ0 A0 e0 V0 τ0 He0 HV0
    | Γ0 Δ0 τ0 e0 σ0 ok0 He0
    | Γ0 Δ0 τ0 σ0 e0 e0' He0 He0'
    | Γ0 Δ0 A0 V0 W0 HV0 HW0
    | Γ0 Δ0 φ0 ψ0 Hφ0 Hψ0
    | Γ0 Δ0 A0 φ0 ok0 Hφ0
    | Γ0 Δ0 τ0 φ0 ok0 Hφ0
    | Γ0 Δ0 φ0 Hφ0
    | Γ0 Δ0 φ0 Hφ0
    | Γ0 Δ0 B0 B0' R0 ok10 ok20 HR0 ];
    intros EΓ EΔ Ee Eτ; try discriminate Ee;
    injection Ee; intros; subst Γ0 Δ0; subst; cbn [dcast].
  - (* variable *) apply lcompat_var.
  - (* λx:A *)
    injection Eτ; intros; subst. uip Eτ. cbn [dcast].
    apply lcompat_lamV. exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl).
  - (* e V *)
    pose proof (ltyped_unique _ _ _ _ He _ He0) as Hu. injection Hu; intros; subst.
    apply lcompat_appV; [exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl) | apply vrelΓ_refl, HV].
  - (* λp:τ *)
    injection Eτ; intros; subst. uip Eτ. cbn [dcast].
    apply lcompat_lamL. exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl).
  - (* e e' *)
    pose proof (ltyped_unique _ _ _ _ He _ He0) as Hu. injection Hu; intros; subst.
    apply lcompat_appL;
      [exact (IH _ _ _ _ He0 eq_refl eq_refl eq_refl eq_refl) | exact (IH' _ _ _ _ He0' eq_refl eq_refl eq_refl eq_refl)].
  - (* V =_A W *) uip Eτ. cbn [dcast]. apply lcompat_eq; apply vrelΓ_refl; assumption.
  - (* φ ⇒ ψ *)
    uip Eτ. cbn [dcast]. apply lcompat_imp;
      [exact (IHφ _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl) | exact (IHψ _ _ _ _ Hψ0 eq_refl eq_refl eq_refl eq_refl)].
  - (* ∀x:A *) uip Eτ. cbn [dcast]. apply lcompat_allV. exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
  - (* ∀p:τ *) uip Eτ. cbn [dcast]. apply lcompat_allL. exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
  - (* ∀X *) uip Eτ. cbn [dcast]. apply lcompat_allTV. exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
  - (* ∀X̲ *) uip Eτ. cbn [dcast]. apply lcompat_allTC. exact (IH _ _ _ _ Hφ0 eq_refl eq_refl eq_refl eq_refl).
  - (* Adm *) uip Eτ. cbn [dcast]. apply lcompat_adm. exact (IH _ _ _ _ HR0 eq_refl eq_refl eq_refl eq_refl).
Qed.

Theorem lcoherence Γ Δ e τ (H H' : Γ ⨾ Δ ⊢ₗ e : τ) : lrel Γ Δ τ (den H) (den H').
Proof. exact (lcoherence_gen Γ Δ e τ H Γ Δ e τ H' eq_refl eq_refl eq_refl eq_refl). Qed.

(* the derivation of a proposition does not matter *)
Lemma den_irr Γ Δ φ (H H' : Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> den H' η γ δ.
Proof. intros Hγ Hδ. exact (lcoherence _ _ _ _ H H' η γ γ δ δ Hγ Hδ). Qed.

(* transporting a derivation along an equation of types casts its meaning *)
Lemma den_transport Γ Δ e τ τ' (E : τ = τ') (H : Γ ⨾ Δ ⊢ₗ e : τ) η γ δ :
  den (eq_rect τ (ltyped Γ Δ e) H τ' E) η γ δ = kcast (f_equal skof E) (den H η γ δ).
Proof. destruct E. reflexivity. Qed.

Lemma den_transport_tm Γ Δ e e' τ (E : e = e') (H : Γ ⨾ Δ ⊢ₗ e : τ) η γ δ :
  den (eq_rect e (fun t => Γ ⨾ Δ ⊢ₗ t : τ) H e' E) η γ δ = den H η γ δ.
Proof. destruct E. reflexivity. Qed.

(* two derivations of a term at types with the same sort, compared through a cast *)
Lemma lcoherence_cast Γ Δ e τ τ' (H : Γ ⨾ Δ ⊢ₗ e : τ) (H' : Γ ⨾ Δ ⊢ₗ e : τ') (E : skof τ' = skof τ) η γ γ' δ δ' :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' ->
  lper τ η (den H η γ δ) (kcast E (den H' η γ' δ')).
Proof.
  intros Hγ Hδ. pose proof (ltyped_unique _ _ _ _ H _ H') as Hu. subst τ'.
  rewrite kcast_id. exact (lcoherence _ _ _ _ H H' η γ γ' δ δ' Hγ Hδ).
Qed.
