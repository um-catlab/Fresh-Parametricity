From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Typing.
Import ListNotations.

(* Renaming preserves typing: value variables by ξv, type variables by ξt.
   The logic's typing renaming lemma (LogicDeep/LogicRen.v) uses it for the
   values inside logical terms. *)

Scheme vtyped_ind_mut := Induction for vtyped Sort Prop
with   ctyped_ind_mut := Induction for ctyped Sort Prop.
Combined Scheme typed_ind_mut from vtyped_ind_mut, ctyped_ind_mut.

Definition ren_ok (ξt ξv : nat -> nat) (Γ Δ : list vty) : Prop :=
  forall i A, nth_error Γ i = Some A -> nth_error Δ (ξv i) = Some (ren_vty ξt A).

Lemma ren_ok_cons ξt ξv Γ Δ A :
  ren_ok ξt ξv Γ Δ -> ren_ok ξt (upRen_vl_vl ξv) (A :: Γ) (ren_vty ξt A :: Δ).
Proof. intros H [|i] B Hi; cbn in *; [injection Hi as <-; reflexivity | exact (H i B Hi)]. Qed.

Lemma nth_error_map_some {X Y} (f : X -> Y) l i x :
  nth_error l i = Some x -> nth_error (map f l) i = Some (f x).
Proof. intro H. rewrite nth_error_map, H. reflexivity. Qed.

Lemma nth_error_map_inv {X Y} (f : X -> Y) l i y :
  nth_error (map f l) i = Some y -> exists x, nth_error l i = Some x /\ y = f x.
Proof.
  rewrite nth_error_map. destruct (nth_error l i) as [x|]; cbn; [|discriminate].
  intro H. injection H as <-. eauto.
Qed.

Lemma ren_vty_up_shift ξ A :
  ren_vty (upRen_vty_vty ξ) (ren_vty S A) = ren_vty S (ren_vty ξ A).
Proof. rewrite !renRen_vty. apply extRen_vty. intro; reflexivity. Qed.

Lemma ren_ok_tshift ξt ξv Γ Δ :
  ren_ok ξt ξv Γ Δ ->
  ren_ok (upRen_vty_vty ξt) ξv (map (ren_vty S) Γ) (map (ren_vty S) Δ).
Proof.
  intros H i B Hi. apply nth_error_map_inv in Hi as (A & Hi & ->).
  rewrite (nth_error_map_some _ _ _ _ (H i A Hi)). f_equal. symmetry. apply ren_vty_up_shift.
Qed.

Lemma ren_cty_inst ξ A B :
  ren_cty ξ (subst_cty (scons A var_vty) B)
  = subst_cty (scons (ren_vty ξ A) var_vty) (ren_cty (upRen_vty_vty ξ) B).
Proof.
  rewrite substRen_cty, renSubst_cty. apply ext_cty. intros [|i]; reflexivity.
Qed.

Lemma typing_ren :
  (forall Γ V A, Γ ⊢v V : A -> forall ξt ξv Δ, ren_ok ξt ξv Γ Δ ->
     Δ ⊢v ren_vl ξt ξv V : ren_vty ξt A) /\
  (forall Γ M B, Γ ⊢c M : B -> forall ξt ξv Δ, ren_ok ξt ξv Γ Δ ->
     Δ ⊢c ren_cm ξt ξv M : ren_cty ξt B).
Proof.
  apply typed_ind_mut; intros; cbn;
    try (econstructor; eauto using ren_ok_cons; fail).
  - (* TLamV *) constructor. apply H. apply ren_ok_tshift. exact H0.
  - (* TAppV *) rewrite ren_cty_inst. constructor. exact (H _ _ _ H0).
Qed.
