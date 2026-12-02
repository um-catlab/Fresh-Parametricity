(* Church existential representation independence at an arbitrary CBPV
   interface D[X]. A package supplies the representation and the fields to
   its client. The invariant can depend on the ambient world and environment. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLLogic.
From Revive.FreshParam.Codex.Ground Require Import Translation.
From Revive.FreshParam.Codex.Bridge Require Import TTBoundary TTCompat TTOpen WrapperSubst.
Import ListNotations.

Definition fields_at D A := subst_vty (scons A var_vty) var_cty D.
Definition consumer D := TU (TAllV (TArr (ren_vty id unscoped.shift D) (var_cty 0))).
Definition existential D := TAllC (TArr (consumer D) (var_cty 0)).
Definition package D A V :=
  TLamC (Lam (consumer D)
    (App (TAppV (Force (var_vl 0)) (ren_vty id unscoped.shift A))
         (ren_vl id unscoped.shift unscoped.shift V))).

Lemma package_typed Γ D A V : plV D = true → plV A = true →
  Γ ⊢PLv V : fields_at D A → Γ ⊢PLc package D A V : existential D.
Proof.
  intros HD HA HV. apply T_TLamC,T_Lam.
  { unfold consumer, okV; cbn. by rewrite (proj1 pl_ren) HD. }
  set (F := fields_at D A). apply (T_App _ _ _ _ _ (ren_vty id unscoped.shift F)).
  - change (TArr (ren_vty id unscoped.shift F) (var_cty 0)) with
      (TArr (ren_vty id unscoped.shift (fields_at D A)) (var_cty 0)).
    assert (ren_vty id unscoped.shift (fields_at D A) =
      fields_at (ren_vty id unscoped.shift D) (ren_vty id unscoped.shift A)) as E.
    { unfold fields_at. rewrite substRen_vty renSubst_vty. apply ext_vty; intros [|n]; reflexivity. }
    rewrite E. change (PL ∣ [] ∣ consumer D :: shiftC Γ ⊢c TAppV (Force (var_vl 0)) (ren_vty id unscoped.shift A) :
      vinst (TArr (ren_vty id unscoped.shift D) (var_cty 0)) (ren_vty id unscoped.shift A)).
    apply T_TAppV; [by apply okV_ren|]. apply T_Force,T_Var. reflexivity.
  - apply (proj1 (typed_ren PL) _ _ _ _ HV id unscoped.shift unscoped.shift).
    intros i. unfold shiftC. cbn. by rewrite nth_error_map.
Qed.

Section abstraction.
Context `{fplG Σ}.
Definition invariant_for Γ D V W : iProp Σ :=
  □ ∀ δ ζ ξ, G false Γ δ (val ζ) (val ξ) -∗
    ∃ R : VR, tV false D (kconsV R δ) (value ζ (trv V), value ξ (trv W)).

Lemma close_fields ζ C f V :
  value (push (typeC ζ C) f) (trv (ren_vl id unscoped.shift unscoped.shift V)) = value ζ (trv V).
Proof.
  rewrite (proj1 trt_ren). unfold value, push, typeC; cbn [tv tc val].
  rewrite renSubst_vl. apply ext_vl; reflexivity.
Qed.

Lemma closed_tlamC B δ ζ ξ M N :
  □ (∀ C C' (K : KR), tC false B (kconsC K δ) (comp (typeC ζ C) M) (comp (typeC ξ C') N)) -∗
  tC false (TAllC B) δ (comp ζ (TLamC M)) (comp ξ (TLamC N)).
Proof.
  iIntros "#H". iApply (TTBoundary.rc_tlamC false). iIntros "!>" (C C' K).
  rewrite !sub_tyC. iApply "H".
Qed.
Lemma closed_lam A B δ ζ ξ A1 A2 M N :
  □ (∀ f g, tV false A δ (f,g) -∗ tC false B δ (comp (push ζ f) M) (comp (push ξ g) N)) -∗
  tC false (TArr A B) δ (comp ζ (Lam A1 M)) (comp ξ (Lam A2 N)).
Proof.
  iIntros "#H". iApply (TTBoundary.rc_lam false). iIntros "!>" (f g) "#Hfg".
  rewrite !sub_vl1. by iApply "H".
Qed.

Lemma close_body ζ C f A V :
  comp (push (typeC ζ C) f) (trc (App (TAppV (Force (var_vl 0)) (ren_vty id unscoped.shift A))
                                          (ren_vl id unscoped.shift unscoped.shift V))) =
  App (fresh_app (Force f) (subst_vty (tv ζ) (scons C (tc ζ)) (trV (ren_vty id unscoped.shift A))))
      (value ζ (trv V)).
Proof.
  match goal with |- _ = ?rhs => change (App (comp (push (typeC ζ C) f) (fresh_app (Force (var_vl 0)) (trV (ren_vty id unscoped.shift A))))
              (value (push (typeC ζ C) f) (trv (ren_vl id unscoped.shift unscoped.shift V))) = rhs) end.
  rewrite close_fields /comp subst_fresh_app. reflexivity.
Qed.

Lemma packages_related Γ D A A' V W : invariant_for Γ D V W -∗
  Jopen Γ (trc (package D A V)) (trc (package D A' W)) (existential D).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#G". iDestruct ("H" with "G") as (R) "#HR".
  unfold package, existential.
  iApply closed_tlamC. iIntros "!>" (C C' K).
  iApply closed_lam. iIntros "!>" (f g) "#Hfg".
  rewrite !close_body.
  iPoseProof (TTBoundary.rv_force false _ _ _ _ with "Hfg") as "Hc".
  iApply (TTBoundary.rc_app false (ren_vty id unscoped.shift D) (var_cty 0) (kconsV R (kconsC K δ)) with "[Hc] [HR]").
  - iApply (TTBoundary.rc_fresh false _ _ _ _ _ _ R with "Hc").
  - rewrite /TTBoundary.rv. change (kconsV R (kconsC K δ)) with (kconsC K (kconsV R δ)).
    by rewrite kshiftc_V.
Qed.
End abstraction.

Theorem representation_independence Γ D A A' V W :
  Forall (fun T => plV T = true) Γ → plV D = true → plV A = true → plV A' = true →
  Γ ⊢PLv V : fields_at D A → Γ ⊢PLv W : fields_at D A' →
  (∀ Σ `{fplG Σ}, ⊢ invariant_for Γ D V W) →
  (∀ Σ `{fplG Σ}, ⊢ invariant_for Γ D W V) →
  map trV Γ ⊢FPL WG Γ (existential D) (trc (package D A V)) ≅
                  WG Γ (existential D) (trc (package D A' W)) : trC (existential D).
Proof.
  intros HΓ HD HA HA' HV HW H1 H2. apply wrapped_contextual; try assumption.
  - unfold existential,consumer. cbn. by rewrite (proj1 pl_ren) HD.
  - by apply package_typed.
  - by apply package_typed.
  - intros. iApply packages_related. iApply H1.
  - intros. iApply packages_related. iApply H2.
Qed.

Print Assumptions representation_independence.
