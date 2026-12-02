(* Substitution equations for the binders of L_FPL, used by the model M. *)
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax.

Lemma sub_vl1 τv τc γ M v :
  vsubst1 (subst_cm (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl γ) M) v = subst_cm τv τc (scons v γ) M.
Proof. unfold vsubst1. asimpl. reflexivity. Qed.

Lemma sub_vl2 τv τc γ M v w :
  vsubst2 (subst_cm (up_vl_vty (up_vl_vty τv)) (up_vl_cty (up_vl_cty τc)) (up_vl_vl (up_vl_vl γ)) M) v w =
  subst_cm τv τc (scons w (scons v γ)) M.
Proof. unfold vsubst2. asimpl. reflexivity. Qed.

Lemma sub_tyV τv τc γ M A :
  tsubstV (subst_cm (up_vty_vty τv) (up_vty_cty τc) (up_vty_vl γ) M) A = subst_cm (scons A τv) τc γ M.
Proof. unfold tsubstV. asimpl. reflexivity. Qed.

Lemma sub_tyC τv τc γ M B :
  tsubstC (subst_cm (up_cty_vty τv) (up_cty_cty τc) (up_cty_vl γ) M) B = subst_cm τv (scons B τc) γ M.
Proof. unfold tsubstC. asimpl. reflexivity. Qed.
