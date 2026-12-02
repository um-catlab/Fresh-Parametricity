(* Simultaneous type and value substitutions accumulated while running a wrapper. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export Boundary.

Record closing := Close { tv : nat → vty; tc : nat → cty; val : nat → vl }.
Definition value ζ v := subst_vl (tv ζ) (tc ζ) (val ζ) v.
Definition comp ζ M := subst_cm (tv ζ) (tc ζ) (val ζ) M.
Definition push ζ v := Close (tv ζ) (tc ζ) (scons v (val ζ)).
Definition typeV ζ A := Close (scons A (tv ζ)) (tc ζ) (val ζ).
Definition typeC ζ B := Close (tv ζ) (scons B (tc ζ)) (val ζ).

Lemma comp_sub1 ζ K V :
  comp ζ (vsubst1 K V) = comp (push ζ (value ζ V)) K.
Proof.
  unfold comp, push, value, vsubst1. cbn [tv tc val]. asimpl.
  apply ext_cm; first [reflexivity | intros [|n]; reflexivity].
Qed.

Definition pair_sub n :=
  match n with 0 => VPair (var_vl 1) (var_vl 0) | S i => var_vl (S (S (S (S i)))) end.
Lemma comp_pair ζ v w a b K :
  comp (push (push (push (push ζ v) w) a) b) (subst_cm var_vty var_cty pair_sub K) =
  comp (push ζ (VPair a b)) K.
Proof.
  unfold comp,push. cbn [tv tc val]. asimpl.
  apply ext_cm; first [reflexivity | intros [|n]; reflexivity].
Qed.

Lemma comp_arg ζ v w M :
  comp (push (push ζ v) w) (App (ren_cm id id (λ n, S (S n)) M) (var_vl 0)) =
  App (comp ζ M) w.
Proof.
  unfold comp,push. cbn [tv tc val subst_cm subst_vl]. f_equal. asimpl.
  apply ext_cm; intros n; reflexivity.
Qed.

Lemma comp_instC ζ A M :
  comp (typeC ζ A) (TAppC (ren_cm id unscoped.shift id M) (var_cty 0)) = TAppC (comp ζ M) A.
Proof.
  unfold comp,typeC. cbn [tv tc val subst_cm subst_cty]. f_equal. asimpl.
  apply ext_cm; intros n; reflexivity.
Qed.

Definition app_under M :=
  New (var_vty 0)
    (App (TAppV (ren_cm unscoped.shift id (λ n, S (S n)) M) (var_vty 0)) (var_vl 0)).
Lemma comp_instV ζ A v M :
  comp (push (typeV ζ A) v) (app_under M) = fresh_app (comp ζ M) A.
Proof.
  unfold comp,push,typeV,app_under,fresh_app. cbn [tv tc val subst_cm subst_cty subst_vty subst_vl].
  f_equal. f_equal. f_equal; last first.
  { cbn. unfold_ups. asimpl. reflexivity. }
  rewrite renSubst_cm substRen_cm. apply ext_cm; intros n; unfold_ups; cbn; reflexivity.
Qed.

Lemma subst_under_lamV ζ A n M :
  vsubst1 (tsubstV
    (subst_cm
      (up_vl_vty (up_vty_vty (tv ζ))) (up_vl_cty (up_vty_cty (tc ζ)))
      (up_vl_vl (up_vty_vl (val ζ))) M) A) (VName n) =
    comp (push (typeV ζ A) (VName n)) M.
Proof.
  unfold vsubst1, tsubstV, comp, push, typeV. cbn [tv tc val].
  rewrite !substSubst_cm. apply ext_cm; intros [|i]; unfold_ups; cbn; asimpl; reflexivity.
Qed.

Lemma pure_comp M N P : pure_steps M N → pure_steps N P → pure_steps M P.
Proof. intros H. induction H; intros; [done|]. econstructor; eauto. Qed.

