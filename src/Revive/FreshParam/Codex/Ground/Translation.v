(* Structural substitution for the current translation. Adapted from the
   frozen TrSubst.v, replacing its binary-logic dependency by Translate. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Translate.
Import ListNotations.

Scheme vl_ind' := Induction for vl Sort Prop
  with cm_ind' := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind from vl_ind', cm_ind'.

Lemma trt_ren :
  (forall V ξv ξc ξx, trv (ren_vl ξv ξc ξx V) = ren_vl ξv ξc ξx (trv V)) /\
  (forall M ξv ξc ξx, trc (ren_cm ξv ξc ξx M) = ren_cm ξv ξc ξx (trc M)).
Proof.
  apply vl_cm_ind; intros; cbn [trv trc ren_vl ren_cm]; rewrite ?(proj1 tr_ren), ?(proj2 tr_ren);
    rewrite ?H, ?H0, ?H1, ?H2; try reflexivity.
  - (* TLamV *) cbn [ren_cm ren_vty]. f_equal. f_equal. rewrite !renRen_cm. apply extRen_cm; reflexivity.
  - (* TAppV *) cbn [ren_cm ren_vl ren_vty]. f_equal. f_equal. f_equal. rewrite !renRen_cm. apply extRen_cm; reflexivity.
Qed.

Ltac trpw := intros [|?]; cbn; unfold funcomp, up_vl_vty, up_vl_cty, up_vl_vl, up_vty_vty, up_vty_cty, up_vty_vl,
  up_cty_vty, up_cty_cty, up_cty_vl, var_zero, shift; cbn;
  rewrite ?(proj1 tr_ren), ?(proj2 tr_ren), ?(proj1 trt_ren); try reflexivity;
  unfold funcomp; rewrite ?(proj1 tr_ren), ?(proj2 tr_ren), ?(proj1 trt_ren); try reflexivity;
  rewrite ?renRen_vl, ?renRen_vty, ?renRen_cty; rewrite ?rinstInst'_vl, ?rinstInst'_vty, ?rinstInst'_cty;
  repeat rewrite substSubst_vl; repeat rewrite substSubst_vty; repeat rewrite substSubst_cty;
  try (first [ apply ext_vl | apply ext_vty | apply ext_cty ]; intros ?; cbn; unfold funcomp; reflexivity).

Lemma trt_subst :
  (forall V τv τc σ, trv (subst_vl τv τc σ V) = subst_vl (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trv V)) /\
  (forall M τv τc σ, trc (subst_cm τv τc σ M) = subst_cm (funcomp trV τv) (funcomp trC τc) (funcomp trv σ) (trc M)).
Proof.
  apply vl_cm_ind; intros; cbn [trv trc subst_vl subst_cm]; rewrite ?(proj1 tr_subst), ?(proj2 tr_subst);
    rewrite ?H, ?H0, ?H1, ?H2; try reflexivity.
  all: repeat (lazymatch goal with
               | |- subst_cm _ _ _ _ = _ => fail | |- ren_cm _ _ _ _ = _ => fail
               | |- subst_vty _ _ _ = _ => fail | |- @eq vl _ _ => fail
               | _ => f_equal end).
  all: try reflexivity.
  all: rewrite ?rinstInst'_cm; repeat rewrite substSubst_cm; repeat rewrite renSubst_cm;
       first [apply ext_cm | apply ext_vty]; trpw.
  all: try (symmetry; first [apply idSubst_vty | apply idSubst_cty | apply idSubst_vl]; intros; reflexivity).
  all: f_equal; match goal with n : nat |- _ => destruct n end; cbn; rewrite ?(proj1 trt_ren); reflexivity.
Qed.

Lemma tr_vsub1 M v : trc (vsubst1 M v) = vsubst1 (trc M) (trv v).
Proof. unfold vsubst1. rewrite (proj2 trt_subst). apply ext_cm; intros [|n]; reflexivity. Qed.
Lemma tr_vsub2 M v w : trc (vsubst2 M v w) = vsubst2 (trc M) (trv v) (trv w).
Proof. unfold vsubst2. rewrite (proj2 trt_subst). apply ext_cm; try (intros n; reflexivity). intros [|[|n]]; reflexivity. Qed.
Lemma tr_tsubV M A : trc (tsubstV M A) = tsubstV (trc M) (trV A).
Proof. unfold tsubstV. rewrite (proj2 trt_subst). apply ext_cm; intros [|n]; reflexivity. Qed.
Lemma tr_tsubC M B : trc (tsubstC M B) = tsubstC (trc M) (trC B).
Proof. unfold tsubstC. rewrite (proj2 trt_subst). apply ext_cm; intros [|n]; reflexivity. Qed.
