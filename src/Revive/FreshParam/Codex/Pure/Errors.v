(* The payload of halt is observed only when execution terminates. Erasing
   all such payloads preserves and reflects every occurrence of error. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
Import ListNotations.

Fixpoint forgetV V :=
  match V with
  | var_vl i => var_vl i | VTru => VTru | VFls => VFls | VName i => VName i
  | VPair u v => VPair (forgetV u) (forgetV v) | VThunk m => VThunk (forgetC m)
  | VInj s v => VInj (forgetV s) (forgetV v) end
with forgetC M :=
  match M with
  | Force v => Force (forgetV v) | Lam A m => Lam A (forgetC m)
  | App m v => App (forgetC m) (forgetV v)
  | TLamV m => TLamV (forgetC m) | TAppV m A => TAppV (forgetC m) A
  | TLamC m => TLamC (forgetC m) | TAppC m A => TAppC (forgetC m) A
  | RecB v m n => RecB (forgetV v) (forgetC m) (forgetC n)
  | RecProd v m => RecProd (forgetV v) (forgetC m)
  | Halt _ => Halt VTru | Err => Err | Fix B m => Fix B (forgetC m)
  | New A m => New A (forgetC m)
  | RecOSum s v m n => RecOSum (forgetV s) (forgetV v) (forgetC m) (forgetC n) end.
Lemma forget_ren :
  (forall v a b c, forgetV (ren_vl a b c v) = ren_vl a b c (forgetV v)) /\
  (forall m a b c, forgetC (ren_cm a b c m) = ren_cm a b c (forgetC m)).
Proof. apply atom_ind; cbn; intros; f_equal; auto. Qed.
Definition compatible (s t : nat -> vl) := forall i, forgetV (s i) = t i.
Lemma comp_vl s t : compatible s t -> compatible (up_vl_vl s) (up_vl_vl t).
Proof. intros H [|i]; [reflexivity|]. unfold up_vl_vl,funcomp; cbn. rewrite (proj1 forget_ren), H. reflexivity. Qed.
Lemma comp_vty s t : compatible s t -> compatible (up_vty_vl s) (up_vty_vl t).
Proof. intros H i. unfold up_vty_vl,funcomp; cbn. rewrite (proj1 forget_ren), H. reflexivity. Qed.
Lemma comp_cty s t : compatible s t -> compatible (up_cty_vl s) (up_cty_vl t).
Proof. intros H i. unfold up_cty_vl,funcomp; cbn. rewrite (proj1 forget_ren), H. reflexivity. Qed.
Lemma forget_sub :
  (forall v a b s t, compatible s t -> forgetV (subst_vl a b s v) = subst_vl a b t (forgetV v)) /\
  (forall m a b s t, compatible s t -> forgetC (subst_cm a b s m) = subst_cm a b t (forgetC m)).
Proof. apply atom_ind; cbn; intros; f_equal; eauto using comp_vl,comp_vty,comp_cty. Qed.
Lemma forget_vsub m v : forgetC (vsubst1 m v) = vsubst1 (forgetC m) (forgetV v).
Proof. apply (proj2 forget_sub); intros [|i]; reflexivity. Qed.
Lemma forget_vsub2 m v w : forgetC (vsubst2 m v w) = vsubst2 (forgetC m) (forgetV v) (forgetV w).
Proof. apply (proj2 forget_sub); intros [|[|i]]; reflexivity. Qed.
Lemma forget_tsubV m A : forgetC (tsubstV m A) = tsubstV (forgetC m) A.
Proof. apply (proj2 forget_sub); intro i; reflexivity. Qed.
Lemma forget_tsubC m B : forgetC (tsubstC m B) = tsubstC (forgetC m) B.
Proof. apply (proj2 forget_sub); intro i; reflexivity. Qed.
Lemma forget_step L m K n : ⟨L ∣ m⟩ ↦ ⟨K ∣ n⟩ -> ⟨L ∣ forgetC m⟩ ↦ ⟨K ∣ forgetC n⟩.
Proof.
  induction 1; cbn; rewrite ?forget_vsub,?forget_vsub2,?forget_tsubV,?forget_tsubC; constructor; assumption.
Qed.
Lemma forget_ready m : ready (forgetC m) = ready m.
Proof.
  induction m; cbn [ready forgetC]; try reflexivity;
    try solve [f_equal; [destruct m;reflexivity|assumption]];
    repeat match goal with v : vl |- context[match forgetV ?v with _ => _ end] => destruct v; cbn end; reflexivity.
Qed.
Lemma forget_steps L m K n : ⟨L ∣ m⟩ ↦* ⟨K ∣ n⟩ -> ⟨L ∣ forgetC m⟩ ↦* ⟨K ∣ forgetC n⟩.
Proof. induction 1; eauto using steps, forget_step. Qed.
Lemma recover_steps L m K n : ⟨L ∣ m⟩ ↦* ⟨K ∣ n⟩ -> forall a, m = forgetC a -> exists b,
  ⟨L ∣ a⟩ ↦* ⟨K ∣ b⟩ /\ n = forgetC b.
Proof.
  induction 1; intros a ->; [exists a;split; constructor|].
  pose proof (step_ready _ _ _ _ H) as Hr. rewrite forget_ready in Hr.
  destruct (ready_step Σ a Hr) as (J & b & Hs).
  destruct (step_det _ _ _ _ H _ _ (forget_step _ _ _ _ Hs)) as [-> ->].
  destruct (IHsteps b eq_refl) as (c & Hc & E). exists c; split; [econstructor;eassumption|assumption].
Qed.
Lemma same_errors m : errs m <-> errs (forgetC m).
Proof.
  split; intros (L & H).
  - exists L; exact (forget_steps _ _ _ _ H).
  - destruct (recover_steps _ _ _ _ H m eq_refl) as (q & Hq & E).
    destruct q; try discriminate; exists L; exact Hq.
Qed.
Scheme cc_focus := Induction for cctx Sort Prop with vc_focus := Induction for vctx Sort Prop.
Combined Scheme focus_ind from cc_focus,vc_focus.
Lemma forget_context p q : forgetC p = forgetC q ->
  (forall C, forgetC (cplug C p) = forgetC (cplug C q)) /\
  (forall V, forgetV (vplug V p) = forgetV (vplug V q)).
Proof. intro E. apply focus_ind; cbn; intros; congruence. Qed.
Theorem error_in_context C p q : forgetC p = forgetC q -> errs (cplug C p) <-> errs (cplug C q).
Proof. intro E. rewrite (same_errors (cplug C p)), (same_errors (cplug C q)), (proj1 (forget_context p q E) C). reflexivity. Qed.
Print Assumptions error_in_context.
