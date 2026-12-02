(* A value-type application can allocate before its operator takes a step.
   A residual records exactly these pending applications. The stored name
   will meet a translated abstraction whose case parameter is unused. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.Codex.Ground Require Export Translation.
From Revive.FreshParam Require Import OblTests.
Import ListNotations.

Inductive residual : cm -> cm -> Prop :=
| code M : residual M (trc M)
| arg M P v : residual M P -> residual (App M v) (App P (trv v))
| comp_arg M P B : residual M P -> residual (TAppC M B) (TAppC P (trC B))
| case_arg M P A n : residual M P ->
    residual (TAppV M A) (App (TAppV P (trV A)) (VName n)).

(* Counts only actual target steps. Each source step will cost at least one. *)
Inductive path : nat -> list vty -> cm -> list vty -> cm -> Prop :=
| path0 L M : path 0 L M L M
| pathS k L M L1 M1 L2 M2 :
    step L M L1 M1 -> path k L1 M1 L2 M2 -> path (S k) L M L2 M2.

Lemma path_cat k L M L1 M1 j L2 M2 :
  path k L M L1 M1 -> path j L1 M1 L2 M2 -> path (k+j) L M L2 M2.
Proof. induction 1; cbn; intros Hnext; eauto using path. Qed.

Lemma path_ctx f (H : forall L M L' M', step L M L' M' -> step L (f M) L' (f M')) k L M L' M' :
  path k L M L' M' -> path k L (f M) L' (f M').
Proof. induction 1; eauto using path. Qed.

Definition advances L M L' M' := exists k, path (S k) L M L' M'.
Lemma advance1 L M L' M' : step L M L' M' -> advances L M L' M'.
Proof. intros H. exists 0. econstructor; [exact H|constructor]. Qed.

Lemma prefix_advance k L M L1 M1 L2 M2 :
  path k L M L1 M1 -> advances L1 M1 L2 M2 -> advances L M L2 M2.
Proof. intros Hp [j Hq]. exists (k+j). replace (S (k+j)) with (k+S j) by lia. eapply path_cat; eassumption. Qed.

Lemma advance_ctx f (H : forall L M L' M', step L M L' M' -> step L (f M) L' (f M')) L M L' M' :
  advances L M L' M' -> advances L (f M) L' (f M').
Proof. intros [k Hk]. exists k. eapply path_ctx; eassumption. Qed.

Lemma drop_shift M v : vsubst1 (ren_cm id id shift M) v = M.
Proof. unfold vsubst1. rewrite renSubst_cm. apply idSubst_cm; reflexivity. Qed.

Lemma prepare M A P L : residual (TAppV M A) P ->
  exists k L' Q n, path k L P L' (App (TAppV Q (trV A)) (VName n)) /\ residual M Q.
Proof.
  intros HR. inversion HR; subst.
  - exists 1, (L ++ [trV A]), (trc M), (length L). split; [|constructor].
    econstructor; [apply S_New|]. cbn [vsubst1 subst_cm subst_vl].
    change (path 0 (L ++ [trV A]) (App (TAppV (vsubst1 (ren_cm id id shift (trc M)) (VName (length L)))
                                (subst_vty var_vty var_cty (trV A))) (VName (length L))) (L ++ [trV A]) (App (TAppV (trc M) (trV A)) (VName (length L)))).
    rewrite drop_shift, subst_id_vty. constructor.
  - eexists 0, L, _, _. split; [constructor|assumption].
Qed.

Lemma beta_fresh M A n L :
  advances L (App (TAppV (trc (TLamV M)) (trV A)) (VName n)) L (trc (tsubstV M A)).
Proof.
  exists 1. econstructor; [apply S_App, S_BetaV|]. econstructor; [apply S_Beta|].
  rewrite tr_tsubV. unfold vsubst1, tsubstV. cbn [trc subst_cm].
  rewrite renSubst_cm, substSubst_cm.
  replace (subst_cm _ _ _ (trc M)) with (tsubstV (trc M) (trV A)).
  - constructor.
  - unfold tsubstV. apply ext_cm; intros [|i]; unfold funcomp; cbn; asimpl; reflexivity.
Qed.

Lemma arg_inv M v P : residual (App M v) P ->
  exists Q, P = App Q (trv v) /\ residual M Q.
Proof. inversion 1; subst. all: eexists; split; [reflexivity|eauto using residual]. Qed.

Lemma comp_arg_inv M B P : residual (TAppC M B) P ->
  exists Q, P = TAppC Q (trC B) /\ residual M Q.
Proof. inversion 1; subst. all: eexists; split; [reflexivity|eauto using residual]. Qed.

Theorem simulate_open_step S0 M S1 N : step S0 M S1 N ->
  forall Γ B, PL ∣ S0 ∣ Γ ⊢c M : B -> forall P L, residual M P ->
  exists L' Q, advances L P L' Q /\ residual N Q.
Proof.
  induction 1; intros Γ C HT P L Hr;
    try solve [inversion HT; discriminate].
  - inversion Hr; subst. exists L, (trc M). split; [apply advance1, S_Force|constructor].
  - inversion Hr; subst; try match goal with h : residual (Lam _ _) _ |- _ => inversion h; subst end;
      exists L, (trc (vsubst1 M V)); split; try constructor; rewrite tr_vsub1; apply advance1, S_Beta.
  - destruct (prepare _ _ _ L Hr) as (k & L' & Q & n & Hk & HQ).
    inversion HQ; subst. exists L', (trc (tsubstV M A)). split; [eapply prefix_advance; [exact Hk|apply beta_fresh]|constructor].
  - inversion Hr; subst; try match goal with h : residual (TLamC _) _ |- _ => inversion h; subst end;
      exists L, (trc (tsubstC M B)); split; try constructor; rewrite tr_tsubC; apply advance1, S_BetaC.
  - inversion Hr; subst. exists L, (trc M). split; [apply advance1, S_RecTrue|constructor].
  - inversion Hr; subst. exists L, (trc N). split; [apply advance1, S_RecFalse|constructor].
  - inversion Hr; subst. exists L, (trc (vsubst2 M V W)). split; [rewrite tr_vsub2; apply advance1, S_RecProd|constructor].
  - inversion Hr; subst. exists L, (trc (vsubst1 M (VThunk (Fix B M)))). split; [rewrite tr_vsub1; apply advance1, S_Fix|constructor].
  - inversion HT; subst. destruct (arg_inv _ _ _ Hr) as (P0 & -> & HR).
    match goal with h : PL ∣ _ ∣ _ ⊢c M : _ |- _ => destruct (IHstep _ _ h _ L HR) as (L' & Q & Hq & HQ) end.
    exists L', (App Q (trv V)). split; [|eauto using residual].
    eapply (advance_ctx (fun X => App X (trv V))); [intros; apply S_App; assumption | exact Hq].
  - inversion HT; subst. destruct (prepare _ _ _ L Hr) as (k & L1 & Q & n & Hk & HQ).
    match goal with h : PL ∣ _ ∣ _ ⊢c M : _ |- _ => destruct (IHstep _ _ h _ L1 HQ) as (L2 & Q' & Hq & HQ') end.
    exists L2, (App (TAppV Q' (trV A)) (VName n)). split; [|constructor; assumption].
    eapply prefix_advance; [exact Hk|]. eapply (advance_ctx (fun X => App (TAppV X (trV A)) (VName n))); [intros; apply S_App, S_AppV; assumption|exact Hq].
  - inversion HT; subst. destruct (comp_arg_inv _ _ _ Hr) as (P0 & -> & HR).
    match goal with h : PL ∣ _ ∣ _ ⊢c M : _ |- _ => destruct (IHstep _ _ h _ L HR) as (L' & Q & Hq & HQ) end.
    exists L', (TAppC Q (trC B)). split; [|eauto using residual].
    eapply (advance_ctx (fun X => TAppC X (trC B))); [intros; apply S_AppC; assumption | exact Hq].
  - destruct (arg_inv _ _ _ Hr) as (Q & -> & HQ). inversion HQ; subst.
    exists L, Err; split; [apply advance1, S_ErrApp|exact (code Err)].
  - destruct (prepare _ _ _ L Hr) as (k & L' & Q & n & Hk & HQ). inversion HQ; subst.
    exists L', Err. split; [|exact (code Err)]. eapply prefix_advance; [exact Hk|].
    exists 1. econstructor; [apply S_App, S_ErrAppV|]. econstructor; [apply S_ErrApp|constructor].
  - destruct (comp_arg_inv _ _ _ Hr) as (Q & -> & HQ). inversion HQ; subst.
    exists L, Err; split; [apply advance1, S_ErrAppC|exact (code Err)].
Qed.

Theorem simulate_step S0 M S1 N : step S0 M S1 N ->
  forall B, PL ∣ S0 ∣ [] ⊢c M : B -> forall P L, residual M P ->
  exists L' Q, advances L P L' Q /\ residual N Q.
Proof. intros H B. exact (simulate_open_step _ _ _ _ H [] B). Qed.
