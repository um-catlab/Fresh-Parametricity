(* Introduction and elimination at the public/fresh boundary with arbitrary
   computation-stack relations at type variables. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export TTModel.
From Revive.FreshParam.Codex.Bridge Require Import Boundary WrapperSubst.

Lemma pure_beta A M v : pure_steps (App (Lam A M) v) (vsubst1 M v).
Proof. econstructor; [intros; apply S_Beta|constructor]. Qed.
Lemma pure_tbeta B M : pure_steps (TAppC (TLamC M) B) (tsubstC M B).
Proof. econstructor; [intros; apply S_BetaC|constructor]. Qed.
Lemma pure_force M : pure_steps (Force (VThunk M)) M.
Proof. econstructor; [intros; apply S_Force|constructor]. Qed.
Section boundary.
Context `{fplG Σ}.
Definition rv (d : bool) A δ := tV d (if d then trV A else A) δ.
Definition rc (d : bool) B δ := tC d (if d then trC B else B) δ.
Global Instance rv_persist d A δ p : Persistent (rv d A δ p).
Proof. apply _. Qed.
Global Instance rc_persist d B δ M N : Persistent (rc d B δ M N).
Proof. apply _. Qed.

Lemma rc_expand d B δ M N M' N' :
  pure_steps M M' → pure_steps N N' → rc d B δ M' N' ⊢ rc d B δ M N.
Proof. apply TT_expand. Qed.

Lemma rc_app d A B δ M N v w :
  rc d (TArr A B) δ M N -∗ rv d A δ (v,w) -∗ rc d B δ (App M v) (App N w).
Proof. destruct d; rewrite /rc /= tC_arr; iIntros "#H #Hv"; iApply ("H" with "Hv"). Qed.
Lemma rc_lam d A B δ A1 A2 M N :
  □ (∀ v w, rv d A δ (v,w) -∗ rc d B δ (vsubst1 M v) (vsubst1 N w)) -∗
  rc d (TArr A B) δ (Lam A1 M) (Lam A2 N).
Proof.
  destruct d; rewrite /rc /= tC_arr; iIntros "#H !>" (v w) "#Hvw";
    iApply (TT_expand _ _ _ (vsubst1 M v) (vsubst1 N w));
    first [apply pure_beta|iApply ("H" with "Hvw")].
Qed.

Lemma rc_fresh d B δ M N A A' (R : VR) :
  rc d (TAllV B) δ M N -∗ rc d B (kconsV R δ) (fresh_app M A) (fresh_app N A').
Proof.
  destruct d; rewrite /rc /=.
  - rewrite tC_allV_raw. iIntros "#H". iApply (TT_new _ (tV true (var_vty 0) (kconsV R δ))).
    iIntros "!>" (n m) "#Hnm". rewrite !fresh_step.
    iPoseProof ("H" $! A A' R) as "Hf". iEval (rewrite tC_arr) in "Hf".
    iApply "Hf". iExists n,m. iFrame "Hnm". done.
  - rewrite tC_allV_fresh. iIntros "#H". iApply (TT_new _ R).
    iIntros "!>" (n m) "#Hnm". rewrite !fresh_step. iApply "H".
Qed.

Lemma rc_tlamV d B δ A1 A2 M N :
  □ (∀ A A' n m (R : VR), rc d B (kconsV R δ)
    (vsubst1 (tsubstV M A) (VName n)) (vsubst1 (tsubstV N A') (VName m))) -∗
  rc d (TAllV B) δ (TLamV (Lam A1 M)) (TLamV (Lam A2 N)).
Proof.
  destruct d; rewrite /rc /=.
  - rewrite tC_allV_raw. iIntros "#H !>" (A A' R). rewrite tC_arr. iIntros "!>" (v w).
    iDestruct 1 as (n m Eq) "#Hnm". injection Eq as -> ->.
    iApply (TT_expand _ _ _ (vsubst1 (tsubstV M A) (VName n)) (vsubst1 (tsubstV N A') (VName m)));
      [econstructor; [intros; apply S_App,S_BetaV|]; rewrite tsubstV_lam; econstructor; [intros; apply S_Beta|constructor]..|iApply "H"].
  - rewrite tC_allV_fresh. iIntros "#H !>" (A A' n m R).
    iApply (TT_expand _ _ _ (vsubst1 (tsubstV M A) (VName n)) (vsubst1 (tsubstV N A') (VName m)));
      [econstructor; [intros; apply S_App,S_BetaV|]; rewrite tsubstV_lam; econstructor; [intros; apply S_Beta|constructor]..|iApply "H"].
Qed.
Lemma rc_tappC d B δ M N A A' (R : KR) :
  rc d (TAllC B) δ M N -∗ rc d B (kconsC R δ) (TAppC M A) (TAppC N A').
Proof. destruct d; rewrite /rc /= tC_allC; iIntros "#H"; iApply "H". Qed.
Lemma rc_tlamC d B δ M N :
  □ (∀ A A' (R : KR), rc d B (kconsC R δ) (tsubstC M A) (tsubstC N A')) -∗
  rc d (TAllC B) δ (TLamC M) (TLamC N).
Proof.
  destruct d; rewrite /rc /= tC_allC; iIntros "#H !>" (A A' R);
    iApply (TT_expand _ _ _ (tsubstC M A) (tsubstC N A')); first [apply pure_tbeta|iApply "H"].
Qed.
Lemma rv_force d B δ v w : rv d (TU B) δ (v,w) -∗ rc d B δ (Force v) (Force w).
Proof.
  destruct d; iDestruct 1 as (M N Eq) "#H"; injection Eq as -> ->;
    iApply (TT_expand _ _ _ M N); first [apply pure_force|done].
Qed.
Lemma rv_thunk d B δ M N :
  rc d B δ M N -∗ rv d (TU B) δ (VThunk M,VThunk N).
Proof. destruct d; iIntros "#H"; iExists _,_; iSplit; done. Qed.

End boundary.
