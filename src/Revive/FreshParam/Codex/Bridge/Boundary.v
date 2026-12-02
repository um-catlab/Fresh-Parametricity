(* Both sides of the boundary support the same introduction/elimination
   interface once their value-universal elimination allocates a private name.
   [true] denotes the target logical relation, [false] the extensional one. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export Extensional.

Section boundary.
Context `{fplG Σ}.
Definition rv (native : bool) A δ p : iProp Σ :=
  if native then iV (trV A) δ p else Jv A δ p.
Definition rc (native : bool) B δ M N : iProp Σ :=
  if native then (□ E (iC (trC B) δ) M N)%I else Jc B δ M N.
Global Instance rv_persist d A δ p : Persistent (rv d A δ p).
Proof. destruct d; apply _. Qed.
Global Instance rc_persist d B δ M N : Persistent (rc d B δ M N).
Proof. destruct d; apply _. Qed.

Lemma rc_expand d B δ M N M' N' :
  pure_steps M M' → pure_steps N N' → rc d B δ M' N' ⊢ rc d B δ M N.
Proof.
  intros Hl Hr. destruct d; last apply (J_expand _ _ _ _ _ _ Hl Hr).
  iIntros "#H !>". iApply (E_expand _ _ _ _ _ Hl Hr with "H").
Qed.

Lemma rc_app d A B δ M N v w :
  rc d (TArr A B) δ M N -∗ rv d A δ (v,w) -∗ rc d B δ (App M v) (App N w).
Proof.
  destruct d; cbn [rc rv trC].
  - iIntros "#H #Hv !>". iApply (E_app_rel with "H Hv").
  - rewrite J_arr. iIntros "#H #Hv". iApply ("H" with "Hv").
Qed.

Lemma rc_lam d A B δ A1 A2 M N :
  □ (∀ v w, rv d A δ (v,w) -∗ rc d B δ (vsubst1 M v) (vsubst1 N w)) -∗
  rc d (TArr A B) δ (Lam A1 M) (Lam A2 N).
Proof.
  destruct d; cbn [rc rv trC].
  - iIntros "#H !>". iApply (E_term _ (TVLam _ _) (TVLam _ _)).
    iExists _,_,_,_. iSplit; [done|]. iIntros "!>" (v w) "#Hvw". iApply ("H" with "Hvw").
  - rewrite J_arr. iIntros "#H !>" (v w) "#Hvw".
    iApply (J_expand _ _ _ _ (vsubst1 M v) (vsubst1 N w)); [econstructor; [intros; constructor|constructor]..|].
    iApply ("H" with "Hvw").
Qed.

Lemma rc_fresh d B δ M N A A' (R : VR) :
  rc d (TAllV B) δ M N -∗ rc d B (iconsV R δ) (fresh_app M A) (fresh_app N A').
Proof.
  destruct d; cbn [rc trC].
  - iIntros "#H !>". iApply (E_fresh_app with "H").
  - rewrite J_allV. iIntros "#H". iApply (J_new _ _ R).
    iIntros "!>" (n m) "#Hnm". rewrite !fresh_step. iApply ("H" with "Hnm").
Qed.

Lemma tsubstV_lam A A' M : tsubstV (Lam A M) A' =
  Lam (subst_vty (scons A' var_vty) var_cty A) (tsubstV M A').
Proof.
  unfold tsubstV. cbn. f_equal. apply ext_cm;
    intros n; unfold_ups; destruct n; cbn; asimpl; reflexivity.
Qed.

Lemma rc_tlamV d B δ A1 A2 M N :
  □ (∀ A A' n m (R : VR), rc d B (iconsV R δ)
    (vsubst1 (tsubstV M A) (VName n)) (vsubst1 (tsubstV N A') (VName m))) -∗
  rc d (TAllV B) δ (TLamV (Lam A1 M)) (TLamV (Lam A2 N)).
Proof.
  destruct d; cbn [rc trC].
  - iIntros "#H !>". iApply (E_term _ (TVTLamV _) (TVTLamV _)).
    iExists _,_. iSplit; [done|]. iIntros "!>" (A A' R).
    rewrite !tsubstV_lam. iApply (E_term _ (TVLam _ _) (TVLam _ _)). iExists _,_,_,_. iSplit; [done|].
    iIntros "!>" (v w). iDestruct 1 as (n m Eq) "#Hnm". injection Eq as -> ->.
    iApply "H".
  - rewrite J_allV. iIntros "#H !>" (A A' n m R Q) "#Hnm".
    iApply (J_expand _ _ _ _ (vsubst1 (tsubstV M A) (VName n))
      (vsubst1 (tsubstV N A') (VName m)));
      [econstructor; [intros; apply S_App, S_BetaV|]; rewrite tsubstV_lam; econstructor; [intros; apply S_Beta|constructor]..|].
    iApply "H".
Qed.

Lemma rc_tappC d B δ M N A A' (R : TR) :
  rc d (TAllC B) δ M N -∗ rc d B (iconsC R δ) (TAppC M A) (TAppC N A').
Proof.
  destruct d; cbn [rc trC]; last by rewrite J_allC; iIntros "#H"; iApply "H".
  iIntros "#H !>". iApply (E_bind_tappC with "H"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (K K') "[%Eq #Hk]". injection Eq as -> ->.
  iApply E_betaC_l. iNext. iApply E_steps_r; [intros; apply step1; constructor|]. iApply "Hk".
Qed.

Lemma rc_tlamC d B δ M N :
  □ (∀ A A' (R : TR), rc d B (iconsC R δ) (tsubstC M A) (tsubstC N A')) -∗
  rc d (TAllC B) δ (TLamC M) (TLamC N).
Proof.
  destruct d; cbn [rc trC].
  - iIntros "#H !>". iApply (E_term _ (TVTLamC _) (TVTLamC _)). iExists _,_. iSplit; [done|].
    iIntros "!>" (A A' R). iApply "H".
  - rewrite J_allC. iIntros "#H !>" (A A' R).
    iApply (J_expand _ _ _ _ (tsubstC M A) (tsubstC N A')); [econstructor; [intros; constructor|constructor]..|].
    iApply "H".
Qed.

Lemma rv_force d B δ v v' :
  rv d (TU B) δ (v,v') -∗ rc d B δ (Force v) (Force v').
Proof.
  destruct d; cbn [rv rc trV trC Jv].
  - iDestruct 1 as (M M' Eq) "#H". injection Eq as -> ->. iModIntro.
    iApply E_force_l. iNext. iApply E_steps_r; [intros; apply step1; constructor|done].
  - iDestruct 1 as (M M' Eq) "#H". injection Eq as -> ->.
    iApply (J_expand _ _ _ _ M M'); [econstructor; [intros; constructor|constructor]..|done].
Qed.

Lemma rv_thunk d B δ M N :
  rc d B δ M N -∗ rv d (TU B) δ (VThunk M, VThunk N).
Proof. destruct d; cbn [rc rv trV Jv]; iIntros "#H"; iExists _,_; iSplit; done. Qed.

End boundary.
