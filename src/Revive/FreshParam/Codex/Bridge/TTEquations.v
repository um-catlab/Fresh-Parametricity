(* Value-type beta and eta for the actual fresh translation, with unrestricted
   source kinds, interfaces, program variables and related substitutions. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate PLRules CtxEquiv.
From Revive.FreshParam.Codex.Ground Require Import Translation.
From Revive.FreshParam.Codex.Bridge Require Import TTOpen TTSound TTBoundary WrapperSubst.

Definition etaV M := TLamV (TAppV (ren_cm unscoped.shift id id M) (var_vty 0)).
Definition vtype ζ A := subst_vty (tv ζ) (WrapperSubst.tc ζ) A.

Lemma comp_tappV ζ M A :
  comp ζ (trc (TAppV M A)) = fresh_app (comp ζ (trc M)) (vtype ζ (trV A)).
Proof. unfold comp, vtype. apply subst_fresh_app. Qed.
Lemma comp_tsubV ζ M A :
  comp ζ (trc (tsubstV M A)) = comp (typeV ζ (vtype ζ (trV A))) (trc M).
Proof.
  rewrite tr_tsubV /comp /typeV /vtype /tsubstV /= substSubst_cm.
  apply ext_cm; intros [|n]; reflexivity.
Qed.
Lemma comp_tr_lamV ζ A n M :
  pure_steps (App (TAppV (comp ζ (trc (TLamV M))) A) (VName n))
             (comp (typeV ζ A) (trc M)).
Proof.
  econstructor; [intros; apply S_App,S_BetaV|]. rewrite tsubstV_lam.
  econstructor; [intros; apply S_Beta|]. rewrite subst_under_lamV.
  assert (∀ e v X, comp (push e v) (ren_cm id id unscoped.shift X) = comp e X) as Hdrop.
  { intros. unfold comp,push. cbn [tv WrapperSubst.tc val]. rewrite renSubst_cm. apply ext_cm; reflexivity. }
  rewrite Hdrop. constructor.
Qed.
Lemma test_etaV ζ A n M :
  pure_steps (App (TAppV (comp ζ (trc (etaV M))) A) (VName n)) (fresh_app (comp ζ (trc M)) A).
Proof.
  unfold etaV. eapply pure_comp; [apply comp_tr_lamV|]. rewrite comp_tappV (proj2 trt_ren).
  replace (comp (typeV ζ A) (ren_cm unscoped.shift id id (trc M))) with (comp ζ (trc M));
    [constructor|].
  unfold comp,typeV. cbn [tv WrapperSubst.tc val]. rewrite renSubst_cm. apply ext_cm; reflexivity.
Qed.

Section equations.
Context `{fplG Σ}.

Lemma q_etaV_r Γ B M N :
  qC false Γ (trc M) (trc N) (TAllV B) -∗ qC false Γ (trc M) (trc (etaV N)) (TAllV B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Hf".
  iEval (rewrite tC_allV_fresh) in "Hf". rewrite tC_allV_fresh.
  iIntros "!>" (A A' n m R). iApply TT_expand; [constructor|apply test_etaV|].
  iApply TT_new_right. iIntros "!>" (m'). rewrite fresh_step. iApply "Hf".
Qed.
Lemma q_etaV_l Γ B M N :
  qC false Γ (trc M) (trc N) (TAllV B) -∗ qC false Γ (trc (etaV M)) (trc N) (TAllV B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#G". iPoseProof ("H" with "G") as "Hf".
  iEval (rewrite tC_allV_fresh) in "Hf". rewrite tC_allV_fresh.
  iIntros "!>" (A A' n m R). iApply TT_expand; [apply test_etaV|constructor|].
  iApply TT_new_left. iIntros "!>" (n'). rewrite fresh_step. iApply "Hf".
Qed.
Lemma q_betaV_l Γ B M N A :
  qC false (shiftV Γ) (trc M) (trc N) B -∗
  qC false Γ (trc (TAppV (TLamV M) A)) (trc (tsubstV N A)) (vinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#G". rewrite comp_tappV comp_tsubV.
  rewrite /tC (TT_proper _ _ _ _ (kvinst false B A δ)).
  iApply TT_new_left. iIntros "!>" (n). rewrite fresh_step.
  iApply TT_expand; [apply comp_tr_lamV|constructor|]. iApply "H". iApply (G_shiftV with "G").
Qed.
Lemma q_betaV_r Γ B M N A :
  qC false (shiftV Γ) (trc M) (trc N) B -∗
  qC false Γ (trc (tsubstV M A)) (trc (TAppV (TLamV N) A)) (vinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#G". rewrite comp_tappV comp_tsubV.
  rewrite /tC (TT_proper _ _ _ _ (kvinst false B A δ)).
  iApply TT_new_right. iIntros "!>" (m). rewrite fresh_step.
  iApply TT_expand; [constructor|apply comp_tr_lamV|]. iApply "H". iApply (G_shiftV with "G").
Qed.
End equations.

Lemma etaV_typed Γ B M : Γ ⊢PLc M : TAllV B → Γ ⊢PLc etaV M : TAllV B.
Proof.
  intros HM. constructor. rewrite <- (vinst_ren_up B). constructor; [done|].
  apply (proj2 (typed_ren PL) _ _ _ _ HM unscoped.shift id id (shiftV Γ)).
  intros x. apply nth_error_map.
Qed.

Theorem wrapped_etaV Γ B M :
  Forall (fun A => plV A = true) Γ → plC B = true → Γ ⊢PLc M : TAllV B →
  map trV Γ ⊢FPL WG Γ (TAllV B) (trc M) ≅ WG Γ (TAllV B) (trc (etaV M)) : trC (TAllV B).
Proof.
  intros HG HB HM. apply wrapped_contextual; [exact HG|exact HB|exact HM|by apply etaV_typed| |].
  - intros. iApply q_etaV_r. iApply (proj2 translated_fundamental _ _ _ _ HM).
  - intros. iApply q_etaV_l. iApply (proj2 translated_fundamental _ _ _ _ HM).
Qed.

Theorem wrapped_betaV Γ B M A :
  Forall (fun X => plV X = true) Γ → plC (vinst B A) = true →
  shiftV Γ ⊢PLc M : B → plV A = true →
  map trV Γ ⊢FPL WG Γ (vinst B A) (trc (TAppV (TLamV M) A)) ≅
                 WG Γ (vinst B A) (trc (tsubstV M A)) : trC (vinst B A).
Proof.
  intros HG HB HM HA. apply wrapped_contextual; [exact HG|exact HB| | | |].
  - constructor; [done|]. constructor. exact HM.
  - apply (typed_tsubstV PL [] Γ M B A); assumption.
  - intros. iApply q_betaV_l. iApply (proj2 translated_fundamental _ _ _ _ HM).
  - intros. iApply q_betaV_r. iApply (proj2 translated_fundamental _ _ _ _ HM).
Qed.

Print Assumptions wrapped_etaV.
Print Assumptions wrapped_betaV.
