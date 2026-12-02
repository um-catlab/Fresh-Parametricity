(* One program uses the native, erased universal interface. The other uses
   the translated universal with a case argument. The argument name is free
   in the relation, independently of the relation chosen for the type. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Import TTCompat Boundary WrapperSubst.
Section simulation.
Context `{fplG Σ}.

Definition protected_abs m := TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift m)).
Lemma step_plain_abs ζ A M : pure_steps (TAppV (comp ζ (TLamV M)) A) (comp (typeV ζ A) M).
Proof. econstructor; [intros; apply S_BetaV|]. rewrite sub_tyV. constructor. Qed.
Lemma step_protected_abs ζ A m M :
 pure_steps (App (TAppV (comp ζ (protected_abs M)) A) (VName m)) (comp (typeV ζ A) M).
Proof.
 econstructor; [intros; apply S_App, S_BetaV|]. rewrite tsubstV_lam.
 econstructor; [intros; apply S_Beta|]. rewrite subst_under_lamV.
 replace (comp (push (typeV ζ A) (VName m)) (ren_cm id id unscoped.shift M)) with (comp (typeV ζ A) M).
 - constructor.
 - unfold comp,push. cbn [tv tc val]. rewrite renSubst_cm. apply ext_cm; reflexivity.
Qed.
Lemma left_abs Γ B M N : present_qC plain_left (shiftV Γ) M N B -∗
 present_qC plain_left Γ (TLamV M) (protected_abs N) (TAllV B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite tC_plain_left. iIntros "!>" (A A' m R).
 iApply (TT_expand _ _ _ _ _ (step_plain_abs ζ A M) (step_protected_abs ξ A' m N)).
 iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma right_abs Γ B M N : present_qC plain_right (shiftV Γ) M N B -∗
 present_qC plain_right Γ (protected_abs M) (TLamV N) (TAllV B).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite tC_plain_right. iIntros "!>" (A A' n R).
 iApply (TT_expand _ _ _ _ _ (step_protected_abs ζ A n M) (step_plain_abs ξ A' N)).
 iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma left_inst Γ B M N A : present_qC plain_left Γ M N (TAllV B) -∗
 present_qC plain_left Γ (TAppV M A) (fresh_app N (trV A)) (vinst B A).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
 iEval (rewrite tC_plain_left) in "Hf".
 rewrite /presentC (TT_proper _ _ _ _ (present_kvinst plain_left B A δ)). unfold comp. rewrite subst_fresh_app.
 iApply TT_new_right. iIntros "!>" (m). rewrite fresh_step. iApply "Hf".
Qed.
Lemma right_inst Γ B M N A : present_qC plain_right Γ M N (TAllV B) -∗
 present_qC plain_right Γ (fresh_app M (trV A)) (TAppV N A) (vinst B A).
Proof.
 iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
 iEval (rewrite tC_plain_right) in "Hf".
 rewrite /presentC (TT_proper _ _ _ _ (present_kvinst plain_right B A δ)). unfold comp. rewrite subst_fresh_app.
 iApply TT_new_left. iIntros "!>" (n). rewrite fresh_step. iApply "Hf".
Qed.

Theorem raw_translated :
 (∀ S Γ V A, PL ∣ S ∣ Γ ⊢v V : A → (⊢ present_qV plain_left Γ V (trv V) A) ∧ (⊢ present_qV plain_right Γ (trv V) V A)) ∧
 (∀ S Γ M B, PL ∣ S ∣ Γ ⊢c M : B → (⊢ present_qC plain_left Γ M (trc M) B) ∧ (⊢ present_qC plain_right Γ (trc M) M B)).
Proof.
 apply (typed_ind PL); intros; try discriminate; cbn [trv trc];
 repeat match goal with H : _ ∧ _ |- _ => destruct H end.
 - split; iApply present_q_var; done.
 - split; iApply present_q_true.
 - split; iApply present_q_false.
 - split; iApply present_q_pair; done.
 - split; iApply present_q_thunk; done.
 - split; iApply present_q_force; done.
 - split; iApply present_q_lam; done.
 - split; iApply present_q_app; done.
 - split; [iApply left_abs|iApply right_abs]; done.
 - split; [iApply left_inst|iApply right_inst]; done.
 - split; iApply present_q_tlamC; done.
 - split; iApply present_q_tappC; done.
 - split; iApply present_q_recB; done.
 - split; iApply present_q_recPair; done.
 - split; iApply present_q_halt; done.
 - split; iApply present_q_err.
 - split; iApply present_q_fix; done.
Qed.
End simulation.
Print Assumptions raw_translated.
