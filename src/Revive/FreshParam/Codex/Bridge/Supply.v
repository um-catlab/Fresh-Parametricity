(* Updating a hidden final supply is an algebra on computations. Arbitrary
   abstract computations in the present target cannot be given such an
   algebra by a polymorphic program. A single visible bit of supply suffices
   to separate the purported operation from all terms of its signature. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Import TTSound WrapperSubst.

Definition action_type := TAllC (TArr (TU (TArr TBool (var_cty 0))) (var_cty 0)).
Definition state_observation := TArr TBool TObs.
Definition handler (read : bool) :=
  Lam TBool (Lam TBool (Halt (if read then var_vl 0 else VFls))).
Definition use_action a b :=
  App (App (TAppC a state_observation) (VThunk (handler b))) VFls.

Lemma handler_false b v : pure_steps (App (App (handler b) v) VFls) (Halt VFls).
Proof.
  destruct b. all: econstructor; [intros; apply S_App,S_Beta|];
    econstructor; [intros; apply S_Beta|constructor].
Qed.

Section test.
Context `{fplG Σ}.
Definition empty_env : @kenv Σ := KEnv (λ _ _, False%I) (λ _ _, False%I).
Definition when_false (p : spine * spine) : iProp Σ :=
  ⌜p = ([AppCtx VFls],[AppCtx VFls])⌝%I.

Lemma test_handlers b c :
  ⊢ tV true (TU (TArr TBool (var_cty 0))) (kconsC when_false empty_env)
          (VThunk (handler b), VThunk (handler c)).
Proof.
  iExists _,_. iSplit; [done|].
  iAssert (tC true (TArr TBool (var_cty 0)) (kconsC when_false empty_env) (handler b) (handler c)) as "H"; last done.
  rewrite tC_arr. iIntros "!>" (v w) "_". iIntros "!>" (s t) "#Ht".
  iDestruct "Ht" as %Hst. injection Hst as -> ->. cbn [run].
  iApply (OE_expand _ _ _ _ (handler_false b v) (handler_false c w)).
  iApply (OE_term (TVHalt VFls) (TVHalt VFls)). right. eexists. eauto.
Qed.

Lemma action_respects a b c :
  FPL ∣ [] ∣ [] ⊢c a : action_type → ⊢ OE (use_action a b) (use_action a c).
Proof.
  intros Ha. iPoseProof (ttfund_c _ _ _ Ha) as "#H".
  iSpecialize ("H" $! empty_env (Close var_vty var_cty var_vl) (Close var_vty var_cty var_vl) with "[]").
  { iIntros "!>" ([|x] A HA); discriminate. }
  rewrite /comp /= !instId'_cm. unfold action_type.
  iEval (rewrite tC_allC) in "H". iSpecialize ("H" $! state_observation state_observation when_false).
  iEval (rewrite tC_arr) in "H". iSpecialize ("H" with "[]"); [iApply (test_handlers b c)|].
  iApply ("H" $! [AppCtx VFls] [AppCtx VFls]). done.
Qed.
End test.

Theorem no_uniform_action a :
  FPL ∣ [] ∣ [] ⊢c a : action_type →
  ¬ (halts (use_action a true) VTru ∧ halts (use_action a false) VFls).
Proof.
  intros Ha [Hv Hw]. pose proof (OE_outcome _ _ (λ Σ hg, @action_respects Σ hg a true false Ha)) as [H _].
  discriminate (halts_det _ _ _ (H _ Hv) Hw).
Qed.
Print Assumptions no_uniform_action.
