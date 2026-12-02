(* Abstract and reopen the variables on a context's path. Each eta
   elimination weakens the operator into one binder and applies it to zero.
   The beta retraction holds for open, even untyped raw syntax. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Bridge Require Import RealizerTest Stacks WrapperSubst NativeAlgebra Hoist.
Import ListNotations.

Fixpoint closeV n m := match n with 0=>m | S k=>TLamV (closeV k m) end.
Fixpoint closeC n m := match n with 0=>m | S k=>TLamC (closeC k m) end.
Fixpoint allV n B := match n with 0=>B | S k=>TAllV (allV k B) end.
Fixpoint allC n B := match n with 0=>B | S k=>TAllC (allC k B) end.
Definition atV m := TAppV (ren_cm unscoped.shift id id m) (var_vty 0).
Definition atC m := TAppC (ren_cm id unscoped.shift id m) (var_cty 0).
Definition atArg m := App (ren_cm id id unscoped.shift m) (var_vl 0).
Fixpoint openV n m := match n with 0=>m |S k=> openV k (atV m) end.
Fixpoint openC n m := match n with 0=>m |S k=> openC k (atC m) end.
Fixpoint apply_args (Γ : list vty) m := match Γ with []=>m | _::Γ' => atArg (apply_args Γ' m) end.
Definition package n c Γ M := closeV n (closeC c (RealizerTest.abstract Γ M)).
Definition package_type n c Γ B := allV n (allC c (abstract_type Γ B)).
Definition reopen n c Γ v := apply_args Γ (openC c (openV n (Force v))).

Lemma pure_subst a b g m n : pure_steps m n -> pure_steps (subst_cm a b g m) (subst_cm a b g n).
Proof.
 induction 1 as [|m n q Hs _ IH];[constructor|]. econstructor;[|exact IH].
 intro L. destruct (step_instance a b g _ _ _ _ (Hs L) L eq_refl) as (R & Hlen & HR).
 assert (HS : steps L (subst_cm a b g m) R (subst_cm a b g n)) by (econstructor;[exact HR|constructor]).
 destruct (steps_grow_by _ _ _ _ HS) as (T & ->).
 rewrite length_app in Hlen. destruct T as [|t T];[now rewrite app_nil_r in HR|cbn in Hlen;lia].
Qed.
Lemma pure_ren a b g m n : pure_steps m n -> pure_steps (ren_cm a b g m) (ren_cm a b g n).
Proof. rewrite !rinstInst'_cm. apply pure_subst. Qed.
Lemma atV_steps m n : pure_steps m n -> pure_steps (atV m) (atV n).
Proof. intros H. apply (run_pure [TAppVCtx (var_vty 0)]),pure_ren,H. Qed.
Lemma atC_steps m n : pure_steps m n -> pure_steps (atC m) (atC n).
Proof. intros H. apply (run_pure [TAppCCtx (var_cty 0)]),pure_ren,H. Qed.
Lemma atArg_steps m n : pure_steps m n -> pure_steps (atArg m) (atArg n).
Proof. intros H. apply (run_pure [AppCtx (var_vl 0)]),pure_ren,H. Qed.
Lemma openV_steps n m p : pure_steps m p -> pure_steps (openV n m) (openV n p).
Proof. revert m p;induction n;intros;[assumption|apply IHn,atV_steps;assumption]. Qed.
Lemma openC_steps n m p : pure_steps m p -> pure_steps (openC n m) (openC n p).
Proof. revert m p;induction n;intros;[assumption|apply IHn,atC_steps;assumption]. Qed.
Lemma args_steps Γ m p : pure_steps m p -> pure_steps (apply_args Γ m) (apply_args Γ p).
Proof. induction Γ;intros;[assumption|apply atArg_steps,IHΓ;assumption]. Qed.

Lemma betaV m : pure_steps (atV (TLamV m)) m.
Proof. econstructor;[intros;apply S_BetaV|]. unfold tsubstV. rewrite renSubst_cm.
 replace (subst_cm _ _ _ m) with m by (symmetry;apply idSubst_cm;intros [|i];reflexivity). constructor. Qed.
Lemma betaC m : pure_steps (atC (TLamC m)) m.
Proof. econstructor;[intros;apply S_BetaC|]. unfold tsubstC. rewrite renSubst_cm.
 replace (subst_cm _ _ _ m) with m by (symmetry;apply idSubst_cm;intros [|i];reflexivity). constructor. Qed.
Lemma betaArg A m : pure_steps (atArg (Lam A m)) m.
Proof. econstructor;[intros;apply S_Beta|]. unfold vsubst1. rewrite renSubst_cm.
 replace (subst_cm _ _ _ m) with m by (symmetry;apply idSubst_cm;intros [|i];reflexivity). constructor. Qed.
Lemma openedV n m : pure_steps (openV n (closeV n m)) m.
Proof. induction n;[constructor|]. cbn. eapply pure_comp;[apply openV_steps,betaV|exact IHn]. Qed.
Lemma openedC n m : pure_steps (openC n (closeC n m)) m.
Proof. induction n;[constructor|]. cbn. eapply pure_comp;[apply openC_steps,betaC|exact IHn]. Qed.
Lemma opened_term Γ m : pure_steps (apply_args Γ (RealizerTest.abstract Γ m)) m.
Proof.
 revert m;induction Γ;intros;[constructor|]. cbn [apply_args RealizerTest.abstract].
 eapply pure_comp;[apply atArg_steps,IHΓ|apply betaArg].
Qed.
Theorem reopened n c Γ M : pure_steps (reopen n c Γ (VThunk (package n c Γ M))) M.
Proof.
 unfold reopen,package. eapply pure_comp;[apply args_steps,openC_steps,openV_steps; econstructor;[intros;apply S_Force|constructor]|].
 eapply pure_comp;[apply args_steps,openC_steps,openedV|]. eapply pure_comp;[apply args_steps,openedC|apply opened_term].
Qed.
Print Assumptions reopened.
