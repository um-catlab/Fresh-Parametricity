(* The translation and every variance-directed boundary can allocate, but
   their own code never opens a dynamic value. Native masking therefore
   leaves them unchanged while truncating a surrounding observer. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import Adapters.
From Revive.FreshParam.Codex.Operational.NoMatch Require Export Contexts.
Import ListNotations.

Definition fixedV (v : vl) := valrel native v v.
Definition fixedC (m : cm) := cmrel native m m.
Lemma fixed_ren a b g m : fixedC m -> fixedC (ren_cm a b g m).
Proof. intro H;exact (proj2 (renamed native) m m H a b g a b). Qed.
Lemma fixed_sub a b g m : fixedC m -> (forall i, fixedV (g i)) -> fixedC (subst_cm a b g m).
Proof. intros H E;exact (proj2 (substituted native) m m H a b g a b g E). Qed.
Lemma fixed_one m v : fixedC m -> fixedV v -> fixedC (vsubst1 m v).
Proof. apply sub_one. Qed.
Lemma fixed_new A m : fixedC m -> fixedC (New A m).
Proof. apply (rnew native A A). Qed.

Create HintDb fixed.
#[local] Hint Constructors valrel cmrel : fixed.
#[local] Hint Resolve fixed_ren fixed_one fixed_new : fixed.

Lemma tr_fixed :
 (forall S G v A, PL ∣ S ∣ G ⊢v v:A -> fixedV (trv v)) /\
 (forall S G m B, PL ∣ S ∣ G ⊢c m:B -> fixedC (trc m)).
Proof. apply typed_ind;intros;try discriminate;cbn [trv trc]; unfold fixedC,fixedV in *; eauto 8 with fixed.
 - apply rtlv,rlam,fixed_ren,H.
 - apply fixed_new,rapp;[apply rtav,fixed_ren,H|constructor]. Qed.
Lemma packing k : fixedC k -> fixedC (subst_cm var_vty var_cty
   (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) k).
Proof. intros H;apply fixed_sub; [exact H|intros [|i];unfold fixedV;cbn;repeat constructor]. Qed.
Lemma adapt_fixed :
 (forall A s d v k, fixedV v -> fixedC k -> fixedC (adaptV s d A v k)) /\
 (forall B s d m, fixedC m -> fixedC (adaptC s d B m)).
Proof.
 apply vty_cty_ind;intros;cbn [adaptV adaptC].
 all: try solve [apply fixed_one;assumption|assumption].
 - apply rsplit; [exact H1|];apply H;[constructor|];apply H0; [constructor|apply packing; assumption].
 - apply fixed_one; [assumption|apply rthunk,H,rforce;assumption].
 - apply rlam,H;[constructor|]; apply H0,rapp;[apply fixed_ren;assumption|constructor].
 - destruct s,d;cbn [elimV introV];repeat (apply rtlv || apply rlam || apply H || apply fixed_new || apply rapp || apply rtav || apply fixed_ren || constructor); assumption.
 - apply rtlc,H,rtac,fixed_ren;assumption.
Qed.
Lemma Wvar_fixed k A m : fixedC m -> fixedC (Wvar k A m).
Proof. intros H. unfold Wvar;rewrite <-(proj1 old_wrapper).
 apply (proj1 adapt_fixed);[constructor|apply fixed_ren,H]. Qed.
Lemma Wvars_fixed G k m : fixedC m -> fixedC (Wvars k G m).
Proof. revert k m; induction G;cbn;intros;[assumption|apply IHG,Wvar_fixed;assumption]. Qed.
Lemma translated_fixed G B m : G ⊢PLc m:B -> fixedC (WG G B (trc m)).
Proof. intros H;unfold WG;apply Wvars_fixed;rewrite <-(proj2 old_wrapper).
 exact (proj2 adapt_fixed B true true _ (proj2 tr_fixed _ _ _ _ H)). Qed.
