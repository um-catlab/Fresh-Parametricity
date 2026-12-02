(* A pure realizer may inspect the explicit machine supply. This is a
   concrete counterexample to comparing CPS procedures in unrestricted U
   contexts or under an ordinary, observable integer argument. The two
   source terms are a value-universal beta instance, and their actual
   wrapped target equivalence was proved in TTEquations. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate PLLogic CtxEquiv Realizers Unwind.
From Revive.FreshParam.Codex.Bridge Require Import Run TTEquations.
Import ListNotations.

Definition caller := [TU TObs].
Definition plain := Force (var_vl 0).
Definition redex := TAppV (TLamV plain) TBool.

Lemma source_beta : caller ⨾ [] ⨾ [] ⊩ PEqC TObs redex plain.
Proof.
  apply (D_BetaTV caller [] [] plain TObs TBool); [apply T_Force,T_Var; reflexivity|reflexivity].
Qed.
Lemma real_equivalence :
  map trV caller ⊢FPL WG caller TObs (trc redex) ≅ WG caller TObs (trc plain) : trC TObs.
Proof.
  apply (wrapped_betaV caller TObs plain TBool); try reflexivity.
  - repeat constructor.
  - apply T_Force,T_Var; reflexivity.
Qed.

(* The second argument of a procedure is the supply. Its outer tag records
   whether it is zero. The callback returns that tag as its observation. *)
Definition spy :=
  UThunk (ULam (ULam (URecProd (var_uv 0) (UHalt (var_uv 1))))).
Definition monitored M := Run.conf [] (WG caller TObs (trc M)) (fun _ => spy) Encode.dummy.

Ltac advance :=
  first [apply US_Force | apply US_Beta | apply US_RecProd |
         apply US_App; advance].
Ltac computes :=
  split; [repeat first [apply USt_refl | eapply USt_step; [advance|]]|constructor].
Lemma plain_observation : monitored plain ⇓ UHalt UFls.
Proof. computes. Qed.
Lemma fresh_observation : monitored redex ⇓ UHalt UTru.
Proof. computes. Qed.
Theorem supply_separates : ~ obsEq (monitored redex) (monitored plain).
Proof.
  intros H. specialize (H (UHalt UTru) (or_introl eq_refl)). pose proof (proj1 H fresh_observation) as Hbad.
  discriminate (ueval_det _ _ _ Hbad plain_observation).
Qed.
Print Assumptions real_equivalence.
Print Assumptions supply_separates.
