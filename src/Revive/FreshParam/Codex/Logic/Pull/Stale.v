(* A fresh name may itself travel through an older name. The two successful
   inspections must preserve the identity of the returned capability. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests.
Import ListNotations.

Definition twice := New (TCase TBool) (New TBool
  (RecOSum (var_vl 1) (VInj (var_vl 1) (var_vl 0))
    (RecOSum (var_vl 1) (VInj (var_vl 0) VTru) (Halt (var_vl 0)) Err) Err)).
Lemma twice_typed : FPL ∣ [] ∣ [] ⊢c twice : TObs.
Proof.
  apply T_New; [reflexivity|apply T_New; [reflexivity|]].
  eapply (T_RecOSum _ _ _ _ _ _ _ (TCase TBool));
    try (eapply T_Inj; [reflexivity|constructor;reflexivity|constructor;reflexivity]); try (constructor;reflexivity).
  eapply (T_RecOSum _ _ _ _ _ _ _ TBool);
    try (eapply T_Inj; [reflexivity|constructor;reflexivity|constructor]); try (constructor;reflexivity).
  constructor;constructor;reflexivity.
Qed.
Lemma twice_returns : halts twice VTru.
Proof. eexists; run. Qed.
Print Assumptions twice_returns.
