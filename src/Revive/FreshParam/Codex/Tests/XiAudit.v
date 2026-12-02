(* Recheck the value-universal eta example from frozen XiCounter.v against
   the current source derivation, actual translation, and both interfaces. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests Translate.
From Revive.FreshParam.Codex.Bridge Require Import TTEquations TTOpen TTCompat TTSound.
Import ListNotations.
Definition T := TAllV TObs.
Definition f := Force (var_vl 0).
Definition l := Lam (TU T) f.
Definition r := Lam (TU T) (etaV f).
Definition B := TArr (TU T) T.
Lemma pl_eq : [] ⨾ [] ⨾ [] ⊩ PEqC B l r.
Proof. apply D_XiLam;[ltc|apply (D_EtaTV [TU T] [] [] f TObs);tc]. Qed.
Definition probe := VThunk (TLamV (Lam (TCase (var_vty 0))
    (RecOSum (var_vl 0) (VInj (var_vl 1) VTru) (Halt VTru) (Halt VFls)))).
Definition test m := New TBool (App (TAppV (App (ren_cm id id unscoped.shift m) probe) TBool) (var_vl 0)).
Lemma raw_outcomes : halts (test (trc l)) VTru /\ halts (test (trc r)) VFls.
Proof. split;eexists;run. Qed.
Theorem protected : [] ⊢FPL WG [] B (trc l) ≅ WG [] B (trc r) : trC B.
Proof.
 apply (wrapped_contextual [] B l r);[constructor|reflexivity|tc|tc| |].
 - intros. iApply q_lam. iApply (q_etaV_r [TU T] TObs f f). iApply (proj2 translated_fundamental);tc.
 - intros. iApply q_lam. iApply (q_etaV_l [TU T] TObs f f). iApply (proj2 translated_fundamental);tc.
Qed.
Print Assumptions protected.

Lemma probe_typed : FPL ∣ [] ∣ [TCase TBool] ⊢v probe : TU (trC T).
Proof.
 apply T_Thunk,T_TLamV,T_Lam;[exact I|].
 eapply (T_RecOSum _ _ _ _ _ _ _ (var_vty 0));[reflexivity|constructor;reflexivity| |constructor;constructor|constructor;constructor].
 eapply (T_Inj _ _ _ _ _ TBool);[reflexivity|constructor;reflexivity|constructor].
Qed.
Lemma test_typed m : FPL ∣ [] ∣ [] ⊢c m : trC B -> FPL ∣ [] ∣ [] ⊢c test m : TObs.
Proof.
 intro H. apply T_New;[reflexivity|].
 eapply (T_App _ _ _ _ _ (TCase TBool));[|constructor;reflexivity].
 apply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) TObs) TBool);[exact I|].
 eapply (T_App _ _ _ _ _ (TU (trC T)));[|apply probe_typed].
 change (FPL ∣ [] ∣ [TCase TBool] ⊢c ren_cm id id unscoped.shift m : trC B).
 apply (proj2 (typed_ren FPL) [] [] m (trC B) H id id unscoped.shift [TCase TBool]). intro x;destruct x;reflexivity.
Qed.
