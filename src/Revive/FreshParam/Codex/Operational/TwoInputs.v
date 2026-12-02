(* The same provider supplies both handles and performs both decodes. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import PLRules Translate OblTests.
From Revive.FreshParam.Codex.Operational Require Import ChurchDictionary.
Import ListNotations.

(* Under [old, new], compare the recovered pair with (true,false). *)
Definition check_pair b := RecB (var_vl 1)
  (RecB (var_vl 0) (Halt VFls) (Halt b)) (Halt VFls).

(* The dictionary may have arbitrary answer effects between these operations. *)
Definition pair_test b := TLamV (Lam (TU (provider (var_vty 0)))
  (bind (dict TBool (var_vty 0)) TObs (TAppV (Force (var_vl 0)) TBool)
    (RecProd (var_vl 0)
      (bind (var_vty 0) TObs (App (Force (var_vl 1)) VTru)
        (bind (var_vty 0) TObs (App (Force (var_vl 2)) VFls)
          (bind TBool TObs (App (Force (var_vl 2)) (var_vl 1))
            (bind TBool TObs (App (Force (var_vl 3)) (var_vl 1))
              (check_pair b)))))))).

Lemma pair_test_true_typed : [] ⊢PLc pair_test VTru : interface.
Proof. tc. Qed.
Lemma pair_test_false_typed : [] ⊢PLc pair_test VFls : interface.
Proof. tc. Qed.
Definition wrapped_pair b := WG [] interface (trc (pair_test b)).
Theorem separating_observations :
  halts (cplug observe (wrapped_pair VTru)) VTru /\
  halts (cplug observe (wrapped_pair VFls)) VFls.
Proof. split; eexists; run. Qed.
Theorem separates_pair_tests :
  ~ ctx_equiv FPL [] (wrapped_pair VTru) (wrapped_pair VFls) (trC interface).
Proof.
  intros [_ [_ H]]. destruct (H _ observe_typed) as [E _].
  destruct separating_observations as [T F].
  discriminate (halts_det _ _ _ (proj1 (E _) T) F).
Qed.
Print Assumptions separates_pair_tests.
