(* A higher-order failure of the prelim's "wrapping of oblivious terms
   is identity", for the actual predicate in Obl.v. This is closed, has no
   type variables, and works for every interpretation of predicate variables. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Obl.
Import ListNotations.

Definition binaryQuery := TAllV (TArr (var_vty 0) (TAllV TObs)).
Definition queryClient := TArr (TU binaryQuery) TObs.

(* Supply the very same case in the two positions of a polymorphic query. *)
Definition shareCase := Lam (TU (trC binaryQuery))
  (New TBool (App (TAppV (App (App (TAppV (Force (var_vl 1)) TBool) (var_vl 0)) VTru) TBool)
                  (var_vl 0))).

Lemma shareCase_typed : FPL ∣ [] ∣ [] ⊢c shareCase : trC queryClient.
Proof.
  apply T_Lam; [exact I|]. apply T_New; [reflexivity|].
  apply (T_App _ _ _ _ _ (TCase TBool)); [|apply T_Var; reflexivity].
  apply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) TObs) TBool); [exact I|].
  apply (T_App _ _ _ _ _ TBool); [|constructor].
  apply (T_App _ _ _ _ _ (TCase TBool)); [|apply T_Var; reflexivity].
  apply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) (TArr (var_vty 0) (trC (TAllV TObs)))) TBool);
    [exact I|apply T_Force, T_Var; reflexivity].
Qed.

Lemma shareCase_oblivious ρ : OblC queryClient ρ [] shareCase.
Proof. intros v Hv Hov. exact I. Qed.

Definition askBoth := CAppL CHole (VThunk tyEq).
Lemma askBoth_typed : ctx_typed FPL askBoth [] (trC queryClient).
Proof. unfold ctx_typed, askBoth. eapply CT_AppL; [constructor|]. apply T_Thunk, tyEq_typed. Qed.

Theorem wrap_oblivious_fails :
  ~ ctx_equiv FPL [] (Wc queryClient shareCase) shareCase (trC queryClient).
Proof.
  intros [_ [_ HH]]. destruct (HH _ askBoth_typed) as [Hb _].
  assert (raw : halts (cplug askBoth shareCase) VTru) by (eexists; run).
  assert (protected : halts (cplug askBoth (Wc queryClient shareCase)) VFls) by (eexists; run).
  discriminate (halts_det _ _ _ (proj2 (Hb _) raw) protected).
Qed.

Corollary counterexample_to_wrap_identity ρ :
  exists B M, plC B = true /\ FPL ∣ [] ∣ [] ⊢c M : trC B /\
              OblC B ρ [] M /\ ~ctx_equiv FPL [] (Wc B M) M (trC B).
Proof.
  exists queryClient, shareCase. split; [reflexivity|]. split; [exact shareCase_typed|].
  split; [apply shareCase_oblivious|exact wrap_oblivious_fails].
Qed.
Print Assumptions counterexample_to_wrap_identity.
