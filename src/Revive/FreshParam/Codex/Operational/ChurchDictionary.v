(* The universal dictionary with the answer-polymorphic CBPV type F A of
   Derived.v. One instantiation returns both functions as an actual pair. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate OblTests.
Import ListNotations.

Definition converter X Y := TU (TArr X (FTy Y)).
Definition dict X Y := TProd (converter X Y) (converter Y X).
Definition provider Y := TAllV (FTy (dict (var_vty 0) (ren_vty shift id Y))).
Definition interface := TAllV (TArr (TU (provider (var_vty 0))) TObs).

(* The global argument of type ∀X. F(Dict X Y) is forced once at Bool.
   Both programs perform the same three binds. Only the final observation
   differs, to account for both error and nontermination. *)
Definition roundtrip (b : vl) := TLamV (Lam (TU (provider (var_vty 0)))
  (bind (dict TBool (var_vty 0)) TObs (TAppV (Force (var_vl 0)) TBool)
    (RecProd (var_vl 0)
      (bind (var_vty 0) TObs (App (Force (var_vl 1)) VTru)
        (bind TBool TObs (App (Force (var_vl 1)) (var_vl 0)) (Halt b)))))).

Lemma roundtrip_typed_true : [] ⊢PLc roundtrip VTru : interface.
Proof. tc. Qed.
Lemma roundtrip_typed_false : [] ⊢PLc roundtrip VFls : interface.
Proof. tc. Qed.

(* Under ΛX.λs.λx the type case s is variable 1. Both closures capture s.
   On a tag mismatch the decoder raises error at F X. *)
Definition encoder := VThunk (Lam (var_vty 0)
  (ret TOSum (VInj (var_vl 1) (var_vl 0)))).
Definition decoder := VThunk (Lam TOSum
  (RecOSum (var_vl 1) (var_vl 0) (ret (var_vty 0) (var_vl 0)) Err)).
Definition sealProvider := VThunk (TLamV (Lam (TCase (var_vty 0))
  (ret (dict (var_vty 0) TOSum) (VPair encoder decoder)))).

Lemma provider_typed Γ : [] ∣ Γ ⊢FPLv sealProvider : TU (trC (provider TOSum)).
Proof.
  unfold sealProvider. eapply T_Thunk. eapply T_TLamV. eapply T_Lam; [exact I|].
  change (FPL ∣ [] ∣ TCase (var_vty 0) :: shiftV Γ ⊢c
    ret (dict (var_vty 0) TOSum) (VPair encoder decoder) : FTy (dict (var_vty 0) TOSum)).
  apply T_Ret; [exact I|]. apply T_Pair.
  - apply T_Thunk, T_Lam; [exact I|]. apply T_Ret; [exact I|].
    eapply T_Inj; [reflexivity|eapply T_Var; reflexivity|eapply T_Var; reflexivity].
  - apply T_Thunk, T_Lam; [exact I|]. eapply T_RecOSum;
      [reflexivity|eapply T_Var; reflexivity|eapply T_Var; reflexivity| |apply T_Err; exact I].
    apply T_Ret; [exact I|apply T_Var; reflexivity].
Qed.

Definition observe_with (f : vl) := CAppR (Lam (TU (trC interface)) (New TOSum
  (App (App (TAppV (Force (var_vl 1)) TOSum) (var_vl 0)) f))) (VCThunk CHole).

Lemma observe_with_typed f : (forall Γ, [] ∣ Γ ⊢FPLv f : TU (trC (provider TOSum))) ->
  ctx_typed FPL (observe_with f) [] (trC interface).
Proof.
  intros Hf. unfold ctx_typed, observe_with. eapply CT_AppR; [|eapply VCT_Thunk; apply CT_Hole].
  eapply T_Lam; [exact I|]. eapply T_New; [reflexivity|].
  eapply T_App; [|apply Hf]. eapply T_App; [|eapply T_Var; reflexivity].
  change (FPL ∣ [] ∣ [TCase TOSum; TU (trC interface)] ⊢c TAppV (Force (var_vl 1)) TOSum :
    vinst (TArr (TCase (var_vty 0)) (TArr (TU (trC (provider (var_vty 0)))) TObs)) TOSum).
  eapply T_TAppV; [exact I|apply T_Force, T_Var; reflexivity].
Qed.

Definition observe := observe_with sealProvider.
Lemma observe_typed : ctx_typed FPL observe [] (trC interface).
Proof. apply observe_with_typed, provider_typed. Qed.

Definition wrapped b := WG [] interface (trc (roundtrip b)).

Lemma observes_true : halts (cplug observe (wrapped VTru)) VTru.
Proof. eexists; run. Qed.
Lemma observes_false : halts (cplug observe (wrapped VFls)) VFls.
Proof. eexists; run. Qed.

Theorem separates_roundtrips : ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof.
  intros [_ [_ contexts]]. destruct (contexts _ observe_typed) as [H _].
  discriminate (halts_det _ _ _ (proj1 (H VTru) observes_true) observes_false).
Qed.

Print Assumptions separates_roundtrips.

(* The supplier may also ignore the incoming case and privately allocate one
   at X. The existing language explicitly permits this type-indexed operation. *)
Definition privateProvider := VThunk (TLamV (Lam (TCase (var_vty 0))
  (New (var_vty 0) (ret (dict (var_vty 0) TOSum) (VPair encoder decoder))))).

Lemma privateProvider_typed Γ : [] ∣ Γ ⊢FPLv privateProvider : TU (trC (provider TOSum)).
Proof.
  unfold privateProvider. apply T_Thunk, T_TLamV, T_Lam; [exact I|].
  apply T_New; [reflexivity|].
  change (FPL ∣ [] ∣ TCase (var_vty 0) :: TCase (var_vty 0) :: shiftV Γ ⊢c
    ret (dict (var_vty 0) TOSum) (VPair encoder decoder) : FTy (dict (var_vty 0) TOSum)).
  apply T_Ret; [exact I|]. apply T_Pair.
  - apply T_Thunk, T_Lam; [exact I|]. apply T_Ret; [exact I|].
    eapply T_Inj; [reflexivity|eapply T_Var; reflexivity|eapply T_Var; reflexivity].
  - apply T_Thunk, T_Lam; [exact I|]. eapply T_RecOSum;
      [reflexivity|eapply T_Var; reflexivity|eapply T_Var; reflexivity| |apply T_Err; exact I].
    apply T_Ret; [exact I|apply T_Var; reflexivity].
Qed.

Theorem private_separation :
  ctx_typed FPL (observe_with privateProvider) [] (trC interface) /\
  halts (cplug (observe_with privateProvider) (wrapped VTru)) VTru /\
  halts (cplug (observe_with privateProvider) (wrapped VFls)) VFls.
Proof.
  split; [apply observe_with_typed, privateProvider_typed|].
  split; eexists; run.
Qed.

Print Assumptions private_separation.
