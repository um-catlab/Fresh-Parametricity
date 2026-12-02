(* A sealed dictionary at an abstract representation type, following the universal
   type example of Devriese, Patrignani and Piessens. This file concerns the
   operational half of the question: the premise about PL derivability is separate. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Translate OblTests.
Import ListNotations.

(* X → (Y → Obs) → Obs, the type of a CPS conversion from X to Y. *)
Definition conversion X Y := TU (TArr X (TArr (TU (TArr Y TObs)) TObs)).
Definition client X Y := TU (TArr (conversion X Y) (TArr (conversion Y X) TObs)).
Definition producer Y := TAllV (TArr (client (var_vty 0) (ren_vty shift id Y)) TObs).
Definition interface := TAllV (TArr (TU (producer (var_vty 0))) TObs).

(* At Y, instantiate the producer at Bool and receive the two converters.
   Pass true to the first, feed the result to the second, and halt with b
   when the second converter calls its success continuation. *)
Definition roundtrip (b : vl) :=
  TLamV (Lam (TU (producer (var_vty 0)))
    (App (TAppV (Force (var_vl 0)) TBool)
      (VThunk (Lam (conversion TBool (var_vty 0)) (Lam (conversion (var_vty 0) TBool)
        (App (App (Force (var_vl 1)) VTru)
          (VThunk (Lam (var_vty 0)
            (App (App (Force (var_vl 1)) (var_vl 0)) (VThunk (Lam TBool (Halt b)))))))))))).

Lemma roundtrip_typed_true : [] ⊢PLc roundtrip VTru : interface.
Proof. tc. Qed.
Lemma roundtrip_typed_false : [] ⊢PLc roundtrip VFls : interface.
Proof. tc. Qed.

(* Under ΛX.λcase.λclient the case is variable 1. Each converter adds two
   binders, so it sees its private case at variable 3. *)
Definition encode := VThunk (Lam (var_vty 0) (Lam (TU (TArr TOSum TObs))
  (App (Force (var_vl 0)) (VInj (var_vl 3) (var_vl 1))))).
Definition decode := VThunk (Lam TOSum (Lam (TU (TArr (var_vty 0) TObs))
  (RecOSum (var_vl 3) (var_vl 1)
    (App (Force (var_vl 1)) (var_vl 0)) (Halt VFls)))).
Definition supply := VThunk (TLamV (Lam (TCase (var_vty 0))
  (Lam (client (var_vty 0) TOSum)
    (App (App (Force (var_vl 0)) encode) decode)))).

Lemma supply_typed Γ : [] ∣ Γ ⊢FPLv supply : TU (trC (producer TOSum)).
Proof.
  unfold supply, producer, client, conversion, encode, decode; cbn.
  repeat first [reflexivity | exact I | eapply T_Thunk | eapply T_TLamV | eapply T_Lam
    | eapply T_App | eapply T_Force | eapply T_Inj | eapply T_RecOSum | eapply T_Halt
    | eapply T_False | eapply T_Var; reflexivity].
Qed.

Definition separating_ctx := CAppR (Lam (TU (trC interface)) (New TOSum
  (App (App (TAppV (Force (var_vl 1)) TOSum) (var_vl 0)) supply))) (VCThunk CHole).

Lemma separating_ctx_typed : ctx_typed FPL separating_ctx [] (trC interface).
Proof.
  unfold ctx_typed, separating_ctx. eapply CT_AppR; [|eapply VCT_Thunk; apply CT_Hole].
  eapply T_Lam; [exact I|]. eapply T_New; [reflexivity|].
  eapply T_App; [|apply supply_typed].
  eapply T_App; [| eapply T_Var; reflexivity].
  change (FPL ∣ [] ∣ [TCase TOSum; TU (trC interface)] ⊢c TAppV (Force (var_vl 1)) TOSum : vinst (TArr (TCase (var_vty 0))
    (TArr (TU (trC (producer (var_vty 0)))) TObs)) TOSum).
  apply T_TAppV; [exact I|]. apply T_Force, T_Var. reflexivity.
Qed.

Definition wrapped b := WG [] interface (trc (roundtrip b)).

Lemma observes_true : halts (cplug separating_ctx (wrapped VTru)) VTru.
Proof. eexists; run. Qed.
Lemma observes_false : halts (cplug separating_ctx (wrapped VFls)) VFls.
Proof. eexists; run. Qed.

Theorem separates_roundtrips : ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof.
  intros [_ [_ contexts]]. destruct (contexts _ separating_ctx_typed) as [H _].
  pose proof (proj1 (H VTru) observes_true) as Hwrong.
  discriminate (halts_det _ _ _ Hwrong observes_false).
Qed.

Print Assumptions separates_roundtrips.

(* The monomorphic CPS type above is too weak an encoding of dictionary
   production for the DPP argument. A producer may re-enter its client.
   The first encoder receives x : X and invokes the client a second time with
   a decoder that closes over x. All code in this example is pure PL. *)
Definition reenter := VThunk (TLamV (Lam (client (var_vty 0) TBool)
  (App (App (Force (var_vl 0))
    (VThunk (Lam (var_vty 0) (Lam (TU (TArr TBool TObs))
      (App (App (Force (var_vl 2))
        (VThunk (Lam (var_vty 0) (Lam (TU (TArr TBool TObs))
          (App (Force (var_vl 0)) VTru)))))
        (VThunk (Lam TBool (Lam (TU (TArr (var_vty 0) TObs))
          (App (Force (var_vl 0)) (var_vl 3))))))))))
    (VThunk (Lam TBool (Lam (TU (TArr (var_vty 0) TObs)) (Halt VFls))))))).

Lemma reenter_typed : [] ⊢PLv reenter : TU (producer TBool).
Proof. tc. Qed.

Definition reenter_ctx := CAppL (CTAppV CHole TBool) reenter.
Lemma reenter_ctx_typed : ctx_typed PL reenter_ctx [] interface.
Proof.
  apply (CT_AppL _ _ _ _ _ _ (TU (producer TBool))); [|apply reenter_typed].
  change (PL ∣ [] ⊢ interface ⇝c CTAppV CHole TBool :
    [] ⊢ vinst (TArr (TU (producer (var_vty 0))) TObs) TBool).
  eapply CT_TAppV; [reflexivity|apply CT_Hole].
Qed.

Theorem source_also_separates :
  ~ ctx_equiv PL [] (roundtrip VTru) (roundtrip VFls) interface.
Proof.
  intros [_ [_ contexts]]. destruct (contexts _ reenter_ctx_typed) as [H _].
  assert (HT : halts (cplug reenter_ctx (roundtrip VTru)) VTru) by (eexists; run).
  assert (HF : halts (cplug reenter_ctx (roundtrip VFls)) VFls) by (eexists; run).
  discriminate (halts_det _ _ _ (proj1 (H VTru) HT) HF).
Qed.

Print Assumptions source_also_separates.
