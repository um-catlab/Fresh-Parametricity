(* A first free theorem in PL, proved from identity extension.
   For g : U(∀X. X → U(X → Obs) → Obs):
     g[X] a k  =  g[𝔹] true (thunk (λy:𝔹. (force k) a))
   g can only use a by passing it to k. The relation is R x y := x = a ∧ y = true. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export PLRules.
Import ListNotations.
Open Scope prop_scope.

(* ∀X. X → U(X → Obs) → Obs *)
Definition Tk : cty := TAllV (TArr (var_vty 0) (TArr (TU (TArr (var_vty 0) TObs)) TObs)).

(* normalize a derived proposition, by computation *)
Ltac norm H := apply (D_NfE _ _ _ _ 20) in H; vm_compute in H.

(* force (thunk M) V = M V *)
Lemma force_thunk_app Γ Δ Φ M V A B :
  Γ ⊢PLc M : TArr A B -> Γ ⊢PLv V : A ->
  Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (App (Force (VThunk M)) V) (App M V).
Proof. intros HM HV. apply (D_CongApp _ _ _ A); [apply D_BetaU; exact HM | exact HV]. Qed.

(* M = N gives M V W = N V W *)
Lemma cong_app2 Γ Δ Φ M N V W A A' B :
  Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TArr A (TArr A' B)) M N -> Γ ⊢PLv V : A -> Γ ⊢PLv W : A' ->
  Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (App (App M V) W) (App (App N V) W).
Proof. intros H HV HW. apply (D_CongApp _ _ _ A'); [apply (D_CongApp _ _ _ A); assumption | exact HW]. Qed.

(* in context  k : U(X → Obs), a : X, g : U Tk  (k = 0, a = 1, g = 2) *)
Definition kA : vl := VThunk (Lam TBool (App (Force (var_vl 1)) (var_vl 2))).

Theorem free_Tk :
  [TU Tk] ⨾ [] ⨾ [] ⊩
    PAllTV (∀ᵥ var_vty 0, ∀ᵥ TU (TArr (var_vty 0) TObs),
      PEqC TObs (App (App (TAppV (Force (var_vl 2)) (var_vty 0)) (var_vl 1)) (var_vl 0))
                (App (App (TAppV (Force (var_vl 2)) TBool) VTru) kA)).
Proof.
  apply D_AllTVI, D_AllVI, D_AllVI. vm_compute.
  set (Γ1 := [TU (TArr (var_vty 0) TObs); var_vty 0; TU Tk]).
  (* g is related to itself at Tk *)
  assert (H0 : Γ1 ⨾ [] ⨾ [] ⊩ appC (relC Tk eqEnv) (Force (var_vl 2)) (Force (var_vl 2))).
  { apply (D_IffE2 _ _ _ _ (PEqC Tk (Force (var_vl 2)) (Force (var_vl 2))));
      [apply D_IdExtC; tc | ltc | apply D_Refl; tc]. }
  norm H0.
  (* instantiate X ↦ (X, 𝔹, R) *)
  pose proof (D_AllTVE _ _ _ _ (var_vty 0) H0 eq_refl) as H1. norm H1.
  pose proof (D_AllTVE _ _ _ _ TBool H1 eq_refl) as H2. norm H2.
  pose proof (D_AllLE _ _ _ _ _
    (LLamV (var_vty 0) (LLamV TBool (PAnd (PEq (var_vty 0) (var_vl 1) (var_vl 3)) (PEq TBool (var_vl 0) VTru))))
    H2) as H3. specialize (H3 ltac:(ltc)). norm H3.
  (* the two arguments a and true are related *)
  pose proof (D_AllVE _ _ _ _ _ (var_vl 1) H3) as H4. specialize (H4 ltac:(tc)). norm H4.
  pose proof (D_AllVE _ _ _ _ _ VTru H4) as H5. specialize (H5 ltac:(tc)). norm H5.
  assert (Hp : Γ1 ⨾ [] ⨾ [] ⊩ PAnd (PEq (var_vty 0) (var_vl 1) (var_vl 1)) (PEq TBool VTru VTru))
    by (apply D_AndI; apply D_Refl; tc).
  pose proof (D_ImpE _ _ _ _ _ H5 Hp) as H6.
  (* the two continuations k and kA are related *)
  pose proof (D_AllVE _ _ _ _ _ (var_vl 0) H6) as H7. specialize (H7 ltac:(tc)). norm H7.
  pose proof (D_AllVE _ _ _ _ _ kA H7) as H8. specialize (H8 ltac:(tc)). norm H8.
  (* ... because they agree on related arguments *)
  assert (Hpre : Γ1 ⨾ [] ⨾ [] ⊩
    (∀ᵥ var_vty 0, ∀ᵥ TBool,
       PAnd (PEq (var_vty 0) (var_vl 1) (var_vl 3)) (PEq TBool (var_vl 0) VTru) ⇒
       PEqC TObs (App (Force (var_vl 2)) (var_vl 1))
                 (App (Force (VThunk (Lam TBool (App (Force (var_vl 3)) (var_vl 4))))) (var_vl 0)))).
  { apply D_AllVI, D_AllVI, D_ImpI. cbn [map].
    set (Γ2 := TBool :: var_vty 0 :: Γ1).
    match goal with |- _ ⨾ _ ⨾ ?P ⊩ _ => set (Φ2 := P) end.
    assert (Hxa : Γ2 ⨾ [] ⨾ Φ2 ⊩ PEq (var_vty 0) (var_vl 1) (var_vl 3)).
    { apply (D_AndE1 _ _ _ _ (PEq TBool (var_vl 0) VTru)); [apply D_Hyp; left; reflexivity | ltc]. }
    pose proof (eq_cong Γ2 [] Φ2 (var_vty 0) (TU TObs)
                  (VThunk (App (Force (var_vl 3)) (var_vl 0))) (var_vl 1) (var_vl 3) ltac:(tc) ltac:(tc) Hxa) as e1.
    vm_compute in e1.
    assert (e2 : Γ2 ⨾ [] ⨾ Φ2 ⊩
      PEqC TObs (App (Force (VThunk (Lam TBool (App (Force (var_vl 3)) (var_vl 4))))) (var_vl 0))
                (App (Lam TBool (App (Force (var_vl 3)) (var_vl 4))) (var_vl 0)))
      by (apply (force_thunk_app _ _ _ _ _ TBool); tc).
    assert (e3 : Γ2 ⨾ [] ⨾ Φ2 ⊩
      PEqC TObs (App (Lam TBool (App (Force (var_vl 3)) (var_vl 4))) (var_vl 0))
                (App (Force (var_vl 2)) (var_vl 3)))
      by (apply (D_BetaLam _ _ _ TBool (App (Force (var_vl 3)) (var_vl 4)) (var_vl 0) TObs); tc).
    eapply eq_trans; [exact e1 | | tc].
    apply eq_sym; [tc |]. eapply eq_trans; [exact e2 | exact e3 | tc]. }
  pose proof (D_ImpE _ _ _ _ _ H8 Hpre) as H9.
  (* clean up force (thunk −) on both sides *)
  set (gX := TAppV (Force (var_vl 2)) (var_vty 0)).
  set (gB := TAppV (Force (var_vl 2)) TBool).
  assert (cL : Γ1 ⨾ [] ⨾ [] ⊩
    PEqC TObs (App (Force (VThunk (App (Force (VThunk (TAppV (Force (VThunk (Force (var_vl 2)))) (var_vty 0))))
                                       (var_vl 1)))) (var_vl 0))
              (App (App gX (var_vl 1)) (var_vl 0))).
  { eapply eq_trans; [apply (force_thunk_app _ _ _ _ _ (TU (TArr (var_vty 0) TObs))); tc | | tc].
    eapply eq_trans; [eapply (cong_app2 _ _ _ _ _ _ _ (var_vty 0) (TU (TArr (var_vty 0) TObs)));
                      [apply D_BetaU | ..]; tc | | tc].
    apply (cong_app2 _ _ _ _ _ _ _ (var_vty 0) (TU (TArr (var_vty 0) TObs))); [| tc | tc].
    apply (D_CongTAppV _ _ _ (TArr (var_vty 0) (TArr (TU (TArr (var_vty 0) TObs)) TObs))); [| reflexivity].
    apply D_BetaU. tc. }
  assert (cR : Γ1 ⨾ [] ⨾ [] ⊩
    PEqC TObs (App (Force (VThunk (App (Force (VThunk (TAppV (Force (VThunk (Force (var_vl 2)))) TBool)))
                                       VTru))) kA)
              (App (App gB VTru) kA)).
  { eapply eq_trans; [apply (force_thunk_app _ _ _ _ _ (TU (TArr TBool TObs))); tc | | tc].
    eapply eq_trans; [eapply (cong_app2 _ _ _ _ _ _ _ TBool (TU (TArr TBool TObs)));
                      [apply D_BetaU | ..]; tc | | tc].
    apply (cong_app2 _ _ _ _ _ _ _ TBool (TU (TArr TBool TObs))); [| tc | tc].
    apply (D_CongTAppV _ _ _ (TArr (var_vty 0) (TArr (TU (TArr (var_vty 0) TObs)) TObs))); [| reflexivity].
    apply D_BetaU. tc. }
  eapply eq_trans; [eapply eq_sym; [| exact cL]; tc | | tc].
  eapply eq_trans; [exact H9 | exact cR | tc].
Qed.
