(* An instance of the roadmap for every PL producer of ∀X. X → Obs.
   Both its type argument and its term argument may vary. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLRules.
From Revive.FreshParam.Codex.Bridge Require Import Fresh.
Import ListNotations.

Definition uniformT := TAllV (TArr (var_vty 0) TObs).
Definition call (g : vl) (A : vty) (v : vl) : cm :=
  App (fresh_app (Force g) A) v.

Section uniform.
Context `{fplG Σ}.
Lemma fresh_uniform Γ g h A B v w :
  orelC Γ (Force g) (Force h) (trC uniformT) -∗
  orelC Γ (call g A v) (call h B w) TObs.
Proof.
  iIntros "#Hg !>" (δ τv τc τv' τc' γ γ') "#G".
  set (R := (λ _ : vl * vl, True%I) : @VR Σ).
  set (δ' := iconsV R δ).
  unfold call. cbn [subst_cm]. rewrite !subst_fresh_app.
  iApply (E_app_rel (var_vty 0) TObs δ'); last by cbn; iModIntro.
  iApply (E_fresh_app _ δ _ _ _ _ R). iApply ("Hg" with "G").
Qed.
End uniform.

(* At the source, reflexivity and identity extension allow the constantly
   true relation between any two argument types. *)
Definition source_call A v := App (TAppV (Force (var_vl 0)) A) v.
Definition source_ctx := [TU uniformT].
Definition left := source_call TBool VTru.
Definition right := source_call (TProd TBool TBool) (VPair VFls VTru).

Ltac logical_nf H := apply (D_NfE _ _ _ _ 16) in H; vm_compute in H.
Lemma source_call_beta A v :
  plV A = true → source_ctx ⊢PLv v : A →
  source_ctx ⨾ [] ⨾ [] ⊩ PEqC TObs
    (App (Force (VThunk (TAppV (Force (VThunk (Force (var_vl 0)))) A))) v)
    (source_call A v).
Proof.
  intros HA Hv. unfold source_call.
  eapply eq_trans.
  - apply (D_CongApp _ _ _ A); [apply D_BetaU | exact Hv].
    change (TArr A TObs) with (vinst (TArr (var_vty 0) TObs) A).
    apply T_TAppV; [exact HA|tc].
  - apply (D_CongApp _ _ _ A); [| exact Hv].
    apply (D_CongTAppV _ _ _ (TArr (var_vty 0) TObs)); [apply D_BetaU;tc|exact HA].
  - constructor. apply (T_App _ _ _ _ _ A); [|exact Hv].
    change (TArr A TObs) with (vinst (TArr (var_vty 0) TObs) A).
    apply T_Force, T_Thunk, T_TAppV; [exact HA|tc].
Qed.
Lemma source_uniform : source_ctx ⨾ [] ⨾ [] ⊩ PEqC TObs left right.
Proof.
  set (f := Force (var_vl 0)).
  assert (H : source_ctx ⨾ [] ⨾ [] ⊩ appC (relC uniformT eqEnv) f f).
  { apply (D_IffE2 _ _ _ _ (PEqC uniformT f f));
      [apply D_IdExtC; tc | ltc | apply D_Refl; tc]. }
  logical_nf H.
  pose proof (D_AllTVE _ _ _ _ TBool H eq_refl) as H1. logical_nf H1.
  pose proof (D_AllTVE _ _ _ _ (TProd TBool TBool) H1 eq_refl) as H2. logical_nf H2.
  pose proof (D_AllLE _ _ _ _ _ (LLamV TBool (LLamV (TProd TBool TBool) PTrue))
     H2 ltac:(ltc)) as H3. logical_nf H3.
  pose proof (D_AllVE _ _ _ _ _ VTru H3 ltac:(tc)) as H4. logical_nf H4.
  pose proof (D_AllVE _ _ _ _ _ (VPair VFls VTru) H4 ltac:(tc)) as H5. logical_nf H5.
  pose proof (D_ImpE _ _ _ _ _ H5 ltac:(apply D_ImpI, D_Hyp; left; reflexivity)) as H6.
  eapply eq_trans; [| | tc].
  - apply eq_sym; [|exact (source_call_beta TBool VTru eq_refl ltac:(tc))]; tc.
  - eapply eq_trans; [exact H6|apply source_call_beta; [done|tc]|tc].
Qed.

(* In this example WG wraps the one free variable g once, identically on
   both sides. The body thereafter is exactly [call] at each instantiation. *)
Definition wrapped_g : vl :=
  VThunk (Wc uniformT (Force (var_vl 0))).
Lemma left_wrapped : WG source_ctx TObs (trc left) = call wrapped_g TBool VTru.
Proof. reflexivity. Qed.
Lemma right_wrapped : WG source_ctx TObs (trc right) =
  call wrapped_g (TProd TBool TBool) (VPair VFls VTru).
Proof. reflexivity. Qed.

Theorem target_uniform :
  map trV source_ctx ⊢FPL WG source_ctx TObs (trc left) ≅ WG source_ctx TObs (trc right) : TObs.
Proof.
  apply M_sound.
  - apply (trW_typed _ _ TObs); tc.
  - apply (trW_typed _ _ TObs); tc.
  - rewrite left_wrapped right_wrapped. intros Σ HG.
    iApply fresh_uniform. iApply fund_c. apply T_Force, T_Thunk.
    apply (proj2 W_typed). apply T_Force, T_Var. reflexivity.
  - rewrite left_wrapped right_wrapped. intros Σ HG.
    iApply fresh_uniform. iApply fund_c. apply T_Force, T_Thunk.
    apply (proj2 W_typed). apply T_Force, T_Var. reflexivity.
Qed.

Print Assumptions source_uniform.
Print Assumptions target_uniform.
