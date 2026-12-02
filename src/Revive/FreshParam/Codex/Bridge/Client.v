(* Representation independence for a higher-order client. A client of type
   ∀X. X → U(X → Obs) → Obs sees a state and its observer. Compare the
   state (true,false) with true, using the first component to observe the
   pair and the corresponding constant observer for the boolean. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre lifting.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLExamples OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Fresh.
Import ListNotations.

Definition pairT := TProd TBool TBool.
Definition state := VPair VTru VFls.
Definition observe := VThunk (Lam pairT (RecProd (var_vl 0) (Halt (var_vl 1)))).
Definition observe_const := VThunk (Lam TBool (App (Force observe) state)).
Definition context := [TU Tk].

Definition src_l := App (App (TAppV (Force (var_vl 0)) pairT) state) observe.
Definition src_r := App (App (TAppV (Force (var_vl 0)) TBool) VTru) observe_const.
Lemma source_client : context ⨾ [] ⨾ [] ⊩ PEqC TObs src_l src_r.
Proof.
  pose proof (D_AllTVE _ _ _ _ pairT free_Tk eq_refl) as H.
  pose proof (D_AllVE _ _ _ _ _ state H ltac:(tc)) as H1.
  pose proof (D_AllVE _ _ _ _ _ observe H1 ltac:(tc)) as H2.
  exact H2.
Qed.

Definition run_client f A v k := App (App (fresh_app f A) v) k.

Section client.
Context `{fplG Σ}.

Lemma E_client δ f f' A A' v v' k k' (R : VR) :
  E (iC (trC Tk) δ) f f' -∗
  iV (var_vty 0) (iconsV R δ) (v,v') -∗
  iV (TU (TArr (var_vty 0) TObs)) (iconsV R δ) (k,k') -∗
  E (iC TObs δ) (run_client f A v k) (run_client f' A' v' k').
Proof.
  iIntros "H #Hv #Hk". unfold run_client.
  iApply (E_app_rel (TU (TArr (var_vty 0) TObs)) TObs (iconsV R δ) with "[H] Hk").
  iApply (E_app_rel (var_vty 0) _ (iconsV R δ) with "[H] Hv").
  iApply (E_fresh_app _ δ _ _ _ _ R with "H").
Qed.

Lemma observer_pair δ :
  ⊢ iV (TU (TArr (var_vty 0) TObs))
    (iconsV (λ p, ⌜p = (state,VTru)⌝%I) δ) (observe, observe_const).
Proof.
  cbn. iExists _,_. iSplit; [done|]. iModIntro.
  iApply (E_term _ (TVLam _ _) (TVLam _ _)).
  iExists _,_,_,_. iSplit; [done|]. iIntros "!>" (v v') "#H".
  iDestruct "H" as %Eq. injection Eq as -> ->. cbn.
  iApply E_recProd_l. iNext. iApply (E_steps_r _ _ _ (Halt VTru)).
  { intros. econstructor; [apply S_App, S_Force|].
    econstructor; [apply S_Beta|]. econstructor; [apply S_RecProd|constructor]. }
  iApply (E_term _ (TVHalt VTru) (TVHalt VTru)).
  iExists VTru. iPureIntro. auto.
Qed.
Lemma E_plain_l T M M1 N :
  (∀ σ, ⟨σ ∣ M⟩ ↦ ⟨σ ∣ M1⟩) → ▷ E T M1 N ⊢ E T M N.
Proof.
  iIntros (Hs) "HE". iIntros (σ) "Hspec".
  iApply (wp_lift_pure_det_step_no_fork (E':=⊤) M M1).
  - intros s. do 4 eexists. apply step_prim_step, Hs.
  - intros s κ e2 s2 efs Hs'.
    destruct (step_det _ _ _ _ (prim_step_step _ _ _ _ _ _ Hs') _ _ (Hs s)) as [-> ->].
    destruct Hs' as [K e e' H1 H2 Hb]. inversion Hb; auto.
  - iApply step_fupd_intro; [done|]. iNext. iIntros "_". iApply ("HE" with "Hspec").
Qed.

Lemma observer_bool δ :
  ⊢ iV (TU (TArr (var_vty 0) TObs))
    (iconsV (λ p, ⌜p = (VTru,state)⌝%I) δ) (observe_const, observe).
Proof.
  cbn. iExists _,_. iSplit; [done|]. iModIntro.
  iApply (E_term _ (TVLam _ _) (TVLam _ _)).
  iExists _,_,_,_. iSplit; [done|]. iIntros "!>" (v v') "#H".
  iDestruct "H" as %Eq. injection Eq as -> ->. cbn.
  iApply E_plain_l; [intros; apply S_App, S_Force|]. iNext.
  iApply E_beta_l. iNext. iApply E_recProd_l. iNext.
  iApply (E_steps_r _ _ _ (Halt VTru)); [intros; apply step1, S_RecProd|].
  iApply (E_term _ (TVHalt VTru) (TVHalt VTru)).
  iExists VTru. iPureIntro. auto.
Qed.

End client.

Definition wrapped_client :=
  Force (VThunk (Wc Tk (Force (var_vl 0)))).

Lemma client_l : WG context TObs (trc src_l) =
    run_client wrapped_client pairT state observe.
Proof. reflexivity. Qed.
Lemma client_r : WG context TObs (trc src_r) =
    run_client wrapped_client TBool VTru observe_const.
Proof. reflexivity. Qed.
Lemma client_typed : FPL ∣ [] ∣ map trV context ⊢c wrapped_client : trC Tk.
Proof.
  apply T_Force, T_Thunk, (proj2 W_typed), T_Force, T_Var. reflexivity.
Qed.

Theorem target_client :
  map trV context ⊢FPL WG context TObs (trc src_l) ≅ WG context TObs (trc src_r) : TObs.
Proof.
  apply M_sound; [apply (trW_typed _ _ TObs); tc | apply (trW_typed _ _ TObs); tc | |];
    rewrite client_l client_r; intros Σ HG;
    iIntros "!>" (δ τv τc τv' τc' γ γ') "#G"; unfold run_client;
    cbn [subst_cm]; rewrite !subst_fresh_app;
    iPoseProof (fund_c _ _ _ client_typed with "G") as "Hf".
  - iApply (E_client _ _ _ _ _ _ _ _ _ (λ p, ⌜p = (state,VTru)⌝%I) with "[Hf] [] []").
    + done.
    + cbn. done.
    + iApply observer_pair.
  - iApply (E_client _ _ _ _ _ _ _ _ _ (λ p, ⌜p = (VTru,state)⌝%I) with "[Hf] [] []").
    + done.
    + cbn. done.
    + iApply observer_bool.
Qed.

Print Assumptions source_client.
Print Assumptions target_client.
