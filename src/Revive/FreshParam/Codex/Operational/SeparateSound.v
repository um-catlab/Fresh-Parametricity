(* The actual wrapped decoder is insensitive to its success continuation in
   every typed FPL context, including contexts that instantiate the free Y. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv PLExamples.
From Revive.FreshParam.Codex.Bridge Require Import Fresh.
From Revive.FreshParam.Codex.Operational Require Import Separate ChurchIntersection.
Import ListNotations.

Definition wrapped_decoder := Force (VThunk (Wc decoder (Force (var_vl 0)))).
Definition invoke f y c := App (TAppC (App (fresh_app f TBool) y) TObs) c.
Lemma wrap_yes : WG Γ TObs (trc (body VTru)) =
  invoke wrapped_decoder (var_vl 1) (k VTru).
Proof. reflexivity. Qed.
Lemma wrap_no : WG Γ TObs (trc (body VFls)) =
  invoke wrapped_decoder (var_vl 1) (k VFls).
Proof. reflexivity. Qed.

Lemma well_decoder : FPL ∣ [] ∣ map trV Γ ⊢c wrapped_decoder : trC decoder.
Proof. apply T_Force, T_Thunk, (proj2 W_typed), T_Force, T_Var; reflexivity. Qed.

Section target.
Context `{fplG Σ}.

Lemma decoder_observation δ f g y z b c :
  E (iC (trC decoder) δ) f g -∗ iV Y δ (y,z) -∗
  E (iC TObs δ) (invoke f y (k b)) (invoke g z (k c)).
Proof.
  iIntros "H #Hy". unfold invoke.
  set (δx := iconsV (λ _ : vl*vl, False%I) δ).
  set (δr := iconsC (iC TObs δ) δx).
  assert (HT : forall p, iC (var_cty 0) δr p ⊣⊢ iC TObs δ p).
  { intros p. change ((□ iC TObs δ p) ⊣⊢ iC TObs δ p)%I. iSplit; iIntros "#H"; done. }
  iApply (bi.equiv_entails_1_1 _ _ (E_proper _ _ HT _ _)).
  iApply (E_app_rel (TU (TArr (var_vty 0) (var_cty 0))) (var_cty 0) δr with "[H] []").
  - iApply (specialize_result δx _ _ _ _ _ (iC TObs δ)).
    iApply (E_app_rel (var_vty 1) (FTy (var_vty 0)) δx with "[H] Hy").
    iApply (E_fresh_app (TArr (var_vty 1) (FTy (var_vty 0))) δ _ _ _ _ (λ _, False%I) with "H").
  - cbn. iExists _,_. iSplit; first done. iModIntro.
    iApply (E_term _ (TVLam _ _) (TVLam _ _)).
    cbn. iExists _,_,_,_. iSplit; first done. iIntros "!>" (v w) "#bad". done.
Qed.
End target.

Theorem contextual : map trV Γ ⊢FPL WG Γ TObs (trc (body VTru)) ≅ WG Γ TObs (trc (body VFls)) : TObs.
Proof.
  apply M_sound; [apply (trW_typed _ _ TObs); tc | apply (trW_typed _ _ TObs); tc | |];
    rewrite wrap_yes wrap_no; intros Σ HG;
    iIntros "!>" (δ τv τc τv' τc' γ γ') "#G"; unfold invoke; cbn [subst_cm];
    rewrite !subst_fresh_app; iApply (decoder_observation δ with "[G] []").
  all: try (iApply (fund_c _ _ _ well_decoder with "G")).
  all: iApply ("G" $! 1 Y); done.
Qed.

Print Assumptions contextual.
