(* Two meanings of a separating case argument. The existing Case evidence
   records a saved invariant and can be duplicated. Generating the pair of
   keys is the operation that extends the world with a fresh resource. *)
From iris.proofmode Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.Codex.Bridge Require Import TTBoundary.

Section cases.
Context `{fplG Σ}.

Lemma case_implication n m (R : @VR Σ) (P : iProp Σ) :
  (named n m R → P) ⊣⊢ (named n m R -∗ P).
Proof. rewrite bi.persistent_impl_wand_affinely bi.affine_affinely. done. Qed.

Lemma exclusive_case_cannot_contract (P : iProp Σ) :
  (P ⊢ P ∗ P) → (P ∗ P ⊢ False) → (P ⊢ False).
Proof. intros Hdup Hexclusive. etrans; [exact Hdup|exact Hexclusive]. Qed.

Theorem fresh_pair_rule d B δ A A' M N (R : @VR Σ) :
  □ (∀ n m, named n m R -∗
      tC d B δ (App (TAppV M A) (VName n)) (App (TAppV N A') (VName m))) -∗
  tC d B δ (fresh_app M A) (fresh_app N A').
Proof.
  iIntros "#H". iApply (TT_new _ R). iIntros "!>" (n m) "#Hnm".
  rewrite !fresh_step. iApply ("H" with "Hnm").
Qed.
End cases.
Print Assumptions fresh_pair_rule.
Print Assumptions case_implication.
