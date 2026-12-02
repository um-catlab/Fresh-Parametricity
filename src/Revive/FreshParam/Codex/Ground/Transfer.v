(* The observation-type instance quantifies over all PL proofs, including
   proofs using impredicativity, identity extension, error and fix. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy CtxEquiv PLLogic.
From Revive.FreshParam.Codex.Logic Require Import GroundContext.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Theorem ground_transfer_from_outcomes M N :
  [] ⊢PLc M : TObs -> [] ⊢PLc N : TObs -> same_outcome M N ->
  ctx_equiv FPL [] (WG [] TObs (trc M)) (WG [] TObs (trc N)) TObs.
Proof.
  intros HM HN [Hb He]. apply ground_context.
  - exact (trW_typed _ _ _ HM).
  - exact (trW_typed _ _ _ HN).
  - intros tv tc g tv' tc' g' L o. cbn [WG Wvars Wc].
    rewrite (translated_ground_outcome _ _ _ _ _ _ HM), (translated_ground_outcome _ _ _ _ _ _ HN).
    destruct o as [b|]; [apply Hb|apply He].
Qed.

Theorem closed_ground_transfer M N :
  [] ⊢PLc M : TObs -> [] ⊢PLc N : TObs -> [] ⨾ [] ⨾ [] ⊩ PEqC TObs M N ->
  ctx_equiv FPL [] (WG [] TObs (trc M)) (WG [] TObs (trc N)) TObs.
Proof.
  intros HM HN HD. apply ground_transfer_from_outcomes; [exact HM|exact HN|].
  destruct (adequacy _ _ _ _ HM HN HD) as [_ [_ HC]].
  exact (HC CHole (CT_Hole PL [] TObs)).
Qed.

Print Assumptions closed_ground_transfer.
