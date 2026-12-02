(* A two-run Iris world genuinely does not admit single-world transitivity at
   the target type Case Bool. This uses the current FPL logical relation and
   a state satisfying its invariant, with two legal fresh names on either side. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSound.
Import ListNotations.

Definition cap `{fplG Σ} n m := iV (TCase TBool) δ0 (VName n,VName m).
Definition left_heap := [TBool; TBool].
Definition right_heap := [TBool; TBool; TBool].

Lemma cap_conflict `{fplG Σ} n m k : m <> k -> cap n m -∗ cap n k -∗ False.
Proof.
  intros Hne. iDestruct 1 as (a b) "(%Eq & H)". injection Eq as <- <-.
  iDestruct 1 as (a b) "(%Eq & H')". injection Eq as <- <-.
  iDestruct "H" as (γ) "(H & _ & _)". iDestruct "H'" as (g) "(H' & _ & _)".
  iDestruct (gset_bij_own_elem_agree with "H H'") as %Heq. iPureIntro. exact (Hne (proj1 Heq eq_refl)).
Qed.

Lemma offset_ghost `{fplG Σ} : ⊢ |==> ∃ (HG : fplG Σ),
  @sinterp _ HG left_heap ∗ @spec _ HG right_heap ∗ @cap _ HG 0 1 ∗ @cap _ HG 1 2.
Proof.
  iMod (ghost_var_alloc right_heap) as (gs) "[Hs HR]".
  iMod (gset_bij_own_alloc_empty (A := nat) (B := nat)) as (gb) "Hb".
  iMod (ghost_map_alloc_empty (K := nat * nat) (V := gname)) as (gp) "Hp".
  pose (HG := FplG Σ fpl_invG fpl_specG fpl_bijG fpl_mapG fpl_predG gs gb gp).
  pose (R := @iV _ HG TBool (@δ0 _ HG)).
  iMod (saved_pred_alloc R DfracDiscarded) as (s) "#Hs0"; [done |].
  iMod (saved_pred_alloc R DfracDiscarded) as (t) "#Hs1"; [done |].
  iMod (gset_bij_own_extend 0 1 with "Hb") as "[Hb #Hb0]"; [set_solver|set_solver|].
  iMod (gset_bij_own_extend 1 2 with "Hb") as "[Hb #Hb1]"; [set_solver|set_solver|].
  iMod (ghost_map_insert_persist (0,1) s with "Hp") as "[Hp #Hp0]"; [done|].
  iMod (ghost_map_insert_persist (1,2) t with "Hp") as "[Hp #Hp1]"; [done|].
  iModIntro. iExists HG. iSplitL "Hs Hb Hp".
  - iExists right_heap, _, _. iFrame "Hs Hb Hp". iPureIntro. split.
    + intros n m Hin. simpl. set_solver.
    + intros nm [z Ez]. destruct (decide (nm = (1,2))) as [->|H1]; [set_solver |].
      rewrite lookup_insert_ne in Ez; [|congruence].
      destruct (decide (nm = (0,1))) as [->|H0]; [set_solver |].
      rewrite lookup_insert_ne in Ez; [rewrite lookup_empty in Ez; discriminate | congruence].
  - iFrame "HR". iSplit.
    + iExists 0,1. iSplit; [done|]. iExists s; iFrame "Hb0 Hp0 Hs0".
    + iExists 1,2. iSplit; [done|]. iExists t; iFrame "Hb1 Hp1 Hs1".
Qed.

Theorem same_world_transitivity_fails :
  ~ (forall Σ (HG : fplG Σ), @sinterp _ HG left_heap -∗ @spec _ HG right_heap -∗
       @cap _ HG 0 1 -∗ @cap _ HG 1 2 -∗ @cap _ HG 0 2).
Proof.
  intro H.
  assert (HE : forall Σ `{fplG Σ}, ⊢ E (iC TObs δ0) (Halt VTru) (Halt VFls)).
  { intros. iIntros (L) "Hs". iApply wp_fupd. iApply (wp_value' _ _ _ (TVHalt VTru)).
    iMod offset_ghost as (HG) "(HW & HR & #H1 & #H2)".
    iPoseProof (H _ HG with "HW HR H1 H2") as "H3".
    iExFalso. iApply (@cap_conflict _ HG 0 1 2 ltac:(congruence) with "H1 H3"). }
  destruct (proj1 (M_outcome _ _ HE) VTru ltac:(exists []; constructor)) as (L & Hbad).
  inversion Hbad; subst. match goal with Hs : step _ (Halt _) _ _ |- _ => inversion Hs end.
Qed.

Print Assumptions same_world_transitivity_fails.
