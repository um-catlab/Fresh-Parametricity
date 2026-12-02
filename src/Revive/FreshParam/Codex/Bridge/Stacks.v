(* Extensional computation tests are elimination stacks. The target's
   operational relation is closed under pure expansion and under simultaneous
   allocation anywhere in these stacks. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre lifting.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate OblTests.
From Revive.FreshParam.Codex.Bridge Require Export Fresh.

Definition spine := list citem.
Fixpoint run (s : spine) (M : cm) : cm :=
  match s with
  | [] => M
  | k :: s' => run s' (fill_citem k M)
  end.

Lemma run_step s : ∀ L M L' M', ⟨L ∣ M⟩ ↦ ⟨L' ∣ M'⟩ →
  ⟨L ∣ run s M⟩ ↦ ⟨L' ∣ run s M'⟩.
Proof. induction s; intros; simpl; [done|]. apply IHs. destruct a; constructor; done. Qed.

Inductive pure_steps : cm → cm → Prop :=
| PS_refl M : pure_steps M M
| PS_cons M N Q : (∀ L, ⟨L ∣ M⟩ ↦ ⟨L ∣ N⟩) → pure_steps N Q → pure_steps M Q.

Lemma run_pure s M N : pure_steps M N → pure_steps (run s M) (run s N).
Proof. induction 1; [constructor|]. econstructor; [intros; apply run_step, H|exact IHpure_steps]. Qed.
Lemma pure_steps_state L M N : pure_steps M N → ⟨L ∣ M⟩ ↦* ⟨L ∣ N⟩.
Proof. induction 1; [constructor|]. econstructor; auto. Qed.

Section stack_rules.
Context `{fplG Σ}.
Lemma E_expand_step T M M1 N :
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
Lemma E_expand T M N M' N' :
  pure_steps M M' → pure_steps N N' → E T M' N' ⊢ E T M N.
Proof.
  intros Hl Hr. induction Hl.
  - apply E_steps_r. intros. apply pure_steps_state, Hr.
  - iIntros "H". iApply E_expand_step; [apply H0|]. iNext. iApply (IHHl with "H").
Qed.

Lemma run_new_nonterminal s A M : to_tval (run s (New A M)) = None.
Proof.
  assert (Hn : ∀ K N, to_tval N = None → to_tval (run K N) = None).
  { induction K; intros; simpl; [done|]. apply IHK. destruct a; done. }
  apply Hn; done.
Qed.

Lemma E_new_spine (s s' : spine) (T : TR) (R : VR) A1 A2 M M' :
  (∀ n m, named n m R -∗ E T (run s (vsubst1 M (VName n))) (run s' (vsubst1 M' (VName m)))) -∗
  E T (run s (New A1 M)) (run s' (New A2 M')).
Proof.
  iIntros "HM". iIntros (ΣR) "Hs".
  iApply wp_lift_step; [apply run_new_nonterminal|]. iIntros (σ1 ns κ κs nt) "Hσ".
  iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
  { iPureIntro. do 4 eexists. apply step_prim_step, run_step, S_New. }
  iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
  pose proof (prim_step_step _ _ _ _ _ _ Hstep) as Hoper.
  destruct (step_det _ _ _ _ Hoper _ _
    (run_step s _ _ _ _ (S_New σ1 A1 M))) as [-> ->].
  assert (efs = []) as -> by (destruct Hstep as [K e e' H1 H2 Hb]; inversion Hb; auto).
  iDestruct "Hσ" as (ΣR0 Bs Pm) "(HsR & Hbij & Hmap & %Hbound & %Hdom)".
  iDestruct (ghost_var_agree with "Hs HsR") as %<-.
  set (n := length σ1). set (m := length ΣR).
  iMod (saved_pred_alloc R DfracDiscarded) as (g) "#Hg"; [done |].
  iMod (gset_bij_own_extend n m with "Hbij") as "[Hbij #Hb]".
  { intros b' Hin. destruct (Hbound _ _ Hin) as [Hlt _]. unfold n in Hlt. lia. }
  { intros a' Hin. destruct (Hbound _ _ Hin) as [_ Hlt]. unfold m in Hlt. lia. }
  iMod (ghost_map_insert_persist (n, m) g with "Hmap") as "[Hmap #Hp]".
  { destruct (Pm !! (n, m)) eqn:Ep; [| reflexivity]. exfalso.
    destruct (Hbound _ _ (Hdom (n, m) ltac:(rewrite Ep; eauto))) as [Hlt _]. unfold n in Hlt. lia. }
  iMod (ghost_var_update_halves (ΣR ++ [A2]) with "Hs HsR") as "[Hs HsR]".
  iModIntro. iSplitL "HsR Hbij Hmap".
  { iExists (ΣR ++ [A2]), ({[(n, m)]} ∪ Bs), (<[(n, m) := g]> Pm). iFrame.
    iPureIntro. split.
    - intros n0 m0 Hin. rewrite !length_app. cbn.
      apply elem_of_union in Hin as [Hin | Hin].
      + apply elem_of_singleton in Hin. injection Hin as -> ->. unfold n, m. lia.
      + destruct (Hbound _ _ Hin). lia.
    - intros nm Hnm. destruct (decide (nm = (n, m))) as [-> | Hne]; [set_solver |].
      rewrite lookup_insert_ne in Hnm; [| congruence]. apply elem_of_union_r, Hdom, Hnm. }
  iSplitL; [| done].
  iApply (wp_wand with "[Hs HM]").
  { iApply ("HM" $! n m with "[] Hs"). iExists g. iFrame "Hb Hp Hg". }
  iIntros (t) "H". iDestruct "H" as (ΣR' t') "(%Hr & Hs & HT)". iExists ΣR', t'. iFrame "Hs HT".
  iPureIntro. econstructor; [apply run_step, S_New | exact Hr].
Qed.
End stack_rules.
