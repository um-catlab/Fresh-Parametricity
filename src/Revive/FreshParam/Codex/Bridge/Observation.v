(* A stack observes a completed ground run. The right state in the coupled
   ghost invariant bounds the allocated public names. The physical execution
   may already have additional private names; no correspondence is needed for
   unreachable garbage. Registering the next public pair catches up the bound. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre lifting adequacy.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Bridge Require Export Stacks.

Definition same_observation (x y : tval) : Prop :=
  (x = TVErr ∧ y = TVErr) ∨ ∃ b, x = TVHalt b ∧ y = TVHalt b ∧ (b = VTru ∨ b = VFls).
Definition witnesses (σ : list vty) (N : cm) (x : tval) : Prop :=
  ∃ σ' y, ⟨σ ∣ N⟩ ↦* ⟨σ' ∣ of_tval y⟩ ∧ same_observation x y.
Lemma witnesses_prefix σ N σ' N' x :
  ⟨σ ∣ N⟩ ↦* ⟨σ' ∣ N'⟩ → witnesses σ' N' x → witnesses σ N x.
Proof. intros Hs (τ & y & Hs' & Ho). exists τ,y. split; [eapply steps_app; eassumption | done]. Qed.

Section observations.
Context `{fplG Σ}.
Definition OE M N : iProp Σ :=
  ∀ (ρ σ : list vty), ⌜length ρ ≤ length σ⌝ → spec ρ -∗
    WP M {{ x, ⌜witnesses σ N x⌝ }}.
Lemma OE_term x y : same_observation x y → ⊢ OE (of_tval x) (of_tval y).
Proof.
  iIntros (Hxy ρ σ Hle) "_". iApply (wp_value' _ _ _ x). iPureIntro.
  exists σ,y. split; [constructor|done].
Qed.
Lemma OE_err : ⊢ OE Err Err.
Proof. iApply (OE_term TVErr TVErr). by left. Qed.
Lemma OE_expand_step M M1 N :
  (∀ σ, ⟨σ ∣ M⟩ ↦ ⟨σ ∣ M1⟩) → ▷ OE M1 N ⊢ OE M N.
Proof.
  iIntros (Hs) "HE". iIntros (ρ σ Hle) "Hs".
  iApply (wp_lift_pure_det_step_no_fork (E':=⊤) M M1).
  - intros s. do 4 eexists. apply step_prim_step, Hs.
  - intros s κ e2 s2 efs Hs'.
    destruct (step_det _ _ _ _ (prim_step_step _ _ _ _ _ _ Hs') _ _ (Hs s)) as [-> ->].
    destruct Hs' as [K e e' H1 H2 Hb]. inversion Hb; auto.
  - iApply step_fupd_intro; [done|]. iNext. iIntros "_". iApply ("HE" with "[%] Hs"). exact Hle.
Qed.
Lemma OE_steps_r M N N' :
  (∀ σ, ⟨σ ∣ N⟩ ↦* ⟨σ ∣ N'⟩) → OE M N' ⊢ OE M N.
Proof.
  iIntros (Hr) "HE". iIntros (ρ σ Hle) "Hs".
  iApply (wp_wand with "[HE Hs]"); [iApply ("HE" with "[%] Hs"); exact Hle|].
  iIntros (x) "%Hx". iPureIntro. eapply witnesses_prefix; [apply Hr|done].
Qed.
Lemma OE_expand M N M' N' :
  pure_steps M M' → pure_steps N N' → OE M' N' ⊢ OE M N.
Proof.
  intros Hl Hr. induction Hl.
  - apply OE_steps_r. intros. apply pure_steps_state, Hr.
  - iIntros "H". iApply OE_expand_step; [apply H0|]. iNext. iApply (IHHl with "H").
Qed.

Lemma OE_new_right s M A N :
  (∀ m, OE M (run s (vsubst1 N (VName m)))) -∗ OE M (run s (New A N)).
Proof.
  iIntros "H" (ρ σ Hle) "Hs". iApply (wp_wand with "[H Hs]").
  { iApply ("H" $! (length σ) ρ (σ ++ [A]) with "[%] Hs"). rewrite length_app /=. lia. }
  iIntros (x) "%Hx". iPureIntro. eapply witnesses_prefix; [econstructor; [apply run_step,S_New|constructor]|exact Hx].
Qed.

Lemma OE_new_left s A M N :
  (∀ n, OE (run s (vsubst1 M (VName n))) N) -∗ OE (run s (New A M)) N.
Proof.
  iIntros "HM" (ρ σ Hle) "Hs".
  iApply wp_lift_step; [apply run_new_nonterminal|]. iIntros (σ1 ns κ κs nt) "Hσ".
  iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
  { iPureIntro. do 4 eexists. apply step_prim_step, run_step, S_New. }
  iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
  pose proof (prim_step_step _ _ _ _ _ _ Hstep) as Hoper.
  destruct (step_det _ _ _ _ Hoper _ _ (run_step s _ _ _ _ (S_New σ1 A M))) as [-> ->].
  assert (efs = []) as -> by (destruct Hstep as [K e e' H1 H2 Hb]; inversion Hb; auto).
  iDestruct "Hσ" as (ρ' Bs Pm) "(HsR & Hbij & Hmap & %Hbound & %Hdom)".
  iModIntro. iSplitL "HsR Hbij Hmap".
  { iExists ρ',Bs,Pm. iFrame. iPureIntro. split; [|exact Hdom].
    intros n m Hin. destruct (Hbound _ _ Hin). rewrite length_app /=. lia. }
  iSplitL; [|done]. iApply ("HM" with "[%] Hs"). exact Hle.
Qed.

Lemma OE_new_spine (s t : spine) (R : VR) A A' M N :
  (∀ n m, named n m R -∗ OE (run s (vsubst1 M (VName n))) (run t (vsubst1 N (VName m)))) -∗
  OE (run s (New A M)) (run t (New A' N)).
Proof.
  iIntros "HM" (ρ σ Hle) "Hs".
  iApply wp_lift_step; [apply run_new_nonterminal|]. iIntros (σ1 ns κ κs nt) "Hσ".
  iApply fupd_mask_intro; [set_solver|]. iIntros "Hclose". iSplit.
  { iPureIntro. do 4 eexists. apply step_prim_step, run_step, S_New. }
  iNext. iIntros (e2 σ2 efs Hstep) "_". iMod "Hclose" as "_".
  pose proof (prim_step_step _ _ _ _ _ _ Hstep) as Hoper.
  destruct (step_det _ _ _ _ Hoper _ _ (run_step s _ _ _ _ (S_New σ1 A M))) as [-> ->].
  assert (efs = []) as -> by (destruct Hstep as [K e e' H1 H2 Hb]; inversion Hb; auto).
  iDestruct "Hσ" as (ρ' Bs Pm) "(HsR & Hbij & Hmap & %Hbound & %Hdom)".
  iDestruct (ghost_var_agree with "Hs HsR") as %<-.
  set (n := length σ1). set (m := length σ).
  iMod (saved_pred_alloc R DfracDiscarded) as (g) "#Hg"; [done |].
  iMod (gset_bij_own_extend n m with "Hbij") as "[Hbij #Hb]".
  { intros b' Hin. destruct (Hbound _ _ Hin) as [Hlt _]. unfold n in Hlt. lia. }
  { intros a' Hin. destruct (Hbound _ _ Hin) as [_ Hlt]. unfold m in Hlt. lia. }
  iMod (ghost_map_insert_persist (n, m) g with "Hmap") as "[Hmap #Hp]".
  { destruct (Pm !! (n, m)) eqn:Ep; [| reflexivity]. exfalso.
    destruct (Hbound _ _ (Hdom (n, m) ltac:(rewrite Ep; eauto))) as [Hlt _]. unfold n in Hlt. lia. }
  iMod (ghost_var_update_halves (σ ++ [A']) with "Hs HsR") as "[Hs HsR]".
  iModIntro. iSplitL "HsR Hbij Hmap".
  { iExists (σ ++ [A']), ({[(n, m)]} ∪ Bs), (<[(n, m) := g]> Pm). iFrame.
    iPureIntro. split.
    - intros n0 m0 Hin. rewrite !length_app /=.
      apply elem_of_union in Hin as [Hin | Hin].
      + apply elem_of_singleton in Hin. injection Hin as -> ->. unfold n, m. lia.
      + destruct (Hbound _ _ Hin). lia.
    - intros nm Hnm. destruct (decide (nm = (n, m))) as [-> | Hne]; [set_solver |].
      rewrite lookup_insert_ne in Hnm; [| congruence]. apply elem_of_union_r, Hdom, Hnm. }
  iSplitL; [|done]. iApply (wp_wand with "[Hs HM]").
  { iDestruct ("HM" $! n m with "[]") as "Hx"; [iExists g; iFrame "Hb Hp Hg"|].
    iApply ("Hx" $! (σ ++ [A']) (σ ++ [A']) with "[%] Hs"). lia. }
  iIntros (x) "%Hx". iPureIntro. eapply witnesses_prefix; [econstructor; [apply run_step,S_New|constructor]|exact Hx].
Qed.
End observations.

Theorem OE_outcome M N :
  (∀ Σ `{fplG Σ}, ⊢ OE M N) →
  (∀ b, halts M b → halts N b) ∧ (errs M → errs N).
Proof.
  intros H. assert (Had : adequate NotStuck M [] (λ x _, witnesses [] N x)).
  { apply (wp_adequacy_gen HasLc fplΣ fpl_lang NotStuck M [] (witnesses [] N)). intros Hinv κs.
    iMod (ghost_var_alloc ([] : list vty)) as (γS0) "[Hs1 Hs2]".
    iMod (gset_bij_own_alloc_empty (A := nat) (B := nat)) as (γB0) "Hb".
    iMod (ghost_map_alloc_empty (K := nat * nat) (V := gname)) as (γP0) "Hp".
    pose (HG := FplG fplΣ Hinv _ _ _ _ γS0 γB0 γP0).
    iModIntro. iExists (λ σ _, @sinterp fplΣ HG σ), (λ _, True%I). iSplitL "Hs2 Hb Hp".
    { iExists [], ∅, ∅. iFrame. iPureIntro. split; [set_solver | intros nm [x Hx]; rewrite lookup_empty in Hx; discriminate]. }
    iApply (H fplΣ HG $! [] [] with "[%] Hs1"). done. }
  split.
  - intros b [σ Hh]. destruct (adequate_result _ _ _ _ Had [] σ (TVHalt b) (steps_erased _ _ _ _ Hh))
      as (σ' & y & Hy & [[Ht _] | (b' & Hb & -> & _)]); [discriminate|].
    injection Hb as <-. exists σ'. exact Hy.
  - intros [σ He]. destruct (adequate_result _ _ _ _ Had [] σ TVErr (steps_erased _ _ _ _ He))
      as (σ' & y & Hy & [[_ ->]|(b & Hb & _)]); [exists σ'; exact Hy|discriminate].
Qed.
Print Assumptions OE_outcome.
