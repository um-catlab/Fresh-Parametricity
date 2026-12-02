(* Two fresh names can be registered with a semantic relation chosen by the
   client of the polymorphic term. This is the raw allocation case of the
   target fundamental lemma, generalized from the interpretation of a fixed
   type to the relation chosen at a type instantiation. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre ectx_lifting.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export FPLSound.
Section fresh.
Context `{fplG Σ}.
Lemma E_new_rel (T : TR) (R : VR) A1 A2 M M' :
  (∀ n m, named n m R -∗ E T (vsubst1 M (VName n)) (vsubst1 M' (VName m))) -∗
  E T (New A1 M) (New A2 M').
Proof.
  iIntros "HM".
  iIntros (ΣR) "Hs".
  iApply wp_lift_base_step; [done |]. iIntros (σ1 ns κ κs nt) "Hσ".
  iDestruct "Hσ" as (ΣR0 Bs Pm) "(HsR & Hbij & Hmap & %Hbound & %Hdom)".
  iDestruct (ghost_var_agree with "Hs HsR") as %<-.
  iApply fupd_mask_intro; [set_solver |]. iIntros "Hclose".
  iSplit; [iPureIntro; do 4 eexists; apply B_New |].
  iNext. iIntros (e2 σ2 efs Hstep) "_". inversion Hstep; subst. iMod "Hclose" as "_".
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
  iPureIntro. econstructor; [apply S_New | exact Hr].
Qed.

Lemma E_app_rel A B δ M M' v v' :
  E (iC (TArr A B) δ) M M' -∗ iV A δ (v, v') -∗
  E (iC B δ) (App M v) (App M' v').
Proof.
  iIntros "HM #Hv". iApply (E_bind_app with "HM"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (A1 M1 A2 M2) "[%Eq #H]". injection Eq as -> ->.
  iApply E_beta_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
  iApply "H". done.
Qed.

Lemma E_tappV_rel δ M M' B A A' (R : VR) :
  E (iC (TAllV B) δ) M M' -∗
  E (iC B (iconsV R δ)) (TAppV M A) (TAppV M' A').
Proof.
  iIntros "HM". iApply (E_bind_tappV with "HM"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (K K') "[%Eq #H]". injection Eq as -> ->.
  iApply E_betaV_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
  iApply "H".
Qed.

(* Application at a fresh case exposes the ordinary parametric universal
   elimination: the caller chooses a relation R between the two argument
   types, just as in the source relational interpretation. *)
Definition fresh_app (M : cm) A :=
  New A (App (TAppV (ren_cm id id unscoped.shift M) A) (var_vl 0)).

Lemma subst_fresh_app M A τv τc γ :
  subst_cm τv τc γ (fresh_app M A) =
  fresh_app (subst_cm τv τc γ M) (subst_vty τv τc A).
Proof.
  unfold fresh_app. cbn. f_equal. f_equal. f_equal. asimpl.
  apply ext_cm; [intros n | intros n | intros n]; reflexivity.
    apply ext_vty; intros n; unfold_ups; asimpl; reflexivity.
Qed.

Lemma fresh_step M A n :
  vsubst1 (App (TAppV (ren_cm id id unscoped.shift M) A) (var_vl 0)) (VName n) =
  App (TAppV M A) (VName n).
Proof. unfold vsubst1. asimpl. reflexivity. Qed.

Lemma E_fresh_app B δ M N A A' (R : VR) :
  E (iC (TAllV (TArr (TCase (var_vty 0)) B)) δ) M N -∗
  E (iC B (iconsV R δ)) (fresh_app M A) (fresh_app N A').
Proof.
  iIntros "H". iApply (E_new_rel _ (iV (var_vty 0) (iconsV R δ))).
  iIntros (n m) "#Hnm". rewrite !fresh_step.
  iApply (E_app_rel (TCase (var_vty 0)) with "[H] []").
  - iApply (E_tappV_rel with "H").
  - cbn. iExists n,m. iSplit; [done|iExact "Hnm"].
Qed.

End fresh.
Print Assumptions E_new_rel.
Print Assumptions E_fresh_app.
