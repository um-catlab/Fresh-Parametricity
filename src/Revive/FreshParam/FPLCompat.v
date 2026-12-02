(* Compatibility lemmas for M: each L_FPL construct preserves the open relation. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre ectx_lifting.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export FPLModel FPLSubst.

Section compat.
Context `{fplG Σ}.

(* related substitutions for Γ; type annotations are substituted freely on each side *)
Definition Gctx (Γ : list vty) (δ : ienv) (γ γ' : nat → vl) : iProp Σ :=
  □ ∀ x A, ⌜nth_error Γ x = Some A⌝ → iV A δ (γ x, γ' x).

Definition orelC Γ M M' B : iProp Σ :=
  □ ∀ δ τv τc τv' τc' γ γ', Gctx Γ δ γ γ' -∗ E (iC B δ) (subst_cm τv τc γ M) (subst_cm τv' τc' γ' M').
Definition orelV Γ V V' A : iProp Σ :=
  □ ∀ δ τv τc τv' τc' γ γ', Gctx Γ δ γ γ' -∗ iV A δ (subst_vl τv τc γ V, subst_vl τv' τc' γ' V').

Global Instance Gctx_persistent Γ δ γ γ' : Persistent (Gctx Γ δ γ γ').
Proof. apply _. Qed.

Lemma Gctx_cons Γ δ γ γ' A v v' : Gctx Γ δ γ γ' -∗ iV A δ (v, v') -∗ Gctx (A :: Γ) δ (scons v γ) (scons v' γ').
Proof.
  iIntros "#G #Hv !>" ([|x] B HB); cbn in HB; [injection HB as <-; iExact "Hv" | iApply "G"; done].
Qed.

Lemma Gctx_shiftV Γ δ γ γ' R : Gctx Γ δ γ γ' -∗ Gctx (shiftV Γ) (iconsV R δ) γ γ'.
Proof.
  iIntros "#G !>" (x A' HA). unfold shiftV in HA. rewrite nth_error_map in HA.
  destruct (nth_error Γ x) as [A|] eqn:E; [| discriminate]. injection HA as <-.
  rewrite ishift_V. iApply "G"; done.
Qed.

Lemma Gctx_shiftC Γ δ γ γ' R : Gctx Γ δ γ γ' -∗ Gctx (shiftC Γ) (iconsC R δ) γ γ'.
Proof.
  iIntros "#G !>" (x A' HA). unfold shiftC in HA. rewrite nth_error_map in HA.
  destruct (nth_error Γ x) as [A|] eqn:E; [| discriminate]. injection HA as <-.
  rewrite ishiftc_V. iApply "G"; done.
Qed.

(* ---------- One step on the left ---------- *)

Ltac pure_l := iApply E_pure_l; [reflexivity | intros; constructor; done | intros ????? Hb; inversion Hb; subst; auto |].

Lemma E_force_l T M M' : ▷ E T M M' ⊢ E T (Force (VThunk M)) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_beta_l T A M v M' : ▷ E T (vsubst1 M v) M' ⊢ E T (App (Lam A M) v) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_betaV_l T M A M' : ▷ E T (tsubstV M A) M' ⊢ E T (TAppV (TLamV M) A) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_betaC_l T M B M' : ▷ E T (tsubstC M B) M' ⊢ E T (TAppC (TLamC M) B) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_recT_l T M N M' : ▷ E T M M' ⊢ E T (RecB VTru M N) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_recF_l T M N M' : ▷ E T N M' ⊢ E T (RecB VFls M N) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_recProd_l T V W M M' : ▷ E T (vsubst2 M V W) M' ⊢ E T (RecProd (VPair V W) M) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_fix_l T B M M' : ▷ E T (vsubst1 M (VThunk (Fix B M))) M' ⊢ E T (Fix B M) M'.
Proof. iIntros "H". pure_l. done. Qed.
Lemma E_match_l T n V M N M' : ▷ E T (vsubst1 M V) M' ⊢ E T (RecOSum (VName n) (VInj (VName n) V) M N) M'.
Proof. iIntros "H". iApply E_pure_l; [reflexivity | intros; apply B_Match | | done].
  intros ????? Hb; inversion Hb; subst; auto; contradiction. Qed.
Lemma E_nomatch_l T n m V M N M' : n ≠ m → ▷ E T N M' ⊢ E T (RecOSum (VName n) (VInj (VName m) V) M N) M'.
Proof. iIntros (Hnm) "H". iApply E_pure_l; [reflexivity | intros; apply B_NoMatch, Hnm | | done].
  intros ????? Hb; inversion Hb; subst; auto; contradiction. Qed.

Lemma step1 Σ0 M N : ⟨Σ0 ∣ M⟩ ↦ ⟨Σ0 ∣ N⟩ → ⟨Σ0 ∣ M⟩ ↦* ⟨Σ0 ∣ N⟩.
Proof. intros Hs. econstructor; [exact Hs | constructor]. Qed.

(* ---------- Values ---------- *)

Lemma cv_var Γ x A : nth_error Γ x = Some A → ⊢ orelV Γ (var_vl x) (var_vl x) A.
Proof. iIntros (Hx); iIntros "!>" (δ τv τc τv' τc' γ γ') "#G". iApply "G"; done. Qed.

Lemma cv_true Γ : ⊢ orelV Γ VTru VTru TBool.
Proof. iIntros "!>" (δ τv τc τv' τc' γ γ') "#G". cbn. iPureIntro. auto. Qed.
Lemma cv_false Γ : ⊢ orelV Γ VFls VFls TBool.
Proof. iIntros "!>" (δ τv τc τv' τc' γ γ') "#G". cbn. iPureIntro. auto. Qed.

Lemma cv_pair Γ V V' W W' A A' :
  orelV Γ V V' A -∗ orelV Γ W W' A' -∗ orelV Γ (VPair V W) (VPair V' W') (TProd A A').
Proof.
  iIntros "#HV #HW !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iExists _, _, _, _. iSplit; [done |]. iSplit; [iApply "HV" | iApply "HW"]; done.
Qed.

Lemma cv_thunk Γ M M' B : orelC Γ M M' B -∗ orelV Γ (VThunk M) (VThunk M') (TU B).
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iExists _, _. iSplit; [done |]. iModIntro. iApply "HM"; done.
Qed.

(* ---------- Computations ---------- *)

Lemma cc_force Γ V V' B : orelV Γ V V' (TU B) -∗ orelC Γ (Force V) (Force V') B.
Proof.
  iIntros "#HV !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iDestruct ("HV" with "G") as (M M') "[%Ep #HE]". injection Ep as -> ->.
  iApply E_force_l. iNext. iApply (E_steps_r _ _ _ M'); [intros; apply step1; constructor | done].
Qed.

Lemma cc_lam Γ A1 A2 A M M' B : orelC (A :: Γ) M M' B -∗ orelC Γ (Lam A1 M) (Lam A2 M') (TArr A B).
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iApply (E_term _ (TVLam _ _) (TVLam _ _)). iExists _, _, _, _. iSplit; [done |].
  iIntros "!>" (v v') "#Hv". rewrite !sub_vl1. iApply "HM". iApply (Gctx_cons with "G Hv").
Qed.

Lemma cc_app Γ M M' V V' A B :
  orelC Γ M M' (TArr A B) -∗ orelV Γ V V' A -∗ orelC Γ (App M V) (App M' V') B.
Proof.
  iIntros "#HM #HV !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iApply (E_bind_app with "(HM G)"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (A1 M1 A2 M1') "[%Ep #Hf]". injection Ep as -> ->. cbn.
  iApply E_beta_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
  iApply "Hf". iApply ("HV" with "G").
Qed.

Lemma E_bind_tappV T T1 M M' A A' :
  E T1 M M' -∗ □ (∀ t t', T1 (t, t') -∗ E T (TAppV (of_tval t) A) (TAppV (of_tval t') A')) -∗
  E T (TAppV M A) (TAppV M' A').
Proof.
  iIntros "HE #Hk" (ΣR) "Hs".
  iApply (wp_bind (@ectxi_language.fill_item fpl_ectxi_lang (TAppVCtx A))).
  iApply (wp_wand with "(HE Hs)"). iIntros (t) "H".
  iDestruct "H" as (ΣR1 t') "(%Hr & Hs & [[-> ->] | HT])".
  - cbn. iApply (wp_pure_base (TAppV Err A) Err);
      [reflexivity | intros; constructor | intros ????? Hb; inversion Hb; auto |].
    iNext. iApply (wp_value' _ _ _ TVErr). iExists ΣR1, TVErr. iFrame "Hs". iSplitR; [| by iLeft].
    iPureIntro. exact (steps_snoc _ _ _ _ _ _ (steps_ctx (λ X, TAppV X A') (λ _ _ _ _ Hs, S_AppV _ _ _ _ _ Hs) _ _ _ _ Hr)
                         (S_ErrAppV _ _)).
  - iApply (wp_wand with "(Hk HT Hs)"). iIntros (u) "H".
    iDestruct "H" as (ΣR2 u') "(%Hr2 & Hs & HT)". iExists ΣR2, u'. iFrame "Hs HT". iPureIntro.
    exact (steps_app _ _ _ _ _ _ (steps_ctx (λ X, TAppV X A') (λ _ _ _ _ Hs, S_AppV _ _ _ _ _ Hs) _ _ _ _ Hr) Hr2).
Qed.

Lemma E_bind_tappC T T1 M M' B B' :
  E T1 M M' -∗ □ (∀ t t', T1 (t, t') -∗ E T (TAppC (of_tval t) B) (TAppC (of_tval t') B')) -∗
  E T (TAppC M B) (TAppC M' B').
Proof.
  iIntros "HE #Hk" (ΣR) "Hs".
  iApply (wp_bind (@ectxi_language.fill_item fpl_ectxi_lang (TAppCCtx B))).
  iApply (wp_wand with "(HE Hs)"). iIntros (t) "H".
  iDestruct "H" as (ΣR1 t') "(%Hr & Hs & [[-> ->] | HT])".
  - cbn. iApply (wp_pure_base (TAppC Err B) Err);
      [reflexivity | intros; constructor | intros ????? Hb; inversion Hb; auto |].
    iNext. iApply (wp_value' _ _ _ TVErr). iExists ΣR1, TVErr. iFrame "Hs". iSplitR; [| by iLeft].
    iPureIntro. exact (steps_snoc _ _ _ _ _ _ (steps_ctx (λ X, TAppC X B') (λ _ _ _ _ Hs, S_AppC _ _ _ _ _ Hs) _ _ _ _ Hr)
                         (S_ErrAppC _ _)).
  - iApply (wp_wand with "(Hk HT Hs)"). iIntros (u) "H".
    iDestruct "H" as (ΣR2 u') "(%Hr2 & Hs & HT)". iExists ΣR2, u'. iFrame "Hs HT". iPureIntro.
    exact (steps_app _ _ _ _ _ _ (steps_ctx (λ X, TAppC X B') (λ _ _ _ _ Hs, S_AppC _ _ _ _ _ Hs) _ _ _ _ Hr) Hr2).
Qed.

Lemma cc_tlamV Γ M M' B : orelC (shiftV Γ) M M' B -∗ orelC Γ (TLamV M) (TLamV M') (TAllV B).
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iApply (E_term _ (TVTLamV _) (TVTLamV _)). iExists _, _. iSplit; [done |].
  iIntros "!>" (A1 A2 R). rewrite !sub_tyV. iApply "HM". iApply (Gctx_shiftV with "G").
Qed.

Lemma cc_tappV Γ M M' B A :
  orelC Γ M M' (TAllV B) -∗ orelC Γ (TAppV M A) (TAppV M' A) (vinst B A).
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iApply (E_bind_tappV with "(HM G)"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (M1 M1') "[%Ep #Hf]". injection Ep as -> ->. cbn.
  iApply E_betaV_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
  rewrite (E_proper _ _ (ivinst B A δ)). iApply "Hf".
Qed.

Lemma cc_tlamC Γ M M' B : orelC (shiftC Γ) M M' B -∗ orelC Γ (TLamC M) (TLamC M') (TAllC B).
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iApply (E_term _ (TVTLamC _) (TVTLamC _)). iExists _, _. iSplit; [done |].
  iIntros "!>" (B1 B2 R). rewrite !sub_tyC. iApply "HM". iApply (Gctx_shiftC with "G").
Qed.

Lemma cc_tappC Γ M M' B B' :
  orelC Γ M M' (TAllC B) -∗ orelC Γ (TAppC M B') (TAppC M' B') (cinst B B').
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iApply (E_bind_tappC with "(HM G)"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (M1 M1') "[%Ep #Hf]". injection Ep as -> ->. cbn.
  iApply E_betaC_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
  rewrite (E_proper _ _ (icinst B B' δ)). iApply "Hf".
Qed.

Lemma cc_recB Γ V V' M M' N N' B :
  orelV Γ V V' TBool -∗ orelC Γ M M' B -∗ orelC Γ N N' B -∗ orelC Γ (RecB V M N) (RecB V' M' N') B.
Proof.
  iIntros "#HV #HM #HN !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iDestruct ("HV" with "G") as %[[-> ->] | [-> ->]].
  - iApply E_recT_l. iNext. iApply E_steps_r; [intros; apply step1; constructor | iApply "HM"; done].
  - iApply E_recF_l. iNext. iApply E_steps_r; [intros; apply step1; constructor | iApply "HN"; done].
Qed.

Lemma cc_recProd Γ V V' M M' A A' B :
  orelV Γ V V' (TProd A A') -∗ orelC (A' :: A :: Γ) M M' B -∗ orelC Γ (RecProd V M) (RecProd V' M') B.
Proof.
  iIntros "#HV #HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iDestruct ("HV" with "G") as (v1 v2 w1 w2) "(%Ep & #H1 & #H2)". injection Ep as -> ->.
  iApply E_recProd_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
  rewrite !sub_vl2. iApply "HM". iApply (Gctx_cons with "[] H2"). iApply (Gctx_cons with "G H1").
Qed.

Lemma cc_halt Γ V V' : orelV Γ V V' TBool -∗ orelC Γ (Halt V) (Halt V') TObs.
Proof.
  iIntros "#HV !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iDestruct ("HV" with "G") as %Hb.
  iApply (E_term _ (TVHalt _) (TVHalt _)). cbn.
  destruct Hb as [[-> ->] | [-> ->]]; iExists _; iPureIntro; split; auto.
Qed.

Lemma cc_err Γ B : ⊢ orelC Γ Err Err B.
Proof. iIntros "!>" (δ τv τc τv' τc' γ γ') "#G". cbn. iApply E_err. Qed.

Lemma cc_fix Γ B1 B2 M M' B : orelC (TU B :: Γ) M M' B -∗ orelC Γ (Fix B1 M) (Fix B2 M') B.
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  set (M1 := subst_cm (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl γ) M).
  set (M1' := subst_cm (up_vl_vty τv') (up_vl_cty τc') (up_vl_vl γ') M').
  iAssert (□ E (iC B δ) (Fix (subst_cty τv τc B1) M1) (Fix (subst_cty τv' τc' B2) M1'))%I as "#Hfix".
  { iLöb as "IH". iModIntro. iApply E_fix_l. iNext.
    iApply E_steps_r; [intros; apply step1; constructor |].
    unfold M1, M1'. rewrite !sub_vl1. iApply "HM". iApply (Gctx_cons with "G").
    cbn. iExists _, _. iSplit; [done |]. iExact "IH". }
  iExact "Hfix".
Qed.

(* ---------- Case names ---------- *)

Lemma cv_inj Γ s s' V V' A :
  orelV Γ s s' (TCase A) -∗ orelV Γ V V' A -∗ orelV Γ (VInj s V) (VInj s' V') TOSum.
Proof.
  iIntros "#Hs #HV !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iDestruct ("Hs" with "G") as (n m) "[%Ep #Hn]". injection Ep as -> ->.
  iExists n, m, (iV A δ), _, _. iSplit; [done |]. iFrame "Hn". iNext. iModIntro. iApply ("HV" with "G").
Qed.

Lemma cc_recOSum Γ s s' V V' M M' N N' A B :
  orelV Γ s s' (TCase A) -∗ orelV Γ V V' TOSum -∗ orelC (A :: Γ) M M' B -∗ orelC Γ N N' B -∗
  orelC Γ (RecOSum s V M N) (RecOSum s' V' M' N') B.
Proof.
  iIntros "#Hs #HV #HM #HN !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  iDestruct ("Hs" with "G") as (n m) "[%Ep #Hn]". injection Ep as -> ->.
  iDestruct ("HV" with "G") as (n' m' R v v') "(%Ep & #Hn' & #HR)". injection Ep as -> ->.
  iDestruct "Hn" as (g1) "(#B1 & #P1 & #S1)". iDestruct "Hn'" as (g2) "(#B2 & #P2 & #S2)".
  iDestruct (gset_bij_own_elem_agree with "B1 B2") as %Hagree.
  destruct (decide (n = n')) as [<- | Hne].
  - assert (m = m') as <- by (apply Hagree; reflexivity).
    iDestruct (ghost_map_elem_agree with "P1 P2") as %<-.
    iDestruct (saved_pred_agree _ _ _ (iV A δ) R (v, v') with "S1 S2") as "#Heq".
    iApply E_match_l. iNext. iApply E_steps_r; [intros; apply step1; constructor |].
    rewrite !sub_vl1. iApply "HM". iApply (Gctx_cons with "G"). iRewrite "Heq". iExact "HR".
  - assert (m ≠ m') as Hmne by (intros Em; apply Hne, Hagree, Em).
    iApply (E_nomatch_l _ _ _ _ _ _ _ Hne). iNext.
    iApply E_steps_r; [intros; apply step1; apply S_NoMatch, Hmne |]. iApply "HN"; done.
Qed.

Lemma cc_new Γ A1 A2 A M M' B :
  orelC (TCase A :: Γ) M M' B -∗ orelC Γ (New A1 M) (New A2 M') B.
Proof.
  iIntros "#HM !>" (δ τv τc τv' τc' γ γ') "#G". cbn.
  set (M1 := subst_cm (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl γ) M).
  set (M1' := subst_cm (up_vl_vty τv') (up_vl_cty τc') (up_vl_vl γ') M').
  iIntros (ΣR) "Hs".
  iApply wp_lift_base_step; [done |]. iIntros (σ1 ns κ κs nt) "Hσ".
  iDestruct "Hσ" as (ΣR0 Bs Pm) "(HsR & Hbij & Hmap & %Hbound & %Hdom)".
  iDestruct (ghost_var_agree with "Hs HsR") as %<-.
  iApply fupd_mask_intro; [set_solver |]. iIntros "Hclose".
  iSplit; [iPureIntro; do 4 eexists; apply B_New |].
  iNext. iIntros (e2 σ2 efs Hstep) "_". inversion Hstep; subst. iMod "Hclose" as "_".
  set (n := length σ1). set (m := length ΣR).
  iMod (saved_pred_alloc (iV A δ) DfracDiscarded) as (g) "#Hg"; [done |].
  iMod (gset_bij_own_extend n m with "Hbij") as "[Hbij #Hb]".
  { intros b' Hin. destruct (Hbound _ _ Hin) as [Hlt _]. unfold n in Hlt. lia. }
  { intros a' Hin. destruct (Hbound _ _ Hin) as [_ Hlt]. unfold m in Hlt. lia. }
  iMod (ghost_map_insert_persist (n, m) g with "Hmap") as "[Hmap #Hp]".
  { destruct (Pm !! (n, m)) eqn:Ep; [| reflexivity]. exfalso.
    destruct (Hbound _ _ (Hdom (n, m) ltac:(rewrite Ep; eauto))) as [Hlt _]. unfold n in Hlt. lia. }
  iMod (ghost_var_update_halves (ΣR ++ [subst_vty τv' τc' A2]) with "Hs HsR") as "[Hs HsR]".
  iModIntro. iSplitL "HsR Hbij Hmap".
  { iExists (ΣR ++ [subst_vty τv' τc' A2]), ({[(n, m)]} ∪ Bs), (<[(n, m) := g]> Pm). iFrame.
    iPureIntro. split.
    - intros n0 m0 Hin. rewrite !length_app. cbn.
      apply elem_of_union in Hin as [Hin | Hin].
      + apply elem_of_singleton in Hin. injection Hin as -> ->. unfold n, m. lia.
      + destruct (Hbound _ _ Hin). lia.
    - intros nm Hnm. destruct (decide (nm = (n, m))) as [-> | Hne]; [set_solver |].
      rewrite lookup_insert_ne in Hnm; [| congruence]. apply elem_of_union_r, Hdom, Hnm. }
  iSplitL; [| done].
  rewrite sub_vl1.
  iApply (wp_wand with "[Hs]").
  { iApply ("HM" $! δ τv τc τv' τc' (scons (VName n) γ) (scons (VName m) γ') with "[] Hs").
    iApply (Gctx_cons with "G"). cbn. iExists n, m. iSplit; [done |]. iExists g. iFrame "Hb Hp Hg". }
  iIntros (t) "H". iDestruct "H" as (ΣR' t') "(%Hr & Hs & HT)". iExists ΣR', t'. iFrame "Hs HT".
  iPureIntro. econstructor; [apply S_New |]. unfold M1'. rewrite sub_vl1. exact Hr.
Qed.

(* ---------- The fundamental lemma ---------- *)

Ltac ih := match goal with IH : _ = _ → bi_emp_valid _ |- _ => iApply (IH eq_refl) end.

Theorem fpl_fundamental :
  (∀ Σ0 Γ V A, FPL ∣ Σ0 ∣ Γ ⊢v V : A → Σ0 = [] → ⊢ orelV Γ V V A) ∧
  (∀ Σ0 Γ M B, FPL ∣ Σ0 ∣ Γ ⊢c M : B → Σ0 = [] → ⊢ orelC Γ M M B).
Proof.
  apply (typed_ind FPL); intros; subst.
  - by iApply cv_var.
  - iApply cv_true.
  - iApply cv_false.
  - iApply cv_pair; ih.
  - iApply cv_thunk; ih.
  - iApply cv_inj; ih.
  - destruct n; discriminate.
  - iApply cc_force; ih.
  - iApply cc_lam; ih.
  - iApply cc_app; ih.
  - iApply cc_tlamV; ih.
  - iApply cc_tappV; ih.
  - iApply cc_tlamC; ih.
  - iApply cc_tappC; ih.
  - iApply cc_recB; ih.
  - iApply cc_recProd; ih.
  - iApply cc_halt; ih.
  - iApply cc_err.
  - iApply cc_fix; ih.
  - iApply cc_new; ih.
  - iApply cc_recOSum; ih.
Qed.

End compat.
