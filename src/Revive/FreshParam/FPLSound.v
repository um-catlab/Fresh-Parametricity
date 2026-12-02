(* Soundness of M: programs related in both directions are contextually equivalent in L_FPL.
   Related programs of type Obs have the same outcome (Iris adequacy), and every L_FPL context
   preserves the relation (compatibility). *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre adequacy.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam Require Export FPLCompat.

(* ---------- Every context preserves the relation ---------- *)

Section ctx.
Context `{fplG Σ}.

Lemma fund_v Γ V A : FPL ∣ [] ∣ Γ ⊢v V : A → ⊢ orelV Γ V V A.
Proof. intros HV. exact (proj1 fpl_fundamental _ _ _ _ HV eq_refl). Qed.
Lemma fund_c Γ M B : FPL ∣ [] ∣ Γ ⊢c M : B → ⊢ orelC Γ M M B.
Proof. intros HM. exact (proj2 fpl_fundamental _ _ _ _ HM eq_refl). Qed.

Ltac fv := iApply fund_v; eassumption.
Ltac fc := iApply fund_c; eassumption.
Ltac ihc := match goal with IH : bi_emp_valid _ |- _ => iApply IH end.

Lemma ctx_rel Γ B M N : (⊢ orelC Γ M N B) →
  (∀ C Γ' B', FPL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' → ⊢ orelC Γ' (cplug C M) (cplug C N) B') ∧
  (∀ C Γ' A', FPL ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' → ⊢ orelV Γ' (vplug C M) (vplug C N) A').
Proof.
  intros HMN. apply (ctx_typed_ind FPL Γ B); intros; cbn [cplug vplug].
  - exact HMN.
  - iApply cc_force; ihc.
  - iApply cc_lam; ihc.
  - iApply cc_app; [ihc | fv].
  - iApply cc_app; [fc | ihc].
  - iApply cc_tlamV; ihc.
  - iApply cc_tappV; ihc.
  - iApply cc_tlamC; ihc.
  - iApply cc_tappC; ihc.
  - iApply cc_recB; [ihc | fc | fc].
  - iApply cc_recB; [fv | ihc | fc].
  - iApply cc_recB; [fv | fc | ihc].
  - iApply cc_recProd; [ihc | fc].
  - iApply cc_recProd; [fv | ihc].
  - iApply cc_halt; ihc.
  - iApply cc_fix; ihc.
  - iApply cc_new; ihc.
  - iApply cc_recOSum; [ihc | fv | fc | fc].
  - iApply cc_recOSum; [fv | ihc | fc | fc].
  - iApply cc_recOSum; [fv | fv | ihc | fc].
  - iApply cc_recOSum; [fv | fv | fc | ihc].
  - iApply cv_pair; [ihc | fv].
  - iApply cv_pair; [fv | ihc].
  - iApply cv_thunk; ihc.
  - iApply cv_inj; [ihc | fv].
  - iApply cv_inj; [fv | ihc].
Qed.

End ctx.
(* ---------- Related programs have the same outcome ---------- *)

Definition fplΣ : gFunctors :=
  #[invΣ; ghost_varΣ (list vty); gset_bijΣ nat nat; ghost_mapΣ (nat * nat) gname; savedPredΣ (vl * vl)].

Definition δ0 `{fplG Σ} : @ienv Σ := IEnv (λ _ _, False%I) (λ _ _, False%I).

Lemma steps_erased Σ1 P Σ2 Q : ⟨Σ1 ∣ P⟩ ↦* ⟨Σ2 ∣ Q⟩ → rtc erased_step ([P], Σ1) ([Q], Σ2).
Proof.
  induction 1 as [| Σa Ma Σb Mb Σc Mc Hs H IH]; [constructor |].
  eapply rtc_l; [| exact IH]. exists []. eapply (step_atomic Ma Σa Mb Σb [] [] []); [reflexivity | reflexivity |].
  exact (step_prim_step _ _ _ _ Hs).
Qed.

Theorem M_outcome (P P' : cm) :
  (∀ Σ `{fplG Σ}, ⊢ E (iC TObs δ0) P P') →
  (∀ b, halts P b → halts P' b) ∧ (errs P → errs P').
Proof.
  intros HE.
  set (φ := λ t : tval, ∃ ΣR' t', ⟨[] ∣ P'⟩ ↦* ⟨ΣR' ∣ of_tval t'⟩ ∧
                         ((t = TVErr ∧ t' = TVErr) ∨ ∃ b, t = TVHalt b ∧ t' = TVHalt b)).
  assert (Had : adequate NotStuck P [] (λ v _, φ v)).
  { apply (wp_adequacy_gen HasLc fplΣ fpl_lang NotStuck P [] φ). intros Hinv κs.
    iMod (ghost_var_alloc ([] : list vty)) as (γS0) "[Hs1 Hs2]".
    iMod (gset_bij_own_alloc_empty (A := nat) (B := nat)) as (γB0) "Hb".
    iMod (ghost_map_alloc_empty (K := nat * nat) (V := gname)) as (γP0) "Hp".
    pose (HG := FplG fplΣ Hinv _ _ _ _ γS0 γB0 γP0).
    iModIntro. iExists (λ σ _, @sinterp fplΣ HG σ), (λ _, True%I).
    iSplitL "Hs2 Hb Hp".
    { iExists [], ∅, ∅. iFrame. iPureIntro. split; [set_solver | intros nm [x Hx]; rewrite lookup_empty in Hx; discriminate]. }
    iPoseProof (HE fplΣ HG $! [] with "Hs1") as "Hwp".
    iApply (wp_wand with "Hwp"). iIntros (t) "H".
    iDestruct "H" as (ΣR' t') "(%Hr & _ & [%Herr | HT])".
    - iPureIntro. exists ΣR', t'. split; [exact Hr | left; exact Herr].
    - iDestruct "HT" as (b) "%Hb". destruct Hb as [Eq _]. injection Eq as -> ->.
      iPureIntro. exists ΣR', (TVHalt b). split; [exact Hr | right; eauto]. }
  split.
  - intros b [Σ0 Hh].
    destruct (adequate_result _ _ _ _ Had [] Σ0 (TVHalt b) (steps_erased _ _ _ _ Hh))
      as (ΣR' & t' & Hr & [[Ht _] | (b' & Eb & ->)]); [discriminate |].
    injection Eb as <-. exists ΣR'. exact Hr.
  - intros [Σ0 He].
    destruct (adequate_result _ _ _ _ Had [] Σ0 TVErr (steps_erased _ _ _ _ He))
      as (ΣR' & t' & Hr & [[_ ->] | (b' & Eb & _)]); [| discriminate].
    exists ΣR'. exact Hr.
Qed.

(* ---------- Soundness of M ---------- *)

Lemma closed_E `{fplG Σ} Γ B M N C :
  (⊢ orelC Γ M N B) → FPL ∣ Γ ⊢ B ⇝c C : [] ⊢ TObs → ⊢ E (iC TObs δ0) (cplug C M) (cplug C N).
Proof.
  intros HMN HC. iPoseProof (proj1 (ctx_rel _ _ _ _ HMN) C [] TObs HC) as "#H".
  iSpecialize ("H" $! δ0 var_vty var_cty var_vty var_cty var_vl var_vl with "[]").
  { iIntros "!>" ([|x] A HA); discriminate. }
  rewrite !instId'_cm. iExact "H".
Qed.

Theorem M_sound Γ M N B :
  FPL ∣ [] ∣ Γ ⊢c M : B → FPL ∣ [] ∣ Γ ⊢c N : B →
  (∀ Σ `{fplG Σ}, ⊢ orelC Γ M N B) → (∀ Σ `{fplG Σ}, ⊢ orelC Γ N M B) →
  Γ ⊢FPL M ≅ N : B.
Proof.
  intros HM HN H1 H2. split; [exact HM | split; [exact HN |]]. intros C HC.
  destruct (M_outcome (cplug C M) (cplug C N) (λ Σ _, closed_E _ _ _ _ _ (H1 Σ _) HC)) as [Hh1 He1].
  destruct (M_outcome (cplug C N) (cplug C M) (λ Σ _, closed_E _ _ _ _ _ (H2 Σ _) HC)) as [Hh2 He2].
  split; [intros b; split; [apply Hh1 | apply Hh2] | split; [apply He1 | apply He2]].
Qed.
