(* Every typed target context preserves the native stack relation. At
   observations the empty test witnesses agreement on all terminal outcomes. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Export TTCompat.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst.
Section sound.
Context `{fplG Σ}.

Lemma ttfund_v Γ V A : FPL ∣ [] ∣ Γ ⊢v V : A → ⊢ qV true Γ V V A.
Proof. intros HV. exact (proj1 raw_fundamental _ _ _ _ HV eq_refl). Qed.
Lemma ttfund_c Γ M B : FPL ∣ [] ∣ Γ ⊢c M : B → ⊢ qC true Γ M M B.
Proof. intros HM. exact (proj2 raw_fundamental _ _ _ _ HM eq_refl). Qed.

Ltac fv := iApply ttfund_v; eassumption.
Ltac fc := iApply ttfund_c; eassumption.
Ltac ihc := match goal with IH : bi_emp_valid _ |- _ => iApply IH end.

Lemma native_context Γ B M N : (⊢ qC true Γ M N B) →
  (∀ C Γ' B', FPL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' → ⊢ qC true Γ' (cplug C M) (cplug C N) B') ∧
  (∀ C Γ' A', FPL ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' → ⊢ qV true Γ' (vplug C M) (vplug C N) A').
Proof.
  intros HMN. apply (ctx_typed_ind FPL Γ B); intros; cbn [cplug vplug].
  - exact HMN.
  - iApply q_force; ihc.
  - iApply q_lam; ihc.
  - iApply q_app; [ihc | fv].
  - iApply q_app; [fc | ihc].
  - iApply q_tlamV; ihc.
  - iApply q_tappV; ihc.
  - iApply q_tlamC; ihc.
  - iApply q_tappC; ihc.
  - iApply q_recB; [ihc | fc | fc].
  - iApply q_recB; [fv | ihc | fc].
  - iApply q_recB; [fv | fc | ihc].
  - iApply q_recPair; [ihc | fc].
  - iApply q_recPair; [fv | ihc].
  - iApply q_halt; ihc.
  - iApply q_fix; ihc.
  - iApply q_new; ihc.
  - iApply q_recOSum; [ihc | fv | fc | fc].
  - iApply q_recOSum; [fv | ihc | fc | fc].
  - iApply q_recOSum; [fv | fv | ihc | fc].
  - iApply q_recOSum; [fv | fv | fc | ihc].
  - iApply q_pair; [ihc | fv].
  - iApply q_pair; [fv | ihc].
  - iApply q_thunk; ihc.
  - iApply q_inj; [ihc | fv].
  - iApply q_inj; [fv | ihc].
Qed.

Lemma observation Γ M N B C :
  (⊢ qC true Γ M N B) → FPL ∣ Γ ⊢ B ⇝c C : [] ⊢ TObs →
  ⊢ OE (cplug C M) (cplug C N).
Proof.
  intros Hq HC. iPoseProof (proj1 (native_context _ _ _ _ Hq) _ _ _ HC) as "H".
  let Δ := constr:(@KEnv Σ (λ _ _,False%I) (λ _ _,False%I)) in
  iSpecialize ("H" $! Δ (Close var_vty var_cty var_vl) (Close var_vty var_cty var_vl) with "[]").
  { iIntros "!>" ([|i] A Hi); discriminate. }
  iSpecialize ("H" $! [] [] with "[]"); [done|].
  rewrite /comp /= !instId'_cm. done.
Qed.
End sound.

Theorem native_sound Γ M N B :
  FPL ∣ [] ∣ Γ ⊢c M : B → FPL ∣ [] ∣ Γ ⊢c N : B →
  (∀ Σ `{fplG Σ}, ⊢ qC true Γ M N B) →
  (∀ Σ `{fplG Σ}, ⊢ qC true Γ N M B) → Γ ⊢FPL M ≅ N : B.
Proof.
  intros HM HN Hq Hr. split; [done|split; [done|]]. intros C HC.
  pose proof (OE_outcome _ _ (λ Σ hg, observation _ _ _ _ _ (Hq Σ hg) HC)) as [Hl El].
  pose proof (OE_outcome _ _ (λ Σ hg, observation _ _ _ _ _ (Hr Σ hg) HC)) as [Hn En].
  split; [intros b; split; [apply Hl|apply Hn] |split; [apply El|apply En]].
Qed.

Print Assumptions native_sound.
