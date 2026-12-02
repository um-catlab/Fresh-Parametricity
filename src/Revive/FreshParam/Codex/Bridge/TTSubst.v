(* Simultaneous substitution at value and computation variables. In
   particular a computation variable is instantiated by the tests of a
   type, even for result types with extensional (higher-order) tests. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.Codex.Bridge Require Export TTModel.
Section semantics.
Context `{fplG Σ}.
Variable d : presentation.

Lemma present_kren :
  (∀ A ξv ξc δ1 δ2, (∀ n p, kV δ1 (ξv n) p ⊣⊢ kV δ2 n p) → (∀ n p, kC δ1 (ξc n) p ⊣⊢ kC δ2 n p) →
     ∀ p, presentV d (ren_vty ξv ξc A) δ1 p ⊣⊢ presentV d A δ2 p) ∧
  (∀ B ξv ξc δ1 δ2, (∀ n p, kV δ1 (ξv n) p ⊣⊢ kV δ2 n p) → (∀ n p, kC δ1 (ξc n) p ⊣⊢ kC δ2 n p) →
     ∀ p, presentK d (ren_cty ξv ξc B) δ1 p ⊣⊢ presentK d B δ2 p).
Proof.
  apply vty_cty_ind.
  - intros n ξv ξc δ1 δ2 Hv Hc p. cbn. rewrite Hv. reflexivity.
  - intros. reflexivity.
  - intros A1 IH1 A2 IH2 ξv ξc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IH1 ξv ξc δ1 δ2 Hv Hc). setoid_rewrite (IH2 ξv ξc δ1 δ2 Hv Hc). reflexivity.
  - intros B IH ξv ξc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (TT_proper _ _ _ _ (IH ξv ξc δ1 δ2 Hv Hc)). reflexivity.
  - intros A1 IH ξv ξc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (named_proper _ _ (IH ξv ξc δ1 δ2 Hv Hc)). reflexivity.
  - intros. reflexivity.
  - intros n ξv ξc δ1 δ2 Hv Hc p. cbn. rewrite Hc. reflexivity.
  - intros. reflexivity.
  - intros A IHA B IHB ξv ξc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IHA ξv ξc δ1 δ2 Hv Hc). setoid_rewrite (IHB ξv ξc δ1 δ2 Hv Hc). reflexivity.
  - intros B IH ξv ξc δ1 δ2 Hv Hc p. cbn.
    do 5 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply IH; [intros [|n] q; cbn; [reflexivity | apply Hv] | exact Hc].
  - intros B IH ξv ξc δ1 δ2 Hv Hc p. cbn.
    do 5 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply IH; [exact Hv | intros [|n] q; cbn; [reflexivity | apply Hc]].
Qed.

Lemma present_kshift_V A R δ p : presentV d (ren_vty unscoped.shift id A) (kconsV R δ) p ⊣⊢ presentV d A δ p.
Proof. apply (proj1 present_kren); intros; reflexivity. Qed.
Lemma present_kshift_C B R δ p : presentK d (ren_cty unscoped.shift id B) (kconsV R δ) p ⊣⊢ presentK d B δ p.
Proof. apply (proj2 present_kren); intros; reflexivity. Qed.
Lemma present_kshiftc_V A R δ p : presentV d (ren_vty id unscoped.shift A) (kconsC R δ) p ⊣⊢ presentV d A δ p.
Proof. apply (proj1 present_kren); intros; reflexivity. Qed.
Lemma present_kshiftc_C B R δ p : presentK d (ren_cty id unscoped.shift B) (kconsC R δ) p ⊣⊢ presentK d B δ p.
Proof. apply (proj2 present_kren); intros; reflexivity. Qed.

Lemma present_ksubst :
  (∀ A τv τc δ1 δ2, (∀ n p, presentV d (τv n) δ1 p ⊣⊢ □ kV δ2 n p) → (∀ n p, presentK d (τc n) δ1 p ⊣⊢ □ kC δ2 n p) →
     ∀ p, presentV d (subst_vty τv τc A) δ1 p ⊣⊢ presentV d A δ2 p) ∧
  (∀ B τv τc δ1 δ2, (∀ n p, presentV d (τv n) δ1 p ⊣⊢ □ kV δ2 n p) → (∀ n p, presentK d (τc n) δ1 p ⊣⊢ □ kC δ2 n p) →
     ∀ p, presentK d (subst_cty τv τc B) δ1 p ⊣⊢ presentK d B δ2 p).
Proof.
  apply vty_cty_ind.
  - intros n τv τc δ1 δ2 Hv Hc p. cbn. apply Hv.
  - intros. reflexivity.
  - intros A1 IH1 A2 IH2 τv τc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IH1 τv τc δ1 δ2 Hv Hc). setoid_rewrite (IH2 τv τc δ1 δ2 Hv Hc). reflexivity.
  - intros B IH τv τc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (TT_proper _ _ _ _ (IH τv τc δ1 δ2 Hv Hc)). reflexivity.
  - intros A1 IH τv τc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (named_proper _ _ (IH τv τc δ1 δ2 Hv Hc)). reflexivity.
  - intros. reflexivity.
  - intros n τv τc δ1 δ2 Hv Hc p. cbn. apply Hc.
  - intros. reflexivity.
  - intros A IHA B IHB τv τc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IHA τv τc δ1 δ2 Hv Hc). setoid_rewrite (IHB τv τc δ1 δ2 Hv Hc). reflexivity.
  - intros B IH τv τc δ1 δ2 Hv Hc p. cbn.
    do 5 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply IH.
    + intros [|n] q; cbn; [reflexivity |]. unfold funcomp. rewrite present_kshift_V. apply Hv.
    + intros n q. cbn. unfold funcomp. rewrite present_kshift_C. apply Hc.
  - intros B IH τv τc δ1 δ2 Hv Hc p. cbn.
    do 5 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply IH.
    + intros n q. cbn. unfold funcomp. rewrite present_kshiftc_V. apply Hv.
    + intros [|n] q; cbn; [reflexivity |]. unfold funcomp. rewrite present_kshiftc_C. apply Hc.
Qed.

Lemma present_kvinst B A δ p : presentK d (vinst B A) δ p ⊣⊢ presentK d B (kconsV (presentV d A δ) δ) p.
Proof.
  apply (proj2 present_ksubst).
  - intros [|n] q; cbn; [| reflexivity]. iSplit; iIntros "#H"; [iModIntro; iExact "H" | iExact "H"].
  - intros n q. reflexivity.
Qed.

Lemma present_kcinst B B' δ p : presentK d (cinst B B') δ p ⊣⊢ presentK d B (kconsC (presentK d B' δ) δ) p.
Proof.
  apply (proj2 present_ksubst).
  - intros n q. reflexivity.
  - intros [|n] q; cbn; [| reflexivity]. iSplit; iIntros "#H"; [iModIntro; iExact "H" | iExact "H"].
Qed.

End semantics.
Section homogeneous.
Context `{fplG Σ}.
Lemma kren (d : bool) :
  (∀ A ξv ξc δ1 δ2, (∀ n p, kV δ1 (ξv n) p ⊣⊢ kV δ2 n p) → (∀ n p, kC δ1 (ξc n) p ⊣⊢ kC δ2 n p) →
     ∀ p, tV d (ren_vty ξv ξc A) δ1 p ⊣⊢ tV d A δ2 p) ∧
  (∀ B ξv ξc δ1 δ2, (∀ n p, kV δ1 (ξv n) p ⊣⊢ kV δ2 n p) → (∀ n p, kC δ1 (ξc n) p ⊣⊢ kC δ2 n p) →
     ∀ p, tK d (ren_cty ξv ξc B) δ1 p ⊣⊢ tK d B δ2 p).
Proof. apply present_kren. Qed.
Lemma kshift_V (d : bool) A R δ p : tV d (ren_vty unscoped.shift id A) (kconsV R δ) p ⊣⊢ tV d A δ p.
Proof. apply present_kshift_V. Qed.
Lemma kshift_C (d : bool) B R δ p : tK d (ren_cty unscoped.shift id B) (kconsV R δ) p ⊣⊢ tK d B δ p.
Proof. apply present_kshift_C. Qed.
Lemma kshiftc_V (d : bool) A R δ p : tV d (ren_vty id unscoped.shift A) (kconsC R δ) p ⊣⊢ tV d A δ p.
Proof. apply present_kshiftc_V. Qed.
Lemma kshiftc_C (d : bool) B R δ p : tK d (ren_cty id unscoped.shift B) (kconsC R δ) p ⊣⊢ tK d B δ p.
Proof. apply present_kshiftc_C. Qed.
Lemma ksubst (d : bool) :
  (∀ A τv τc δ1 δ2, (∀ n p, tV d (τv n) δ1 p ⊣⊢ □ kV δ2 n p) → (∀ n p, tK d (τc n) δ1 p ⊣⊢ □ kC δ2 n p) →
     ∀ p, tV d (subst_vty τv τc A) δ1 p ⊣⊢ tV d A δ2 p) ∧
  (∀ B τv τc δ1 δ2, (∀ n p, tV d (τv n) δ1 p ⊣⊢ □ kV δ2 n p) → (∀ n p, tK d (τc n) δ1 p ⊣⊢ □ kC δ2 n p) →
     ∀ p, tK d (subst_cty τv τc B) δ1 p ⊣⊢ tK d B δ2 p).
Proof. apply present_ksubst. Qed.
Lemma kvinst (d : bool) B A δ p : tK d (vinst B A) δ p ⊣⊢ tK d B (kconsV (tV d A δ) δ) p.
Proof. apply present_kvinst. Qed.
Lemma kcinst (d : bool) B B' δ p : tK d (cinst B B') δ p ⊣⊢ tK d B (kconsC (tK d B' δ) δ) p.
Proof. apply present_kcinst. Qed.
End homogeneous.
Print Assumptions kcinst.
