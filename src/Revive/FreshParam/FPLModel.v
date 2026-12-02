(* M: a binary logical relation for L_FPL, in Iris.
   The left program runs under WP; the right program is reduced in Rocq, from a state of
   allocated names held as a ghost token (spec ΣR). Related case names are recorded in a
   bijection, each pair with the saved relation of its type:
     Case A ∋ (σₙ, σₘ)        n ↔ m in the bijection, saved with ⟦A⟧
     OSum ∋ (inj σₙ v, inj σₘ v')   n ↔ m saved with some R, and ▷ R (v, v')
   A computation type relates terminals; E relates computations whose runs end in related
   terminals, or both in ℧. *)

From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre ectx_lifting.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export IrisLang Typing.

Class fplG Σ := FplG {
  fpl_invG :: invGS Σ;
  fpl_specG :: ghost_varG Σ (list vty);
  fpl_bijG :: gset_bijG Σ nat nat;
  fpl_mapG :: ghost_mapG Σ (nat * nat) gname;
  fpl_predG :: savedPredG Σ (vl * vl);
  γS : gname; γB : gname; γP : gname }.

Section model.
Context `{fplG Σ}.

(* the right program's allocated names *)
Definition spec (ΣR : list vty) : iProp Σ := ghost_var γS (1/2) ΣR.

(* the left state, the right state, and the related names, all allocated *)
Definition sinterp (ΣL : list vty) : iProp Σ :=
  ∃ ΣR (B : gset (nat * nat)) (Pm : gmap (nat * nat) gname),
    ghost_var γS (1/2) ΣR ∗ gset_bij_own_auth γB (DfracOwn 1) B ∗ ghost_map_auth γP 1 Pm ∗
    ⌜∀ n m, (n, m) ∈ B → n < length ΣL ∧ m < length ΣR⌝ ∗
    ⌜∀ nm, is_Some (Pm !! nm) → nm ∈ B⌝.

Global Instance fpl_irisGS : irisGS fpl_lang Σ := {
  iris_invGS := fpl_invG;
  state_interp ΣL _ _ _ := sinterp ΣL;
  fork_post _ := True%I;
  num_laters_per_step _ := 0;
  state_interp_mono _ _ _ _ := fupd_intro _ _ }.

Definition VR : Type := vl * vl → iProp Σ.
Definition TR : Type := tval * tval → iProp Σ.

(* relations for the type variables *)
Record ienv := IEnv { dV : nat → VR; dC : nat → TR }.
Definition iconsV (R : VR) (δ : ienv) : ienv := IEnv (scons R (dV δ)) (dC δ).
Definition iconsC (R : TR) (δ : ienv) : ienv := IEnv (dV δ) (scons R (dC δ)).

(* computations whose runs end in related terminals, or both in ℧ *)
Definition E (T : TR) (M M' : cm) : iProp Σ :=
  ∀ ΣR, spec ΣR -∗
    WP M {{ t, ∃ ΣR' t', ⌜⟨ΣR ∣ M'⟩ ↦* ⟨ΣR' ∣ of_tval t'⟩⌝ ∗ spec ΣR' ∗
                         (⌜t = TVErr ∧ t' = TVErr⌝ ∨ T (t, t')) }}.

(* n ↔ m, saved with R *)
Definition named (n m : nat) (R : VR) : iProp Σ :=
  ∃ γ, gset_bij_own_elem γB n m ∗ ghost_map_elem γP (n, m) DfracDiscarded γ ∗
       saved_pred_own γ DfracDiscarded R.

Fixpoint iV (A : vty) (δ : ienv) : VR :=
  match A with
  | var_vty X => λ p, □ dV δ X p
  | TBool => λ p, ⌜(p.1 = VTru ∧ p.2 = VTru) ∨ (p.1 = VFls ∧ p.2 = VFls)⌝
  | TProd A1 A2 => λ p, ∃ v1 v2 w1 w2, ⌜p = (VPair v1 v2, VPair w1 w2)⌝ ∗ iV A1 δ (v1, w1) ∗ iV A2 δ (v2, w2)
  | TU B => λ p, ∃ M M', ⌜p = (VThunk M, VThunk M')⌝ ∗ □ E (iC B δ) M M'
  | TCase A1 => λ p, ∃ n m, ⌜p = (VName n, VName m)⌝ ∗ named n m (iV A1 δ)
  | TOSum => λ p, ∃ n m (R : VR) v v', ⌜p = (VInj (VName n) v, VInj (VName m) v')⌝ ∗
                   named n m R ∗ ▷ □ R (v, v')
  end%I
with iC (B : cty) (δ : ienv) : TR :=
  match B with
  | var_cty X => λ p, □ dC δ X p
  | TObs => λ p, ∃ b, ⌜p = (TVHalt b, TVHalt b) ∧ (b = VTru ∨ b = VFls)⌝
  | TArr A B1 => λ p, ∃ A1 M A2 M', ⌜p = (TVLam A1 M, TVLam A2 M')⌝ ∗
                   □ ∀ v v', iV A δ (v, v') -∗ E (iC B1 δ) (vsubst1 M v) (vsubst1 M' v')
  | TAllV B1 => λ p, ∃ M M', ⌜p = (TVTLamV M, TVTLamV M')⌝ ∗
                   □ ∀ A1 A2 (R : VR), E (iC B1 (iconsV R δ)) (tsubstV M A1) (tsubstV M' A2)
  | TAllC B1 => λ p, ∃ M M', ⌜p = (TVTLamC M, TVTLamC M')⌝ ∗
                   □ ∀ B1' B2' (R : TR), E (iC B1 (iconsC R δ)) (tsubstC M B1') (tsubstC M' B2')
  end%I.

Lemma iV_iC_persistent : (∀ A δ p, Persistent (iV A δ p)) ∧ (∀ B δ p, Persistent (iC B δ p)).
Proof. apply vty_cty_ind; intros; cbn; apply _. Qed.

Global Instance iV_persistent A δ p : Persistent (iV A δ p).
Proof. apply (proj1 iV_iC_persistent). Qed.
Global Instance iC_persistent B δ p : Persistent (iC B δ p).
Proof. apply (proj2 iV_iC_persistent). Qed.

(* ---------- Reasoning about E ---------- *)

Lemma steps_ctx (f : cm → cm) :
  (∀ L M L' M', ⟨L ∣ M⟩ ↦ ⟨L' ∣ M'⟩ → ⟨L ∣ f M⟩ ↦ ⟨L' ∣ f M'⟩) →
  ∀ L M L' M', ⟨L ∣ M⟩ ↦* ⟨L' ∣ M'⟩ → ⟨L ∣ f M⟩ ↦* ⟨L' ∣ f M'⟩.
Proof. intros Hf L M L' M' Hs. induction Hs; [constructor | econstructor; [apply Hf; eassumption | assumption]]. Qed.

Lemma steps_snoc L M L' M' L'' M'' : ⟨L ∣ M⟩ ↦* ⟨L' ∣ M'⟩ → ⟨L' ∣ M'⟩ ↦ ⟨L'' ∣ M''⟩ → ⟨L ∣ M⟩ ↦* ⟨L'' ∣ M''⟩.
Proof. intros H1 H2. induction H1; [econstructor; [exact H2 | constructor] | econstructor; [eassumption | auto]]. Qed.

Lemma steps_app L M L' M' L'' M'' : ⟨L ∣ M⟩ ↦* ⟨L' ∣ M'⟩ → ⟨L' ∣ M'⟩ ↦* ⟨L'' ∣ M''⟩ → ⟨L ∣ M⟩ ↦* ⟨L'' ∣ M''⟩.
Proof. intros H1 H2. induction H1; [exact H2 | econstructor; [eassumption | auto]]. Qed.

Lemma wp_pure_base M M1 Φ :
  to_tval M = None → (∀ Σ0, base_step M Σ0 [] M1 Σ0 []) →
  (∀ Σ0 κ M2 Σ2 efs, base_step M Σ0 κ M2 Σ2 efs → κ = [] ∧ Σ2 = Σ0 ∧ M2 = M1 ∧ efs = []) →
  ▷ WP M1 {{ Φ }} ⊢ WP M {{ Φ }}.
Proof.
  iIntros (Hv Hs Hd) "H". iApply (wp_lift_pure_det_base_step_no_fork' (Λ := fpl_ectx_lang) M M1);
    [exact Hv | intros Σ0; do 4 eexists; apply Hs | exact Hd |].
  iNext. iIntros "_". iExact "H".
Qed.

Lemma E_term T t t' : T (t, t') ⊢ E T (of_tval t) (of_tval t').
Proof.
  iIntros "HT" (ΣR) "Hs". iApply (wp_value' _ _ _ t). iExists ΣR, t'. iFrame "Hs".
  iSplitR; [iPureIntro; constructor | by iRight].
Qed.

Lemma E_err T : ⊢ E T Err Err.
Proof.
  iIntros (ΣR) "Hs". iApply (wp_value' _ _ _ TVErr). iExists ΣR, TVErr. iFrame "Hs".
  iSplitR; [iPureIntro; constructor | by iLeft].
Qed.

Lemma E_pure_l T M M1 M' :
  to_tval M = None → (∀ Σ0, base_step M Σ0 [] M1 Σ0 []) →
  (∀ Σ0 κ M2 Σ2 efs, base_step M Σ0 κ M2 Σ2 efs → κ = [] ∧ Σ2 = Σ0 ∧ M2 = M1 ∧ efs = []) →
  ▷ E T M1 M' ⊢ E T M M'.
Proof.
  iIntros (Hv Hs Hd) "HE". iIntros (ΣR) "Hspec". iApply (wp_pure_base M M1); [exact Hv | exact Hs | exact Hd |].
  iNext. iApply ("HE" with "Hspec").
Qed.

Lemma E_steps_r T M M' M1' : (∀ Σ0, ⟨Σ0 ∣ M'⟩ ↦* ⟨Σ0 ∣ M1'⟩) → E T M M1' ⊢ E T M M'.
Proof.
  iIntros (Hr) "HE". iIntros (ΣR) "Hs". iApply (wp_wand with "(HE Hs)").
  iIntros (t) "H". iDestruct "H" as (ΣR' t') "(%Hr' & Hs & HT)". iExists ΣR', t'. iFrame "Hs HT".
  iPureIntro. exact (steps_app _ _ _ _ _ _ (Hr ΣR) Hr').
Qed.

Lemma E_bind_app T T1 M M' v v' :
  E T1 M M' -∗ □ (∀ t t', T1 (t, t') -∗ E T (App (of_tval t) v) (App (of_tval t') v')) -∗
  E T (App M v) (App M' v').
Proof.
  iIntros "HE #Hk" (ΣR) "Hs".
  iApply (wp_bind (@ectxi_language.fill_item fpl_ectxi_lang (AppCtx v))).
  iApply (wp_wand with "(HE Hs)"). iIntros (t) "H".
  iDestruct "H" as (ΣR1 t') "(%Hr & Hs & [[-> ->] | HT])".
  - cbn. iApply (wp_pure_base (App Err v) Err);
      [reflexivity | intros; constructor | intros ????? Hb; inversion Hb; auto |].
    iNext. iApply (wp_value' _ _ _ TVErr). iExists ΣR1, TVErr. iFrame "Hs". iSplitR; [| by iLeft].
    iPureIntro. exact (steps_snoc _ _ _ _ _ _ (steps_ctx (λ X, App X v') (λ _ _ _ _ Hs, S_App _ _ _ _ _ Hs) _ _ _ _ Hr)
                         (S_ErrApp _ _)).
  - iApply (wp_wand with "(Hk HT Hs)"). iIntros (u) "H".
    iDestruct "H" as (ΣR2 u') "(%Hr2 & Hs & HT)". iExists ΣR2, u'. iFrame "Hs HT". iPureIntro.
    exact (steps_app _ _ _ _ _ _ (steps_ctx (λ X, App X v') (λ _ _ _ _ Hs, S_App _ _ _ _ _ Hs) _ _ _ _ Hr) Hr2).
Qed.

(* ---------- Renaming and substitution of types ---------- *)

Lemma E_proper T1 T2 : (∀ p, T1 p ⊣⊢ T2 p) → ∀ M M', E T1 M M' ⊣⊢ E T2 M M'.
Proof.
  intros HT M M'. unfold E. apply bi.forall_proper; intros ΣR. apply bi.wand_proper; [reflexivity |].
  apply wp_proper; intros t. apply bi.exist_proper; intros ΣR'. apply bi.exist_proper; intros t'.
  apply bi.sep_proper; [reflexivity | apply bi.sep_proper; [reflexivity | apply bi.or_proper; [reflexivity | apply HT]]].
Qed.

Lemma named_proper R1 R2 : (∀ p, R1 p ⊣⊢ R2 p) → ∀ n m, named n m R1 ⊣⊢ named n m R2.
Proof.
  intros HR n m. unfold named. apply bi.exist_proper; intros γ.
  apply bi.sep_proper; [reflexivity | apply bi.sep_proper; [reflexivity |]].
  unfold saved_pred_own. apply saved_anything_proper. intros x. cbn. f_equiv. apply HR.
Qed.

Lemma iren :
  (∀ A ξv ξc δ1 δ2, (∀ n p, dV δ1 (ξv n) p ⊣⊢ dV δ2 n p) → (∀ n p, dC δ1 (ξc n) p ⊣⊢ dC δ2 n p) →
     ∀ p, iV (ren_vty ξv ξc A) δ1 p ⊣⊢ iV A δ2 p) ∧
  (∀ B ξv ξc δ1 δ2, (∀ n p, dV δ1 (ξv n) p ⊣⊢ dV δ2 n p) → (∀ n p, dC δ1 (ξc n) p ⊣⊢ dC δ2 n p) →
     ∀ p, iC (ren_cty ξv ξc B) δ1 p ⊣⊢ iC B δ2 p).
Proof.
  apply vty_cty_ind.
  - intros n ξv ξc δ1 δ2 Hv Hc p. cbn. rewrite Hv. reflexivity.
  - intros. reflexivity.
  - intros A1 IH1 A2 IH2 ξv ξc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IH1 ξv ξc δ1 δ2 Hv Hc). setoid_rewrite (IH2 ξv ξc δ1 δ2 Hv Hc). reflexivity.
  - intros B IH ξv ξc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (E_proper _ _ (IH ξv ξc δ1 δ2 Hv Hc)). reflexivity.
  - intros A1 IH ξv ξc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (named_proper _ _ (IH ξv ξc δ1 δ2 Hv Hc)). reflexivity.
  - intros. reflexivity.
  - intros n ξv ξc δ1 δ2 Hv Hc p. cbn. rewrite Hc. reflexivity.
  - intros. reflexivity.
  - intros A IHA B IHB ξv ξc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IHA ξv ξc δ1 δ2 Hv Hc). setoid_rewrite (E_proper _ _ (IHB ξv ξc δ1 δ2 Hv Hc)). reflexivity.
  - intros B IH ξv ξc δ1 δ2 Hv Hc p. cbn.
    do 2 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply bi.intuitionistically_proper. do 3 (apply bi.forall_proper; intros ?). apply E_proper.
    apply IH; [intros [|n] q; cbn; [reflexivity | apply Hv] | exact Hc].
  - intros B IH ξv ξc δ1 δ2 Hv Hc p. cbn.
    do 2 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply bi.intuitionistically_proper. do 3 (apply bi.forall_proper; intros ?). apply E_proper.
    apply IH; [exact Hv | intros [|n] q; cbn; [reflexivity | apply Hc]].
Qed.

Lemma ishift_V A R δ p : iV (ren_vty unscoped.shift id A) (iconsV R δ) p ⊣⊢ iV A δ p.
Proof. apply (proj1 iren); intros; reflexivity. Qed.
Lemma ishift_C B R δ p : iC (ren_cty unscoped.shift id B) (iconsV R δ) p ⊣⊢ iC B δ p.
Proof. apply (proj2 iren); intros; reflexivity. Qed.
Lemma ishiftc_V A R δ p : iV (ren_vty id unscoped.shift A) (iconsC R δ) p ⊣⊢ iV A δ p.
Proof. apply (proj1 iren); intros; reflexivity. Qed.
Lemma ishiftc_C B R δ p : iC (ren_cty id unscoped.shift B) (iconsC R δ) p ⊣⊢ iC B δ p.
Proof. apply (proj2 iren); intros; reflexivity. Qed.

Lemma isubst :
  (∀ A τv τc δ1 δ2, (∀ n p, iV (τv n) δ1 p ⊣⊢ □ dV δ2 n p) → (∀ n p, iC (τc n) δ1 p ⊣⊢ □ dC δ2 n p) →
     ∀ p, iV (subst_vty τv τc A) δ1 p ⊣⊢ iV A δ2 p) ∧
  (∀ B τv τc δ1 δ2, (∀ n p, iV (τv n) δ1 p ⊣⊢ □ dV δ2 n p) → (∀ n p, iC (τc n) δ1 p ⊣⊢ □ dC δ2 n p) →
     ∀ p, iC (subst_cty τv τc B) δ1 p ⊣⊢ iC B δ2 p).
Proof.
  apply vty_cty_ind.
  - intros n τv τc δ1 δ2 Hv Hc p. cbn. apply Hv.
  - intros. reflexivity.
  - intros A1 IH1 A2 IH2 τv τc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IH1 τv τc δ1 δ2 Hv Hc). setoid_rewrite (IH2 τv τc δ1 δ2 Hv Hc). reflexivity.
  - intros B IH τv τc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (E_proper _ _ (IH τv τc δ1 δ2 Hv Hc)). reflexivity.
  - intros A1 IH τv τc δ1 δ2 Hv Hc p. cbn. setoid_rewrite (named_proper _ _ (IH τv τc δ1 δ2 Hv Hc)). reflexivity.
  - intros. reflexivity.
  - intros n τv τc δ1 δ2 Hv Hc p. cbn. apply Hc.
  - intros. reflexivity.
  - intros A IHA B IHB τv τc δ1 δ2 Hv Hc p. cbn.
    setoid_rewrite (IHA τv τc δ1 δ2 Hv Hc). setoid_rewrite (E_proper _ _ (IHB τv τc δ1 δ2 Hv Hc)). reflexivity.
  - intros B IH τv τc δ1 δ2 Hv Hc p. cbn.
    do 2 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply bi.intuitionistically_proper. do 3 (apply bi.forall_proper; intros ?). apply E_proper.
    apply IH.
    + intros [|n] q; cbn; [reflexivity |]. unfold funcomp. rewrite ishift_V. apply Hv.
    + intros n q. cbn. unfold funcomp. rewrite ishift_C. apply Hc.
  - intros B IH τv τc δ1 δ2 Hv Hc p. cbn.
    do 2 (apply bi.exist_proper; intros ?). apply bi.sep_proper; [reflexivity |].
    apply bi.intuitionistically_proper. do 3 (apply bi.forall_proper; intros ?). apply E_proper.
    apply IH.
    + intros n q. cbn. unfold funcomp. rewrite ishiftc_V. apply Hv.
    + intros [|n] q; cbn; [reflexivity |]. unfold funcomp. rewrite ishiftc_C. apply Hc.
Qed.

Lemma ivinst B A δ p : iC (vinst B A) δ p ⊣⊢ iC B (iconsV (iV A δ) δ) p.
Proof.
  apply (proj2 isubst).
  - intros [|n] q; cbn; [| reflexivity]. iSplit; iIntros "#H"; [iModIntro; iExact "H" | iExact "H"].
  - intros n q. reflexivity.
Qed.

Lemma icinst B B' δ p : iC (cinst B B') δ p ⊣⊢ iC B (iconsC (iC B' δ) δ) p.
Proof.
  apply (proj2 isubst).
  - intros n q. reflexivity.
  - intros [|n] q; cbn; [| reflexivity]. iSplit; iIntros "#H"; [iModIntro; iExact "H" | iExact "H"].
Qed.

End model.
