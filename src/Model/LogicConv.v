(* Soundness of typed conversion: convertible logical terms have related meanings.
     Γ ⨾ Δ ⊢ₗ e ≡ e' : τ   ⟹   lrel Γ Δ τ0 ⟦e⟧ ⟦e'⟧   for any derivations of e, e' : τ0
   The type τ of the conversion judgment is not used: a rule may hold for terms at another
   type (LC_BetaV has no typing premise), and the theorem is stated at the type τ0 of the
   two derivations. Conversion keeps the type of a term (lconv_type), so a premise's two
   sides have the same type whenever the conclusion's do.
   One lemma per conversion rule. Each first replaces the given derivations by ones of the
   rule's shape (coherence, lrel_switch), then uses a compatibility lemma (LogicResp.v) or,
   for β, semantic substitution (LogicSubst.v). *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export LogicSubst.
Import ListNotations.

(* ---------- Conversion keeps types ---------- *)

Lemma inv_LamL_ok Γ Δ τ e T : Γ ⨾ Δ ⊢ₗ LLamL τ e : T -> τ ∈ˡ L.
Proof. intros H. inversion H; subst. assumption. Qed.

Lemma inv_AllL_ok Γ Δ τ φ T : Γ ⨾ Δ ⊢ₗ PAllL τ φ : T -> τ ∈ˡ L.
Proof. intros H. inversion H; subst. assumption. Qed.

Lemma lconv_type Γ Δ e e' τ : Γ ⨾ Δ ⊢ₗ e ≡ e' : τ ->
  forall τ0 τ1, Γ ⨾ Δ ⊢ₗ e : τ0 -> Γ ⨾ Δ ⊢ₗ e' : τ1 -> τ0 = τ1.
Proof.
  induction 1 as [ | Γ Δ e e' τ C IH | Γ Δ e e' e'' τ Hm C1 IH1 C2 IH2 | Γ Δ A e V τ | Γ Δ τ e e' σ
    | Γ Δ A e e' τ C IH | Γ Δ A e e' V τ C IH | Γ Δ τ e e' σ C IH | Γ Δ τ σ e1 e1' e2 e2' C1 IH1 C2 IH2
    | | | | | | ]; intros τ0 τ1 Ht0 Ht1; try (inversion Ht0; inversion Ht1; reflexivity).
  - exact (eq_sym (ltyped_unique _ _ _ _ Ht0 _ Ht1)).
  - symmetry. exact (IH _ _ Ht1 Ht0).
  - rewrite (IH1 _ _ Ht0 Hm). exact (IH2 _ _ Hm Ht1).
  - destruct (inv_AppV _ _ _ _ _ Ht0) as (A1 & Hl & HV). destruct (inv_LamV _ _ _ _ _ Hl) as (σ & He & Eσ).
    injection Eσ as -> ->. exact (eq_sym (ltyped_unique _ _ _ _ (ltyped_instV _ _ _ _ _ _ He HV) _ Ht1)).
  - destruct (inv_AppL _ _ _ _ _ Ht0) as (τ2 & Hl & He'). destruct (inv_LamL _ _ _ _ _ Hl) as (σ' & He & Eσ).
    injection Eσ as -> ->. exact (eq_sym (ltyped_unique _ _ _ _ (ltyped_instL _ _ _ _ _ _ He He') _ Ht1)).
  - destruct (inv_LamV _ _ _ _ _ Ht0) as (σ0 & He0 & ->). destruct (inv_LamV _ _ _ _ _ Ht1) as (σ1 & He1 & ->).
    f_equal. exact (IH _ _ He0 He1).
  - destruct (inv_AppV _ _ _ _ _ Ht0) as (A0 & He0 & _). destruct (inv_AppV _ _ _ _ _ Ht1) as (A1 & He1 & _).
    pose proof (IH _ _ He0 He1) as E. congruence.
  - destruct (inv_LamL _ _ _ _ _ Ht0) as (σ0 & He0 & ->). destruct (inv_LamL _ _ _ _ _ Ht1) as (σ1 & He1 & ->).
    f_equal. exact (IH _ _ He0 He1).
  - destruct (inv_AppL _ _ _ _ _ Ht0) as (τ2 & He0 & _). destruct (inv_AppL _ _ _ _ _ Ht1) as (τ3 & He1 & _).
    pose proof (IH1 _ _ He0 He1) as E. congruence.
Qed.

(* ---------- Switching derivations ---------- *)

Lemma lrel_switch Γ Δ e e' τ (H K : Γ ⨾ Δ ⊢ₗ e : τ) (H' K' : Γ ⨾ Δ ⊢ₗ e' : τ) :
  lrel Γ Δ τ (den K) (den K') -> lrel Γ Δ τ (den H) (den H').
Proof.
  intros R. exact (lrel_trans _ _ _ _ _ _ (lcoherence _ _ _ _ H K) (lrel_trans _ _ _ _ _ _ R (lcoherence _ _ _ _ K' H'))).
Qed.

Lemma prop_type Γ Δ φ τ (H : Γ ⨾ Δ ⊢ₗ φ : τ) :
  match φ with PImp _ _ | PAllV _ _ | PAllL _ _ | PAllTV _ | PAllTC _ | PAdm _ _ _ => τ = LProp | _ => True end.
Proof. destruct H; reflexivity. Qed.

(* ---------- The statement, one lemma per rule ---------- *)

Definition ConvSem Γ Δ e e' : Prop :=
  forall τ0 (H : Γ ⨾ Δ ⊢ₗ e : τ0) (H' : Γ ⨾ Δ ⊢ₗ e' : τ0), lrel Γ Δ τ0 (den H) (den H').

Lemma conv_refl Γ Δ e : ConvSem Γ Δ e e.
Proof. intros τ0 H H'. apply lcoherence. Qed.

Lemma conv_sym Γ Δ e e' : ConvSem Γ Δ e e' -> ConvSem Γ Δ e' e.
Proof. intros IH τ0 H H'. apply lrel_sym, IH. Qed.

Lemma conv_trans Γ Δ e e' e'' τ (Hm : Γ ⨾ Δ ⊢ₗ e' : τ) :
  Γ ⨾ Δ ⊢ₗ e ≡ e' : τ -> ConvSem Γ Δ e e' -> ConvSem Γ Δ e' e'' -> ConvSem Γ Δ e e''.
Proof.
  intros C IH1 IH2 τ0 H H''. pose proof (lconv_type _ _ _ _ _ C _ _ H Hm) as <-.
  exact (lrel_trans _ _ _ _ _ _ (IH1 _ H Hm) (IH2 _ Hm H'')).
Qed.

Lemma conv_betaV Γ Δ A e V : ConvSem Γ Δ (LAppV (LLamV A e) V) e.[V/𝑥]ˡ.
Proof.
  intros τ0 H H'. destruct (inv_AppV _ _ _ _ _ H) as (A1 & Hl & HV).
  pose proof (inv_LamV_ok _ _ _ _ _ Hl) as ok. destruct (inv_LamV _ _ _ _ _ Hl) as (σ & He & Eσ).
  injection Eσ as -> ->.
  apply (lrel_switch _ _ _ _ _ H (L_AppV _ _ A _ V σ (L_LamV _ _ A e σ ok He) HV) H' H').
  intros η γ γ' δ δ' Hγ Hδ. cbn [den]. exact (den_instV _ _ _ _ _ _ He HV H' η γ γ' δ δ' Hγ Hδ).
Qed.

Lemma conv_betaL Γ Δ τ e e' : ConvSem Γ Δ (LAppL (LLamL τ e) e') e.[e'/𝑝]ˡ.
Proof.
  intros σ0 H H'. destruct (inv_AppL _ _ _ _ _ H) as (τ1 & Hl & He').
  pose proof (inv_LamL_ok _ _ _ _ _ Hl) as ok. destruct (inv_LamL _ _ _ _ _ Hl) as (σ & He & Eσ).
  injection Eσ as -> ->.
  apply (lrel_switch _ _ _ _ _ H (L_AppL _ _ τ σ _ e' (L_LamL _ _ τ e σ ok He) He') H' H').
  intros η γ γ' δ δ' Hγ Hδ. cbn [den]. exact (den_instL _ _ _ _ _ _ He He' H' η γ γ' δ δ' Hγ Hδ).
Qed.

Lemma conv_lamV Γ Δ A e e' : ConvSem (A :: Γ) Δ e e' -> ConvSem Γ Δ (LLamV A e) (LLamV A e').
Proof.
  intros IH τ0 H H'. pose proof (inv_LamV_ok _ _ _ _ _ H) as ok. pose proof (inv_LamV_ok _ _ _ _ _ H') as ok'.
  destruct (inv_LamV _ _ _ _ _ H) as (σ & He & ->). destruct (inv_LamV _ _ _ _ _ H') as (σ' & He' & E).
  injection E as <-.
  apply (lrel_switch _ _ _ _ _ H (L_LamV _ _ A e σ ok He) H' (L_LamV _ _ A e' σ ok' He')).
  apply lcompat_lamV, IH.
Qed.

Lemma conv_appV Γ Δ A e e' V τ : Γ ⨾ Δ ⊢ₗ e ≡ e' : LArrV A τ ->
  ConvSem Γ Δ e e' -> ConvSem Γ Δ (LAppV e V) (LAppV e' V).
Proof.
  intros C IH τ0 H H'. destruct (inv_AppV _ _ _ _ _ H) as (A1 & He & HV). destruct (inv_AppV _ _ _ _ _ H') as (A2 & He' & HV').
  pose proof (lconv_type _ _ _ _ _ C _ _ He He') as E. injection E as <-.
  apply (lrel_switch _ _ _ _ _ H (L_AppV _ _ A1 e V τ0 He HV) H' (L_AppV _ _ A1 e' V τ0 He' HV')).
  apply lcompat_appV; [apply IH | apply vrelΓ_refl, HV].
Qed.

Lemma conv_lamL Γ Δ τ e e' : ConvSem Γ (τ :: Δ) e e' -> ConvSem Γ Δ (LLamL τ e) (LLamL τ e').
Proof.
  intros IH τ0 H H'. pose proof (inv_LamL_ok _ _ _ _ _ H) as ok. pose proof (inv_LamL_ok _ _ _ _ _ H') as ok'.
  destruct (inv_LamL _ _ _ _ _ H) as (σ & He & ->). destruct (inv_LamL _ _ _ _ _ H') as (σ' & He' & E).
  injection E as <-.
  apply (lrel_switch _ _ _ _ _ H (L_LamL _ _ τ e σ ok He) H' (L_LamL _ _ τ e' σ ok' He')).
  apply lcompat_lamL, IH.
Qed.

Lemma conv_appL Γ Δ τ σ e1 e1' e2 e2' : Γ ⨾ Δ ⊢ₗ e1 ≡ e1' : LArrL τ σ ->
  ConvSem Γ Δ e1 e1' -> ConvSem Γ Δ e2 e2' -> ConvSem Γ Δ (LAppL e1 e2) (LAppL e1' e2').
Proof.
  intros C IH1 IH2 τ0 H H'. destruct (inv_AppL _ _ _ _ _ H) as (τ1 & He1 & He2).
  destruct (inv_AppL _ _ _ _ _ H') as (τ2 & He1' & He2').
  pose proof (lconv_type _ _ _ _ _ C _ _ He1 He1') as E. injection E as <-.
  apply (lrel_switch _ _ _ _ _ H (L_AppL _ _ τ1 τ0 _ _ He1 He2) H' (L_AppL _ _ τ1 τ0 _ _ He1' He2')).
  apply lcompat_appL; [apply IH1 | apply IH2].
Qed.

Lemma conv_imp Γ Δ φ φ' ψ ψ' :
  ConvSem Γ Δ φ φ' -> ConvSem Γ Δ ψ ψ' -> ConvSem Γ Δ (φ ⇒ ψ) (φ' ⇒ ψ').
Proof.
  intros IH1 IH2 τ0 H H'. pose proof (prop_type _ _ _ _ H) as E. cbn in E. subst τ0.
  destruct (inv_Imp _ _ _ _ _ H) as [Hφ Hψ]. destruct (inv_Imp _ _ _ _ _ H') as [Hφ' Hψ'].
  apply (lrel_switch _ _ _ _ _ H (L_Imp _ _ _ _ Hφ Hψ) H' (L_Imp _ _ _ _ Hφ' Hψ')).
  apply lcompat_imp; [apply IH1 | apply IH2].
Qed.

Lemma conv_allV Γ Δ A φ φ' : ConvSem (A :: Γ) Δ φ φ' -> ConvSem Γ Δ (∀ᵥ A, φ) (∀ᵥ A, φ').
Proof.
  intros IH τ0 H H'. pose proof (prop_type _ _ _ _ H) as E. cbn in E. subst τ0.
  pose proof (inv_AllV _ _ _ _ _ H) as Hφ. pose proof (inv_AllV _ _ _ _ _ H') as Hφ'.
  apply (lrel_switch _ _ _ _ _ H (L_AllV _ _ _ _ (inv_AllV_ok _ _ _ _ _ H) Hφ)
    H' (L_AllV _ _ _ _ (inv_AllV_ok _ _ _ _ _ H') Hφ')).
  apply lcompat_allV, IH.
Qed.

Lemma conv_allL Γ Δ τ φ φ' : ConvSem Γ (τ :: Δ) φ φ' -> ConvSem Γ Δ (∀ₗ τ, φ) (∀ₗ τ, φ').
Proof.
  intros IH τ0 H H'. pose proof (prop_type _ _ _ _ H) as E. cbn in E. subst τ0.
  pose proof (inv_AllL _ _ _ _ _ H) as Hφ. pose proof (inv_AllL _ _ _ _ _ H') as Hφ'.
  apply (lrel_switch _ _ _ _ _ H (L_AllL _ _ _ _ (inv_AllL_ok _ _ _ _ _ H) Hφ)
    H' (L_AllL _ _ _ _ (inv_AllL_ok _ _ _ _ _ H') Hφ')).
  apply lcompat_allL, IH.
Qed.

Lemma conv_allTV Γ Δ φ φ' : ConvSem (shiftV Γ) (shiftLV Δ) φ φ' -> ConvSem Γ Δ (PAllTV φ) (PAllTV φ').
Proof.
  intros IH τ0 H H'. pose proof (prop_type _ _ _ _ H) as E. cbn in E. subst τ0.
  apply (lrel_switch _ _ _ _ _ H (L_AllTV _ _ _ (inv_AllTV _ _ _ _ H)) H' (L_AllTV _ _ _ (inv_AllTV _ _ _ _ H'))).
  apply lcompat_allTV, IH.
Qed.

Lemma conv_allTC Γ Δ φ φ' : ConvSem (shiftC Γ) (shiftLC Δ) φ φ' -> ConvSem Γ Δ (PAllTC φ) (PAllTC φ').
Proof.
  intros IH τ0 H H'. pose proof (prop_type _ _ _ _ H) as E. cbn in E. subst τ0.
  apply (lrel_switch _ _ _ _ _ H (L_AllTC _ _ _ (inv_AllTC _ _ _ _ H)) H' (L_AllTC _ _ _ (inv_AllTC _ _ _ _ H'))).
  apply lcompat_allTC, IH.
Qed.

Lemma conv_adm Γ Δ B B' R R' : ConvSem Γ Δ R R' -> ConvSem Γ Δ (PAdm B B' R) (PAdm B B' R').
Proof.
  intros IH τ0 H H'. pose proof (prop_type _ _ _ _ H) as E. cbn in E. subst τ0.
  destruct (inv_Adm_ok _ _ _ _ _ _ H) as [ok1 ok2]. destruct (inv_Adm_ok _ _ _ _ _ _ H') as [ok1' ok2'].
  apply (lrel_switch _ _ _ _ _ H (L_Adm _ _ _ _ _ ok1 ok2 (inv_Adm _ _ _ _ _ _ H))
    H' (L_Adm _ _ _ _ _ ok1' ok2' (inv_Adm _ _ _ _ _ _ H'))).
  apply lcompat_adm, IH.
Qed.

(* ---------- Soundness of conversion ---------- *)

Theorem lconv_sound Γ Δ e e' τ : Γ ⨾ Δ ⊢ₗ e ≡ e' : τ -> ConvSem Γ Δ e e'.
Proof.
  induction 1.
  - apply conv_refl.
  - apply conv_sym; assumption.
  - eapply conv_trans; eassumption.
  - apply conv_betaV.
  - apply conv_betaL.
  - apply conv_lamV; assumption.
  - eapply conv_appV; eassumption.
  - apply conv_lamL; assumption.
  - eapply conv_appL; eassumption.
  - apply conv_imp; assumption.
  - apply conv_allV; assumption.
  - apply conv_allL; assumption.
  - apply conv_allTV; assumption.
  - apply conv_allTC; assumption.
  - apply conv_adm; assumption.
Qed.

(* convertible propositions mean the same *)
Corollary den_conv Γ Δ φ ψ τ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  Γ ⨾ Δ ⊢ₗ φ ≡ ψ : τ -> ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den Hφ η γ δ <-> den Hψ η γ δ.
Proof. intros C Hγ Hδ. exact (lconv_sound _ _ _ _ _ C _ Hφ Hψ η γ γ δ δ Hγ Hδ). Qed.
