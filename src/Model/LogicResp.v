(* The logical fundamental lemma: the meaning of a well-formed logical term respects
   equality. Related value environments and related logical environments give related
   meanings:
     Γ ⨾ Δ ⊢ₗ e : τ   ⟹   ∀ η, γ ~ γ' at Γ, δ ~ δ' at Δ.   lper τ η (⟦e⟧ η γ δ) (⟦e⟧ η γ' δ')
   One compatibility lemma per formation rule, each relating the meanings of two terms with
   the same head; the same lemmas give coherence (LogicCoherence.v) and the congruence rules
   of conversion (LogicConv.v). Values are related by the fundamental lemma of L. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export LogicDen.
Import ListNotations.

Definition lsem (τ : lty) : Type := PEnv -> (nat -> uv) -> lenv -> carrier τ.

(* two meanings of Γ ⨾ Δ ⊢ₗ – : τ are related *)
Definition lrel (Γ : list vty) (Δ : list lty) (τ : lty) (F G : lsem τ) : Prop :=
  forall η γ γ' δ δ', ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> lper τ η (F η γ δ) (G η γ' δ').

Lemma lrel_sym Γ Δ τ F G : lrel Γ Δ τ F G -> lrel Γ Δ τ G F.
Proof.
  intros H η γ γ' δ δ' Hγ Hδ. apply lper_sym, H; [| apply lenv_rel_sym, Hδ].
  intros x A Hx. destruct (Hγ x A Hx) as (H1 & H2 & H3).
  split; [apply (relV_diag (denV A)), vper_sym, (relV_diag (denV A)), H1 | split; assumption].
Qed.

Lemma lrel_trans Γ Δ τ F G K : lrel Γ Δ τ F G -> lrel Γ Δ τ G K -> lrel Γ Δ τ F K.
Proof.
  intros H1 H2 η γ γ' δ δ' Hγ Hδ.
  exact (lper_trans _ _ _ _ _ (H1 η γ γ' δ δ' Hγ Hδ) (H2 η γ' γ' δ' δ' (ctxRel_diag_r _ _ _ _ Hγ) (lenv_rel_r _ _ _ _ Hδ))).
Qed.

(* related values: two values of L that mean related realizers at Γ *)
Definition vrelΓ (Γ : list vty) (A : vty) (V V' : vl) : Prop :=
  forall η γ γ', ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ A ⟧ᵛᵖ η (evl γ V) (evl γ' V').

Lemma vrelΓ_refl Γ A V : Γ ⊢L_v V : A -> vrelΓ Γ A V V.
Proof. intros HV η γ γ' Hγ. exact (evl_rel _ _ _ _ _ _ HV Hγ). Qed.

(* ---------- Compatibility ---------- *)

Lemma lcompat_var Γ Δ n τ (Hn Hn' : nth_error Δ n = Some τ) :
  lrel Γ Δ τ (den (L_Var Γ Δ n τ Hn)) (den (L_Var Γ Δ n τ Hn')).
Proof. intros η γ γ' δ δ' _ Hδ. exact (Hδ n τ Hn). Qed.

Lemma lcompat_lamV Γ Δ A e e' τ ok ok' (He : A :: Γ ⨾ Δ ⊢ₗ e : τ) (He' : A :: Γ ⨾ Δ ⊢ₗ e' : τ) :
  lrel (A :: Γ) Δ τ (den He) (den He') ->
  lrel Γ Δ (LArrV A τ) (den (L_LamV Γ Δ A e τ ok He)) (den (L_LamV Γ Δ A e' τ ok' He')).
Proof.
  intros IH η γ γ' δ δ' Hγ Hδ v w Hvw. exact (IH η _ _ δ δ' (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hvw) Hδ).
Qed.

Lemma lcompat_appV Γ Δ A e e' V V' τ (He : Γ ⨾ Δ ⊢ₗ e : LArrV A τ) (He' : Γ ⨾ Δ ⊢ₗ e' : LArrV A τ) HV HV' :
  lrel Γ Δ (LArrV A τ) (den He) (den He') -> vrelΓ Γ A V V' ->
  lrel Γ Δ τ (den (L_AppV Γ Δ A e V τ He HV)) (den (L_AppV Γ Δ A e' V' τ He' HV')).
Proof. intros IH EV η γ γ' δ δ' Hγ Hδ. exact (IH η γ γ' δ δ' Hγ Hδ _ _ (EV η γ γ' Hγ)). Qed.

Lemma lcompat_lamL Γ Δ τ e e' σ ok ok' (He : Γ ⨾ τ :: Δ ⊢ₗ e : σ) (He' : Γ ⨾ τ :: Δ ⊢ₗ e' : σ) :
  lrel Γ (τ :: Δ) σ (den He) (den He') ->
  lrel Γ Δ (LArrL τ σ) (den (L_LamL Γ Δ τ e σ ok He)) (den (L_LamL Γ Δ τ e' σ ok' He')).
Proof.
  intros IH η γ γ' δ δ' Hγ Hδ x y Hxy. exact (IH η γ γ' _ _ Hγ (lenv_rel_cons _ _ _ _ _ _ _ Hδ Hxy)).
Qed.

Lemma lcompat_appL Γ Δ τ σ e1 e1' e2 e2' (H1 : Γ ⨾ Δ ⊢ₗ e1 : LArrL τ σ) (H1' : Γ ⨾ Δ ⊢ₗ e1' : LArrL τ σ)
    (H2 : Γ ⨾ Δ ⊢ₗ e2 : τ) (H2' : Γ ⨾ Δ ⊢ₗ e2' : τ) :
  lrel Γ Δ (LArrL τ σ) (den H1) (den H1') -> lrel Γ Δ τ (den H2) (den H2') ->
  lrel Γ Δ σ (den (L_AppL Γ Δ τ σ e1 e2 H1 H2)) (den (L_AppL Γ Δ τ σ e1' e2' H1' H2')).
Proof. intros IH1 IH2 η γ γ' δ δ' Hγ Hδ. exact (IH1 η γ γ' δ δ' Hγ Hδ _ _ (IH2 η γ γ' δ δ' Hγ Hδ)). Qed.

Lemma lcompat_eq Γ Δ A V V' W W' HV HV' HW HW' :
  vrelΓ Γ A V V' -> vrelΓ Γ A W W' ->
  lrel Γ Δ LProp (den (L_Eq Γ Δ A V W HV HW)) (den (L_Eq Γ Δ A V' W' HV' HW')).
Proof.
  intros EV EW η γ γ' δ δ' Hγ _. cbn. pose proof (EV η γ γ' Hγ) as E1. pose proof (EW η γ γ' Hγ) as E2.
  split; intros E.
  - exact (vper_trans _ _ _ _ (vper_trans _ _ _ _ (vper_sym _ _ _ E1) E) E2).
  - exact (vper_trans _ _ _ _ (vper_trans _ _ _ _ E1 E) (vper_sym _ _ _ E2)).
Qed.

Lemma lcompat_imp Γ Δ φ φ' ψ ψ' (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hφ' : Γ ⨾ Δ ⊢ₗ φ' : LProp)
    (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) (Hψ' : Γ ⨾ Δ ⊢ₗ ψ' : LProp) :
  lrel Γ Δ LProp (den Hφ) (den Hφ') -> lrel Γ Δ LProp (den Hψ) (den Hψ') ->
  lrel Γ Δ LProp (den (L_Imp Γ Δ φ ψ Hφ Hψ)) (den (L_Imp Γ Δ φ' ψ' Hφ' Hψ')).
Proof.
  intros IH1 IH2 η γ γ' δ δ' Hγ Hδ. pose proof (IH1 η γ γ' δ δ' Hγ Hδ) as K1. pose proof (IH2 η γ γ' δ δ' Hγ Hδ) as K2.
  cbn in *. tauto.
Qed.

Lemma lcompat_allV Γ Δ A φ φ' ok ok' (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) (Hφ' : A :: Γ ⨾ Δ ⊢ₗ φ' : LProp) :
  lrel (A :: Γ) Δ LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllV Γ Δ A φ ok Hφ)) (den (L_AllV Γ Δ A φ' ok' Hφ')).
Proof.
  intros IH η γ γ' δ δ' Hγ Hδ. cbn.
  split; intros K v Hv; apply (IH η (scons v γ) (scons v γ') δ δ' (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hv) Hδ), K, Hv.
Qed.

Lemma lcompat_allL Γ Δ τ φ φ' ok ok' (Hφ : Γ ⨾ τ :: Δ ⊢ₗ φ : LProp) (Hφ' : Γ ⨾ τ :: Δ ⊢ₗ φ' : LProp) :
  lrel Γ (τ :: Δ) LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllL Γ Δ τ φ ok Hφ)) (den (L_AllL Γ Δ τ φ' ok' Hφ')).
Proof.
  intros IH η γ γ' δ δ' Hγ Hδ. cbn.
  split; intros K x Hx; apply (IH η γ γ' (lext x δ) (lext x δ') Hγ (lenv_rel_cons _ _ _ _ _ _ _ Hδ Hx)), K, Hx.
Qed.

Lemma lcompat_allTV Γ Δ φ φ' (Hφ : shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp) (Hφ' : shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ' : LProp) :
  lrel (shiftV Γ) (shiftLV Δ) LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllTV Γ Δ φ Hφ)) (den (L_AllTV Γ Δ φ' Hφ')).
Proof.
  intros IH η γ γ' δ δ' Hγ Hδ. cbn.
  split; intros K P; apply (IH (extPerV P η) γ γ' δ δ' (ctxRel_diag_shiftV _ _ _ _ _ Hγ) (lenv_rel_shiftV _ _ _ _ _ Hδ)), K.
Qed.

Lemma lcompat_allTC Γ Δ φ φ' (Hφ : shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp) (Hφ' : shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ' : LProp) :
  lrel (shiftC Γ) (shiftLC Δ) LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllTC Γ Δ φ Hφ)) (den (L_AllTC Γ Δ φ' Hφ')).
Proof.
  intros IH η γ γ' δ δ' Hγ Hδ. cbn.
  split; intros K P; apply (IH (extPerC P η) γ γ' δ δ' (ctxRel_diag_shiftC _ _ _ _ _ Hγ) (lenv_rel_shiftC _ _ _ _ _ Hδ)), K.
Qed.

Lemma lcompat_adm Γ Δ B B' R R' ok1 ok2 ok1' ok2' (HR : Γ ⨾ Δ ⊢ₗ R : CRel B B') (HR' : Γ ⨾ Δ ⊢ₗ R' : CRel B B') :
  lrel Γ Δ (CRel B B') (den HR) (den HR') ->
  lrel Γ Δ LProp (den (L_Adm Γ Δ B B' R ok1 ok2 HR)) (den (L_Adm Γ Δ B B' R' ok1' ok2' HR')).
Proof. intros IH η γ γ' δ δ' Hγ Hδ. apply adm_resp, IH; assumption. Qed.

(* ---------- The logical fundamental lemma ---------- *)

Theorem lfundamental Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) : lrel Γ Δ τ (den H) (den H).
Proof.
  induction H.
  - apply lcompat_var.
  - apply lcompat_lamV; assumption.
  - apply lcompat_appV; [assumption | apply vrelΓ_refl; assumption].
  - apply lcompat_lamL; assumption.
  - apply lcompat_appL; assumption.
  - apply lcompat_eq; apply vrelΓ_refl; assumption.
  - apply lcompat_imp; assumption.
  - apply lcompat_allV; assumption.
  - apply lcompat_allL; assumption.
  - apply lcompat_allTV; assumption.
  - apply lcompat_allTC; assumption.
  - apply lcompat_adm; assumption.
Qed.

(* a meaning in related environments is related to itself, at either end *)
Lemma den_self Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> lper τ η (den H η γ δ) (den H η γ δ).
Proof. intros Hγ Hδ. exact (lfundamental _ _ _ _ H η γ γ δ δ Hγ Hδ). Qed.
