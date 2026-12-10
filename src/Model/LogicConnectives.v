(* The meaning of the encoded connectives (Logic/Syntax.v). Each is a second-order encoding,
   and means what it encodes:
     ⟦⊥⟧ = False   ⟦⊤⟧ = True   ⟦φ ∧ ψ⟧ = ⟦φ⟧ ∧ ⟦ψ⟧   ⟦φ ∨ ψ⟧ = ⟦φ⟧ ∨ ⟦ψ⟧   ⟦¬φ⟧ = ¬⟦φ⟧
     ⟦φ ⟺ ψ⟧ = (⟦φ⟧ ↔ ⟦ψ⟧)   ⟦∃x:A. φ⟧ = ∃v ∈ dom ⟦A⟧. ⟦φ⟧[x ↦ v]
     ⟦R V W⟧ = ⟦R⟧ ⟦V⟧ ⟦W⟧    ⟦CompRel(B̲, B̲', R)⟧ = ⟦R⟧ relates thunk ℧ to itself, and Adm
   Each lemma is stated for any derivation of the encoded formula: it is compared with the
   derivation built from the components by coherence (den_irr). *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export LogicConv.
Import ListNotations.

Local Lemma okProp : LProp ∈ˡ L.
Proof. reflexivity. Qed.

(* the new logical variable of sort Prop, read at Prop *)
Local Lemma lookup_prop (p : Prop) δ : lookupK (@lext LProp p δ 0) KProp = p.
Proof. exact (lookup_lext0 LProp p δ). Qed.

Local Lemma lper_prop η (p : Prop) : lper LProp η p p.
Proof. reflexivity. Qed.

(* a proposition weakened past a new logical variable of sort Prop *)
Local Lemma den_wkL_prop Γ Δ φ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (H' : Γ ⨾ LProp :: Δ ⊢ₗ φ.[↑𝑝]ˡ : LProp) η γ δ (p : Prop) :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den Hφ η γ δ <-> den H' η γ (@lext LProp p δ).
Proof. intros Hγ Hδ. exact (den_wkL _ _ _ _ _ Hφ H' η γ γ δ δ (p : carrier LProp) Hγ (lper_prop η p) Hδ). Qed.

Lemma den_imp Γ Δ φ ψ (H : Γ ⨾ Δ ⊢ₗ (φ ⇒ ψ) : LProp) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> (den Hφ η γ δ -> den Hψ η γ δ).
Proof. intros Hγ Hδ. exact (den_irr _ _ _ H (L_Imp _ _ _ _ Hφ Hψ) η γ δ Hγ Hδ). Qed.

Lemma den_false Γ Δ (H : Γ ⨾ Δ ⊢ₗ ⊥ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> False.
Proof.
  intros Hγ Hδ. rewrite (den_irr _ _ _ H (L_AllL _ _ _ _ okProp (L_Var _ (LProp :: Δ) 0 LProp eq_refl)) η γ δ Hγ Hδ).
  cbn [den]. split; [intros K; apply (K False), lper_prop | contradiction].
Qed.

Lemma den_not Γ Δ φ (H : Γ ⨾ Δ ⊢ₗ (¬ φ) : LProp) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> ~ den Hφ η γ δ.
Proof.
  intros Hγ Hδ. pose proof (inv_Imp _ _ _ _ _ H) as [_ Hf].
  pose proof (den_imp _ _ _ _ H Hφ Hf η γ δ Hγ Hδ). pose proof (den_false _ _ Hf η γ δ Hγ Hδ). tauto.
Qed.

Lemma den_and Γ Δ φ ψ (H : Γ ⨾ Δ ⊢ₗ (φ ∧ ψ) : LProp) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> den Hφ η γ δ /\ den Hψ η γ δ.
Proof.
  intros Hγ Hδ. pose proof (ltyped_wkL _ _ _ _ LProp Hφ) as Hφ'. pose proof (ltyped_wkL _ _ _ _ LProp Hψ) as Hψ'.
  pose (p0 := L_Var Γ (LProp :: Δ) 0 LProp eq_refl).
  rewrite (den_irr _ _ _ H (L_AllL _ _ _ _ okProp (L_Imp _ _ _ _ (L_Imp _ _ _ _ Hφ' (L_Imp _ _ _ _ Hψ' p0)) p0))
    η γ δ Hγ Hδ).
  cbn [den]. unfold p0; cbn [den]. split.
  - intros K. set (P := den Hφ η γ δ /\ den Hψ η γ δ). apply (K P (lper_prop η _)). rewrite lookup_prop.
    intros K1 K2. split; [apply (den_wkL_prop _ _ _ Hφ Hφ' η γ δ P Hγ Hδ), K1 | apply (den_wkL_prop _ _ _ Hψ Hψ' η γ δ P Hγ Hδ), K2].
  - intros [K1 K2] p _. rewrite lookup_prop. intros K. apply K;
      [apply (den_wkL_prop _ _ _ Hφ Hφ' η γ δ p Hγ Hδ), K1 | apply (den_wkL_prop _ _ _ Hψ Hψ' η γ δ p Hγ Hδ), K2].
Qed.

Lemma den_or Γ Δ φ ψ (H : Γ ⨾ Δ ⊢ₗ (φ ∨ ψ) : LProp) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> den Hφ η γ δ \/ den Hψ η γ δ.
Proof.
  intros Hγ Hδ. pose proof (ltyped_wkL _ _ _ _ LProp Hφ) as Hφ'. pose proof (ltyped_wkL _ _ _ _ LProp Hψ) as Hψ'.
  pose (p0 := L_Var Γ (LProp :: Δ) 0 LProp eq_refl).
  rewrite (den_irr _ _ _ H (L_AllL _ _ _ _ okProp
    (L_Imp _ _ _ _ (L_Imp _ _ _ _ Hφ' p0) (L_Imp _ _ _ _ (L_Imp _ _ _ _ Hψ' p0) p0))) η γ δ Hγ Hδ).
  cbn [den]. unfold p0; cbn [den]. split.
  - intros K. set (P := den Hφ η γ δ \/ den Hψ η γ δ). apply (K P (lper_prop η _)); rewrite lookup_prop; intros K1;
      [left; apply (den_wkL_prop _ _ _ Hφ Hφ' η γ δ P Hγ Hδ), K1 | right; apply (den_wkL_prop _ _ _ Hψ Hψ' η γ δ P Hγ Hδ), K1].
  - intros K p _. rewrite lookup_prop. intros K1 K2. destruct K as [K | K];
      [apply K1, (den_wkL_prop _ _ _ Hφ Hφ' η γ δ p Hγ Hδ), K | apply K2, (den_wkL_prop _ _ _ Hψ Hψ' η γ δ p Hγ Hδ), K].
Qed.

Lemma den_iff Γ Δ φ ψ (H : Γ ⨾ Δ ⊢ₗ (φ ⟺ ψ) : LProp) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> (den Hφ η γ δ <-> den Hψ η γ δ).
Proof.
  intros Hγ Hδ. rewrite (den_and _ _ _ _ H (L_Imp _ _ _ _ Hφ Hψ) (L_Imp _ _ _ _ Hψ Hφ) η γ δ Hγ Hδ). cbn [den]. tauto.
Qed.

Lemma den_true Γ Δ (H : Γ ⨾ Δ ⊢ₗ ⊤ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ.
Proof.
  intros Hγ Hδ. pose proof (inv_Imp _ _ _ _ _ H) as [Hf _].
  apply (den_imp _ _ _ _ H Hf Hf η γ δ Hγ Hδ). tauto.
Qed.

Lemma den_exV Γ Δ A φ (H : Γ ⨾ Δ ⊢ₗ (∃ᵥ A, φ) : LProp) (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ ->
  den H η γ δ <-> exists v, ⟦ A ⟧ᵛᵖ η v v /\ den Hφ η (scons v γ) δ.
Proof.
  intros Hγ Hδ.
  assert (ok : A ∈ᵛ L).
  { pose proof (inv_AllL _ _ _ _ _ H) as H1. destruct (inv_Imp _ _ _ _ _ H1) as [H2 _]. exact (inv_AllV_ok _ _ _ _ _ H2). }
  pose proof (ltyped_wkL _ _ _ _ LProp Hφ) as Hφ'.
  pose (p0 := L_Var Γ (LProp :: Δ) 0 LProp eq_refl).
  rewrite (den_irr _ _ _ H (L_AllL _ _ _ _ okProp (L_Imp _ _ _ _
    (L_AllV _ _ _ _ ok (L_Imp _ _ _ _ Hφ' (L_Var (A :: Γ) (LProp :: Δ) 0 LProp eq_refl))) p0)) η γ δ Hγ Hδ).
  cbn [den]. unfold p0; cbn [den]. split.
  - intros K. set (P := exists v, ⟦ A ⟧ᵛᵖ η v v /\ den Hφ η (scons v γ) δ). apply (K P (lper_prop η _)). rewrite lookup_prop.
    intros v Hv K1. exists v. split; [exact Hv |].
    apply (den_wkL_prop _ _ _ Hφ Hφ' η _ δ P (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hv) Hδ), K1.
  - intros (v & Hv & K) p _. rewrite lookup_prop. intros K1. specialize (K1 v Hv).
    apply K1, (den_wkL_prop _ _ _ Hφ Hφ' η _ δ p (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hv) Hδ), K.
Qed.

(* ---------- Relations applied to values ---------- *)

Lemma den_app2 Γ Δ R V W A A' (H : Γ ⨾ Δ ⊢ₗ app2 R V W : LProp) (HR : Γ ⨾ Δ ⊢ₗ R : Rel A A')
    (HV : Γ ⊢L_v V : A) (HW : Γ ⊢L_v W : A') η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> den HR η γ δ (evl γ V) (evl γ W).
Proof.
  intros Hγ Hδ. exact (den_irr _ _ _ H (L_AppV _ _ _ _ _ _ (L_AppV _ _ _ _ _ _ HR HV) HW) η γ δ Hγ Hδ).
Qed.

(* a relation between computations relates thunk ℧ to thunk ℧, and is admissible *)
Lemma den_compRel Γ Δ B B' R (H : Γ ⨾ Δ ⊢ₗ CompRel B B' R : LProp) (HR : Γ ⨾ Δ ⊢ₗ R : CRel B B') η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ ->
  den H η γ δ <-> den HR η γ δ (UThunk UErr) (UThunk UErr) /\ adm (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) (den HR η γ δ).
Proof.
  intros Hγ Hδ. pose proof (inv_AllL _ _ _ _ _ H) as H1. destruct (inv_Imp _ _ _ _ _ H1) as [H2 _].
  destruct (inv_Imp _ _ _ _ _ H2) as [_ H3]. destruct (inv_Imp _ _ _ _ _ H3) as [H4 _].
  pose proof (inv_Adm_ok _ _ _ _ _ _ H4) as [ok ok']. cbn in ok, ok'. rewrite rinstId'_cty in ok, ok'.
  assert (HE : Γ ⊢L_v VThunk Err : TU B) by (apply T_Thunk, T_Err, ok).
  assert (HE' : Γ ⊢L_v VThunk Err : TU B') by (apply T_Thunk, T_Err, ok').
  rewrite (den_and _ _ _ _ H (L_AppV _ _ _ _ _ _ (L_AppV _ _ _ _ _ _ HR HE) HE') (L_Adm _ _ _ _ _ ok ok' HR) η γ δ Hγ Hδ).
  reflexivity.
Qed.
