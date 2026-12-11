(* Soundness of the logic (Logic/Derivations.v) in the PER model.
   A judgment Γ ⨾ Δ ⨾ Φ ⊩ φ is valid when, for any formation of its hypotheses and of φ,
   φ holds in every environment of the model in which the hypotheses hold:
     valid Γ Δ Φ φ  :=  ∀ η γ δ, ⟦Γ⟧(diag η) γ γ → δ : Δ → ⟦Φ⟧ η γ δ → ⟦φ⟧ η γ δ
   The judgment does not presuppose that its formulas are well formed: a valid judgment says
   nothing about formulas without a formation. Every rule keeps validity (one lemma each,
   named sound_ and the rule), and deriv_sound cites them.
   The model reads PAdm_{B̲,B̲'}(R) as closedness, relative to the PERs of B̲ and B̲', of R read
   on thunks and restricted to those PERs (adm, Model/LogicDen.v). *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export EqSound LogicIdExt.  (* LogicIdExt last: relV, relC are the logic's *)
Import ListNotations.
Local Open Scope L_scope.  (* for types and programs, such as U B :: Γ *)

Local Tactic Notation "evals" := cbn [den app2_der evl erv erc subst_uv subst_uc scons].
Local Tactic Notation "evals" "in" hyp_list(Hs) := cbn [den app2_der evl erv erc subst_uv subst_uc scons] in Hs.

(* ---------- The hypotheses ---------- *)

Fixpoint denL {Γ Δ Φ} (HΦ : ltypedL Γ Δ Φ) (η : PEnv) (γ : nat -> uv) (δ : lenv) : Prop :=
  match HΦ with
  | LT_nil _ _ => True
  | LT_cons _ _ _ _ Hφ HΦ => den Hφ η γ δ /\ denL HΦ η γ δ
  end.

Lemma denL_in Γ Δ Φ φ (HΦ : ltypedL Γ Δ Φ) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> In φ Φ -> denL HΦ η γ δ -> den Hφ η γ δ.
Proof.
  intros Hγ Hδ. induction HΦ as [| ψ Φ Hψ HΦ IH]; cbn; [contradiction |].
  intros [E | Hin] [K1 K2]; [destruct E; exact (proj1 (den_irr _ _ _ Hψ Hφ η γ δ Hγ Hδ) K1) | exact (IH Hin K2)].
Qed.

(* the hypotheses, carried under a binder *)
Lemma denL_map Γ Δ Γ' Δ' (f : ltm -> ltm) (F : forall φ, Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ' ⨾ Δ' ⊢ₗ f φ : LProp)
    Φ (HΦ : ltypedL Γ Δ Φ) η γ δ η' γ' δ' :
  (forall φ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp), den Hφ η γ δ -> den (F φ Hφ) η' γ' δ') ->
  denL HΦ η γ δ -> denL (ltypedL_map Γ Δ Γ' Δ' f F Φ HΦ) η' γ' δ'.
Proof. intros HF. induction HΦ as [| ψ Φ Hψ HΦ IH]; cbn; [trivial |]. intros [K1 K2]. split; [apply HF, K1 | apply IH, K2]. Qed.

(* the hypotheses under a binder of each sort, and their meaning there *)
Definition wkV_hyps {Γ Δ Φ} A (HΦ : ltypedL Γ Δ Φ) : ltypedL (A :: Γ) Δ (map lift_vl Φ) :=
  ltypedL_map _ _ _ _ _ (fun ψ Hψ => ltyped_wkV _ _ _ _ A Hψ) Φ HΦ.
Definition wkV2_hyps {Γ Δ Φ} A A' (HΦ : ltypedL Γ Δ Φ) :
    ltypedL (A' :: A :: Γ) Δ (map (fun φ => φ.[↑𝑥]ˡ.[↑𝑥]ˡ) Φ) :=
  ltypedL_map _ _ _ _ _ (fun ψ Hψ => ltyped_wkV _ _ _ _ A' (ltyped_wkV _ _ _ _ A Hψ)) Φ HΦ.
Definition wkL_hyps {Γ Δ Φ} τ (HΦ : ltypedL Γ Δ Φ) : ltypedL Γ (τ :: Δ) (map lift_ltm Φ) :=
  ltypedL_map _ _ _ _ _ (fun ψ Hψ => ltyped_wkL _ _ _ _ τ Hψ) Φ HΦ.
Definition wkTV_hyps {Γ Δ Φ} (HΦ : ltypedL Γ Δ Φ) : ltypedL (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) :=
  ltypedL_map _ _ _ _ _ (fun ψ Hψ => ltyped_wkTV _ _ _ _ Hψ) Φ HΦ.
Definition wkTC_hyps {Γ Δ Φ} (HΦ : ltypedL Γ Δ Φ) : ltypedL (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) :=
  ltypedL_map _ _ _ _ _ (fun ψ Hψ => ltyped_wkTC _ _ _ _ Hψ) Φ HΦ.

Lemma denL_wkV Γ Δ Φ A (HΦ : ltypedL Γ Δ Φ) η γ δ v :
  ⟦ Γ ⟧ (diag η) γ γ -> ⟦ A ⟧ᵛᵖ η v v -> lenv_rel η Δ δ δ -> denL HΦ η γ δ -> denL (wkV_hyps A HΦ) η (scons v γ) δ.
Proof.
  intros Hγ Hv Hδ. apply denL_map. intros ψ Hψ K. exact (proj1 (den_wkV _ _ _ _ _ Hψ _ η γ γ δ δ v Hγ Hv Hδ) K).
Qed.

Lemma denL_wkV2 Γ Δ Φ A A' (HΦ : ltypedL Γ Δ Φ) η γ δ v w :
  ⟦ Γ ⟧ (diag η) γ γ -> ⟦ A ⟧ᵛᵖ η v v -> ⟦ A' ⟧ᵛᵖ η w w -> lenv_rel η Δ δ δ -> denL HΦ η γ δ ->
  denL (wkV2_hyps A A' HΦ) η (scons w (scons v γ)) δ.
Proof.
  intros Hγ Hv Hw Hδ. apply denL_map. intros ψ Hψ K.
  pose proof (proj1 (den_wkV _ _ _ _ _ Hψ (ltyped_wkV _ _ _ _ A Hψ) η γ γ δ δ v Hγ Hv Hδ) K) as K1.
  exact (proj1 (den_wkV _ _ _ LProp A' (ltyped_wkV _ _ _ _ A Hψ) _ η _ _ δ δ w (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hv) Hw Hδ) K1).
Qed.

Lemma denL_wkL Γ Δ Φ τ (HΦ : ltypedL Γ Δ Φ) η γ δ (x : carrier τ) :
  ⟦ Γ ⟧ (diag η) γ γ -> lper τ η x x -> lenv_rel η Δ δ δ -> denL HΦ η γ δ -> denL (wkL_hyps τ HΦ) η γ (lext x δ).
Proof.
  intros Hγ Hx Hδ. apply denL_map. intros ψ Hψ K. exact (proj1 (den_wkL _ _ _ _ _ Hψ _ η γ γ δ δ x Hγ Hx Hδ) K).
Qed.

Lemma denL_wkTV Γ Δ Φ (HΦ : ltypedL Γ Δ Φ) η γ δ P :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> denL HΦ η γ δ -> denL (wkTV_hyps HΦ) (extPerV P η) γ δ.
Proof. intros Hγ Hδ. apply denL_map. intros ψ Hψ K. exact (proj1 (den_wkTV _ _ _ Hψ _ η γ γ δ δ P Hγ Hδ) K). Qed.

Lemma denL_wkTC Γ Δ Φ (HΦ : ltypedL Γ Δ Φ) η γ δ P :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> denL HΦ η γ δ -> denL (wkTC_hyps HΦ) (extPerC P η) γ δ.
Proof. intros Hγ Hδ. apply denL_map. intros ψ Hψ K. exact (proj1 (den_wkTC _ _ _ Hψ _ η γ γ δ δ P Hγ Hδ) K). Qed.

Definition valid (Γ : list vty) (Δ : list lty) (Φ : list ltm) (φ : ltm) : Prop :=
  forall (HΦ : ltypedL Γ Δ Φ) (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ,
    ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> denL HΦ η γ δ -> den Hφ η γ δ.

(* ---------- Equations ---------- *)

Lemma den_eq Γ Δ A V W (H : Γ ⨾ Δ ⊢ₗ (V =[A] W) : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den H η γ δ <-> ⟦ A ⟧ᵛᵖ η (evl γ V) (evl γ W).
Proof.
  intros Hγ Hδ. destruct (inv_Eq _ _ _ _ _ _ H) as (HV & HW & _).
  exact (den_irr _ _ _ H (L_Eq _ _ _ _ _ HV HW) η γ δ Hγ Hδ).
Qed.

Lemma uR_thunk (P : crel) c d : uR P (UThunk c) (UThunk d) <-> P c d.
Proof.
  split; [intros (c' & d' & E1 & E2 & K); injection E1 as <-; injection E2 as <-; exact K |].
  intros K. exists c, d. split; [reflexivity | split; [reflexivity | exact K]].
Qed.

Lemma den_eqC Γ Δ B M N (H : Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ ->
  den H η γ δ <-> ⟦ B ⟧ᶜᵖ η (subst_uc γ (erc M)) (subst_uc γ (erc N)).
Proof. intros Hγ Hδ. rewrite (den_eq _ _ _ _ _ H η γ δ Hγ Hδ). apply uR_thunk. Qed.

(* ---------- Hypotheses and conversion ---------- *)

Lemma sound_hyp Γ Δ Φ φ : In φ Φ -> valid Γ Δ Φ φ.
Proof. intros Hin HΦ Hφ η γ δ Hγ Hδ HD. exact (denL_in _ _ _ _ HΦ Hφ η γ δ Hγ Hδ Hin HD). Qed.

Lemma sound_conv Γ Δ Φ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) :
  valid Γ Δ Φ φ -> Γ ⨾ Δ ⊢ₗ φ ≡ ψ : LProp -> valid Γ Δ Φ ψ.
Proof.
  intros IH C HΦ Hψ η γ δ Hγ Hδ HD.
  exact (proj1 (den_conv _ _ _ _ _ Hφ Hψ η γ δ C Hγ Hδ) (IH HΦ Hφ η γ δ Hγ Hδ HD)).
Qed.

(* ---------- Implication ---------- *)

Lemma sound_impI Γ Δ Φ φ ψ : valid Γ Δ (φ :: Φ) ψ -> valid Γ Δ Φ (φ ⇒ ψ).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose (Hφ := fst (inv_Imp _ _ _ _ _ H)). pose (Hψ := snd (inv_Imp _ _ _ _ _ H)).
  apply (den_imp _ _ _ _ H Hφ Hψ η γ δ Hγ Hδ). intros K.
  exact (IH (LT_cons _ _ _ _ Hφ HΦ) Hψ η γ δ Hγ Hδ (conj K HD)).
Qed.

Lemma sound_impE Γ Δ Φ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) :
  valid Γ Δ Φ (φ ⇒ ψ) -> valid Γ Δ Φ φ -> valid Γ Δ Φ ψ.
Proof.
  intros I1 I2 HΦ Hψ η γ δ Hγ Hδ HD.
  exact (I1 HΦ (L_Imp _ _ _ _ Hφ Hψ) η γ δ Hγ Hδ HD (I2 HΦ Hφ η γ δ Hγ Hδ HD)).
Qed.

(* ---------- ∀ over values ---------- *)

Lemma sound_allVI Γ Δ Φ A φ : valid (A :: Γ) Δ (map lift_vl Φ) φ -> valid Γ Δ Φ (∀ᵥ A, φ).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose proof (inv_AllV_ok _ _ _ _ _ H) as ok. pose (Hφ := inv_AllV _ _ _ _ _ H).
  apply (den_irr _ _ _ H (L_AllV _ _ _ _ ok Hφ) η γ δ Hγ Hδ). cbn [den]. intros v Hv.
  exact (IH (wkV_hyps A HΦ) Hφ η (scons v γ) δ (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hv) Hδ
    (denL_wkV _ _ _ _ HΦ η γ δ v Hγ Hv Hδ HD)).
Qed.

Lemma sound_allVE Γ Δ Φ A φ V (Hall : Γ ⨾ Δ ⊢ₗ (∀ᵥ A, φ) : LProp) :
  valid Γ Δ Φ (∀ᵥ A, φ) -> Γ ⊢L_v V : A -> valid Γ Δ Φ φ.[V/𝑥]ˡ.
Proof.
  intros IH HV HΦ H η γ δ Hγ Hδ HD. pose proof (IH HΦ Hall η γ δ Hγ Hδ HD) as K.
  pose proof (inv_AllV_ok _ _ _ _ _ Hall) as ok. pose (Hφ := inv_AllV _ _ _ _ _ Hall).
  apply (den_irr _ _ _ Hall (L_AllV _ _ _ _ ok Hφ) η γ δ Hγ Hδ) in K. cbn [den] in K.
  exact (proj1 (den_instV _ _ _ _ _ _ Hφ HV H η γ γ δ δ Hγ Hδ) (K _ (evl_dom _ _ _ _ _ HV Hγ))).
Qed.

(* ---------- ∀ over logical terms ---------- *)

Lemma sound_allLI Γ Δ Φ τ φ : valid Γ (τ :: Δ) (map lift_ltm Φ) φ -> valid Γ Δ Φ (∀ₗ τ, φ).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose proof (inv_AllL_ok _ _ _ _ _ H) as ok. pose (Hφ := inv_AllL _ _ _ _ _ H).
  apply (den_irr _ _ _ H (L_AllL _ _ _ _ ok Hφ) η γ δ Hγ Hδ). cbn [den]. intros x Hx.
  exact (IH (wkL_hyps τ HΦ) Hφ η γ (lext x δ) Hγ (lenv_rel_cons _ _ _ _ _ _ _ Hδ Hx)
    (denL_wkL _ _ _ _ HΦ η γ δ x Hγ Hx Hδ HD)).
Qed.

Lemma sound_allLE Γ Δ Φ τ φ e (Hall : Γ ⨾ Δ ⊢ₗ (∀ₗ τ, φ) : LProp) :
  valid Γ Δ Φ (∀ₗ τ, φ) -> Γ ⨾ Δ ⊢ₗ e : τ -> valid Γ Δ Φ φ.[e/𝑝]ˡ.
Proof.
  intros IH He HΦ H η γ δ Hγ Hδ HD. pose proof (IH HΦ Hall η γ δ Hγ Hδ HD) as K.
  pose proof (inv_AllL_ok _ _ _ _ _ Hall) as ok. pose (Hφ := inv_AllL _ _ _ _ _ Hall).
  apply (den_irr _ _ _ Hall (L_AllL _ _ _ _ ok Hφ) η γ δ Hγ Hδ) in K. cbn [den] in K.
  exact (proj1 (den_instL _ _ _ _ _ _ Hφ He H η γ γ δ δ Hγ Hδ) (K _ (den_self _ _ _ _ He η γ δ Hγ Hδ))).
Qed.

(* ---------- ∀ over value types and computation types ---------- *)

Lemma sound_allTVI Γ Δ Φ φ : valid (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) φ -> valid Γ Δ Φ (PAllTV φ).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose (Hφ := inv_AllTV _ _ _ _ H).
  apply (den_irr _ _ _ H (L_AllTV _ _ _ Hφ) η γ δ Hγ Hδ). cbn [den]. intros P.
  exact (IH (wkTV_hyps HΦ) Hφ (extPerV P η) γ δ (ctxRel_diag_shiftV _ _ _ _ _ Hγ) (lenv_rel_shiftV _ _ _ _ _ Hδ)
    (denL_wkTV _ _ _ HΦ η γ δ P Hγ Hδ HD)).
Qed.

Lemma sound_allTVE Γ Δ Φ φ A (Hall : Γ ⨾ Δ ⊢ₗ PAllTV φ : LProp) :
  valid Γ Δ Φ (PAllTV φ) -> valid Γ Δ Φ φ.[A/𝑋]ˡ.
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose proof (IH HΦ Hall η γ δ Hγ Hδ HD) as K. pose (Hφ := inv_AllTV _ _ _ _ Hall).
  apply (den_irr _ _ _ Hall (L_AllTV _ _ _ Hφ) η γ δ Hγ Hδ) in K. cbn [den] in K.
  exact (proj1 (den_instTV _ _ _ _ Hφ H η γ γ δ δ Hγ Hδ) (K _)).
Qed.

Lemma sound_allTCI Γ Δ Φ φ : valid (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) φ -> valid Γ Δ Φ (PAllTC φ).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose (Hφ := inv_AllTC _ _ _ _ H).
  apply (den_irr _ _ _ H (L_AllTC _ _ _ Hφ) η γ δ Hγ Hδ). cbn [den]. intros P.
  exact (IH (wkTC_hyps HΦ) Hφ (extPerC P η) γ δ (ctxRel_diag_shiftC _ _ _ _ _ Hγ) (lenv_rel_shiftC _ _ _ _ _ Hδ)
    (denL_wkTC _ _ _ HΦ η γ δ P Hγ Hδ HD)).
Qed.

Lemma sound_allTCE Γ Δ Φ φ B (Hall : Γ ⨾ Δ ⊢ₗ PAllTC φ : LProp) :
  valid Γ Δ Φ (PAllTC φ) -> valid Γ Δ Φ φ.[B/𝑋̲]ˡ.
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose proof (IH HΦ Hall η γ δ Hγ Hδ HD) as K. pose (Hφ := inv_AllTC _ _ _ _ Hall).
  apply (den_irr _ _ _ Hall (L_AllTC _ _ _ Hφ) η γ δ Hγ Hδ) in K. cbn [den] in K.
  exact (proj1 (den_instTC _ _ _ _ Hφ H η γ γ δ δ Hγ Hδ) (K _)).
Qed.

(* ---------- Equality of values ---------- *)

Lemma sound_refl Γ Δ Φ A V : Γ ⊢L_v V : A -> valid Γ Δ Φ (V =[A] V).
Proof. intros HV HΦ H η γ δ Hγ Hδ _. apply (den_eq _ _ _ _ _ H η γ δ Hγ Hδ), (evl_dom _ _ _ _ _ HV Hγ). Qed.

Lemma sound_subst Γ Δ Φ A V W φ (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) (Heq : Γ ⨾ Δ ⊢ₗ (V =[A] W) : LProp) :
  valid Γ Δ Φ (V =[A] W) -> valid Γ Δ Φ φ.[V/𝑥]ˡ -> valid Γ Δ Φ φ.[W/𝑥]ˡ.
Proof.
  intros I1 I2 HΦ H η γ δ Hγ Hδ HD. destruct (inv_Eq _ _ _ _ _ _ Heq) as (HV & HW & _).
  pose proof (proj1 (den_eq _ _ _ _ _ Heq η γ δ Hγ Hδ) (I1 HΦ Heq η γ δ Hγ Hδ HD)) as E.
  pose (HφV := ltyped_instV _ _ _ _ _ _ Hφ HV).
  pose proof (proj2 (den_instV _ _ _ _ _ _ Hφ HV HφV η γ γ δ δ Hγ Hδ) (I2 HΦ HφV η γ δ Hγ Hδ HD)) as K.
  apply (den_instV _ _ _ _ _ _ Hφ HW H η γ γ δ δ Hγ Hδ).
  exact (proj1 (lfundamental _ _ _ _ Hφ η _ _ δ δ (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ E) Hδ) K).
Qed.

(* ---------- The equational theory of L ---------- *)

Lemma sound_eqV Γ Δ Φ A V W : Γ ⊢L_v V ≡ W : A -> valid Γ Δ Φ (V =[A] W).
Proof.
  intros E HΦ H η γ δ Hγ Hδ _. apply (den_eq _ _ _ _ _ H η γ δ Hγ Hδ).
  apply (relV_diag (denV A)). exact (proj1 eq_sound _ _ _ _ E (diag η) γ γ (wf_diag η) Hγ).
Qed.

Lemma sound_eqC Γ Δ Φ B M N : Γ ⊢L_c M ≡ N : B -> valid Γ Δ Φ (M =ᶜ[B] N).
Proof.
  intros E HΦ H η γ δ Hγ Hδ _. apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ).
  apply (relC_diag (denC B)). exact (proj2 eq_sound _ _ _ _ E (diag η) γ γ (wf_diag η) Hγ).
Qed.

(* ---------- Pairs are pairs ---------- *)

Lemma inv_ExV2_ok Γ Δ A A' φ T : Γ ⨾ Δ ⊢ₗ (∃ᵥ A, ∃ᵥ A', φ) : T -> A ∈ᵛ L /\ A' ∈ᵛ L.
Proof.
  intros H. pose proof (inv_AllL _ _ _ _ _ H) as H1. destruct (inv_Imp _ _ _ _ _ H1) as [H2 _].
  split; [exact (inv_AllV_ok _ _ _ _ _ H2) |].
  pose proof (inv_AllV _ _ _ _ _ H2) as H3. destruct (inv_Imp _ _ _ _ _ H3) as [H4 _].
  pose proof (inv_AllL _ _ _ _ _ H4) as H5. destruct (inv_Imp _ _ _ _ _ H5) as [H6 _].
  pose proof (inv_AllV_ok _ _ _ _ _ H6) as ok. cbn in ok. rewrite rinstId'_vty in ok. exact ok.
Qed.

Lemma evl_ren_sh2 γ a b ξv ξc V : evl (scons b (scons a γ)) (ren_vl ξv ξc sh2 V) = evl γ V.
Proof. unfold evl. rewrite (proj1 erase_ren), renSubst_uv. reflexivity. Qed.

Lemma sound_surjPair Γ Δ Φ V A A' :
  Γ ⊢L_v V : A × A' -> valid Γ Δ Φ (∃ᵥ A, ∃ᵥ A', (V.[↑𝑥, 𝑦]ᵛ =[A × A'] ⦅#1, #0⦆)).
Proof.
  intros HV HΦ H η γ δ Hγ Hδ _. destruct (inv_ExV2_ok _ _ _ _ _ _ H) as [okA okA'].
  assert (HV2 : A' :: A :: Γ ⊢L_v V.[↑𝑥, 𝑦]ᵛ : A × A').
  { pose proof (proj1 (typed_ren L) _ _ _ _ HV id id sh2 (A' :: A :: Γ)
      (ren_ok_app [A'; A] Γ : ren_ok id id sh2 Γ (A' :: A :: Γ))) as K.
    rewrite rinstId'_vty in K. exact K. }
  assert (HP : A' :: A :: Γ ⊢L_v ⦅#1, #0⦆ : A × A') by (repeat econstructor).
  pose (Hb := L_Eq _ Δ _ _ _ HV2 HP).
  apply (den_exV _ _ _ _ H (exV_der _ _ _ _ okA' Hb) η γ δ Hγ Hδ).
  pose proof (evl_dom _ _ _ _ _ HV Hγ) as (a & b & c & d & E1 & E2 & Ha & Hb').
  rewrite E1 in E2. injection E2 as <- <-. exists a. split; [exact Ha |].
  apply (den_exV_intro _ _ _ _ okA' Hb η (scons a γ) δ b (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Ha) Hδ Hb').
  unfold Hb; cbn [den]. rewrite evl_ren_sh2, E1. apply (pR_pair (⟦ A ⟧ᵛᵖ η) (⟦ A' ⟧ᵛᵖ η)). split; assumption.
Qed.

(* ---------- Congruence in computation positions ---------- *)

Lemma thunk_inv Σ Γ M B : L ∣ Σ ∣ Γ ⊢v VThunk M : TU B -> L ∣ Σ ∣ Γ ⊢c M : B.
Proof. intros H. inversion H; subst; assumption. Qed.

Lemma eqC_inv Γ Δ B M N (H : Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp) : Γ ⊢L_c M : B /\ Γ ⊢L_c N : B.
Proof. destruct (inv_Eq _ _ _ _ _ _ H) as (HM & HN & _). split; apply thunk_inv; assumption. Qed.

Lemma recB_inv Γ V M N B : Γ ⊢L_c RecB V M N : B -> Γ ⊢L_c M : B /\ Γ ⊢L_c N : B.
Proof. intros H. inversion H; subst; split; assumption. Qed.

Lemma sound_congApp Γ Δ Φ A B M N V (HMN : Γ ⨾ Δ ⊢ₗ (M =ᶜ[A → B] N) : LProp) :
  valid Γ Δ Φ (M =ᶜ[A → B] N) -> Γ ⊢L_v V : A -> valid Γ Δ Φ (M · V =ᶜ[B] N · V).
Proof.
  intros IH HV HΦ H η γ δ Hγ Hδ HD. apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ).
  pose proof (proj1 (den_eqC _ _ _ _ _ HMN η γ δ Hγ Hδ) (IH HΦ HMN η γ δ Hγ Hδ HD)) as K.
  pose proof (evl_dom _ _ _ _ _ HV Hγ) as Hv. exact (K _ _ Hv Hv Hv).
Qed.

Lemma sound_congTAppV Γ Δ Φ B M N A (HMN : Γ ⨾ Δ ⊢ₗ (M =ᶜ[∀ᵛ B] N) : LProp) :
  valid Γ Δ Φ (M =ᶜ[∀ᵛ B] N) -> A ∈ᵛ L -> valid Γ Δ Φ (M ·ᵛ A =ᶜ[B.[A/𝑋]] N ·ᵛ A).
Proof.
  intros IH _ HΦ H η γ δ Hγ Hδ HD. apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ).
  pose proof (proj1 (den_eqC _ _ _ _ _ HMN η γ δ Hγ Hδ) (IH HΦ HMN η γ δ Hγ Hδ HD)) as K.
  set (P := ⟦ A ⟧ᵛᵖ η). specialize (K P P P (vsat_per P)).
  apply (relC_diag (denC (vinst B A)) η), (den_vinst B A (diag η)).
  apply (relC_resp (denC B) _ _ (extV_rel_resp _ _ _ _ _ (relV_diag (denV A) η))), K.
Qed.

Lemma sound_congTAppC Γ Δ Φ B M N B' (HMN : Γ ⨾ Δ ⊢ₗ (M =ᶜ[∀ᶜ B] N) : LProp) :
  valid Γ Δ Φ (M =ᶜ[∀ᶜ B] N) -> B' ∈ᶜ L -> valid Γ Δ Φ (M ·ᶜ B' =ᶜ[B.[B'/𝑋̲]] N ·ᶜ B').
Proof.
  intros IH _ HΦ H η γ δ Hγ Hδ HD. apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ).
  pose proof (proj1 (den_eqC _ _ _ _ _ HMN η γ δ Hγ Hδ) (IH HΦ HMN η γ δ Hγ Hδ HD)) as K.
  set (P := ⟦ B' ⟧ᶜᵖ η). specialize (K P P P (csat_per P) (closedR_per P)).
  apply (relC_diag (denC (cinst B B')) η), (den_cinst B B' (diag η)).
  apply (relC_resp (denC B) _ _ (extC_rel_resp _ _ _ _ _ (relC_diag (denC B') η))), K.
Qed.

Lemma sound_congRecB Γ Δ Φ V M M' N N' B :
  Γ ⊢L_v V : 𝔹 -> valid Γ Δ Φ (M =ᶜ[B] M') -> valid Γ Δ Φ (N =ᶜ[B] N') ->
  valid Γ Δ Φ ((ifᵇ V then M else N) =ᶜ[B] (ifᵇ V then M' else N')).
Proof.
  intros HV IM IN HΦ H η γ δ Hγ Hδ HD. destruct (eqC_inv _ _ _ _ _ H) as [H1 H2].
  destruct (recB_inv _ _ _ _ _ H1) as [HM HN]. destruct (recB_inv _ _ _ _ _ H2) as [HM' HN'].
  pose (EM := L_Eq Γ Δ (TU B) _ _ (T_Thunk _ _ _ _ _ HM) (T_Thunk _ _ _ _ _ HM')).
  pose (EN := L_Eq Γ Δ (TU B) _ _ (T_Thunk _ _ _ _ _ HN) (T_Thunk _ _ _ _ _ HN')).
  pose proof (proj1 (den_eqC _ _ _ _ _ EM η γ δ Hγ Hδ) (IM HΦ EM η γ δ Hγ Hδ HD)) as KM.
  pose proof (proj1 (den_eqC _ _ _ _ _ EN η γ δ Hγ Hδ) (IN HΦ EN η γ δ Hγ Hδ HD)) as KN.
  apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ). cbn [erc subst_uc].
  pose proof (evl_dom _ _ _ _ _ HV Hγ) as Hv. unfold evl in Hv. cbn in Hv.
  destruct Hv as [[E _] | [E _]]; rewrite E.
  - exact (per_antired _ _ _ _ _ (ustep1 _ _ (US_RecT _ _)) (ustep1 _ _ (US_RecT _ _)) KM).
  - exact (per_antired _ _ _ _ _ (ustep1 _ _ (US_RecF _ _)) (ustep1 _ _ (US_RecF _ _)) KN).
Qed.

(* ---------- Congruence under binders ---------- *)

(* the premise gives M ≈ N at the same argument; the fundamental lemma moves N's argument *)
Lemma sound_xiLam Γ Δ Φ A B M N (Hp : A :: Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp) :
  valid (A :: Γ) Δ (map lift_vl Φ) (M =ᶜ[B] N) -> valid Γ Δ Φ ((λ A, M) =ᶜ[A → B] (λ A, N)).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. destruct (eqC_inv _ _ _ _ _ Hp) as [_ HN].
  apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ). cbn [erc subst_uc]. intros v w Hv Hw Hvw.
  apply (per_antired _ _ _ _ _ (ustep1 _ _ (US_Beta _ _)) (ustep1 _ _ (US_Beta _ _))). rewrite !usubst1_up.
  pose proof (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hv) as Hγv.
  pose proof (IH (wkV_hyps A HΦ) Hp η (scons v γ) δ Hγv Hδ (denL_wkV _ _ _ _ HΦ η γ δ v Hγ Hv Hδ HD)) as K.
  apply (den_eqC _ _ _ _ _ Hp η _ δ Hγv Hδ) in K.
  pose proof (proj2 fundamental _ _ _ _ HN (diag η) _ _ (wf_diag η) (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hvw)) as K2.
  apply (relC_diag (denC B)) in K2. exact (cper_trans _ _ _ _ K K2).
Qed.

(* the premise gives M ≈ N at each PER; the fundamental lemma gives M related to itself at
   each relation, and the relation is closed under the PER of its right side *)
Lemma sound_xiTLamV Γ Δ Φ B M N (Hp : shiftV Γ ⨾ shiftLV Δ ⊢ₗ (M =ᶜ[B] N) : LProp) :
  valid (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) (M =ᶜ[B] N) -> valid Γ Δ Φ ((Λᵛ M) =ᶜ[∀ᵛ B] (Λᵛ N)).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. destruct (eqC_inv _ _ _ _ _ Hp) as [HM _].
  apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ). cbn [erc]. intros P Q R HR.
  pose proof (wf_extV P Q R _ HR (wf_diag η)) as Hwf.
  pose proof (proj2 fundamental _ _ _ _ HM _ γ γ Hwf (ctxRel_shiftV _ _ _ _ P Q R Hγ)) as K1.
  pose proof (ctxRel_diag_shiftV _ _ Q _ _ Hγ) as HγQ. pose proof (lenv_rel_shiftV _ Q _ _ _ Hδ) as HδQ.
  pose proof (IH (wkTV_hyps HΦ) Hp (extPerV Q η) γ δ HγQ HδQ (denL_wkTV _ _ _ HΦ η γ δ Q Hγ Hδ HD)) as K2.
  apply (den_eqC _ _ _ _ _ Hp _ γ δ HγQ HδQ) in K2.
  exact (proj2 (relC_sat (denC B) _ Hwf) _ _ _ K1 K2).
Qed.

Lemma sound_xiTLamC Γ Δ Φ B M N (Hp : shiftC Γ ⨾ shiftLC Δ ⊢ₗ (M =ᶜ[B] N) : LProp) :
  valid (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) (M =ᶜ[B] N) -> valid Γ Δ Φ ((Λᶜ M) =ᶜ[∀ᶜ B] (Λᶜ N)).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. destruct (eqC_inv _ _ _ _ _ Hp) as [HM _].
  apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ). cbn [erc]. intros P Q R HR HC.
  pose proof (wf_extC P Q R _ HR HC (wf_diag η)) as Hwf.
  pose proof (proj2 fundamental _ _ _ _ HM _ γ γ Hwf (ctxRel_shiftC _ _ _ _ P Q R Hγ)) as K1.
  pose proof (ctxRel_diag_shiftC _ _ Q _ _ Hγ) as HγQ. pose proof (lenv_rel_shiftC _ Q _ _ _ Hδ) as HδQ.
  pose proof (IH (wkTC_hyps HΦ) Hp (extPerC Q η) γ δ HγQ HδQ (denL_wkTC _ _ _ HΦ η γ δ Q Hγ Hδ HD)) as K2.
  apply (den_eqC _ _ _ _ _ Hp _ γ δ HγQ HδQ) in K2.
  exact (proj2 (relC_sat (denC B) _ Hwf) _ _ _ K1 K2).
Qed.

Lemma sound_xiProd Γ Δ Φ V M N A A' B (HV : Γ ⊢L_v V : A × A') (Hp : A' :: A :: Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp) :
  valid (A' :: A :: Γ) Δ (map (fun φ => φ.[↑𝑥]ˡ.[↑𝑥]ˡ) Φ) (M =ᶜ[B] N) ->
  valid Γ Δ Φ ((unpair V in M) =ᶜ[B] (unpair V in N)).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ). cbn [erc subst_uc].
  pose proof (evl_dom _ _ _ _ _ HV Hγ) as (a & b & c & d & E1 & E2 & Ha & Hb).
  rewrite E1 in E2. injection E2 as <- <-. unfold evl in E1. rewrite E1.
  apply (per_antired _ _ _ _ _ (ustep1 _ _ (US_RecProd _ _ _)) (ustep1 _ _ (US_RecProd _ _ _))). rewrite !usubst2_up.
  pose proof (ctxRel_diag_cons _ _ _ _ _ _ _ (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Ha) Hb) as Hγ2.
  apply (den_eqC _ _ _ _ _ Hp η _ δ Hγ2 Hδ).
  exact (IH (wkV2_hyps A A' HΦ) Hp η _ δ Hγ2 Hδ (denL_wkV2 _ _ _ _ _ HΦ η γ δ a b Hγ Ha Hb Hδ HD)).
Qed.

(* fixpoint approximants, compared as for λ *)
Lemma sound_xiFix Γ Δ Φ B M N (Hp : TU B :: Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp) :
  valid (TU B :: Γ) Δ (map lift_vl Φ) (M =ᶜ[B] N) -> valid Γ Δ Φ ((μ B, M) =ᶜ[B] (μ B, N)).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. destruct (eqC_inv _ _ _ _ _ Hp) as [_ HN].
  apply (den_eqC _ _ _ _ _ H η γ δ Hγ Hδ). cbn [erc subst_uc].
  apply per_fix_approx. intros k. induction k as [| k IHk]; [apply per_fix0 |].
  apply (per_antired _ _ _ _ _ (fixN_step k _) (fixN_step k _)). rewrite !usubst1_up.
  pose proof (uthunk_rel _ _ _ IHk : ⟦ TU B ⟧ᵛᵖ η _ _) as Ht. pose proof (vdom_l _ _ _ Ht) as Htm.
  pose proof (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Htm) as Hγt.
  pose proof (IH (wkV_hyps (TU B) HΦ) Hp η _ δ Hγt Hδ (denL_wkV _ _ _ _ HΦ η γ δ _ Hγ Htm Hδ HD)) as K.
  apply (den_eqC _ _ _ _ _ Hp η _ δ Hγt Hδ) in K.
  pose proof (proj2 fundamental _ _ _ _ HN (diag η) _ _ (wf_diag η) (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Ht)) as K2.
  apply (relC_diag (denC B)) in K2. exact (cper_trans _ _ _ _ K K2).
Qed.

(* ---------- Booleans ---------- *)

Lemma sound_indB Γ Δ Φ φ :
  valid Γ Δ Φ φ.[VTru/𝑥]ˡ -> valid Γ Δ Φ φ.[VFls/𝑥]ˡ -> valid Γ Δ Φ (∀ᵥ 𝔹, φ).
Proof.
  intros IT IF HΦ H η γ δ Hγ Hδ HD. pose proof (inv_AllV_ok _ _ _ _ _ H) as ok. pose (Hφ := inv_AllV _ _ _ _ _ H).
  apply (den_irr _ _ _ H (L_AllV _ _ _ _ ok Hφ) η γ δ Hγ Hδ). cbn [den]. intros v Hv.
  assert (HT : Γ ⊢L_v VTru : 𝔹) by constructor. assert (HF : Γ ⊢L_v VFls : 𝔹) by constructor.
  cbn in Hv. destruct Hv as [[-> _] | [-> _]].
  - exact (proj2 (den_instV _ _ _ _ _ _ Hφ HT _ η γ γ δ δ Hγ Hδ) (IT HΦ (ltyped_instV _ _ _ _ _ _ Hφ HT) η γ δ Hγ Hδ HD)).
  - exact (proj2 (den_instV _ _ _ _ _ _ Hφ HF _ η γ γ δ δ Hγ Hδ) (IF HΦ (ltyped_instV _ _ _ _ _ _ Hφ HF) η γ δ Hγ Hδ HD)).
Qed.

Lemma sound_trueNeFalse Γ Δ Φ : valid Γ Δ Φ (¬ (VTru =[𝔹] VFls)).
Proof.
  intros HΦ H η γ δ Hγ Hδ _. pose (Hφ := fst (inv_Imp _ _ _ _ _ H)).
  apply (den_not _ _ _ H Hφ η γ δ Hγ Hδ). rewrite (den_eq _ _ _ _ _ Hφ η γ δ Hγ Hδ). cbn.
  intros [[_ E] | [E _]]; discriminate E.
Qed.

(* ---------- Identity extension ---------- *)

(* the formation of R V W ⟺ ψ contains a formation of R, weakened past the Prop variable of
   the encoded conjunction *)
Lemma inv_iff_app2 Γ Δ R V W ψ T (H : Γ ⨾ Δ ⊢ₗ (app2 R V W ⟺ ψ) : T) :
  { τ : lty & Γ ⨾ LProp :: Δ ⊢ₗ R.[↑𝑝]ˡ : τ }.
Proof.
  pose proof (inv_AllL _ _ _ _ _ H) as H1. destruct (inv_Imp _ _ _ _ _ H1) as [H2 _].
  destruct (inv_Imp _ _ _ _ _ H2) as [H3 _]. destruct (inv_Imp _ _ _ _ _ H3) as [H4 _].
  destruct (inv_AppV _ _ _ _ _ H4) as (A1 & H5 & _). destruct (inv_AppV _ _ _ _ _ H5) as (A0 & H6 & _).
  exists (LArrV A0 (LArrV A1 LProp)). exact H6.
Qed.

Lemma okV_ren_id A : ren_vty id id A ∈ᵛ L -> A ∈ᵛ L.
Proof. rewrite rinstId'_vty. trivial. Qed.

(* a formation of relV A ρ, weakened, gives the side conditions back, as okRV_typed *)
Lemma okRC_lift B ρ Γ Δ T : Γ ⨾ Δ ⊢ₗ (relC B ρ).[↑𝑝]ˡ : T -> okRC B ρ.
Proof.
  intros H. destruct B; try exact I; [split; reflexivity | | |];
    pose proof (inv_LamV_ok _ _ _ _ _ H) as ok1; destruct (inv_LamV _ _ _ _ _ H) as (σ & H1 & _);
    pose proof (inv_LamV_ok _ _ _ _ _ H1) as ok2; (split; [exact (okV_ren_id _ ok1) | exact (okV_ren_id _ ok2)]).
Qed.

Lemma okRV_lift A ρ Γ Δ T : Γ ⨾ Δ ⊢ₗ (relV A ρ).[↑𝑝]ˡ : T -> okRV A ρ.
Proof.
  intros H. destruct A; try exact I; [split; reflexivity | | exact (okRC_lift _ _ _ _ _ H) | |];
    pose proof (inv_LamV_ok _ _ _ _ _ H) as ok1; destruct (inv_LamV _ _ _ _ _ H) as (σ & H1 & _);
    pose proof (inv_LamV_ok _ _ _ _ _ H1) as ok2;
    [split; [exact (okV_ren_id _ ok1) | exact (okV_ren_id _ ok2)] | discriminate ok1 | discriminate ok1].
Qed.

Lemma tLV_eqEnv A : tLV eqEnv A = A.
Proof. apply instId'_vty. Qed.
Lemma tRV_eqEnv A : tRV eqEnv A = A.
Proof. apply instId'_vty. Qed.
Lemma tLC_eqEnv B : tLC eqEnv B = B.
Proof. apply instId'_cty. Qed.
Lemma tRC_eqEnv B : tRC eqEnv B = B.
Proof. apply instId'_cty. Qed.

Lemma sound_idExtV Γ Δ Φ A V W :
  Γ ⊢L_v V : A -> Γ ⊢L_v W : A -> valid Γ Δ Φ (app2 (relV A eqEnv) V W ⟺ V =[A] W).
Proof.
  intros HV HW HΦ H η γ δ Hγ Hδ _.
  destruct (inv_iff_app2 _ _ _ _ _ _ _ H) as [τ Hl]. pose proof (okRV_lift _ _ _ _ _ Hl) as ok.
  pose (HR := relV_der A eqEnv Γ Δ (eqEnv_typed Γ Δ) ok).
  assert (HV' : Γ ⊢L_v V : tLV eqEnv A) by (rewrite tLV_eqEnv; exact HV).
  assert (HW' : Γ ⊢L_v W : tRV eqEnv A) by (rewrite tRV_eqEnv; exact HW).
  apply (den_iff _ _ _ _ H (app2_der _ _ _ _ _ _ _ HR HV' HW') (L_Eq _ _ _ _ _ HV HW) η γ δ Hγ Hδ).
  cbn [den app2_der].
  exact (idext_V Γ Δ A HR η γ δ Hγ Hδ _ _ (evl_dom _ _ _ _ _ HV Hγ) (evl_dom _ _ _ _ _ HW Hγ)).
Qed.

Lemma sound_idExtC Γ Δ Φ B M N :
  Γ ⊢L_c M : B -> Γ ⊢L_c N : B -> valid Γ Δ Φ (appC (relC B eqEnv) M N ⟺ M =ᶜ[B] N).
Proof.
  intros HM HN HΦ H η γ δ Hγ Hδ _.
  destruct (inv_iff_app2 _ _ _ _ _ _ _ H) as [τ Hl]. pose proof (okRC_lift _ _ _ _ _ Hl) as ok.
  pose (HR := relC_der B eqEnv Γ Δ (eqEnv_typed Γ Δ) ok).
  assert (HM' : Γ ⊢L_v thunk M : TU (tLC eqEnv B)) by (rewrite tLC_eqEnv; constructor; exact HM).
  assert (HN' : Γ ⊢L_v thunk N : TU (tRC eqEnv B)) by (rewrite tRC_eqEnv; constructor; exact HN).
  apply (den_iff _ _ _ _ H (app2_der _ _ _ _ _ _ _ HR HM' HN')
    (L_Eq _ _ (TU B) _ _ (T_Thunk _ _ _ _ _ HM) (T_Thunk _ _ _ _ _ HN)) η γ δ Hγ Hδ).
  cbn [den app2_der].
  pose proof (models_c_dom _ _ _ _ _ _ (proj2 fundamental _ _ _ _ HM) Hγ) as [Dm _].
  pose proof (models_c_dom _ _ _ _ _ _ (proj2 fundamental _ _ _ _ HN) Hγ) as [Dn _].
  etransitivity; [exact (idext_C Γ Δ B HR η γ δ Hγ Hδ _ _ Dm Dn) | symmetry; apply uR_thunk].
Qed.

(* ---------- Admissibility ---------- *)

Lemma sound_admEq Γ Δ Φ B : B ∈ᶜ L -> valid Γ Δ Φ (PAdm B B (eqR (TU B))).
Proof.
  intros ok HΦ H η γ δ Hγ Hδ _.
  apply (den_irr _ _ _ H (L_Adm _ _ _ _ _ ok ok (eqR_der Γ Δ (TU B) ok)) η γ δ Hγ Hδ).
  exact (adm_uR _ _ _ (closedR_per (⟦ B ⟧ᶜᵖ η))).
Qed.

(* Fixpoint induction in the model: an admissible relation that the step functions preserve
   relates the fixpoints. The approximants are related by induction, and the relation
   restricted to the domains is closed, so it contains their limits. *)
Lemma fix_ind_core (P Q : CPER) (r : vrel) (f g : uv) (Mf Mg : uc) :
  adm P Q r -> UPER (arrC (UPER P) P) f f -> UPER (arrC (UPER Q) Q) g g ->
  (forall n, UFixN (S n) Mf ⤳* UApp (UForce f) (UThunk (UFixN n Mf))) ->
  (forall n, UFixN (S n) Mg ⤳* UApp (UForce g) (UThunk (UFixN n Mg))) ->
  (forall x y, UPER P x x -> UPER Q y y -> r x y -> r (UThunk (UApp (UForce f) x)) (UThunk (UApp (UForce g) y))) ->
  r (UThunk (UFix Mf)) (UThunk (UFix Mg)).
Proof.
  intros Hadm Hf Hg Sf Sg Hstep.
  assert (app_dom : forall (P0 : CPER) h x, UPER (arrC (UPER P0) P0) h h -> UPER P0 x x ->
                      P0 (UApp (UForce h) x) (UApp (UForce h) x)).
  { intros P0 h x (c & c' & E & E' & Hc) Hx. subst h. injection E' as <-.
    exact (per_antired _ _ _ _ _ (app_ft_steps c x) (app_ft_steps c x) (Hc x x Hx Hx Hx)). }
  assert (domf : forall n, P (UFixN n Mf) (UFixN n Mf)).
  { induction n as [| n IH]; [apply per_fix0 |].
    exact (per_antired _ _ _ _ _ (Sf n) (Sf n) (app_dom P f _ Hf (uthunk_rel _ _ _ IH))). }
  assert (domg : forall n, Q (UFixN n Mg) (UFixN n Mg)).
  { induction n as [| n IH]; [apply per_fix0 |].
    exact (per_antired _ _ _ _ _ (Sg n) (Sg n) (app_dom Q g _ Hg (uthunk_rel _ _ _ IH))). }
  pose proof (Hadm : closedR P Q (crestr P Q (thunkR r))) as HS.
  assert (approx : forall n, crestr P Q (thunkR r) (UFixN n Mf) (UFixN n Mg)).
  { induction n as [| n IH].
    - apply (closedR_fix0 _ _ _ _ _ HS); apply per_fix0.
    - apply (closedR_antired _ _ _ _ _ _ _ HS (domf (S n)) (domg (S n)) (Sf n) (Sg n)).
      split; [exact (app_dom P f _ Hf (uthunk_rel _ _ _ (domf n))) |].
      split; [exact (app_dom Q g _ Hg (uthunk_rel _ _ _ (domg n))) |].
      exact (Hstep _ _ (uthunk_rel _ _ _ (domf n)) (uthunk_rel _ _ _ (domg n)) (proj2 (proj2 IH))). }
  exact (proj2 (proj2 (closedR_fix_approx _ _ _ _ _ HS (per_fix_approx P _ _ domf) (per_fix_approx Q _ _ domg) approx))).
Qed.

(* R, weakened past k value variables *)
Definition ltyped_lift Γ0 Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) : Γ0 ++ Γ ⨾ Δ ⊢ₗ lift_vln (length Γ0) e : τ.
Proof.
  pose proof (ltyped_ren _ _ _ _ H id id (fun n => length Γ0 + n) id (Γ0 ++ Γ) Δ (ren_ok_app Γ0 Γ) (lren_ok_id Δ)) as H'.
  rewrite rinstId'_lty in H'. exact H'.
Defined.

Lemma den_lift Γ0 Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) (H' : Γ0 ++ Γ ⨾ Δ ⊢ₗ lift_vln (length Γ0) e : τ) η γ γ' δ :
  ⟦ Γ ⟧ (diag η) γ (funcomp γ' (fun n => length Γ0 + n)) -> ⟦ Γ0 ++ Γ ⟧ (diag η) γ' γ' -> lenv_rel η Δ δ δ ->
  lper τ η (den H η γ δ) (den H' η γ' δ).
Proof.
  intros Hγ Hγ' Hδ.
  exact (lren_sem _ _ _ _ H id id (fun n => length Γ0 + n) id _ _ _ H' eq_refl η η γ γ' δ δ
    (eq_sym (rinstId'_lty τ)) (lren_ok_id Δ) ltac:(split; intros n x y; reflexivity) Hγ
    (fun n τ0 Hn => Hδ n τ0 Hn) Hγ' Hδ).
Qed.

Lemma okC_thunkArr B : B ∈ᶜ L -> TU (TArr (TU B) B) ∈ᵛ L.
Proof. cbn. intros ok. rewrite ok. reflexivity. Qed.

Lemma fc_ty_step Γ B B' :
  (TU B' :: TU B :: TU (TArr (TU B') B') :: TU (TArr (TU B) B) :: Γ ⊢L_v #1 : TU B) /\
  (TU B' :: TU B :: TU (TArr (TU B') B') :: TU (TArr (TU B) B) :: Γ ⊢L_v #0 : TU B') /\
  (TU B' :: TU B :: TU (TArr (TU B') B') :: TU (TArr (TU B) B) :: Γ ⊢L_v thunk (force #3 · #1) : TU B) /\
  (TU B' :: TU B :: TU (TArr (TU B') B') :: TU (TArr (TU B) B) :: Γ ⊢L_v thunk (force #2 · #0) : TU B').
Proof. repeat split; repeat econstructor. Qed.

Lemma fc_ty_fix Γ B B' : B ∈ᶜ L -> B' ∈ᶜ L ->
  (TU (TArr (TU B') B') :: TU (TArr (TU B) B) :: Γ ⊢L_v thunk (μ B, force #2 · #0) : TU B) /\
  (TU (TArr (TU B') B') :: TU (TArr (TU B) B) :: Γ ⊢L_v thunk (μ B', force #1 · #0) : TU B').
Proof. intros ok ok'. split; repeat econstructor; assumption. Qed.

(* the formation of FixClosed B̲ B̲' R from that of R *)
Definition fixClosed_der Γ Δ B B' R (ok : B ∈ᶜ L) (ok' : B' ∈ᶜ L) (HR : Γ ⨾ Δ ⊢ₗ R : CRel B B') :
  Γ ⨾ Δ ⊢ₗ FixClosed B B' R : LProp :=
  L_AllV _ _ _ _ (okC_thunkArr B ok) (L_AllV _ _ _ _ (okC_thunkArr B' ok') (L_Imp _ _ _ _
    (L_AllV _ _ _ _ (ok : TU B ∈ᵛ L) (L_AllV _ _ _ _ (ok' : TU B' ∈ᵛ L) (L_Imp _ _ _ _
      (app2_der _ _ _ _ _ _ _ (ltyped_lift [TU B'; TU B; TU (TArr (TU B') B'); TU (TArr (TU B) B)] _ _ _ _ HR)
        (proj1 (fc_ty_step Γ B B')) (proj1 (proj2 (fc_ty_step Γ B B'))))
      (app2_der _ _ _ _ _ _ _ (ltyped_lift [TU B'; TU B; TU (TArr (TU B') B'); TU (TArr (TU B) B)] _ _ _ _ HR)
        (proj1 (proj2 (proj2 (fc_ty_step Γ B B')))) (proj2 (proj2 (proj2 (fc_ty_step Γ B B'))))))))
    (app2_der _ _ _ _ _ _ _ (ltyped_lift [TU (TArr (TU B') B'); TU (TArr (TU B) B)] _ _ _ _ HR)
      (proj1 (fc_ty_fix Γ B B' ok ok')) (proj2 (fc_ty_fix Γ B B' ok ok'))))).

Lemma sound_fixInd Γ Δ Φ B B' R (HA : Γ ⨾ Δ ⊢ₗ PAdm B B' R : LProp) :
  valid Γ Δ Φ (PAdm B B' R) -> valid Γ Δ Φ (FixClosed B B' R).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD.
  pose proof (inv_Adm_ok _ _ _ _ _ _ HA) as [ok ok']. pose (HR := inv_Adm _ _ _ _ _ _ HA).
  pose proof (IH HΦ HA η γ δ Hγ Hδ HD) as Hadm.
  apply (den_irr _ _ _ HA (L_Adm _ _ _ _ _ ok ok' HR) η γ δ Hγ Hδ) in Hadm. cbn [den] in Hadm.
  apply (den_irr _ _ _ H (fixClosed_der Γ Δ B B' R ok ok' HR) η γ δ Hγ Hδ).
  cbn [den fixClosed_der app2_der]. intros f Hf g Hg Hstep.
  set (r := den HR η γ δ) in *. set (γ2 := scons g (scons f γ)).
  pose proof (ctxRel_diag_cons _ _ _ _ _ _ _ (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ Hf) Hg) as Hγ2.
  pose proof (fc_ty_fix Γ B B' ok ok') as [Tf Tg].
  pose proof (den_lift [TU (TArr (TU B') B'); TU (TArr (TU B) B)] Γ Δ R _ HR (ltyped_lift _ _ _ _ _ HR)
    η γ γ2 δ Hγ Hγ2 Hδ) as L2.
  refine (proj1 (L2 _ _ (evl_dom _ _ _ _ _ Tf Hγ2) _ _ (evl_dom _ _ _ _ _ Tg Hγ2)) _).
  apply (fix_ind_core (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) r f g
    (subst_uc (up_uv_uv γ2) (UApp (UForce (var_uv 2)) (var_uv 0)))
    (subst_uc (up_uv_uv γ2) (UApp (UForce (var_uv 1)) (var_uv 0))) Hadm Hf Hg).
  - intros n. pose proof (fixN_step n (subst_uc (up_uv_uv γ2) (UApp (UForce (var_uv 2)) (var_uv 0)))) as K.
    rewrite usubst1_up in K. exact K.
  - intros n. pose proof (fixN_step n (subst_uc (up_uv_uv γ2) (UApp (UForce (var_uv 1)) (var_uv 0)))) as K.
    rewrite usubst1_up in K. exact K.
  - intros x y Hx Hy Hr. set (γ4 := scons y (scons x γ2)).
    pose proof (ctxRel_diag_cons _ _ _ _ (TU B') _ _ (ctxRel_diag_cons _ _ _ _ (TU B) _ _ Hγ2 Hx) Hy) as Hγ4.
    pose proof (fc_ty_step Γ B B') as (_ & _ & T3 & T2).
    pose proof (den_lift [TU B'; TU B; TU (TArr (TU B') B'); TU (TArr (TU B) B)] Γ Δ R _ HR
      (ltyped_lift _ _ _ _ _ HR) η γ γ4 δ Hγ Hγ4 Hδ) as L4.
    apply (proj2 (L4 _ _ (evl_dom _ _ _ _ _ T3 Hγ4) _ _ (evl_dom _ _ _ _ _ T2 Hγ4))).
    apply (Hstep x Hx y Hy). exact (proj1 (L4 _ _ Hx _ _ Hy) Hr).
Qed.

(* ---------- Computation types are algebras ---------- *)

Lemma inv_CompRel_ok Γ Δ B B' R T : Γ ⨾ Δ ⊢ₗ CompRel B B' R : T -> B ∈ᶜ L /\ B' ∈ᶜ L.
Proof.
  intros H. pose proof (inv_AllL _ _ _ _ _ H) as H1. destruct (inv_Imp _ _ _ _ _ H1) as [H2 _].
  destruct (inv_Imp _ _ _ _ _ H2) as [_ H3]. destruct (inv_Imp _ _ _ _ _ H3) as [H4 _].
  pose proof (inv_Adm_ok _ _ _ _ _ _ H4) as [ok ok']. cbn in ok, ok'. rewrite rinstId'_cty in ok, ok'.
  split; assumption.
Qed.

(* the premises give each relation of ρ for a computation type variable Adm; identity
   extension's semantics of relC then gives CompRel *)
Lemma sound_compRel Γ Δ Φ B ρ (TV : forall X, Γ ⨾ Δ ⊢ₗ vRel ρ X : Rel (vL ρ X) (vR ρ X))
    (TC : forall X, Γ ⨾ Δ ⊢ₗ cRel ρ X : CRel (cL ρ X) (cR ρ X))
    (HC : forall X, Γ ⨾ Δ ⊢ₗ CompRel (cL ρ X) (cR ρ X) (cRel ρ X) : LProp) :
  (forall X, valid Γ Δ Φ (CompRel (cL ρ X) (cR ρ X) (cRel ρ X))) ->
  valid Γ Δ Φ (CompRel (tLC ρ B) (tRC ρ B) (relC B ρ)).
Proof.
  intros IH HΦ H η γ δ Hγ Hδ HD. pose (T := (TV, TC) : renv_typed Γ Δ ρ).
  assert (HA : forall X, adm (⟦ cL ρ X ⟧ᶜᵖ η) (⟦ cR ρ X ⟧ᶜᵖ η) (den (snd T X) η γ δ)).
  { intros X. exact (proj2 (proj1 (den_compRel _ _ _ _ _ (HC X) (TC X) η γ δ Hγ Hδ) (IH X HΦ (HC X) η γ δ Hγ Hδ HD))). }
  destruct (inv_CompRel_ok _ _ _ _ _ _ H) as [okL okR].
  pose (HrelC := relC_der B ρ Γ Δ T (okRC_of B ρ okL okR)).
  apply (den_compRel _ _ _ _ _ H HrelC η γ δ Hγ Hδ).
  exact (compRel_relC Γ Δ ρ T B HrelC η γ δ (semOK_of_adm Γ Δ ρ T η γ δ Hγ Hδ HA)).
Qed.

(* ---------- Soundness ---------- *)

Theorem deriv_sound Γ Δ Φ φ : Γ ⨾ Δ ⨾ Φ ⊩ φ -> valid Γ Δ Φ φ.
Proof.
  induction 1.
  - apply sound_hyp; assumption.
  - eapply sound_conv; eassumption.
  - apply sound_impI; assumption.
  - eapply sound_impE; eassumption.
  - apply sound_allVI; assumption.
  - eapply sound_allVE; eassumption.
  - apply sound_allLI; assumption.
  - eapply sound_allLE; eassumption.
  - apply sound_allTVI; assumption.
  - eapply sound_allTVE; eassumption.
  - apply sound_allTCI; assumption.
  - eapply sound_allTCE; eassumption.
  - apply sound_refl; assumption.
  - eapply sound_subst; eassumption.
  - apply sound_eqV; assumption.
  - apply sound_eqC; assumption.
  - apply sound_surjPair; assumption.
  - eapply sound_congApp; eassumption.
  - eapply sound_congTAppV; eassumption.
  - eapply sound_congTAppC; eassumption.
  - apply sound_congRecB; assumption.
  - eapply sound_xiLam; eassumption.
  - eapply sound_xiTLamV; eassumption.
  - eapply sound_xiTLamC; eassumption.
  - eapply sound_xiProd; eassumption.
  - eapply sound_xiFix; eassumption.
  - apply sound_indB; assumption.
  - apply sound_trueNeFalse.
  - apply sound_idExtV; assumption.
  - apply sound_idExtC; assumption.
  - apply sound_admEq; assumption.
  - eapply sound_fixInd; eassumption.
  - eapply sound_compRel; eassumption.
Qed.

(* a closed judgment with no hypotheses holds in every environment *)
Corollary deriv_sound_closed φ (Hφ : [] ⨾ [] ⊢ₗ φ : LProp) :
  [] ⨾ [] ⨾ [] ⊩ φ -> forall η γ δ, den Hφ η γ δ.
Proof.
  intros D η γ δ. apply (deriv_sound _ _ _ _ D (LT_nil _ _) Hφ η γ δ); [| | exact I];
    intros [|n] ? E; discriminate E.
Qed.

(* ---------- From the logic to semantic equivalence ---------- *)

(* An equation the logic proves, with no logical hypotheses, relates the two programs at
   every pair of related environments γ ~ γ':
     γ M ~ γ' M     the fundamental lemma
     γ' M ≈ γ' N    soundness, read at the right-hand environment
   joined by closure of ⟦B⟧ᶜ under the right-hand PER. *)
Theorem deriv_models Γ M N B :
  Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
  Γ ⨾ [] ⨾ [] ⊩ M =ᶜ[B] N -> Γ ⊨c erc M ≈ erc N : B.
Proof.
  intros HM HN D ρ γ γ' Hρ HG.
  destruct (relC_sat (denC B) ρ Hρ) as [_ Hr].
  apply (Hr _ _ (subst_uc γ' (erc M))); [exact (proj2 fundamental _ _ _ _ HM ρ γ γ' Hρ HG) |].
  pose (δ := fun _ : nat => existT carrierK KProp True : dyn).
  pose proof (deriv_sound _ _ _ _ D (LT_nil _ _)
    (L_Eq _ _ (TU B) _ _ (T_Thunk _ _ _ _ _ HM) (T_Thunk _ _ _ _ _ HN))
    (envR ρ) γ' δ (ctxRel_diagR _ _ _ _ HG)) as H.
  apply uR_thunk. apply H; [intros [|n] ? E; discriminate E | exact I].
Qed.
