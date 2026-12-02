(* Soundness of HOL conversion, binding, equality substitution and universal
   reasoning. These rules include the untyped conversion relation of the
   current PL sources. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel Soundness.
From Revive.FreshParam.Codex.Kripke Require Export Instantiation.
Import ListNotations.

Section rules.
Context {F : frame} (I : basis F) (E : extensional_basis I) (J : reindexing I) (T : type_specialization I J).
Local Notation eqv := (@same F).
Definition valid Γ Δ Φ φ := forall η w γ δ, regular δ -> programs I η w Γ γ γ -> logicals I η w Δ δ δ ->
  (forall ψ, In ψ Φ -> forcing I η γ δ ψ w) -> forcing I η γ δ φ w.
Lemma hyps_future η w u γ δ Φ : next w u -> (forall ψ, In ψ Φ -> forcing I η γ δ ψ w) ->
  forall ψ, In ψ Φ -> forcing I η γ δ ψ u.
Proof. intros H K ψ Hin. eapply persists; [exact H|apply K,Hin]. Qed.
Lemma congruent_eval e η γ δ δ' t : (forall i, aligned (δ i) (δ' i)) ->
   eqv t (denote I η γ δ e t) (denote I η γ δ' e t).
Proof.
  intro H. pose proof (rename I J e id id id id (Env I η γ δ) (Env I η γ δ')
    (ident I J η) (fun _ => eq_refl) H t) as K. unfold eval in K. cbn [types vals logs] in K.
  rewrite rinstId'_ltm in K. exact K.
Qed.
Lemma step_valid e e' : lstep e e' -> forall η γ δ t, regular δ ->
  eqv t (denote I η γ δ e t) (denote I η γ δ e' t).
Proof.
  induction 1; intros η γ δ s Hw; cbn [denote].
  - apply same_sym,instantiate_value; assumption.
  - destruct s; try apply same_default. intros v. apply IHlstep,Hw.
  - apply (IHlstep _ _ _ (KArrV s) Hw).
  - destruct s as [|s|a b]; try apply same_default. destruct (lsk_eq_dec a (sk τ)); [|apply same_default].
    intros x y Hxy. eapply same_trans; [apply IHlstep,regular_add;[eapply same_trans; [exact Hxy|apply same_sym,Hxy]|exact Hw]|].
    apply congruent_eval. intros [|i]; [exists a,x,y;auto|exact (aligned_refl _ i Hw)].
  - apply (IHlstep _ _ _ (KArrL _ s) Hw),regular_eval; assumption.
  - rewrite <- (skof_lstep _ _ H (kinds δ)). apply (regular_eval I J e1 η γ δ (KArrL _ s) Hw),(IHlstep _ _ _ _ Hw).
  - destruct s; try apply same_default. intro w. split; intros Himp u Hu Hp; apply Himp; try exact Hu;
      apply (IHlstep η γ δ KProp Hw u),Hp.
  - destruct s; try apply same_default. intro w. split; intros Himp u Hu Hp;
      apply (IHlstep η γ δ KProp Hw u), Himp; assumption.
  - destruct s; try apply same_default. intro w. split; intros Hφ u Hu x Hx; apply (IHlstep η (scons x γ) δ KProp Hw u), Hφ; assumption.
  - destruct s; try apply same_default. intro w. split; intros Hφ u Hu [k x] [Hk [Hx Hl]];
      apply (IHlstep η γ (add_logical k x δ) KProp (regular_add _ _ _ Hx Hw) u), (Hφ u Hu (existT _ k x)); split; auto.
  - destruct s; try apply same_default. intro w. split; intros Hφ u Hu P HP; apply (IHlstep (add_value I P η) γ δ KProp Hw u), Hφ; assumption.
  - destruct s; try apply same_default. intro w. split; intros Hφ u Hu P HP; apply (IHlstep (add_comp I P η) γ δ KProp Hw u), Hφ; assumption.
  - destruct s; try apply same_default. intros w. apply (adm_extensional I E). intros u _ a b _ _.
    exact (IHlstep η γ δ (KArrV (KArrV KProp)) Hw a b u).
Qed.
Lemma conversion Γ Δ Φ φ ψ : valid Γ Δ Φ φ -> lconv φ ψ -> valid Γ Δ Φ ψ.
Proof.
  intros Hp Hc η w γ δ Hw HG HD HΦ.
  assert (forall a b, lconv a b -> forcing I η γ δ a w <-> forcing I η γ δ b w) as H.
  { intros a b H. induction H; [apply (step_valid _ _ H η γ δ KProp Hw w)|reflexivity|symmetry;assumption|transitivity (forcing I η γ δ e' w); assumption]. }
  apply (H _ _ Hc), Hp; assumption.
Qed.

Lemma implication_intro Γ Δ Φ φ ψ : valid Γ Δ (φ::Φ) ψ -> valid Γ Δ Φ (PImp φ ψ).
Proof.
  intros H η w γ δ Hr HG HD HF u Hu Hφ. apply H; [exact Hr|eapply programs_future; eassumption|eapply logicals_future; eassumption|].
  intros χ [<- | Hin]; [exact Hφ|eapply hyps_future; eassumption].
Qed.
Lemma implication_elim Γ Δ Φ φ ψ : valid Γ Δ Φ (PImp φ ψ) -> valid Γ Δ Φ φ -> valid Γ Δ Φ ψ.
Proof. intros H K η w γ δ Hr HG HD HF. apply (H η w γ δ Hr HG HD HF w (stay w)), K; assumption. Qed.
Lemma all_values_intro Γ Δ Φ A φ : valid (A::Γ) Δ (map lift_vl Φ) φ -> valid Γ Δ Φ (PAllV A φ).
Proof.
  intros H η w γ δ Hr HG HD HF u Hu x Hx. apply H; [exact Hr|apply programs_add; [eapply programs_future; eassumption|exact Hx]|eapply logicals_future; eassumption|].
  intros χ Hin. apply in_map_iff in Hin as (ψ & <- & Hin).
  apply (eval_weak_x I J ψ (Env I η γ δ) x KProp Hr u). eapply hyps_future; eassumption.
Qed.
Lemma all_values_elim Γ Δ Φ A φ V : valid Γ Δ Φ (PAllV A φ) -> Γ ⊢PLv V : A -> valid Γ Δ Φ (instP_vl φ V).
Proof.
  intros H HV η w γ δ Hr HG HD HF. apply (instantiate_value I J φ V η γ δ KProp Hr w).
  apply (H η w γ δ Hr HG HD HF w (stay w)). eapply fundamental_value; eassumption.
Qed.
Lemma all_logicals_intro Γ Δ Φ τ φ : valid Γ (τ::Δ) (map lift_ltm Φ) φ -> valid Γ Δ Φ (PAllL τ φ).
Proof.
  intros H η w γ δ Hr HG HD HF u Hu [k x] [Hk [Hx Hl]]. cbn in Hk; subst k. cbn in Hx,Hl.
  apply H; [apply regular_add; assumption|eapply programs_future; eassumption|apply logicals_add;[eapply logicals_future; eassumption|exact Hl]|].
  intros χ Hin. apply in_map_iff in Hin as (ψ & <- & Hin).
  apply (eval_weak_l I J ψ (Env I η γ δ) (sk τ) x KProp Hr u). eapply hyps_future; eassumption.
Qed.
Lemma all_logicals_elim Γ Δ Φ τ φ e : valid Γ Δ Φ (PAllL τ φ) -> Γ ⨾ Δ ⊢ₗ e : τ -> valid Γ Δ Φ (instP_ltm φ e).
Proof.
  intros H He η w γ δ Hr HG HD HF.
  apply (instantiate_logical I J T _ _ _ _ φ η γ δ KProp He (proj1 (kinds_typed I _ _ _ _ _ HD)) Hr w).
  apply (H η w γ δ Hr HG HD HF w (stay w) (existT _ (sk τ) (denote I η γ δ e (sk τ)))).
  split; [reflexivity|]. split; [apply regular_eval,Hr|eapply logical_fundamental; eassumption].
  exact J.
Qed.
Lemma all_vtypes_intro Γ Δ Φ φ : valid (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) φ -> valid Γ Δ Φ (PAllTV φ).
Proof.
  intros H η w γ δ Hr HG HD HF u Hu P _. apply H; [exact Hr| | |].
  - eapply shift_programs; [apply weakened_v,E|eapply programs_future; eassumption].
  - eapply shift_logicals; [apply weakened_v,E|eapply logicals_future; eassumption].
  - intros χ Hin. apply in_map_iff in Hin as (ψ & <- & Hin).
    apply (eval_weak_V I J T ψ (Env I η γ δ) P KProp Hr u). eapply hyps_future; eassumption.
Qed.
Lemma all_ctypes_intro Γ Δ Φ φ : valid (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) φ -> valid Γ Δ Φ (PAllTC φ).
Proof.
  intros H η w γ δ Hr HG HD HF u Hu P _. apply H; [exact Hr| | |].
  - eapply shift_programs; [apply weakened_c,E|eapply programs_future; eassumption].
  - eapply shift_logicals; [apply weakened_c,E|eapply logicals_future; eassumption].
  - intros χ Hin. apply in_map_iff in Hin as (ψ & <- & Hin).
    apply (eval_weak_C I J T ψ (Env I η γ δ) P KProp Hr u). eapply hyps_future; eassumption.
Qed.
Lemma all_vtypes_elim Γ Δ Φ φ A : valid Γ Δ Φ (PAllTV φ) -> plV A=true -> valid Γ Δ Φ (instP_vty φ A).
Proof.
  intros H HA η w γ δ Hr HG HD HF. destruct (instance_value I J T η A HA) as (P & K).
  apply (instantiate_typeV I J φ η γ δ A P KProp Hr K w), (H η w γ δ Hr HG HD HF w (stay w) P); trivial.
Qed.
Lemma all_ctypes_elim Γ Δ Φ φ B : valid Γ Δ Φ (PAllTC φ) -> plC B=true -> valid Γ Δ Φ (instP_cty φ B).
Proof.
  intros H HB η w γ δ Hr HG HD HF. destruct (instance_comp I J T η B HB) as (P & K).
  apply (instantiate_typeC I J φ η γ δ B P KProp Hr K w), (H η w γ δ Hr HG HD HF w (stay w) P); trivial.
Qed.
Lemma equality_reflexive Γ Δ Φ A V : Γ ⊢PLv V : A -> valid Γ Δ Φ (PEq A V V).
Proof. intros H η w γ δ Hr HG HD HF. eapply fundamental_value; eassumption. Qed.
Lemma equality_substitute Γ Δ Φ A V W φ : A::Γ ⨾ Δ ⊢ₗ φ : LProp ->
  valid Γ Δ Φ (PEq A V W) -> valid Γ Δ Φ (instP_vl φ V) -> valid Γ Δ Φ (instP_vl φ W).
Proof.
  intros H K L η w γ δ Hr HG HD HF.
  apply (leibniz I J E _ _ _ _ _ _ H η w γ δ Hr HG HD (K η w γ δ Hr HG HD HF)),L; assumption.
Qed.
End rules.
Print Assumptions equality_substitute.
