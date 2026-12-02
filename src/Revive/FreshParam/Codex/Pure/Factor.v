(* A returned Church payload may syntactically contain the continuation.
   Since its type omits the answer variable, the abstraction theorem makes
   that dependency observationally irrelevant. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy Derived.
From Revive.FreshParam.Codex.Pure Require Import Church.
Import ListNotations.

Lemma sub_one γ M v : subst_uc γ (usubst1 M v) = usubst1 (subst_uc (up_uv_uv γ) M) (subst_uv γ v).
Proof. rewrite usubst1_up. unfold usubst1. rewrite substSubst_uc. apply ext_uc; intros [|i]; reflexivity. Qed.
Lemma sub_two γ M v w : subst_uc γ (usubst2 M v w) =
  usubst2 (subst_uc (up_uv_uv (up_uv_uv γ)) M) (subst_uv γ v) (subst_uv γ w).
Proof. rewrite usubst2_up. unfold usubst2. rewrite substSubst_uc. apply ext_uc; intros [|[|i]]; reflexivity. Qed.
Lemma ustep_substitute γ M N : M ⤳ N -> subst_uc γ M ⤳ subst_uc γ N.
Proof.
  induction 1; cbn; try solve [constructor; assumption].
  all: rewrite ?sub_one, ?sub_two; constructor.
Qed.
Lemma usteps_substitute γ M N : M ⤳* N -> subst_uc γ M ⤳* subst_uc γ N.
Proof. induction 1; [constructor|eapply USt_step; [apply ustep_substitute; eassumption|eassumption]]. Qed.

Definition fallback A := VThunk (Lam A Err).
Definition reify A v := fill_payload TObs (fallback A) v.
Lemma reify_typed A v : plV A = true -> [callback (shift_answer A)] ⊢PLv v : shift_answer A ->
  [] ⊢PLv reify A v : A.
Proof. intros HA Hv. apply (fill_scoped A TObs (fallback A) v eq_refl); [|assumption].
  apply T_Thunk,T_Lam; [exact HA|apply T_Err; reflexivity]. Qed.

Definition totalC : crel := fun _ _ => True.
Lemma wf_totalC P Q ρ : wf ρ -> wf (rconsC P Q totalC ρ).
Proof. intro H. apply wf_rconsC; [split; intros; exact I|intros m n _ _ _; exact I|assumption]. Qed.

Definition callbackPER A P η := tPV (semV (callback (shift_answer A))) (pconsC P η).
Lemma payload_parametric A v P Q ρ k k' γ γ' :
  [callback (shift_answer A)] ⊢PLv v : shift_answer A -> wf ρ ->
  vdom (callbackPER A P (eL ρ)) k -> vdom (callbackPER A Q (eR ρ)) k' ->
  tRV (semV A) ρ (subst_uv (scons k γ) (erv v)) (subst_uv (scons k' γ') (erv v)).
Proof.
  intros HT Hρ Hk Hk'. apply (shiftC_R A P Q totalC ρ).
  apply (proj1 fundamental _ _ _ _ HT); [now apply wf_totalC|].
  intros [|[|i]] T E; try discriminate. injection E as <-. split; [|now split].
  destruct Hk as (m & n & -> & E & _). destruct Hk' as (w & u & -> & E' & _).
  exists m,w. repeat split; try reflexivity.
Qed.

Lemma fallback_dom A P η : vdom (callbackPER A P η) (erv (fallback A)).
Proof.
  exists (ULam UErr), (ULam UErr). repeat split; try reflexivity.
  intros x y Hx Hy Hxy. eapply (per_expand P); [apply ustep1, US_Beta|apply ustep1, US_Beta|]. apply per_err.
Qed.
Lemma closed_ren_sub γ k p : subst_uc (scons k γ) (erc (ren_cm id shift shift p)) = subst_uc γ (erc p).
Proof. rewrite (proj2 erase_ren), renSubst_uc. apply ext_uc; reflexivity. Qed.
Lemma generic_erased γ k p : subst_uc (scons k γ) (erc (generic p)) = UApp (subst_uc γ (erc p)) k.
Proof. unfold generic. cbn. now rewrite closed_ren_sub. Qed.
Lemma reify_erased A v γ : subst_uv γ (erv (reify A v)) = subst_uv (scons (erv (fallback A)) γ) (erv v).
Proof.
  unfold reify, fill_payload. rewrite (proj1 erase_subst), substSubst_uv. apply ext_uv. intros [|i]; reflexivity.
Qed.

Lemma returned_erasure p A v γ k : [] ⊢PLc p : FTy A ->
  ⟨[] ∣ generic p⟩ ↦* ⟨[] ∣ call v⟩ ->
  UApp (subst_uc γ (erc p)) k ⤳* UApp (UForce k) (subst_uv (scons k γ) (erv v)).
Proof. intros HT H. pose proof (erase_steps _ _ _ _ H _ _ (generic_typed _ _ HT)) as E.
  pose proof (usteps_substitute (scons k γ) _ _ E) as F. now rewrite generic_erased in F. Qed.
Lemma ret_erasure A x γ k : UApp (subst_uc γ (erc (ret A x))) k ⤳* UApp (UForce k) (subst_uv γ (erv x)).
Proof.
  eapply USt_step with (M' := usubst1 (subst_uc (up_uv_uv γ)
     (UApp (UForce (var_uv 0)) (erv (ren_vl id shift shift x)))) k); [apply US_Beta|].
  rewrite usubst1_up. cbn [subst_uc subst_uv]. rewrite (proj1 erase_ren),renSubst_uv.
  replace (subst_uv _ (erv x)) with (subst_uv γ (erv x)); [constructor|apply ext_uv; reflexivity].
Qed.

Lemma call_dom A p P η γ k : [] ⊢PLc p : FTy A -> vdom (callbackPER A P η) k ->
  P (UApp (subst_uc γ (erc p)) k) (UApp (subst_uc γ (erc p)) k).
Proof.
  intros Hp Hk. pose proof (proj2 fundamental _ _ _ _ Hp (diag η) γ γ (wf_diag η)
    ltac:(intros [|i] T E; discriminate)) as H.
  specialize (H P P P (csat_per P) (closedR_per P) k k Hk Hk).
  apply H.
  apply (proj2 (tRV_ext (semV (callback (shift_answer A))) _ _ (rconsC_diag P η) _ _)).
  apply (tRV_id _ _), Hk.
Qed.
Lemma payload_dom A v P η k γ : [callback (shift_answer A)] ⊢PLv v : shift_answer A ->
  vdom (callbackPER A P η) k -> vdom (tPV (semV A) η) (subst_uv (scons k γ) (erv v)).
Proof. intros Hv Hk. apply diag_domV. exact (payload_parametric A v P P (diag η) k k γ γ Hv (wf_diag η) Hk Hk). Qed.

Lemma steps_typed_open S M T N : ⟨S ∣ M⟩ ↦* ⟨T ∣ N⟩ -> forall Γ B,
  PL ∣ S ∣ Γ ⊢c M : B -> PL ∣ T ∣ Γ ⊢c N : B.
Proof. induction 1; intros; [assumption|eapply IHsteps, preservation; eassumption]. Qed.
Theorem returned_factor p A v : plV A = true -> [] ⊢PLc p : FTy A ->
  ⟨[] ∣ generic p⟩ ↦* ⟨[] ∣ call v⟩ -> cequiv [] p (ret A (reify A v)) (FTy A).
Proof.
  intros HA Hp Hrun. pose proof (steps_typed_open _ _ _ _ Hrun _ _ (generic_typed _ _ Hp)) as Hcall.
  assert (Hv : [callback (shift_answer A)] ⊢PLv v : shift_answer A).
  { inversion Hcall; subst. match goal with H : _ ∣ _ ∣ _ ⊢c Force _ : _ |- _ => inversion H; subst end.
    match goal with H : _ ∣ _ ∣ _ ⊢v var_vl _ : _ |- _ => inversion H; subst end.
    match goal with E : nth_error _ _ = _ |- _ => injection E as E; inversion E; subst; assumption end. }
  assert (Hret : [] ⊢PLc ret A (reify A v) : FTy A) by (apply T_Ret; [exact HA|now apply reify_typed]).
  intros ρ γ γ' Hρ HG P Q S Hsat Hclosed k k' Hk Hk' Hkk'.
  eapply (closedR_expand P Q S); [exact Hclosed|exact (call_dom A p P (eL ρ) γ k Hp Hk)|exact (call_dom A _ Q (eR ρ) γ' k' Hret Hk')| | |].
  - exact (returned_erasure p A v γ k Hp Hrun).
  - apply ret_erasure.
  - rewrite reify_erased. set (v1 := subst_uv (scons k γ) (erv v)). set (v2 := subst_uv (scons (erv (fallback A)) γ') (erv v)).
    assert (H1 : vdom (tPV (semV A) (eL ρ)) v1) by exact (payload_dom A v P (eL ρ) k γ Hv Hk).
    assert (H2 : vdom (tPV (semV A) (eR ρ)) v2) by exact (payload_dom A v Q (eR ρ) _ γ' Hv (fallback_dom A Q (eR ρ))).
    assert (HR : tRV (semV A) ρ v1 v2) by exact (payload_parametric A v P Q ρ k _ γ γ' Hv Hρ Hk (fallback_dom A Q (eR ρ))).
    destruct Hkk' as (m & n & Ek & Ek' & Hmn).
    rewrite Ek, Ek'. eapply (closedR_expand P Q S); [exact Hclosed| | |apply ustep1,US_App,US_Force|apply ustep1,US_App,US_Force|].
    + destruct Hk as (a & b & E & E' & Hm). rewrite Ek in E,E'. injection E as <-. injection E' as <-.
      eapply per_expand; [apply ustep1,US_App,US_Force|apply ustep1,US_App,US_Force|].
      apply Hm; apply (shiftC_P A P (eL ρ)), H1.
    + destruct Hk' as (a & b & E & E' & Hn). rewrite Ek' in E,E'. injection E as <-. injection E' as <-.
      eapply per_expand; [apply ustep1,US_App,US_Force|apply ustep1,US_App,US_Force|].
      apply Hn; apply (shiftC_P A Q (eR ρ)), H2.
    + apply Hmn; [apply (shiftC_P A P (eL ρ)), H1|apply (shiftC_P A Q (eR ρ)), H2|apply (shiftC_R A P Q S ρ), HR].
Qed.
Print Assumptions returned_factor.
