From Stdlib Require Import List Morphisms_Prop.
Require Import core unscoped Syntax Untyped.
From Language Require Import Typing Scoping Erasure OpSem ClosedReturns.
From Model Require Export PER Types Trackers SemSubst.
Import ListNotations.

(* Closure under antireduction: computation relations are closed under
   backward steps, on each side independently. *)
Lemma antired B : forall ρ (M M' N N' : ClosedComp),
  steps (proj1_sig M) (proj1_sig M') ->
  steps (proj1_sig N) (proj1_sig N') ->
  den_cty ρ B M' N' -> den_cty ρ B M N.
Proof.
  induction B as [A B IH | B IH | A]; intros ρ M M' N N' HM HN H.
  - intros V W Hvw.
    apply (IH ρ _ (closed_app M' V) _ (closed_app N' W)).
    + apply steps_app, HM.
    + apply steps_app, HN.
    + exact (H V W Hvw).
  - intro R. exact (IH (scons R ρ) M M' N N' HM HN (H R)).
  - destruct H as (V & W & HV & HW & HR).
    exists V, W. split; [eapply steps_returns; eassumption |].
    split; [eapply steps_returns; eassumption | exact HR].
Qed.

Lemma ctx_cons ρ Γ σ τ A V W :
  den_Ctx' ρ Γ σ τ -> den_vty ρ A V W ->
  den_Ctx' ρ (A :: Γ) (scons V σ) (scons W τ).
Proof.
  intros H HV [|i] B Hi; cbn in Hi.
  - injection Hi as <-. exact HV.
  - exact (H i B Hi).
Qed.

(* ---- Compatibility lemmas -------------------------------------- *)

(* Each term former preserves relatedness: related subterms give related
   terms. The fundamental lemma uses them with the same term on both
   sides; the congruence rules of the equational theory use them with
   two different terms. *)

Lemma compat_pair Γ V V' W W' A A' :
  den_vj Γ A (eraseCl_vl V) (eraseCl_vl V') ->
  den_vj Γ A' (eraseCl_vl W) (eraseCl_vl W') ->
  den_vj Γ (TProd A A') (eraseCl_vl (VPair V W)) (eraseCl_vl (VPair V' W')).
Proof.
  intros HV HW ρ σ τ HΓ.
  exists (eraseCl_vl V σ), (eraseCl_vl W σ), (eraseCl_vl V' τ), (eraseCl_vl W' τ).
  split; [apply eraseCl_vl_pair |]. split; [apply eraseCl_vl_pair |].
  split; [apply HV | apply HW]; exact HΓ.
Qed.

Lemma compat_thunk Γ M N B :
  den_cj Γ B (eraseCl_cm M) (eraseCl_cm N) ->
  den_vj Γ (TU B) (eraseCl_vl (VThunk M)) (eraseCl_vl (VThunk N)).
Proof.
  intros H ρ σ τ HΓ.
  apply (antired B ρ _ (eraseCl_cm M σ) _ (eraseCl_cm N τ)).
  - apply steps_one, StepForce.
  - apply steps_one, StepForce.
  - exact (H ρ σ τ HΓ).
Qed.

Lemma compat_force Γ V W B :
  den_vj Γ (TU B) (eraseCl_vl V) (eraseCl_vl W) ->
  den_cj Γ B (eraseCl_cm (Force V)) (eraseCl_cm (Force W)).
Proof.
  intros H ρ σ τ HΓ.
  rewrite !eraseCl_cm_force. exact (H ρ σ τ HΓ).
Qed.

Lemma compat_lam Γ A M N B :
  den_cj (A :: Γ) B (eraseCl_cm M) (eraseCl_cm N) ->
  den_cj Γ (TArr A B) (eraseCl_cm (Lam A M)) (eraseCl_cm (Lam A N)).
Proof.
  intros H ρ σ τ HΓ V W HVW.
  apply (antired B ρ _ (eraseCl_cm M (scons V σ)) _ (eraseCl_cm N (scons W τ))).
  - apply steps_one. exact (den_lam_step A M σ V).
  - apply steps_one. exact (den_lam_step A N τ W).
  - apply H. apply ctx_cons; assumption.
Qed.

Lemma compat_app Γ M N V W A B :
  den_cj Γ (TArr A B) (eraseCl_cm M) (eraseCl_cm N) ->
  den_vj Γ A (eraseCl_vl V) (eraseCl_vl W) ->
  den_cj Γ B (eraseCl_cm (App M V)) (eraseCl_cm (App N W)).
Proof.
  intros HM HV ρ σ τ HΓ.
  rewrite !eraseCl_cm_app. exact (HM ρ σ τ HΓ _ _ (HV ρ σ τ HΓ)).
Qed.

Lemma compat_tlamv Γ M N B :
  den_cj (map (ren_vty shift) Γ) B (eraseCl_cm M) (eraseCl_cm N) ->
  den_cj Γ (TAllV B) (eraseCl_cm (TLamV M)) (eraseCl_cm (TLamV N)).
Proof.
  intros H ρ σ τ HΓ R.
  apply H. apply den_ctx_shift, HΓ.
Qed.

Lemma compat_tappv Γ M N B A :
  den_cj Γ (TAllV B) (eraseCl_cm M) (eraseCl_cm N) ->
  den_cj Γ (subst_cty (scons A var_vty) B)
    (eraseCl_cm (TAppV M A)) (eraseCl_cm (TAppV N A)).
Proof.
  intros H ρ σ τ HΓ.
  apply den_cty_inst. exact (H ρ σ τ HΓ (den_vty ρ A)).
Qed.

Lemma compat_ret Γ V W A :
  den_vj Γ A (eraseCl_vl V) (eraseCl_vl W) ->
  den_cj Γ (TF A) (eraseCl_cm (Ret V)) (eraseCl_cm (Ret W)).
Proof.
  intros H ρ σ τ HΓ.
  exists (eraseCl_vl V σ), (eraseCl_vl W τ).
  split; [constructor |]. split; [constructor | exact (H ρ σ τ HΓ)].
Qed.

Lemma compat_bind Γ M M' N N' A B :
  den_cj Γ (TF A) (eraseCl_cm M) (eraseCl_cm M') ->
  den_cj (A :: Γ) B (eraseCl_cm N) (eraseCl_cm N') ->
  den_cj Γ B (eraseCl_cm (Bind M N)) (eraseCl_cm (Bind M' N')).
Proof.
  intros HM HN ρ σ τ HΓ.
  destruct (HM ρ σ τ HΓ) as (V & W & HMV & HMW & HVW).
  apply (antired B ρ _ (eraseCl_cm N (scons V σ)) _ (eraseCl_cm N' (scons W τ))).
  - exact (den_bind_steps M N σ V HMV).
  - exact (den_bind_steps M' N' τ W HMW).
  - apply HN. apply ctx_cons; assumption.
Qed.

Lemma compat_recprod Γ P P' M N A A' B :
  den_vj Γ (TProd A A') (eraseCl_vl P) (eraseCl_vl P') ->
  den_cj (A' :: A :: Γ) B (eraseCl_cm M) (eraseCl_cm N) ->
  den_cj Γ B (eraseCl_cm (RecProd P M)) (eraseCl_cm (RecProd P' N)).
Proof.
  intros HP HM ρ σ τ HΓ.
  destruct (HP ρ σ τ HΓ) as (V & W & V' & W' & HPσ & HPτ & HV & HW).
  apply (antired B ρ _ (eraseCl_cm M (scons W (scons V σ)))
                            _ (eraseCl_cm N (scons W' (scons V' τ)))).
  - apply steps_one. exact (den_recprod_step P M σ V W HPσ).
  - apply steps_one. exact (den_recprod_step P' N τ V' W' HPτ).
  - apply HM. apply ctx_cons; [apply ctx_cons; assumption | exact HW].
Qed.

Lemma compat_inl Γ V W A A' :
  den_vj Γ A (eraseCl_vl V) (eraseCl_vl W) ->
  den_vj Γ (TSum A A') (eraseCl_vl (VInl V)) (eraseCl_vl (VInl W)).
Proof.
  intros H ρ σ τ HΓ. left.
  exists (eraseCl_vl V σ), (eraseCl_vl W τ).
  split; [apply eraseCl_vl_inl |]. split; [apply eraseCl_vl_inl | exact (H ρ σ τ HΓ)].
Qed.

Lemma compat_inr Γ V W A A' :
  den_vj Γ A' (eraseCl_vl V) (eraseCl_vl W) ->
  den_vj Γ (TSum A A') (eraseCl_vl (VInr V)) (eraseCl_vl (VInr W)).
Proof.
  intros H ρ σ τ HΓ. right.
  exists (eraseCl_vl V σ), (eraseCl_vl W τ).
  split; [apply eraseCl_vl_inr |]. split; [apply eraseCl_vl_inr | exact (H ρ σ τ HΓ)].
Qed.

(* Related scrutinees carry the same tag, so both sides take the same branch. *)
Lemma compat_case Γ P P' M M' N N' A A' B :
  den_vj Γ (TSum A A') (eraseCl_vl P) (eraseCl_vl P') ->
  den_cj (A :: Γ) B (eraseCl_cm M) (eraseCl_cm M') ->
  den_cj (A' :: Γ) B (eraseCl_cm N) (eraseCl_cm N') ->
  den_cj Γ B (eraseCl_cm (Case P M N)) (eraseCl_cm (Case P' M' N')).
Proof.
  intros HP HM HN ρ σ τ HΓ.
  destruct (HP ρ σ τ HΓ) as [(V & V' & HPσ & HPτ & HV) | (W & W' & HPσ & HPτ & HW)].
  - apply (antired B ρ _ (eraseCl_cm M (scons V σ)) _ (eraseCl_cm M' (scons V' τ))).
    + apply steps_one. exact (den_case_inl_step P M N σ V HPσ).
    + apply steps_one. exact (den_case_inl_step P' M' N' τ V' HPτ).
    + apply HM. apply ctx_cons; assumption.
  - apply (antired B ρ _ (eraseCl_cm N (scons W σ)) _ (eraseCl_cm N' (scons W' τ))).
    + apply steps_one. exact (den_case_inr_step P M N σ W HPσ).
    + apply steps_one. exact (den_case_inr_step P' M' N' τ W' HPτ).
    + apply HN. apply ctx_cons; assumption.
Qed.

(* ---- The fundamental lemma -------------------------------------- *)

Scheme vtyped_mut := Induction for vtyped Sort Prop
with   ctyped_mut := Induction for ctyped Sort Prop.
Combined Scheme typed_mut from vtyped_mut, ctyped_mut.

(* Every well-typed term is related to itself: the variable and unit
   cases directly, every other case by its compatibility lemma. *)
Theorem fundamental :
  (forall Γ V A, Γ ⊢v V : A -> den_vj Γ A (eraseCl_vl V) (eraseCl_vl V)) /\
  (forall Γ M B, Γ ⊢c M : B -> den_cj Γ B (eraseCl_cm M) (eraseCl_cm M)).
Proof.
  apply typed_mut.
  - (* Variable *)
    intros Γ n A Hn ρ σ τ HΓ.
    rewrite !eraseCl_vl_var. exact (HΓ n A Hn).
  - (* Unit *)
    intros. split; reflexivity.
  - (* Pair *)        intros. apply compat_pair; assumption.
  - (* Thunk *)       intros. apply compat_thunk; assumption.
  - (* Inl *)         intros. apply compat_inl; assumption.
  - (* Inr *)         intros. apply compat_inr; assumption.
  - (* Force *)       intros. apply compat_force; assumption.
  - (* Lambda *)      intros. apply compat_lam; assumption.
  - (* Application *) intros. eapply compat_app; eassumption.
  - (* Type abstraction *) intros. apply compat_tlamv; assumption.
  - (* Type application *) intros. apply compat_tappv; assumption.
  - (* Return *)      intros. apply compat_ret; assumption.
  - (* Bind *)        intros. eapply compat_bind; eassumption.
  - (* Product elimination *) intros. eapply compat_recprod; eassumption.
  - (* Sum elimination *) intros. eapply compat_case; eassumption.
Qed.

(* ---- Denotations of terms -------------------------------------- *)

(* [[V]] : [[Θ;Γ ⊢ A]]. The tracker is eraseCl_vl V = γ ↦ er(V)[γ];
   the fundamental lemma says it is related to itself. *)
Definition den_vtm {Γ V A} (H : Γ ⊢v V : A) : Dom (den_vj Γ A) :=
  exist (fun f => den_vj Γ A f f) (eraseCl_vl V) (proj1 fundamental Γ V A H).

(* [[M]] : [[Θ;Γ ⊢ B]],  tracker eraseCl_cm M = γ ↦ er(M)[γ] *)
Definition den_ctm {Γ M B} (H : Γ ⊢c M : B) : Dom (den_cj Γ B) :=
  exist (fun f => den_cj Γ B f f) (eraseCl_cm M) (proj2 fundamental Γ M B H).
