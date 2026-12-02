(* Closing substitutions can assign arbitrary target types. They preserve
   traces: allocations consult the heap length, never the type annotations. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst OblTests.
From Revive.FreshParam.Codex.Ground Require Export Simulation.
From Revive.FreshParam.Codex.Logic Require Import Opaque.
Import ListNotations.

Lemma sub_beta τ υ γ M V :
  subst_cm τ υ γ (vsubst1 M V) =
  vsubst1 (subst_cm (up_vl_vty τ) (up_vl_cty υ) (up_vl_vl γ) M) (subst_vl τ υ γ V).
Proof. rewrite sub_vl1. unfold vsubst1. asimpl. reflexivity. Qed.

Lemma sub_beta2 τ υ γ M V W :
  subst_cm τ υ γ (vsubst2 M V W) =
  vsubst2 (subst_cm (up_vl_vty (up_vl_vty τ)) (up_vl_cty (up_vl_cty υ)) (up_vl_vl (up_vl_vl γ)) M)
          (subst_vl τ υ γ V) (subst_vl τ υ γ W).
Proof. rewrite sub_vl2. unfold vsubst2. asimpl. reflexivity. Qed.

Lemma sub_betaV τ υ γ M A :
  subst_cm τ υ γ (tsubstV M A) =
  tsubstV (subst_cm (up_vty_vty τ) (up_vty_cty υ) (up_vty_vl γ) M) (subst_vty τ υ A).
Proof. rewrite sub_tyV. unfold tsubstV. asimpl. reflexivity. Qed.

Lemma sub_betaC τ υ γ M B :
  subst_cm τ υ γ (tsubstC M B) =
  tsubstC (subst_cm (up_cty_vty τ) (up_cty_cty υ) (up_cty_vl γ) M) (subst_cty τ υ B).
Proof. rewrite sub_tyC. unfold tsubstC. asimpl. reflexivity. Qed.

Lemma step_instance τ υ γ S M S' N : step S M S' N ->
  forall L, length S = length L -> exists L', length S' = length L' /\
    step L (subst_cm τ υ γ M) L' (subst_cm τ υ γ N).
Proof.
  induction 1; intros L Hl; cbn [subst_cm subst_vl].
  all: try solve [exists L; split; [assumption|constructor]].
  all: try solve [destruct (IHstep _ Hl) as (L' & He & Hs); exists L'; split; [assumption|constructor; assumption]].
  all: rewrite ?sub_beta, ?sub_betaV, ?sub_betaC, ?sub_beta2; cbn [subst_cm subst_vl].
  all: try solve [exists L; split; [assumption|constructor; assumption]].
  exists (L ++ [subst_vty τ υ A]). split; [rewrite !length_app, Hl; reflexivity|].
  rewrite Hl. constructor.
Qed.

Lemma path_instance τ υ γ k S M S' N : path k S M S' N ->
  forall L, length S = length L -> exists L', length S' = length L' /\
    path k L (subst_cm τ υ γ M) L' (subst_cm τ υ γ N).
Proof.
  induction 1; intros J Hlen.
  - exists J. split; [assumption|constructor].
  - destruct (step_instance τ υ γ _ _ _ _ H _ Hlen) as (J1 & Hl & Hs).
    destruct (IHpath _ Hl) as (J2 & Hl2 & Hp). exists J2. split; [exact Hl2|].
    econstructor; eassumption.
Qed.

Lemma advance_instance τ υ γ S M S' N : advances S M S' N ->
  exists L, advances S (subst_cm τ υ γ M) L (subst_cm τ υ γ N).
Proof.
  intros [k Hp]. destruct (path_instance τ υ γ _ _ _ _ _ Hp S eq_refl) as (L & _ & H).
  exists L,k; assumption.
Qed.

Lemma simulate_open_instance Γ τ υ γ S M S' N : step S M S' N ->
  PL ∣ S ∣ Γ ⊢c M : TObs -> forall L P, residual M P ->
  exists L' Q, advances L (subst_cm τ υ γ P) L' (subst_cm τ υ γ Q) /\ residual N Q.
Proof.
  intros Hs HT L P HR. destruct (simulate_open_step _ _ _ _ Hs Γ TObs HT P L HR) as (J & Q & Ha & HQ).
  destruct (advance_instance τ υ γ _ _ _ _ Ha) as (L' & H). eauto.
Qed.

Lemma to_path L M L' N : steps L M L' N -> exists k, path k L M L' N.
Proof. induction 1; [exists 0; constructor|destruct IHsteps as (k & Hk); exists (S k); econstructor; eassumption]. Qed.
Lemma from_path k L M L' N : path k L M L' N -> steps L M L' N.
Proof. induction 1; eauto using steps. Qed.

From Revive.FreshParam.Codex.Logic Require Import GroundContext.

Lemma result_terminal o : terminal (result_cm o).
Proof. destruct o; constructor. Qed.
Lemma terminal_no_step L M L' M' : terminal M -> ~ step L M L' M'.
Proof. inversion 1; subst; intro Hs; inversion Hs. Qed.

Lemma path_terminal_prefix i L M L1 N : path i L M L1 N -> forall k Lf O,
  path k L M Lf O -> terminal O ->
  exists j, k = i + j /\ path j L1 N Lf O.
Proof.
  induction 1; intros m Lf O Hp HO.
  - exists m. auto.
  - inversion Hp; subst.
    + exfalso. eapply terminal_no_step; eassumption.
    + match goal with h : step L M _ _ |- _ =>
        first [constr_eq h H; fail 1 | destruct (step_det _ _ _ _ H _ _ h) as [-> ->]] end.
      match goal with h : path _ _ _ Lf O |- _ => destruct (IHpath _ _ _ h HO) as (j & -> & Hrest) end.
      exists j. auto.
Qed.

Section opaque_runs.
Context (Γ : list vty) (HΓ : opaque_context Γ).

Lemma opaque_final_instance S o P τ υ γ : PL ∣ S ∣ Γ ⊢c result_cm o : TObs ->
  residual (result_cm o) P -> subst_cm τ υ γ P = result_cm o.
Proof.
  destruct o as [v|]; cbn; intros HT HR; inversion HR; subst; cbn; [|reflexivity].
  inversion HT; subst. match goal with h : PL ∣ _ ∣ Γ ⊢v v : TBool |- _ =>
    destruct (opaque_bool _ _ _ HΓ h) as [->| ->]; reflexivity end.
Qed.

Lemma opaque_forward_observation τ υ γ S M Sf T : steps S M Sf T ->
  forall o, T = result_cm o -> PL ∣ S ∣ Γ ⊢c M : TObs ->
  forall L P, residual M P -> ground_outcome L (subst_cm τ υ γ P) o.
Proof.
  induction 1; intros o -> HT J P HR.
  - exists J. rewrite (opaque_final_instance _ _ _ _ _ _ HT HR). constructor.
  - destruct (simulate_open_instance Γ τ υ γ _ _ _ _ H HT J P HR) as (J1 & Q & [k Hp] & HQ).
    destruct (IHsteps o eq_refl (preservation _ _ _ _ _ H _ _ HT) J1 Q HQ) as (J2 & Hrun).
    destruct (to_path _ _ _ _ Hrun) as (m & Hm). exists J2. eapply from_path, path_cat; eassumption.
Qed.

Lemma terminal_path_eq k L M L' N : terminal M -> path k L M L' N -> M = N.
Proof. intros Ht Hp. inversion Hp; subst; [reflexivity|exfalso; eapply terminal_no_step; eassumption]. Qed.

Lemma opaque_backward_observation τ υ γ k : forall L P Lf o,
  path k L (subst_cm τ υ γ P) Lf (result_cm o) ->
  forall S M, PL ∣ S ∣ Γ ⊢c M : TObs -> residual M P -> ground_outcome S M o.
Proof.
  induction k as [k IH] using Wf_nat.lt_wf_ind.
  intros L P Lf o Hrun S M HT HR.
  destruct (opaque_progress _ _ _ _ HT HΓ) as [Hterm | (S1 & N & Hstep)].
  - destruct (opaque_terminal_obs _ _ _ HT Hterm) as [[b ->]| ->].
    + rewrite (opaque_final_instance S (Some b) _ _ _ _ HT HR) in Hrun.
      pose proof (terminal_path_eq _ _ _ _ _ (Te_Halt b) Hrun) as E.
      exists S. cbn in E. rewrite <- E. constructor.
    + rewrite (opaque_final_instance S None _ _ _ _ HT HR) in Hrun.
      pose proof (terminal_path_eq _ _ _ _ _ Te_Err Hrun) as E.
      exists S. rewrite <- E. constructor.
  - destruct (simulate_open_instance Γ τ υ γ _ _ _ _ Hstep HT L P HR) as (L1 & Q & [i Hi] & HQ).
    destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hrun (result_terminal o)) as (j & Hlen & Hj).
    destruct (IH j ltac:(lia) _ _ _ _ Hj _ _ (preservation _ _ _ _ _ Hstep _ _ HT) HQ) as (Sf & Hs).
    exists Sf. econstructor; eassumption.
Qed.

Theorem translated_opaque_outcome M τ υ γ L o : Γ ⊢PLc M : TObs ->
  ground_outcome L (subst_cm τ υ γ (trc M)) o <-> ground_outcome [] M o.
Proof.
  intros HT. split; intros (L' & H).
  - destruct (to_path _ _ _ _ H) as (k & Hk).
    exact (opaque_backward_observation _ _ _ _ _ _ _ _ Hk _ _ HT (code M)).
  - exact (opaque_forward_observation _ _ _ _ _ _ _ H o eq_refl HT L _ (code M)).
Qed.

End opaque_runs.

Definition simulate_instance := simulate_open_instance [].
Definition final_instance := opaque_final_instance [] opaque_nil.
Definition forward_observation := opaque_forward_observation [] opaque_nil.
Definition backward_observation := opaque_backward_observation [] opaque_nil.
Definition translated_ground_outcome := translated_opaque_outcome [] opaque_nil.

Print Assumptions translated_opaque_outcome.
Print Assumptions translated_ground_outcome.
