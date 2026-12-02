(* Logical equality at Obs in an open context of abstract values. Every
   source observation is invariant under arbitrary target substitutions for
   these values, including substitutions by name-carrying terms. *)
From Stdlib Require Import List PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy CtxEquiv PLLogic.
From Revive.FreshParam.Codex.Logic Require Import Opaque GroundContext.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Definition at_bool (M : cm) :=
  subst_cm (fun _ => TBool) var_cty (fun _ => VTru) M.

Lemma at_bool_typed Γ M : opaque_context Γ -> Γ ⊢PLc M : TObs ->
  [] ⊢PLc at_bool M : TObs.
Proof.
  intros HG HT. apply (proj2 (typed_subst PL) [] _ _ _ HT (fun _ => TBool) var_cty (fun _ => VTru) []);
    [split; reflexivity |].
  intros i A E. destruct (HG i A E) as [x ->]. constructor.
Qed.

Lemma opaque_specialize Γ M tv tc g o : opaque_context Γ -> Γ ⊢PLc M : TObs ->
  [] ⊢PLc subst_cm tv tc g M : TObs ->
  ground_outcome [] (subst_cm tv tc g M) o <-> ground_outcome [] M o.
Proof.
  intros HΓ HT HC. rewrite <- (translated_ground_outcome _ var_vty var_cty var_vl [] o HC), instId'_cm.
  rewrite (proj2 trt_subst), (translated_opaque_outcome _ HΓ _ _ _ _ [] o HT). reflexivity.
Qed.

Lemma opaque_reference Γ M o : opaque_context Γ -> Γ ⊢PLc M : TObs ->
  ground_outcome [] (at_bool M) o <-> ground_outcome [] M o.
Proof.
  intros HΓ HT. rewrite <- (translated_ground_outcome _ var_vty var_cty var_vl [] o (at_bool_typed _ _ HΓ HT)), instId'_cm.
  unfold at_bool. rewrite (proj2 trt_subst), (translated_opaque_outcome _ HΓ _ _ _ _ [] o HT).
  reflexivity.
Qed.

Lemma source_opaque_obs Γ M N :
  opaque_context Γ -> Γ ⊢PLc M : TObs -> Γ ⊢PLc N : TObs ->
  Γ ⨾ [] ⨾ [] ⊩ PEqC TObs M N -> forall o, ground_outcome [] M o <-> ground_outcome [] N o.
Proof.
  intros HG HM HN HD o. rewrite <- (opaque_reference Γ M o HG HM), <- (opaque_reference Γ N o HG HN).
  set (η := PEnv (fun _ => boolPER) (fun _ => obsC)).
  assert (Henv : GrelP η Γ (fun _ => UTru) (fun _ => UTru)).
  { intros i A E. destruct (HG i A E) as [x ->]. left; auto. }
  pose proof (soundness _ _ _ _ HD η _ δ0 Dwf_δ0 Henv ltac:(intros [|i] τ E; discriminate)
    ltac:(intros φ [])) as H. apply holds_PEqC in H.
  assert (He : obsEq (erc (at_bool M)) (erc (at_bool N))).
  { unfold at_bool. rewrite !(proj2 erase_subst). exact (H [] [] perp_obs). }
  destruct (same_outcome_erase _ _ (at_bool_typed _ _ HG HM) (at_bool_typed _ _ HG HN) He) as [Hb Herr].
  destruct o; [apply Hb | exact Herr].
Qed.

Lemma wrap_var_opaque k x M : Wvar k (var_vty x) M = M.
Proof.
  unfold Wvar. cbn. unfold vsubst1. rewrite renSubst_cm. apply idSubst_cm; try reflexivity.
  intro i. unfold funcomp, swap0. destruct (Nat.eqb i k) eqn:E; [apply Nat.eqb_eq in E; subst |]; reflexivity.
Qed.
Lemma wrap_opaque Γ : opaque_context Γ -> forall k M, Wvars k Γ M = M.
Proof.
  induction Γ as [|A Γ IH]; intros H k M; [reflexivity |].
  destruct (H 0 A eq_refl) as [x ->]. cbn [Wvars]. rewrite wrap_var_opaque. apply IH.
  intros i T E. exact (H (S i) T E).
Qed.

Theorem opaque_ground_transfer Γ M N :
  opaque_context Γ -> Γ ⊢PLc M : TObs -> Γ ⊢PLc N : TObs ->
  Γ ⨾ [] ⨾ [] ⊩ PEqC TObs M N ->
  map trV Γ ⊢FPL WG Γ TObs (trc M) ≅ WG Γ TObs (trc N) : TObs.
Proof.
  intros HG HM HN HD. apply ground_context.
  - exact (trW_typed _ _ _ HM).
  - exact (trW_typed _ _ _ HN).
  - intros tv tc g tv' tc' g' S o. unfold WG. rewrite !(wrap_opaque _ HG).
    cbn [Wc]. rewrite (translated_opaque_outcome _ HG M tv tc g S o HM),
                       (translated_opaque_outcome _ HG N tv' tc' g' S o HN).
    exact (source_opaque_obs _ _ _ HG HM HN HD o).
Qed.

Print Assumptions opaque_ground_transfer.
