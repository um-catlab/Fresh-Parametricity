(* The sublanguage can be interpreted using freshness at universal elimination.
   β for value-type abstraction allocates a private key. Its relational
   validity follows from ground observations in supported tests, including
   tests that themselves allocate keys. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Export Protected Staging.
Import ListNotations.

Lemma pure_source_support f :
  (forall Σ Γ V A, PL ∣ Σ ∣ Γ ⊢v V : A -> atomsV f (trv V) = trv V) /\
  (forall Σ Γ M B, PL ∣ Σ ∣ Γ ⊢c M : B -> atomsC f (trc M) = trc M).
Proof.
  apply typed_ind; cbn; intros; try discriminate; rewrite ?(proj2 (atoms_ren f)); congruence.
Qed.
Lemma support_inst_v L tv tc g V Γ A : Γ ⊢PLv V : A -> (forall i, supported_v L (g i)) ->
  supported_v L (subst_vl tv tc g (trv V)).
Proof.
  intros HT HS f Hf. rewrite (proj1 (atoms_sub f) _ _ _ g g), (proj1 (pure_source_support f) _ _ _ _ HT);
    [reflexivity|]. intros i. apply HS,Hf.
Qed.
Lemma support_inst_c L tv tc g M Γ B : Γ ⊢PLc M : B -> (forall i, supported_v L (g i)) ->
  supported_c L (subst_cm tv tc g (trc M)).
Proof.
  intros HT HS f Hf. rewrite (proj2 (atoms_sub f) _ _ _ g g), (proj2 (pure_source_support f) _ _ _ _ HT);
    [reflexivity|]. intros i. apply HS,Hf.
Qed.

Lemma choose_case M A J : step J (perform (fresh_instance A) M) (J++[A]) (App (TAppV M A) (VName (length J))).
Proof.
  replace (App (TAppV M A) (VName (length J))) with
    (vsubst1 (App (TAppV (ren_cm id id shift M) A) (var_vl 0)) (VName (length J)))
    by (unfold vsubst1; asimpl; reflexivity). constructor.
Qed.
Lemma discard_case M A x :
  vsubst1 (subst_cm (up_vl_vty (scons A var_vty)) (up_vl_cty var_cty) (up_vl_vl var_vl) (ren_cm id id shift M)) x = tsubstV M A.
Proof. rewrite sub_vl1, renSubst_cm. unfold tsubstV. apply ext_cm; reflexivity. Qed.

Lemma fresh_beta_steps M A J :
  steps J (trc (TAppV (TLamV M) A)) (J++[trV A]) (trc (tsubstV M A)).
Proof.
  eapply St_step; [apply choose_case|]. eapply St_step; [apply S_App,S_BetaV|].
  eapply St_step; [apply S_Beta|]. rewrite tr_tsubV.
  change (steps (J++[trV A]) (vsubst1 (subst_cm (up_vl_vty (scons (trV A) var_vty))
    (up_vl_cty var_cty) (up_vl_vl var_vl) (ren_cm id id shift (trc M))) (VName (length J)))
    (J++[trV A]) (tsubstV (trc M) (trV A))). rewrite discard_case; constructor.
Qed.

Theorem fresh_beta_tested L tv tc g M A : supported_c L (subst_cm tv tc g (trc (tsubstV M A))) ->
  tested_equal L (subst_cm tv tc g (trc (TAppV (TLamV M) A))) (subst_cm tv tc g (trc (tsubstV M A))).
Proof.
  intro HS. apply tested_private; [exact HS|]. intro J.
  destruct (to_path _ _ _ _ (fresh_beta_steps M A J)) as (n & Hn).
  destruct (path_instance tv tc g _ _ _ _ _ Hn J eq_refl) as (K & Hlen & H).
  exists K. split; [rewrite <- Hlen,length_app; cbn; lia|eapply from_path; exact H].
Qed.

Lemma expand_full G B a u m n m' n' :
  tested_equal (heap G u) m m' -> tested_equal (heap G u) n n' ->
  computation G B (diagonal G a) (identity G u) m' n' ->
  computation G B (diagonal G a) (identity G u) m n.
Proof.
  intros Hm Hn HR. apply (proj1 (computation_closure G B)). intros s t Hs Ht Hst.
  eapply obs_trans; [apply Hm,Hs|]. eapply obs_trans; [exact (Hst _ _ HR)|apply obs_sym,Hn,Ht].
Qed.

Lemma expand_mixed G B e w m n m' n' :
  domains_closed_at G e w ->
  tested_equal (heap G (origin G w)) m m' -> tested_equal (heap G (destination G w)) n n' ->
  computation G B (diagonal G (left_a G e)) (identity G (origin G w)) m' m' ->
  computation G B (diagonal G (right_a G e)) (identity G (destination G w)) n' n' ->
  computation G B e w m' n' -> computation G B e w m n.
Proof.
  intros Hc Hm Hn Hl Hr HR. eapply closed_replace; [apply (proj2 (computation_closure G B)),Hc| | |exact HR|exact Hm|exact Hn];
    eapply expand_full; eassumption.
Qed.

Theorem fresh_beta_sound G B a u tv tc g M A :
  supported_c (heap G u) (subst_cm tv tc g (trc (tsubstV M A))) ->
  computation G B (diagonal G a) (identity G u)
    (subst_cm tv tc g (trc (tsubstV M A))) (subst_cm tv tc g (trc (tsubstV M A))) ->
  computation G B (diagonal G a) (identity G u)
    (subst_cm tv tc g (trc (TAppV (TLamV M) A))) (subst_cm tv tc g (trc (tsubstV M A))).
Proof.
  intros Hs H. eapply expand_full; [apply fresh_beta_tested,Hs| |exact H]. intros s _. apply obs_refl.
Qed.

Print Assumptions fresh_beta_sound.
