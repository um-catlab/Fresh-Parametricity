(* Adequacy: L ▷ R closed at type Obs implies L and R have the same outcome, and
   L ▷ R open and typed at the same type implies L ≅ R. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Export Step.
Import ListNotations.

(* ---------- Many steps ---------- *)

Lemma left_run ΣL L ΣL1 L1 : ⟨ΣL ∣ L⟩ ↦* ⟨ΣL1 ∣ L1⟩ ->
  forall πl ΣI n R κ ΣR, crel πl (length ΣL) ΣI [] n L R κ -> inv πl ΣI (length ΣL) (length ΣR) ->
  exists ΣR1 R1 πl1 ΣI1 m, ⟨ΣR ∣ R⟩ ↦* ⟨ΣR1 ∣ R1⟩ /\ crel πl1 (length ΣL1) ΣI1 [] m L1 R1 κ.
Proof.
  induction 1; intros πl ΣI n R κ ΣR HR Hi.
  - exists ΣR, R, πl, ΣI, n. split; [constructor | exact HR].
  - destruct (step_sim _ _ _ _ _ _ _ _ _ _ HR H Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR [He [Hi' HM]]]]]]]]].
    + apply (IHsteps _ _ _ _ _ ΣR HM). eapply inv_grow; [exact Hi | exact (step_len _ _ _ _ H)].
    + destruct (IHsteps _ _ _ _ _ _ HM Hi') as (ΣR1 & R1 & πl1 & ΣI1 & m1 & Hr & H1).
      exists ΣR1, R1, πl1, ΣI1, m1. split; [econstructor; eassumption | exact H1].
Qed.

Definition final (T : cm) : Prop := (exists b, T = Halt b) \/ T = Err.

Lemma final_inv πl nL ΣI n L R κ : crel πl nL ΣI [] n L R κ -> final L -> R = L.
Proof.
  intros H [[b ->] | ->]; [eapply halt_inv | eapply err_inv]; eauto.
Qed.

Lemma final_nostep Σ T Σ' T' : final T -> ~ ⟨Σ ∣ T⟩ ↦ ⟨Σ' ∣ T'⟩.
Proof. intros [[b ->] | ->] H; inversion H. Qed.

Lemma left_final ΣL L ΣL1 T : ⟨ΣL ∣ L⟩ ↦* ⟨ΣL1 ∣ T⟩ -> final T ->
  forall πl ΣI n R κ ΣR, crel πl (length ΣL) ΣI [] n L R κ -> inv πl ΣI (length ΣL) (length ΣR) ->
  exists ΣR1, ⟨ΣR ∣ R⟩ ↦* ⟨ΣR1 ∣ T⟩.
Proof.
  intros Hr Hf πl ΣI n R κ ΣR HR Hi.
  destruct (left_run _ _ _ _ Hr _ _ _ _ _ _ HR Hi) as (ΣR1 & R1 & πl1 & ΣI1 & m & Hr' & H1).
  rewrite (final_inv _ _ _ _ _ _ _ H1 Hf) in Hr'. eauto.
Qed.

Lemma right_final ΣR R ΣR1 T : ⟨ΣR ∣ R⟩ ↦* ⟨ΣR1 ∣ T⟩ -> final T ->
  forall n πl ΣI L κ ΣL, crel πl (length ΣL) ΣI [] n L R κ -> inv πl ΣI (length ΣL) (length ΣR) ->
  L_OSum ∣ ΣL ∣ [] ⊢c L : TObs ->
  exists ΣL1, ⟨ΣL ∣ L⟩ ↦* ⟨ΣL1 ∣ T⟩.
Proof.
  induction 1 as [ΣR R | ΣR R ΣR2 R2 ΣR3 R3 HsR Hr IH]; intros Hf n;
    induction n as [n IHn] using (well_founded_induction Wf_nat.lt_wf); intros πl ΣI L κ ΣL HR Hi HT.
  - destruct (progress _ _ _ _ HT) as [Ht | (ΣL' & L' & Hs)].
    + assert (Hf' : final L) by (destruct (terminal_obs _ _ _ HT Ht) as [[b ->] | ->]; [left; eauto | right; auto]).
      rewrite (final_inv _ _ _ _ _ _ _ HR Hf'). exists ΣL. constructor.
    + destruct (step_sim _ _ _ _ _ _ _ _ _ _ HR Hs Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR [He [Hi' HM]]]]]]]]].
      * destruct (IHn m Hm _ _ _ _ _ HM (inv_grow _ _ _ _ _ Hi (step_len _ _ _ _ Hs)) (preservation _ _ _ _ _ Hs _ _ HT))
          as [ΣL1 Hr1].
        exists ΣL1. econstructor; eassumption.
      * exfalso. exact (final_nostep _ _ _ _ Hf HsR).
  - destruct (progress _ _ _ _ HT) as [Ht | (ΣL' & L' & Hs)].
    + assert (Hf' : final L) by (destruct (terminal_obs _ _ _ HT Ht) as [[b ->] | ->]; [left; eauto | right; auto]).
      rewrite (final_inv _ _ _ _ _ _ _ HR Hf') in HsR. exfalso. exact (final_nostep _ _ _ _ Hf' HsR).
    + destruct (step_sim _ _ _ _ _ _ _ _ _ _ HR Hs Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR' [He [Hi' HM]]]]]]]]].
      * destruct (IHn m Hm _ _ _ _ _ HM (inv_grow _ _ _ _ _ Hi (step_len _ _ _ _ Hs)) (preservation _ _ _ _ _ Hs _ _ HT))
          as [ΣL1 Hr1].
        exists ΣL1. econstructor; eassumption.
      * destruct (step_det _ _ _ _ HsR _ _ HsR') as [<- <-].
        destruct (IH Hf m _ _ _ _ _ HM Hi' (preservation _ _ _ _ _ Hs _ _ HT)) as [ΣL1 Hr1].
        exists ΣL1. econstructor; eassumption.
Qed.

Lemma inv_nil : inv [] [] 0 0.
Proof. repeat split; constructor. Qed.

Theorem adequacy_closed n L R κ :
  L_OSum ∣ [] ∣ [] ⊢c L : TObs -> crel [] 0 [] [] n L R κ -> same_outcome L R.
Proof.
  intros HT HR. split; [intros b; split | split].
  - intros [Σ Hr]. exact (left_final _ _ _ _ Hr (or_introl (ex_intro _ b eq_refl)) _ _ _ _ _ [] HR inv_nil).
  - intros [Σ Hr]. exact (right_final _ _ _ _ Hr (or_introl (ex_intro _ b eq_refl)) n _ _ _ _ [] HR inv_nil HT).
  - intros [Σ Hr]. exact (left_final _ _ _ _ Hr (or_intror eq_refl) _ _ _ _ _ [] HR inv_nil).
  - intros [Σ Hr]. exact (right_final _ _ _ _ Hr (or_intror eq_refl) n _ _ _ _ [] HR inv_nil HT).
Qed.

(* ---------- Reflexivity and congruence ---------- *)

Definition envI (Γ : list vty) : list entry := map (fun A => Live (imdV A)) Γ.

Lemma envI_shiftV Γ : envI (shiftV Γ) = shiftEV (envI Γ).
Proof.
  unfold envI, shiftV, shiftEV. rewrite !map_map. apply map_ext. intros A. cbn.
  unfold imdV. rewrite (proj1 (mode_ren _ _)). reflexivity.
Qed.

Lemma envI_shiftC Γ : envI (shiftC Γ) = shiftEC (envI Γ).
Proof.
  unfold envI, shiftC, shiftEC. rewrite !map_map. apply map_ext. intros A. cbn.
  unfold imdV. rewrite (proj1 (mode_ren _ _)). reflexivity.
Qed.

Lemma nth_envI Γ x A : nth_error Γ x = Some A -> nth_error (envI Γ) x = Some (Live (imdV A)).
Proof. intros H. unfold envI. now rewrite nth_error_map, H. Qed.

Lemma rel_refl ℓ :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> Σ = [] -> vrel [] 0 [] (envI Γ) 0 V V (imdV A)) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> Σ = [] -> exists n, crel [] 0 [] (envI Γ) n M M (imdC B)).
Proof.
  apply typed_ind; intros; subst; cbn [imdV imdC modeV modeC] in *.
  - constructor. now apply nth_envI.
  - constructor.
  - constructor.
  - econstructor; eauto.
  - destruct (H eq_refl) as [n Hn]. econstructor; eauto.
  - econstructor; [apply H | apply H0]; reflexivity.
  - destruct n; discriminate.
  - eexists. constructor. auto.
  - destruct (H eq_refl) as [n Hn]. eexists. econstructor. exact Hn.
  - destruct (H eq_refl) as [n Hn]. eexists. econstructor; [exact Hn | auto].
  - destruct (H eq_refl) as [n Hn]. eexists. econstructor. rewrite <- envI_shiftV. exact Hn.
  - destruct (H eq_refl) as [n Hn]. eexists. fold (imdC (vinst B A)). unfold imdC. rewrite mode_vinst.
    eapply R_TAppV. exact Hn.
  - destruct (H eq_refl) as [n Hn]. eexists. econstructor. rewrite <- envI_shiftC. exact Hn.
  - destruct (H eq_refl) as [n Hn]. eexists. fold (imdC (cinst B B')). unfold imdC. rewrite mode_cinst.
    eapply R_TAppC. exact Hn.
  - destruct (H0 eq_refl) as [n1 Hn1]. destruct (H1 eq_refl) as [n2 Hn2]. eexists. econstructor; eauto.
  - destruct (H0 eq_refl) as [n Hn]. eexists. econstructor; [eauto | exact Hn].
  - eexists. econstructor. auto.
  - eexists. constructor.
  - destruct (H eq_refl) as [n Hn]. eexists. econstructor. exact Hn.
  - destruct (H eq_refl) as [n Hn]. eexists. econstructor. exact Hn.
  - destruct (H1 eq_refl) as [n1 H1']. destruct (H2 eq_refl) as [n2 H2']. eexists.
    econstructor; [apply H | apply H0 | exact H1' | exact H2']; reflexivity.
Qed.

Lemma rel_plug ℓ Γ B M R n : crel [] 0 [] (envI Γ) n M R (imdC B) ->
  (forall C Γ' B', ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> exists m, crel [] 0 [] (envI Γ') m (cplug C M) (cplug C R) (imdC B')) /\
  (forall C Γ' A', ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' -> exists b, vrel [] 0 [] (envI Γ') b (vplug C M) (vplug C R) (imdV A')).
Proof.
  intros HMR.
  pose proof (fun Γ V A H => proj1 (rel_refl ℓ) [] Γ V A H eq_refl) as RV.
  pose proof (fun Γ M B H => proj2 (rel_refl ℓ) [] Γ M B H eq_refl) as RC.
  apply ctx_typed_ind; intros; cbn [cplug vplug] in *;
    repeat match goal with
           | H : exists _, _ |- _ => destruct H
           | H : ℓ ∣ [] ∣ _ ⊢c _ : _ |- _ => apply RC in H; destruct H
           | H : ℓ ∣ [] ∣ _ ⊢v _ : _ |- _ => apply RV in H
           end;
    cbn [imdV imdC modeV modeC] in *.
  all: try (eexists; econstructor; eauto; fail).
  - eexists. econstructor. rewrite <- envI_shiftV. eassumption.
  - eexists. fold (imdC (vinst B' A)). unfold imdC. rewrite mode_vinst. eapply R_TAppV. eassumption.
  - eexists. econstructor. rewrite <- envI_shiftC. eassumption.
  - eexists. fold (imdC (cinst B' B1)). unfold imdC. rewrite mode_cinst. eapply R_TAppC. eassumption.
  - eexists. eapply R_New with (ι := imdV A). eassumption.
Qed.

Theorem adequacy Γ L R B n :
  L_OSum ∣ [] ∣ Γ ⊢c L : B -> L_OSum ∣ [] ∣ Γ ⊢c R : B ->
  crel [] 0 [] (envI Γ) n L R (imdC B) -> ctx_equiv L_OSum Γ L R B.
Proof.
  intros HL HR H. split; [exact HL | split; [exact HR |]]. intros C HC.
  destruct (proj1 (rel_plug L_OSum _ _ _ _ _ H) _ _ _ HC) as [m Hm].
  eapply adequacy_closed; [exact (proj1 (plug_typed _ _ _ _ HL) _ _ _ HC) | exact Hm].
Qed.
