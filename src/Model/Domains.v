(* Two facts about the relations of the model, used by the model of the logic.
   1. The relation of a type only looks at the domains of its two PERs. Restricting every
      relation of an environment to the domains of its sides (restrict) changes nothing on
      the domains:  ⟦A⟧ρ v w ⟺ ⟦A⟧(restrict ρ) v w  when v and w are in the domains.
      The logic's relations respect the two PERs but may relate values outside them; the
      model's satisfy vsat. Each kind becomes the other after restriction, so this is what
      lets the logic's ∀R : Rel Y Z range over the same relations as the model's ∀X.
   2. A closed relation is closed under reduction as well as anti-reduction, on the domains. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export SemSubst.

(* ---------- Restriction to the domains ---------- *)

Definition vrestr (P Q : VPER) (R : vrel) : vrel := fun v w => P v v /\ Q w w /\ R v w.
Definition crestr (P Q : CPER) (R : crel) : crel := fun c d => P c c /\ Q d d /\ R c d.

Definition restrict (ρ : REnv) : REnv :=
  mkREnv (envL ρ) (envR ρ)
    (fun n => vrestr (perVar (envL ρ) n) (perVar (envR ρ) n) (relVar ρ n))
    (fun n => crestr (perCVar (envL ρ) n) (perCVar (envR ρ) n) (relCVar ρ n)).

Lemma vsat_restr P Q R : vsat P Q R -> vsat P Q (vrestr P Q R).
Proof.
  intros [Hl Hr]. split.
  - intros v v' w H1 (H2 & H3 & H4). split; [exact (vdom_l _ _ _ H1) | split; [exact H3 | exact (Hl _ _ _ H1 H4)]].
  - intros v w w' (H2 & H3 & H4) H1. split; [exact H2 | split; [exact (vdom_r _ _ _ H1) | exact (Hr _ _ _ H4 H1)]].
Qed.

Lemma csat_restr P Q R : csat P Q R -> csat P Q (crestr P Q R).
Proof.
  intros [Hl Hr]. split.
  - intros c c' d H1 (H2 & H3 & H4). split; [exact (cdom_l _ _ _ H1) | split; [exact H3 | exact (Hl _ _ _ H1 H4)]].
  - intros c d d' (H2 & H3 & H4) H1. split; [exact H2 | split; [exact (cdom_r _ _ _ H1) | exact (Hr _ _ _ H4 H1)]].
Qed.

Lemma closedR_restr (P Q : CPER) R : closedR P Q R -> closedR P Q (crestr P Q R).
Proof.
  intros HC c d Hc Hd HT. split; [exact Hc | split; [exact Hd |]].
  apply HC; [exact Hc | exact Hd |]. revert HT. apply TTr_mono. intros c' d' (_ & _ & H). exact H.
Qed.

Lemma wf_restrict ρ : wf ρ -> wf (restrict ρ).
Proof.
  intros [HV HC]. split; [intros n; apply vsat_restr, HV |].
  intros n. destruct (HC n) as [H1 H2]. split; [apply csat_restr, H1 | apply closedR_restr, H2].
Qed.

Lemma restrict_resp ρ σ : req ρ σ -> req (restrict ρ) (restrict σ).
Proof.
  intros ([L1 L2] & [R1 R2] & E1 & E2). split; [split; assumption |]. split; [split; assumption |]. split.
  - intros n v w. cbn. unfold vrestr.
    split; intros (H1 & H2 & H3); (split; [| split]);
      first [apply (L1 n v v) | apply (R1 n w w) | apply (E1 n v w)]; assumption.
  - intros n c d. cbn. unfold crestr.
    split; intros (H1 & H2 & H3); (split; [| split]);
      first [apply (L2 n c c) | apply (R2 n d d) | apply (E2 n c d)]; assumption.
Qed.

(* restricting twice is restricting once; restriction commutes with binding a variable *)
Lemma restrict_extV P Q R ρ :
  req (restrict (restrict ρ ,ᵛ (P, Q, R))) (restrict (ρ ,ᵛ (P, Q, R))).
Proof.
  split; [apply peq_refl |]. split; [apply peq_refl |]. split.
  - intros [|n] v w; cbn; unfold vrestr; tauto.
  - intros n c d; cbn; unfold crestr; tauto.
Qed.

Lemma restrict_extC P Q R ρ :
  req (restrict (restrict ρ ,ᶜ (P, Q, R))) (restrict (ρ ,ᶜ (P, Q, R))).
Proof.
  split; [apply peq_refl |]. split; [apply peq_refl |]. split.
  - intros n v w; cbn; unfold vrestr; tauto.
  - intros [|n] c d; cbn; unfold crestr; tauto.
Qed.

(* the domain of ∀X at P is the domain of the body at X ↦ P *)
Lemma allV_dom B η P c : ⟦ TAllV B ⟧ᶜᵖ η c c -> ⟦ B ⟧ᶜᵖ (extPerV P η) c c.
Proof.
  intros H. pose proof (H P P P (vsat_per P)) as H3.
  apply (relC_resp _ _ _ (extV_diag P η)), (relC_diag (denC B)) in H3. exact H3.
Qed.

Lemma allC_dom B η P c : ⟦ TAllC B ⟧ᶜᵖ η c c -> ⟦ B ⟧ᶜᵖ (extPerC P η) c c.
Proof.
  intros H. pose proof (H P P P (csat_per P) (closedR_per P)) as H3.
  apply (relC_resp _ _ _ (extC_diag P η)), (relC_diag (denC B)) in H3. exact H3.
Qed.

Theorem den_restrict :
  (forall A ρ v w, ⟦ A ⟧ᵛᵖ (envL ρ) v v -> ⟦ A ⟧ᵛᵖ (envR ρ) w w ->
     (⟦ A ⟧ᵛ ρ v w <-> ⟦ A ⟧ᵛ (restrict ρ) v w)) /\
  (forall B ρ c d, ⟦ B ⟧ᶜᵖ (envL ρ) c c -> ⟦ B ⟧ᶜᵖ (envR ρ) d d ->
     (⟦ B ⟧ᶜ ρ c d <-> ⟦ B ⟧ᶜ (restrict ρ) c d)).
Proof.
  apply vty_cty_ind; intros; cbn in *; try reflexivity.
  - (* X *) unfold vrestr. tauto.
  - (* × *)
    destruct H1 as (p1 & p2 & p1' & p2' & Ep & Ep' & Hp1 & Hp2).
    destruct H2 as (q1 & q2 & q1' & q2' & Eq & Eq' & Hq1 & Hq2). subst.
    injection Ep' as <- <-. injection Eq' as <- <-.
    split; intros (a1 & a2 & b1 & b2 & Ea & Eb & K1 & K2);
      injection Ea as <- <-; injection Eb as <- <-;
      exists p1, p2, q1, q2; repeat split;
      first [apply (H _ _ _ Hp1 Hq1) | apply (H0 _ _ _ Hp2 Hq2)]; assumption.
  - (* U *)
    destruct H0 as (e1 & e1' & Ee & Ee' & He). destruct H1 as (f1 & f1' & Ef & Ef' & Hf). subst.
    injection Ee' as <-. injection Ef' as <-.
    split; intros (a & b & Ea & Eb & K); injection Ea as <-; injection Eb as <-;
      exists e1, f1; repeat split; apply (H _ _ _ He Hf); assumption.
  - (* X̲ *) unfold crestr. tauto.
  - (* → *)
    unfold arrR. split; intros Hf u u' Hu Hu' Hr.
    + apply (H0 _ _ _ (H1 u u Hu Hu Hu) (H2 u' u' Hu' Hu' Hu')).
      apply Hf; [exact Hu | exact Hu' |]. apply (H _ _ _ Hu Hu'), Hr.
    + apply (H0 _ _ _ (H1 u u Hu Hu Hu) (H2 u' u' Hu' Hu' Hu')).
      apply Hf; [exact Hu | exact Hu' |]. apply (H _ _ _ Hu Hu'), Hr.
  - (* ∀X *)
    assert (K : forall P Q R, ⟦ c ⟧ᶜ (ρ ,ᵛ (P, Q, R)) c0 d <-> ⟦ c ⟧ᶜ (restrict ρ ,ᵛ (P, Q, R)) c0 d).
    { intros P Q R.
      assert (HcL : ⟦ c ⟧ᶜᵖ (envL (ρ ,ᵛ (P, Q, R))) c0 c0) by exact (allV_dom c _ P c0 H0).
      assert (HdR : ⟦ c ⟧ᶜᵖ (envR (ρ ,ᵛ (P, Q, R))) d d) by exact (allV_dom c _ Q d H1).
      rewrite (H _ _ _ HcL HdR), (H (restrict ρ ,ᵛ (P, Q, R)) c0 d HcL HdR).
      apply (relC_resp (denC c)), req_sym, restrict_extV. }
    split; intros Hf P Q R HR; apply K, Hf, HR.
  - (* ∀X̲ *)
    assert (K : forall P Q R, ⟦ c ⟧ᶜ (ρ ,ᶜ (P, Q, R)) c0 d <-> ⟦ c ⟧ᶜ (restrict ρ ,ᶜ (P, Q, R)) c0 d).
    { intros P Q R.
      assert (HcL : ⟦ c ⟧ᶜᵖ (envL (ρ ,ᶜ (P, Q, R))) c0 c0) by exact (allC_dom c _ P c0 H0).
      assert (HdR : ⟦ c ⟧ᶜᵖ (envR (ρ ,ᶜ (P, Q, R))) d d) by exact (allC_dom c _ Q d H1).
      rewrite (H _ _ _ HcL HdR), (H (restrict ρ ,ᶜ (P, Q, R)) c0 d HcL HdR).
      apply (relC_resp (denC c)), req_sym, restrict_extC. }
    split; intros Hf P Q R HR HC; apply K, Hf; assumption.
Qed.

(* ---------- Closure under reduction ---------- *)

Lemma TTr_red P Q S M N M' N' : M ⤳* N -> M' ⤳* N' -> TTr P Q S M M' -> TTr P Q S N N'.
Proof.
  intros H H' HM k k' Hk s T HT.
  rewrite <- (usteps_obsEq k _ _ H s T HT), <- (usteps_obsEq k' _ _ H' s T HT).
  apply HM, HT. exact Hk.
Qed.

Lemma closedR_red P Q S M N M' N' :
  closedR P Q S -> P N N -> Q N' N' -> M ⤳* N -> M' ⤳* N' -> S M M' -> S N N'.
Proof.
  intros HC HN HN' H H' HM. apply HC; [assumption | assumption |].
  eapply TTr_red; [eassumption | eassumption | apply TTr_incl, HM].
Qed.

Lemma per_red (P : CPER) M N M' N' : M ⤳* N -> M' ⤳* N' -> P M M' -> P N N'.
Proof.
  intros H H' HM. apply cper_closed. intros k k' Hk s T HT.
  rewrite <- (usteps_obsEq k _ _ H s T HT), <- (usteps_obsEq k' _ _ H' s T HT).
  exact (Hk _ _ HM s T HT).
Qed.

(* the relation of a computation type, on its domains, is invariant under reduction *)
Lemma rc_red B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> ⟦ B ⟧ᶜᵖ (envL ρ) M M -> ⟦ B ⟧ᶜᵖ (envR ρ) M' M' ->
  ⟦ B ⟧ᶜ ρ M M' -> ⟦ B ⟧ᶜ ρ N N'.
Proof.
  intros Hρ H H' HM HM'. apply (closedR_red _ _ _ M N M' N' (relC_closed _ ρ Hρ)); try assumption;
    eapply per_red; eassumption.
Qed.
