(* The interpretation of PL types commutes with renaming and substitution:
     ⟦A⟨ξ⟩⟧ρ = ⟦A⟧(ρ ∘ ξ)        ⟦A[τ]⟧ρ = ⟦A⟧(X ↦ ⟦τ X⟧ρ)
   in particular ⟦B̲[A/X]⟧ρ = ⟦B̲⟧(ρ, X ↦ ⟦A⟧ρ). Equalities are pointwise iff. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Model.
From Revive.FreshParam Require Import Typing.

(* ---------- Iff for the computation PERs of the type formers ---------- *)


Lemma tPV_via F G η η' : vrel_iff (tRV F (diag η)) (tRV G (diag η')) -> vrel_iff (tPV F η) (tPV G η').
Proof. intros E x y. rewrite <- (tRV_id F η x y), <- (tRV_id G η' x y). apply E. Qed.

Lemma tPC_via F G η η' : crel_iff (tRC F (diag η)) (tRC G (diag η')) -> crel_iff (tPC F η) (tPC G η').
Proof. intros E x y. rewrite <- (tRC_id F η x y), <- (tRC_id G η' x y). apply E. Qed.

(* ---------- Renaming ---------- *)

Definition penv_ren (ξv ξc : nat -> nat) (η : penv) : penv :=
  PEnv (fun n => pV η (ξv n)) (fun n => pC η (ξc n)).
Definition renv_ren (ξv ξc : nat -> nat) (ρ : renv) : renv :=
  REnv (penv_ren ξv ξc (eL ρ)) (penv_ren ξv ξc (eR ρ)) (fun n => rV ρ (ξv n)) (fun n => rC ρ (ξc n)).

Lemma renv_ren_diag ξv ξc η : req (renv_ren ξv ξc (diag η)) (diag (penv_ren ξv ξc η)).
Proof. repeat split; auto. Qed.

Lemma renv_ren_up_V ξv ξc P Q R ρ :
  req (renv_ren (up_ren ξv) ξc (rconsV P Q R ρ)) (rconsV P Q R (renv_ren ξv ξc ρ)).
Proof. repeat split; destruct n; cbn; auto. Qed.

Lemma renv_ren_up_C ξv ξc P Q R ρ :
  req (renv_ren ξv (up_ren ξc) (rconsC P Q R ρ)) (rconsC P Q R (renv_ren ξv ξc ρ)).
Proof. repeat split; destruct n; cbn; auto. Qed.

Lemma renv_ren_eq ξv ξc ρ σ : req ρ σ -> req (renv_ren ξv ξc ρ) (renv_ren ξv ξc σ).
Proof.
  intros ([L1 L2] & [R1 R2] & E1 & E2). repeat split;
    first [apply L1 | apply L2 | apply R1 | apply R2 | apply E1 | apply E2].
Qed.

Lemma sem_ren :
  (forall A ξv ξc ρ, vrel_iff (tRV (semV (ren_vty ξv ξc A)) ρ) (tRV (semV A) (renv_ren ξv ξc ρ))) /\
  (forall B ξv ξc ρ, crel_iff (tRC (semC (ren_cty ξv ξc B)) ρ) (tRC (semC B) (renv_ren ξv ξc ρ))).
Proof.
  apply vty_cty_ind; intros; cbn; unfold_ups; try (intros ? ?; reflexivity).
  - apply pR_iff; auto.
  - apply uR_iff; auto.
  - (* → *)
    assert (EPL : vrel_iff (tPV (semV (ren_vty ξv ξc v)) (eL ρ)) (tPV (semV v) (penv_ren ξv ξc (eL ρ))))
      by (apply tPV_via; intros x y; rewrite (H _ _ _ x y); apply (tRV_ext _ _ _ (renv_ren_diag _ _ _))).
    assert (EPR : vrel_iff (tPV (semV (ren_vty ξv ξc v)) (eR ρ)) (tPV (semV v) (penv_ren ξv ξc (eR ρ))))
      by (apply tPV_via; intros x y; rewrite (H _ _ _ x y); apply (tRV_ext _ _ _ (renv_ren_diag _ _ _))).
    apply arrR_iff; auto.
  - (* ∀X *)
    intros x y. split; intros Hx P Q R HR.
    + apply (tRC_ext _ _ _ (renv_ren_up_V ξv ξc P Q R ρ)). apply H, Hx, HR.
    + apply H. apply (tRC_ext _ _ _ (req_sym _ _ (renv_ren_up_V ξv ξc P Q R ρ))). apply Hx, HR.
  - (* ∀X̲ *)
    intros x y. split; intros Hx P Q R HR HC.
    + apply (tRC_ext _ _ _ (renv_ren_up_C ξv ξc P Q R ρ)). apply H, Hx; assumption.
    + apply H. apply (tRC_ext _ _ _ (req_sym _ _ (renv_ren_up_C ξv ξc P Q R ρ))). apply Hx; assumption.
Qed.

Lemma sem_renP_V A ξv ξc η : vrel_iff (tPV (semV (ren_vty ξv ξc A)) η) (tPV (semV A) (penv_ren ξv ξc η)).
Proof. apply tPV_via. intros x y. rewrite (proj1 sem_ren _ _ _ _ x y). apply (tRV_ext _ _ _ (renv_ren_diag _ _ _)). Qed.

Lemma sem_renP_C B ξv ξc η : crel_iff (tPC (semC (ren_cty ξv ξc B)) η) (tPC (semC B) (penv_ren ξv ξc η)).
Proof. apply tPC_via. intros x y. rewrite (proj2 sem_ren _ _ _ _ x y). apply (tRC_ext _ _ _ (renv_ren_diag _ _ _)). Qed.

(* skipping a freshly bound variable gets the old environment back *)
Lemma penv_ren_shiftV P η : peq (penv_ren shift id (pconsV P η)) η.
Proof. split; intros n x y; reflexivity. Qed.
Lemma penv_ren_shiftC P η : peq (penv_ren id shift (pconsC P η)) η.
Proof. split; intros n x y; reflexivity. Qed.
Lemma renv_ren_shiftV P Q R ρ : req (renv_ren shift id (rconsV P Q R ρ)) ρ.
Proof. repeat split; auto. Qed.
Lemma renv_ren_shiftC P Q R ρ : req (renv_ren id shift (rconsC P Q R ρ)) ρ.
Proof. repeat split; auto. Qed.

(* ---------- Substitution ---------- *)

Definition penv_subst (τv : nat -> vty) (τc : nat -> cty) (η : penv) : penv :=
  PEnv (fun n => tPV (semV (τv n)) η) (fun n => tPC (semC (τc n)) η).
Definition renv_subst (τv : nat -> vty) (τc : nat -> cty) (ρ : renv) : renv :=
  REnv (penv_subst τv τc (eL ρ)) (penv_subst τv τc (eR ρ))
       (fun n => tRV (semV (τv n)) ρ) (fun n => tRC (semC (τc n)) ρ).

Lemma renv_subst_diag τv τc η : req (renv_subst τv τc (diag η)) (diag (penv_subst τv τc η)).
Proof.
  repeat split; cbn; intros H; try exact H;
    first [exact (proj1 (tRV_id _ _ _ _) H) | exact (proj2 (tRV_id _ _ _ _) H)
          | exact (proj1 (tRC_id _ _ _ _) H) | exact (proj2 (tRC_id _ _ _ _) H)].
Qed.

(* types shifted past a new value type variable ignore it *)
Lemma shiftV_P A P η : vrel_iff (tPV (semV (ren_vty shift id A)) (pconsV P η)) (tPV (semV A) η).
Proof. intros x y. rewrite (sem_renP_V A shift id _ x y). apply (tPV_ext _ _ _ (penv_ren_shiftV _ _)). Qed.
Lemma shiftV_PC B P η : crel_iff (tPC (semC (ren_cty shift id B)) (pconsV P η)) (tPC (semC B) η).
Proof. intros x y. rewrite (sem_renP_C B shift id _ x y). apply (tPC_ext _ _ _ (penv_ren_shiftV _ _)). Qed.
Lemma shiftV_R A P Q R ρ : vrel_iff (tRV (semV (ren_vty shift id A)) (rconsV P Q R ρ)) (tRV (semV A) ρ).
Proof. intros x y. rewrite (proj1 sem_ren A shift id _ x y). apply (tRV_ext _ _ _ (renv_ren_shiftV _ _ _ _)). Qed.
Lemma shiftV_RC B P Q R ρ : crel_iff (tRC (semC (ren_cty shift id B)) (rconsV P Q R ρ)) (tRC (semC B) ρ).
Proof. intros x y. rewrite (proj2 sem_ren B shift id _ x y). apply (tRC_ext _ _ _ (renv_ren_shiftV _ _ _ _)). Qed.

(* and past a new computation type variable *)
Lemma shiftC_P A P η : vrel_iff (tPV (semV (ren_vty id shift A)) (pconsC P η)) (tPV (semV A) η).
Proof. intros x y. rewrite (sem_renP_V A id shift _ x y). apply (tPV_ext _ _ _ (penv_ren_shiftC _ _)). Qed.
Lemma shiftC_PC B P η : crel_iff (tPC (semC (ren_cty id shift B)) (pconsC P η)) (tPC (semC B) η).
Proof. intros x y. rewrite (sem_renP_C B id shift _ x y). apply (tPC_ext _ _ _ (penv_ren_shiftC _ _)). Qed.
Lemma shiftC_R A P Q R ρ : vrel_iff (tRV (semV (ren_vty id shift A)) (rconsC P Q R ρ)) (tRV (semV A) ρ).
Proof. intros x y. rewrite (proj1 sem_ren A id shift _ x y). apply (tRV_ext _ _ _ (renv_ren_shiftC _ _ _ _)). Qed.
Lemma shiftC_RC B P Q R ρ : crel_iff (tRC (semC (ren_cty id shift B)) (rconsC P Q R ρ)) (tRC (semC B) ρ).
Proof. intros x y. rewrite (proj2 sem_ren B id shift _ x y). apply (tRC_ext _ _ _ (renv_ren_shiftC _ _ _ _)). Qed.

Ltac shift_close H :=
  first [ exact (proj1 (shiftV_P _ _ _ _ _) H) | exact (proj2 (shiftV_P _ _ _ _ _) H)
        | exact (proj1 (shiftV_PC _ _ _ _ _) H) | exact (proj2 (shiftV_PC _ _ _ _ _) H)
        | exact (proj1 (shiftV_R _ _ _ _ _ _ _) H) | exact (proj2 (shiftV_R _ _ _ _ _ _ _) H)
        | exact (proj1 (shiftV_RC _ _ _ _ _ _ _) H) | exact (proj2 (shiftV_RC _ _ _ _ _ _ _) H)
        | exact (proj1 (shiftC_P _ _ _ _ _) H) | exact (proj2 (shiftC_P _ _ _ _ _) H)
        | exact (proj1 (shiftC_PC _ _ _ _ _) H) | exact (proj2 (shiftC_PC _ _ _ _ _) H)
        | exact (proj1 (shiftC_R _ _ _ _ _ _ _) H) | exact (proj2 (shiftC_R _ _ _ _ _ _ _) H)
        | exact (proj1 (shiftC_RC _ _ _ _ _ _ _) H) | exact (proj2 (shiftC_RC _ _ _ _ _ _ _) H) ].

Lemma renv_subst_up_V τv τc P Q R ρ :
  req (renv_subst (up_vty_vty τv) (up_vty_cty τc) (rconsV P Q R ρ)) (rconsV P Q R (renv_subst τv τc ρ)).
Proof.
  unfold up_vty_vty, up_vty_cty, funcomp. repeat split; destruct n; cbn; intros H; try exact H; shift_close H.
Qed.

Lemma renv_subst_up_C τv τc P Q R ρ :
  req (renv_subst (up_cty_vty τv) (up_cty_cty τc) (rconsC P Q R ρ)) (rconsC P Q R (renv_subst τv τc ρ)).
Proof.
  unfold up_cty_vty, up_cty_cty, funcomp. repeat split; destruct n; cbn; intros H; try exact H; shift_close H.
Qed.

Lemma sem_subst :
  (forall A τv τc ρ, vrel_iff (tRV (semV (subst_vty τv τc A)) ρ) (tRV (semV A) (renv_subst τv τc ρ))) /\
  (forall B τv τc ρ, crel_iff (tRC (semC (subst_cty τv τc B)) ρ) (tRC (semC B) (renv_subst τv τc ρ))).
Proof.
  apply vty_cty_ind; intros; cbn; try (intros ? ?; reflexivity).
  - apply pR_iff; auto.
  - apply uR_iff; auto.
  - assert (EPL : vrel_iff (tPV (semV (subst_vty τv τc v)) (eL ρ)) (tPV (semV v) (penv_subst τv τc (eL ρ))))
      by (apply tPV_via; intros x y; rewrite (H _ _ _ x y); apply (tRV_ext _ _ _ (renv_subst_diag _ _ _))).
    assert (EPR : vrel_iff (tPV (semV (subst_vty τv τc v)) (eR ρ)) (tPV (semV v) (penv_subst τv τc (eR ρ))))
      by (apply tPV_via; intros x y; rewrite (H _ _ _ x y); apply (tRV_ext _ _ _ (renv_subst_diag _ _ _))).
    apply arrR_iff; auto.
  - intros x y. split; intros Hx P Q R HR.
    + apply (tRC_ext _ _ _ (renv_subst_up_V τv τc P Q R ρ)). apply H, Hx, HR.
    + apply H. apply (tRC_ext _ _ _ (req_sym _ _ (renv_subst_up_V τv τc P Q R ρ))). apply Hx, HR.
  - intros x y. split; intros Hx P Q R HR HC.
    + apply (tRC_ext _ _ _ (renv_subst_up_C τv τc P Q R ρ)). apply H, Hx; assumption.
    + apply H. apply (tRC_ext _ _ _ (req_sym _ _ (renv_subst_up_C τv τc P Q R ρ))). apply Hx; assumption.
Qed.

(* ---------- Instantiation ---------- *)

Definition rconsA (A : vty) (ρ : renv) : renv :=
  rconsV (tPV (semV A) (eL ρ)) (tPV (semV A) (eR ρ)) (tRV (semV A) ρ) ρ.
Definition rconsB (B : cty) (ρ : renv) : renv :=
  rconsC (tPC (semC B) (eL ρ)) (tPC (semC B) (eR ρ)) (tRC (semC B) ρ) ρ.

Theorem sem_vinst B A ρ : crel_iff (tRC (semC (vinst B A)) ρ) (tRC (semC B) (rconsA A ρ)).
Proof.
  intros x y. unfold vinst. rewrite (proj2 sem_subst B _ _ ρ x y). apply tRC_ext.
  repeat split; destruct n; cbn; intros H; exact H.
Qed.

Theorem sem_cinst B B' ρ : crel_iff (tRC (semC (cinst B B')) ρ) (tRC (semC B) (rconsB B' ρ)).
Proof.
  intros x y. unfold cinst. rewrite (proj2 sem_subst B _ _ ρ x y). apply tRC_ext.
  repeat split; destruct n; cbn; intros H; exact H.
Qed.
