(* The interpretation of L types commutes with renaming and substitution:
     ⟦A⟨ξ⟩⟧ρ = ⟦A⟧(ρ ∘ ξ)        ⟦A[τ]⟧ρ = ⟦A⟧(X ↦ ⟦τ X⟧ρ)
   in particular ⟦B̲[A/X]⟧ρ = ⟦B̲⟧(ρ, X ↦ ⟦A⟧ρ). Equalities are pointwise iff. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export Model.
From Revive.FreshParam.Language Require Import Typing.

(* ---------- PERs from relations at the identity ---------- *)

Lemma perV_via A A' η η' : vrel_iff (relV A (diag η)) (relV A' (diag η')) -> vrel_iff (perV A η) (perV A' η').
Proof. intros E x y. rewrite <- (relV_diag A η x y), <- (relV_diag A' η' x y). apply E. Qed.

Lemma perC_via B B' η η' : crel_iff (relC B (diag η)) (relC B' (diag η')) -> crel_iff (perC B η) (perC B' η').
Proof. intros E x y. rewrite <- (relC_diag B η x y), <- (relC_diag B' η' x y). apply E. Qed.

(* ---------- Renaming ---------- *)

Definition ren_PEnv (ξv ξc : nat -> nat) (η : PEnv) : PEnv :=
  mkPEnv (fun n => perVar η (ξv n)) (fun n => perCVar η (ξc n)).
Definition ren_REnv (ξv ξc : nat -> nat) (ρ : REnv) : REnv :=
  mkREnv (ren_PEnv ξv ξc (envL ρ)) (ren_PEnv ξv ξc (envR ρ)) (fun n => relVar ρ (ξv n)) (fun n => relCVar ρ (ξc n)).

Lemma ren_REnv_diag ξv ξc η : req (ren_REnv ξv ξc (diag η)) (diag (ren_PEnv ξv ξc η)).
Proof. repeat split; auto. Qed.

Lemma ren_REnv_upV ξv ξc P Q R ρ :
  req (ren_REnv (up_ren ξv) ξc (ρ ,ᵛ (P, Q, R))) (ren_REnv ξv ξc ρ ,ᵛ (P, Q, R)).
Proof. repeat split; destruct n; cbn; auto. Qed.

Lemma ren_REnv_upC ξv ξc P Q R ρ :
  req (ren_REnv ξv (up_ren ξc) (ρ ,ᶜ (P, Q, R))) (ren_REnv ξv ξc ρ ,ᶜ (P, Q, R)).
Proof. repeat split; destruct n; cbn; auto. Qed.

Lemma ren_REnv_resp ξv ξc ρ σ : req ρ σ -> req (ren_REnv ξv ξc ρ) (ren_REnv ξv ξc σ).
Proof.
  intros ([L1 L2] & [R1 R2] & E1 & E2). repeat split;
    first [apply L1 | apply L2 | apply R1 | apply R2 | apply E1 | apply E2].
Qed.

Lemma den_ren :
  (forall A ξv ξc ρ, vrel_iff (⟦ ren_vty ξv ξc A ⟧ᵛ ρ) (⟦ A ⟧ᵛ (ren_REnv ξv ξc ρ))) /\
  (forall B ξv ξc ρ, crel_iff (⟦ ren_cty ξv ξc B ⟧ᶜ ρ) (⟦ B ⟧ᶜ (ren_REnv ξv ξc ρ))).
Proof.
  apply vty_cty_ind; intros; cbn; unfold_ups; try (intros ? ?; reflexivity).
  - apply pR_iff; auto.
  - apply uR_iff; auto.
  - (* → *)
    assert (EPL : vrel_iff (⟦ ren_vty ξv ξc v ⟧ᵛᵖ (envL ρ)) (⟦ v ⟧ᵛᵖ (ren_PEnv ξv ξc (envL ρ))))
      by (apply perV_via; intros x y; rewrite (H _ _ _ x y); apply (relV_resp _ _ _ (ren_REnv_diag _ _ _))).
    assert (EPR : vrel_iff (⟦ ren_vty ξv ξc v ⟧ᵛᵖ (envR ρ)) (⟦ v ⟧ᵛᵖ (ren_PEnv ξv ξc (envR ρ))))
      by (apply perV_via; intros x y; rewrite (H _ _ _ x y); apply (relV_resp _ _ _ (ren_REnv_diag _ _ _))).
    apply arrR_iff; auto.
  - (* ∀X *)
    intros x y. split; intros Hx P Q R HR.
    + apply (relC_resp _ _ _ (ren_REnv_upV ξv ξc P Q R ρ)). apply H, Hx, HR.
    + apply H. apply (relC_resp _ _ _ (req_sym _ _ (ren_REnv_upV ξv ξc P Q R ρ))). apply Hx, HR.
  - (* ∀X̲ *)
    intros x y. split; intros Hx P Q R HR HC.
    + apply (relC_resp _ _ _ (ren_REnv_upC ξv ξc P Q R ρ)). apply H, Hx; assumption.
    + apply H. apply (relC_resp _ _ _ (req_sym _ _ (ren_REnv_upC ξv ξc P Q R ρ))). apply Hx; assumption.
Qed.

Lemma den_ren_perV A ξv ξc η : vrel_iff (⟦ ren_vty ξv ξc A ⟧ᵛᵖ η) (⟦ A ⟧ᵛᵖ (ren_PEnv ξv ξc η)).
Proof. apply perV_via. intros x y. rewrite (proj1 den_ren _ _ _ _ x y). apply (relV_resp _ _ _ (ren_REnv_diag _ _ _)). Qed.

Lemma den_ren_perC B ξv ξc η : crel_iff (⟦ ren_cty ξv ξc B ⟧ᶜᵖ η) (⟦ B ⟧ᶜᵖ (ren_PEnv ξv ξc η)).
Proof. apply perC_via. intros x y. rewrite (proj2 den_ren _ _ _ _ x y). apply (relC_resp _ _ _ (ren_REnv_diag _ _ _)). Qed.

(* skipping a freshly bound variable gets the old environment back *)
Lemma ren_PEnv_shiftV P η : peq (ren_PEnv shift id (extPerV P η)) η.
Proof. split; intros n x y; reflexivity. Qed.
Lemma ren_PEnv_shiftC P η : peq (ren_PEnv id shift (extPerC P η)) η.
Proof. split; intros n x y; reflexivity. Qed.
Lemma ren_REnv_shiftV P Q R ρ : req (ren_REnv shift id (ρ ,ᵛ (P, Q, R))) ρ.
Proof. repeat split; auto. Qed.
Lemma ren_REnv_shiftC P Q R ρ : req (ren_REnv id shift (ρ ,ᶜ (P, Q, R))) ρ.
Proof. repeat split; auto. Qed.

(* ---------- Substitution ---------- *)

Definition subst_PEnv (τv : nat -> vty) (τc : nat -> cty) (η : PEnv) : PEnv :=
  mkPEnv (fun n => ⟦ τv n ⟧ᵛᵖ η) (fun n => ⟦ τc n ⟧ᶜᵖ η).
Definition subst_REnv (τv : nat -> vty) (τc : nat -> cty) (ρ : REnv) : REnv :=
  mkREnv (subst_PEnv τv τc (envL ρ)) (subst_PEnv τv τc (envR ρ))
       (fun n => ⟦ τv n ⟧ᵛ ρ) (fun n => ⟦ τc n ⟧ᶜ ρ).

Lemma subst_REnv_diag τv τc η : req (subst_REnv τv τc (diag η)) (diag (subst_PEnv τv τc η)).
Proof.
  repeat split; cbn; intros H; try exact H;
    first [exact (proj1 (relV_diag _ _ _ _) H) | exact (proj2 (relV_diag _ _ _ _) H)
          | exact (proj1 (relC_diag _ _ _ _) H) | exact (proj2 (relC_diag _ _ _ _) H)].
Qed.

(* types shifted past a new value type variable ignore it *)
Lemma shiftV_P A P η : vrel_iff (⟦ ren_vty shift id A ⟧ᵛᵖ (extPerV P η)) (⟦ A ⟧ᵛᵖ η).
Proof. intros x y. rewrite (den_ren_perV A shift id _ x y). apply (perV_resp _ _ _ (ren_PEnv_shiftV _ _)). Qed.
Lemma shiftV_PC B P η : crel_iff (⟦ ren_cty shift id B ⟧ᶜᵖ (extPerV P η)) (⟦ B ⟧ᶜᵖ η).
Proof. intros x y. rewrite (den_ren_perC B shift id _ x y). apply (perC_resp _ _ _ (ren_PEnv_shiftV _ _)). Qed.
Lemma shiftV_R A P Q R ρ : vrel_iff (⟦ ren_vty shift id A ⟧ᵛ (ρ ,ᵛ (P, Q, R))) (⟦ A ⟧ᵛ ρ).
Proof. intros x y. rewrite (proj1 den_ren A shift id _ x y). apply (relV_resp _ _ _ (ren_REnv_shiftV _ _ _ _)). Qed.
Lemma shiftV_RC B P Q R ρ : crel_iff (⟦ ren_cty shift id B ⟧ᶜ (ρ ,ᵛ (P, Q, R))) (⟦ B ⟧ᶜ ρ).
Proof. intros x y. rewrite (proj2 den_ren B shift id _ x y). apply (relC_resp _ _ _ (ren_REnv_shiftV _ _ _ _)). Qed.

(* and past a new computation type variable *)
Lemma shiftC_P A P η : vrel_iff (⟦ ren_vty id shift A ⟧ᵛᵖ (extPerC P η)) (⟦ A ⟧ᵛᵖ η).
Proof. intros x y. rewrite (den_ren_perV A id shift _ x y). apply (perV_resp _ _ _ (ren_PEnv_shiftC _ _)). Qed.
Lemma shiftC_PC B P η : crel_iff (⟦ ren_cty id shift B ⟧ᶜᵖ (extPerC P η)) (⟦ B ⟧ᶜᵖ η).
Proof. intros x y. rewrite (den_ren_perC B id shift _ x y). apply (perC_resp _ _ _ (ren_PEnv_shiftC _ _)). Qed.
Lemma shiftC_R A P Q R ρ : vrel_iff (⟦ ren_vty id shift A ⟧ᵛ (ρ ,ᶜ (P, Q, R))) (⟦ A ⟧ᵛ ρ).
Proof. intros x y. rewrite (proj1 den_ren A id shift _ x y). apply (relV_resp _ _ _ (ren_REnv_shiftC _ _ _ _)). Qed.
Lemma shiftC_RC B P Q R ρ : crel_iff (⟦ ren_cty id shift B ⟧ᶜ (ρ ,ᶜ (P, Q, R))) (⟦ B ⟧ᶜ ρ).
Proof. intros x y. rewrite (proj2 den_ren B id shift _ x y). apply (relC_resp _ _ _ (ren_REnv_shiftC _ _ _ _)). Qed.

Ltac shift_close H :=
  first [ exact (proj1 (shiftV_P _ _ _ _ _) H) | exact (proj2 (shiftV_P _ _ _ _ _) H)
        | exact (proj1 (shiftV_PC _ _ _ _ _) H) | exact (proj2 (shiftV_PC _ _ _ _ _) H)
        | exact (proj1 (shiftV_R _ _ _ _ _ _ _) H) | exact (proj2 (shiftV_R _ _ _ _ _ _ _) H)
        | exact (proj1 (shiftV_RC _ _ _ _ _ _ _) H) | exact (proj2 (shiftV_RC _ _ _ _ _ _ _) H)
        | exact (proj1 (shiftC_P _ _ _ _ _) H) | exact (proj2 (shiftC_P _ _ _ _ _) H)
        | exact (proj1 (shiftC_PC _ _ _ _ _) H) | exact (proj2 (shiftC_PC _ _ _ _ _) H)
        | exact (proj1 (shiftC_R _ _ _ _ _ _ _) H) | exact (proj2 (shiftC_R _ _ _ _ _ _ _) H)
        | exact (proj1 (shiftC_RC _ _ _ _ _ _ _) H) | exact (proj2 (shiftC_RC _ _ _ _ _ _ _) H) ].

Lemma subst_REnv_upV τv τc P Q R ρ :
  req (subst_REnv (up_vty_vty τv) (up_vty_cty τc) (ρ ,ᵛ (P, Q, R))) (subst_REnv τv τc ρ ,ᵛ (P, Q, R)).
Proof.
  unfold up_vty_vty, up_vty_cty, funcomp. repeat split; destruct n; cbn; intros H; try exact H; shift_close H.
Qed.

Lemma subst_REnv_upC τv τc P Q R ρ :
  req (subst_REnv (up_cty_vty τv) (up_cty_cty τc) (ρ ,ᶜ (P, Q, R))) (subst_REnv τv τc ρ ,ᶜ (P, Q, R)).
Proof.
  unfold up_cty_vty, up_cty_cty, funcomp. repeat split; destruct n; cbn; intros H; try exact H; shift_close H.
Qed.

Lemma den_subst :
  (forall A τv τc ρ, vrel_iff (⟦ subst_vty τv τc A ⟧ᵛ ρ) (⟦ A ⟧ᵛ (subst_REnv τv τc ρ))) /\
  (forall B τv τc ρ, crel_iff (⟦ subst_cty τv τc B ⟧ᶜ ρ) (⟦ B ⟧ᶜ (subst_REnv τv τc ρ))).
Proof.
  apply vty_cty_ind; intros; cbn; try (intros ? ?; reflexivity).
  - apply pR_iff; auto.
  - apply uR_iff; auto.
  - assert (EPL : vrel_iff (⟦ subst_vty τv τc v ⟧ᵛᵖ (envL ρ)) (⟦ v ⟧ᵛᵖ (subst_PEnv τv τc (envL ρ))))
      by (apply perV_via; intros x y; rewrite (H _ _ _ x y); apply (relV_resp _ _ _ (subst_REnv_diag _ _ _))).
    assert (EPR : vrel_iff (⟦ subst_vty τv τc v ⟧ᵛᵖ (envR ρ)) (⟦ v ⟧ᵛᵖ (subst_PEnv τv τc (envR ρ))))
      by (apply perV_via; intros x y; rewrite (H _ _ _ x y); apply (relV_resp _ _ _ (subst_REnv_diag _ _ _))).
    apply arrR_iff; auto.
  - intros x y. split; intros Hx P Q R HR.
    + apply (relC_resp _ _ _ (subst_REnv_upV τv τc P Q R ρ)). apply H, Hx, HR.
    + apply H. apply (relC_resp _ _ _ (req_sym _ _ (subst_REnv_upV τv τc P Q R ρ))). apply Hx, HR.
  - intros x y. split; intros Hx P Q R HR HC.
    + apply (relC_resp _ _ _ (subst_REnv_upC τv τc P Q R ρ)). apply H, Hx; assumption.
    + apply H. apply (relC_resp _ _ _ (req_sym _ _ (subst_REnv_upC τv τc P Q R ρ))). apply Hx; assumption.
Qed.

(* ---------- Instantiation ---------- *)

Definition extA (A : vty) (ρ : REnv) : REnv :=
  ρ ,ᵛ (⟦ A ⟧ᵛᵖ (envL ρ), ⟦ A ⟧ᵛᵖ (envR ρ), ⟦ A ⟧ᵛ ρ).
Definition extB (B : cty) (ρ : REnv) : REnv :=
  ρ ,ᶜ (⟦ B ⟧ᶜᵖ (envL ρ), ⟦ B ⟧ᶜᵖ (envR ρ), ⟦ B ⟧ᶜ ρ).

Theorem den_vinst B A ρ : crel_iff (⟦ vinst B A ⟧ᶜ ρ) (⟦ B ⟧ᶜ (extA A ρ)).
Proof.
  intros x y. unfold vinst. rewrite (proj2 den_subst B _ _ ρ x y). apply relC_resp.
  repeat split; destruct n; cbn; intros H; exact H.
Qed.

Theorem den_cinst B B' ρ : crel_iff (⟦ cinst B B' ⟧ᶜ ρ) (⟦ B ⟧ᶜ (extB B' ρ)).
Proof.
  intros x y. unfold cinst. rewrite (proj2 den_subst B _ _ ρ x y). apply relC_resp.
  repeat split; destruct n; cbn; intros H; exact H.
Qed.
