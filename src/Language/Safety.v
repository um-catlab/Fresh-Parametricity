(* Type safety for ℓ and L_OSum: substitution, preservation, progress.
   Consequence: a well-typed closed program of type Obs halts with a boolean, raises ℧,
   or diverges, and diverges exactly when it does neither. *)

From Stdlib Require Import List PeanoNat Bool.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export Typing OpSem.
Import ListNotations.

(* ---------- L types are closed under substitution ---------- *)

Definition plS (τv : nat -> vty) (τc : nat -> cty) : Prop :=
  (forall n, (τv n) ∈ᵛ L) /\ (forall n, (τc n) ∈ᶜ L).

Lemma plS_upV τv τc : plS τv τc -> plS (up_vty_vty τv) (up_vty_cty τc).
Proof.
  intros [Hv Hc]. cbn [okV okC] in *. unfold up_vty_vty, up_vty_cty, funcomp.
  split; [intros [|n]; cbn; [reflexivity |] | intros n]; cbn [okV okC]; rewrite ?(proj1 pl_ren), ?(proj2 pl_ren); auto.
Qed.

Lemma plS_upC τv τc : plS τv τc -> plS (up_cty_vty τv) (up_cty_cty τc).
Proof.
  intros [Hv Hc]. cbn [okV okC] in *. unfold up_cty_vty, up_cty_cty, funcomp.
  split; [intros n | intros [|n]; cbn; [reflexivity |]]; cbn [okV okC]; rewrite ?(proj1 pl_ren), ?(proj2 pl_ren); auto.
Qed.

Lemma pl_subst :
  (forall A τv τc, plS τv τc -> A ∈ᵛ L -> (subst_vty τv τc A) ∈ᵛ L) /\
  (forall B τv τc, plS τv τc -> B ∈ᶜ L -> (subst_cty τv τc B) ∈ᶜ L).
Proof.
  apply vty_cty_ind; cbn; intros; cbn [okV okC] in *; try discriminate; try reflexivity.
  - apply (proj1 H).
  - apply andb_true_iff in H2 as [? ?]. apply andb_true_iff; auto.
  - auto.
  - apply (proj2 H).
  - apply andb_true_iff in H2 as [? ?]. apply andb_true_iff; auto.
  - apply H; [apply plS_upV |]; assumption.
  - apply H; [apply plS_upC |]; assumption.
Qed.

Definition okS (ℓ : lang) (τv : nat -> vty) (τc : nat -> cty) : Prop :=
  match ℓ with L => plS τv τc | L_OSum => True end.

Lemma okV_subst ℓ A τv τc : okS ℓ τv τc -> A ∈ᵛ ℓ -> (subst_vty τv τc A) ∈ᵛ ℓ.
Proof. destruct ℓ; cbn; [apply (proj1 pl_subst) | auto]. Qed.

Lemma okC_subst ℓ B τv τc : okS ℓ τv τc -> B ∈ᶜ ℓ -> (subst_cty τv τc B) ∈ᶜ ℓ.
Proof. destruct ℓ; cbn; [apply (proj2 pl_subst) | auto]. Qed.

Lemma okS_upV ℓ τv τc : okS ℓ τv τc -> okS ℓ (up_vty_vty τv) (up_vty_cty τc).
Proof. destruct ℓ; [apply plS_upV | auto]. Qed.

Lemma okS_upC ℓ τv τc : okS ℓ τv τc -> okS ℓ (up_cty_vty τv) (up_cty_cty τc).
Proof. destruct ℓ; [apply plS_upC | auto]. Qed.

(* ---------- Substitution lemmas on types ---------- *)

Lemma subst_vinst τv τc B A :
  subst_cty τv τc (vinst B A) = vinst (subst_cty (up_vty_vty τv) (up_vty_cty τc) B) (subst_vty τv τc A).
Proof.
  unfold vinst. rewrite !substSubst_cty. apply ext_cty.
  - intros [|x]; [reflexivity |]. cbn. unfold funcomp.
    rewrite renSubst_vty. symmetry. apply idSubst_vty; reflexivity.
  - intros x. cbn. unfold up_vty_cty, funcomp.
    rewrite renSubst_cty. symmetry. apply idSubst_cty; reflexivity.
Qed.

Lemma subst_cinst τv τc B B' :
  subst_cty τv τc (cinst B B') = cinst (subst_cty (up_cty_vty τv) (up_cty_cty τc) B) (subst_cty τv τc B').
Proof.
  unfold cinst. rewrite !substSubst_cty. apply ext_cty.
  - intros x. cbn. unfold up_cty_vty, funcomp.
    rewrite renSubst_vty. symmetry. apply idSubst_vty; reflexivity.
  - intros [|x]; [reflexivity |]. cbn. unfold funcomp.
    rewrite renSubst_cty. symmetry. apply idSubst_cty; reflexivity.
Qed.

Lemma subst_shiftV τv τc A :
  subst_vty (up_vty_vty τv) (up_vty_cty τc) (ren_vty shift id A) = ren_vty shift id (subst_vty τv τc A).
Proof. rewrite renSubst_vty, substRen_vty. apply ext_vty; reflexivity. Qed.

Lemma subst_shiftC τv τc A :
  subst_vty (up_cty_vty τv) (up_cty_cty τc) (ren_vty id shift A) = ren_vty id shift (subst_vty τv τc A).
Proof. rewrite renSubst_vty, substRen_vty. apply ext_vty; reflexivity. Qed.

(* under a term binder the type substitutions are unchanged *)
Lemma subst_cm_upvl τv τc σ M :
  subst_cm (up_vl_vty τv) (up_vl_cty τc) σ M = subst_cm τv τc σ M.
Proof. apply ext_cm; intros; unfold up_vl_vty, up_vl_cty, funcomp; try apply rinstId'_vty; try apply rinstId'_cty; reflexivity. Qed.

Lemma subst_id_vty A : subst_vty var_vty var_cty A = A.
Proof. apply idSubst_vty; reflexivity. Qed.

(* ---------- Weakening helpers ---------- *)

Lemma map_ren_id Σ : map (ren_vty id id) Σ = Σ.
Proof. rewrite (map_ext _ id); [apply map_id | apply rinstId'_vty]. Qed.

Lemma typed_wk ℓ Σ Δ V A A0 :
  ℓ ∣ Σ ∣ Δ ⊢v V : A -> ℓ ∣ Σ ∣ A0 :: Δ ⊢v ren_vl id id shift V : A.
Proof.
  intros H. pose proof (proj1 (typed_ren ℓ) _ _ _ _ H id id shift (A0 :: Δ)) as H'.
  rewrite map_ren_id, rinstId'_vty in H'. apply H'. intros x. cbn.
  destruct (nth_error Δ x); cbn; [rewrite rinstId'_vty |]; reflexivity.
Qed.

Lemma typed_shiftV ℓ Σ Δ V A :
  ℓ ∣ Σ ∣ Δ ⊢v V : A -> ℓ ∣ shiftV Σ ∣ shiftV Δ ⊢v ren_vl shift id id V : ren_vty shift id A.
Proof.
  intros H. apply (proj1 (typed_ren ℓ) _ _ _ _ H). intros x. unfold shiftV. rewrite nth_error_map. reflexivity.
Qed.

Lemma typed_shiftC ℓ Σ Δ V A :
  ℓ ∣ Σ ∣ Δ ⊢v V : A -> ℓ ∣ shiftC Σ ∣ shiftC Δ ⊢v ren_vl id shift id V : ren_vty id shift A.
Proof.
  intros H. apply (proj1 (typed_ren ℓ) _ _ _ _ H). intros x. unfold shiftC. rewrite nth_error_map. reflexivity.
Qed.

(* ---------- Substitution preserves typing ---------- *)

Definition subst_ok (ℓ : lang) (τv : nat -> vty) (τc : nat -> cty) (σ : nat -> vl)
  (Σ' : list vty) (Γ Δ : list vty) : Prop :=
  forall x A, nth_error Γ x = Some A -> ℓ ∣ Σ' ∣ Δ ⊢v σ x : subst_vty τv τc A.

Lemma subst_ok_cons ℓ τv τc σ Σ' Γ Δ A :
  subst_ok ℓ τv τc σ Σ' Γ Δ ->
  subst_ok ℓ τv τc (up_vl_vl σ) Σ' (A :: Γ) (subst_vty τv τc A :: Δ).
Proof.
  intros H [|x] B Hx; cbn in Hx.
  - injection Hx as <-. constructor. reflexivity.
  - unfold up_vl_vl, funcomp. cbn. apply typed_wk, H, Hx.
Qed.

Lemma subst_ok_shiftV ℓ τv τc σ Σ' Γ Δ :
  subst_ok ℓ τv τc σ Σ' Γ Δ ->
  subst_ok ℓ (up_vty_vty τv) (up_vty_cty τc) (up_vty_vl σ) (shiftV Σ') (shiftV Γ) (shiftV Δ).
Proof.
  intros H x B Hx. unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [B0|] eqn:E; [injection Hx as <- | discriminate].
  rewrite subst_shiftV. unfold up_vty_vl, funcomp. apply typed_shiftV, H, E.
Qed.

Lemma subst_ok_shiftC ℓ τv τc σ Σ' Γ Δ :
  subst_ok ℓ τv τc σ Σ' Γ Δ ->
  subst_ok ℓ (up_cty_vty τv) (up_cty_cty τc) (up_cty_vl σ) (shiftC Σ') (shiftC Γ) (shiftC Δ).
Proof.
  intros H x B Hx. unfold shiftC in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [B0|] eqn:E; [injection Hx as <- | discriminate].
  rewrite subst_shiftC. unfold up_cty_vl, funcomp. apply typed_shiftC, H, E.
Qed.

Lemma map_subst_shiftV τv τc Σ :
  map (subst_vty (up_vty_vty τv) (up_vty_cty τc)) (shiftV Σ) = shiftV (map (subst_vty τv τc) Σ).
Proof. unfold shiftV. rewrite !map_map. apply map_ext. apply subst_shiftV. Qed.

Lemma map_subst_shiftC τv τc Σ :
  map (subst_vty (up_cty_vty τv) (up_cty_cty τc)) (shiftC Σ) = shiftC (map (subst_vty τv τc) Σ).
Proof. unfold shiftC. rewrite !map_map. apply map_ext. apply subst_shiftC. Qed.

Lemma typed_subst ℓ :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> forall τv τc σ Δ, okS ℓ τv τc ->
     subst_ok ℓ τv τc σ (map (subst_vty τv τc) Σ) Γ Δ ->
     ℓ ∣ map (subst_vty τv τc) Σ ∣ Δ ⊢v subst_vl τv τc σ V : subst_vty τv τc A) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> forall τv τc σ Δ, okS ℓ τv τc ->
     subst_ok ℓ τv τc σ (map (subst_vty τv τc) Σ) Γ Δ ->
     ℓ ∣ map (subst_vty τv τc) Σ ∣ Δ ⊢c subst_cm τv τc σ M : subst_cty τv τc B).
Proof.
  apply typed_ind; intros; cbn; rewrite ?subst_cm_upvl.
  - apply H0, e.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - constructor; [assumption |]. rewrite nth_error_map, e0. reflexivity.
  - constructor. auto.
  - constructor; [apply okV_subst; assumption |]. apply H; [assumption |]. apply subst_ok_cons, H1.
  - econstructor; eauto.
  - constructor. rewrite <- map_subst_shiftV. apply H; [apply okS_upV, H0 |].
    rewrite map_subst_shiftV. apply subst_ok_shiftV, H1.
  - rewrite subst_vinst. constructor; [apply okV_subst; assumption |]. auto.
  - constructor. rewrite <- map_subst_shiftC. apply H; [apply okS_upC, H0 |].
    rewrite map_subst_shiftC. apply subst_ok_shiftC, H1.
  - rewrite subst_cinst. constructor; [apply okC_subst; assumption |]. auto.
  - constructor; auto.
  - apply (T_RecProd _ _ _ _ _ (subst_vty τv τc A) (subst_vty τv τc A')); [apply H; assumption |].
    apply H0; [assumption |]. apply subst_ok_cons, subst_ok_cons, H2.
  - constructor. auto.
  - constructor. apply okC_subst; assumption.
  - constructor; [apply okC_subst; assumption |]. apply H; [assumption |].
    apply (subst_ok_cons _ _ _ _ _ _ _ (TU B)), H1.
  - constructor; [assumption |]. apply H; [assumption |].
    apply (subst_ok_cons _ _ _ _ _ _ _ (TCase A)), H1.
  - econstructor; [assumption | eauto | eauto | | eauto].
    apply H1; [assumption |]. apply subst_ok_cons; assumption.
Qed.

(* ---------- The substitutions the semantics performs ---------- *)

Lemma subst_id_cty B : subst_cty var_vty var_cty B = B.
Proof. apply idSubst_cty; reflexivity. Qed.

Lemma map_subst_id Σ : map (subst_vty var_vty var_cty) Σ = Σ.
Proof. rewrite (map_ext _ id); [apply map_id | apply subst_id_vty]. Qed.

Lemma okS_id ℓ : okS ℓ var_vty var_cty.
Proof. destruct ℓ; [split; reflexivity | exact I]. Qed.

Lemma typed_vsubst1 ℓ Σ Γ A M B V :
  ℓ ∣ Σ ∣ A :: Γ ⊢c M : B -> ℓ ∣ Σ ∣ Γ ⊢v V : A -> ℓ ∣ Σ ∣ Γ ⊢c vsubst1 M V : B.
Proof.
  intros HM HV. pose proof (proj2 (typed_subst ℓ) _ _ _ _ HM var_vty var_cty (scons V var_vl) Γ (okS_id ℓ)) as H.
  rewrite map_subst_id, subst_id_cty in H. apply H.
  intros [|x] A0 Hx; cbn in Hx; rewrite subst_id_vty; [injection Hx as <-; exact HV | constructor; exact Hx].
Qed.

Lemma typed_vsubst2 ℓ Σ Γ A A' M B V W :
  ℓ ∣ Σ ∣ A' :: A :: Γ ⊢c M : B -> ℓ ∣ Σ ∣ Γ ⊢v V : A -> ℓ ∣ Σ ∣ Γ ⊢v W : A' ->
  ℓ ∣ Σ ∣ Γ ⊢c vsubst2 M V W : B.
Proof.
  intros HM HV HW.
  pose proof (proj2 (typed_subst ℓ) _ _ _ _ HM var_vty var_cty (scons W (scons V var_vl)) Γ (okS_id ℓ)) as H.
  rewrite map_subst_id, subst_id_cty in H. apply H.
  intros [|[|x]] A0 Hx; cbn in Hx; rewrite subst_id_vty;
    [injection Hx as <-; exact HW | injection Hx as <-; exact HV | constructor; exact Hx].
Qed.

Lemma okS_instV ℓ A : A ∈ᵛ ℓ -> okS ℓ (scons A var_vty) var_cty.
Proof. destruct ℓ; [intros H; split; [intros [|n]; [exact H | reflexivity] | reflexivity] | auto]. Qed.

Lemma okS_instC ℓ B : B ∈ᶜ ℓ -> okS ℓ var_vty (scons B var_cty).
Proof. destruct ℓ; [intros H; split; [reflexivity | intros [|n]; [exact H | reflexivity]] | auto]. Qed.

Lemma typed_tsubstV ℓ Σ Γ M B A :
  ℓ ∣ shiftV Σ ∣ shiftV Γ ⊢c M : B -> A ∈ᵛ ℓ -> ℓ ∣ Σ ∣ Γ ⊢c tsubstV M A : vinst B A.
Proof.
  intros HM HA.
  assert (E : forall C, subst_vty (scons A var_vty) var_cty (ren_vty shift id C) = C).
  { intros C. rewrite renSubst_vty. apply idSubst_vty; reflexivity. }
  pose proof (proj2 (typed_subst ℓ) _ _ _ _ HM (scons A var_vty) var_cty var_vl Γ (okS_instV ℓ A HA)) as H.
  assert (ES : map (subst_vty (scons A var_vty) var_cty) (shiftV Σ) = Σ).
  { unfold shiftV. rewrite map_map, (map_ext _ id); [apply map_id | intros; apply E]. }
  rewrite ES in H. apply H.
  intros x C Hx. unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) eqn:Ex; [injection Hx as <- | discriminate]. rewrite E. constructor. exact Ex.
Qed.

Lemma typed_tsubstC ℓ Σ Γ M B B' :
  ℓ ∣ shiftC Σ ∣ shiftC Γ ⊢c M : B -> B' ∈ᶜ ℓ -> ℓ ∣ Σ ∣ Γ ⊢c tsubstC M B' : cinst B B'.
Proof.
  intros HM HB.
  assert (E : forall C, subst_vty var_vty (scons B' var_cty) (ren_vty id shift C) = C).
  { intros C. rewrite renSubst_vty. apply idSubst_vty; reflexivity. }
  pose proof (proj2 (typed_subst ℓ) _ _ _ _ HM var_vty (scons B' var_cty) var_vl Γ (okS_instC ℓ B' HB)) as H.
  assert (ES : map (subst_vty var_vty (scons B' var_cty)) (shiftC Σ) = Σ).
  { unfold shiftC. rewrite map_map, (map_ext _ id); [apply map_id | intros; apply E]. }
  rewrite ES in H. apply H.
  intros x C Hx. unfold shiftC in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) eqn:Ex; [injection Hx as <- | discriminate]. rewrite E. constructor. exact Ex.
Qed.

(* ---------- Allocation only extends Σ ---------- *)

Lemma typed_store ℓ :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> forall Σ0, ℓ ∣ Σ ++ Σ0 ∣ Γ ⊢v V : A) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> forall Σ0, ℓ ∣ Σ ++ Σ0 ∣ Γ ⊢c M : B).
Proof.
  apply typed_ind; intros; try (econstructor; eauto; fail).
  - constructor; [assumption |]. rewrite nth_error_app1; [assumption |].
    apply nth_error_Some. congruence.
  - constructor. unfold shiftV in *. rewrite map_app. apply H.
  - constructor. unfold shiftC in *. rewrite map_app. apply H.
Qed.

Lemma step_store Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> exists Σ0, Σ' = Σ ++ Σ0.
Proof.
  induction 1; try (exists []; rewrite app_nil_r; reflexivity); eauto.
Qed.

(* ---------- Preservation ---------- *)

Lemma okC_arr ℓ A B : (TArr A B) ∈ᶜ ℓ -> B ∈ᶜ ℓ.
Proof. destruct ℓ; cbn; [intros H; apply andb_true_iff in H; tauto | auto]. Qed.

Ltac inv_typed :=
  repeat match goal with
  | H : _ ∣ _ ∣ _ ⊢v VThunk _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢v VPair _ _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢v VInj _ _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢v VCase _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c Lam _ _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c TLamV _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c TLamC _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c Err : _ |- _ => inversion H; subst; clear H
  end.

Theorem preservation ℓ Σ M Σ' M' :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> forall Γ B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> ℓ ∣ Σ' ∣ Γ ⊢c M' : B.
Proof.
  induction 1; intros Γ B0 HT.
  - inversion HT; subst. inv_typed. assumption.
  - inversion HT; subst. inv_typed. eapply typed_vsubst1; eassumption.
  - inversion HT; subst. inv_typed. apply typed_tsubstV; assumption.
  - inversion HT; subst. inv_typed. apply typed_tsubstC; assumption.
  - inversion HT; subst. assumption.
  - inversion HT; subst. assumption.
  - inversion HT; subst. inv_typed. eapply typed_vsubst2; eassumption.
  - eapply typed_vsubst1; [| constructor; exact HT]. inversion HT; subst. assumption.
  - inversion HT; subst. eapply typed_vsubst1.
    + apply (proj2 (typed_store _)). eassumption.
    + constructor; [reflexivity |]. rewrite nth_error_app2, PeanoNat.Nat.sub_diag; reflexivity.
  - inversion HT; subst. inv_typed.
    match goal with H1 : nth_error ?S ?n = Some ?A, H2 : nth_error ?S ?n = Some ?A' |- _ =>
      assert (A = A') by congruence; subst end.
    eapply typed_vsubst1; eassumption.
  - inversion HT; subst. assumption.
  - inversion HT; subst. destruct (step_store _ _ _ _ H) as [Σ0 ->].
    econstructor; [apply IHstep; eassumption | apply (proj1 (typed_store ℓ)); eassumption].
  - inversion HT; subst. constructor; [assumption | apply IHstep; assumption].
  - inversion HT; subst. constructor; [assumption | apply IHstep; assumption].
  - inversion HT; subst. inv_typed. constructor. eapply okC_arr; eassumption.
  - inversion HT; subst. inv_typed. constructor. apply okC_subst; [apply okS_instV |]; assumption.
  - inversion HT; subst. inv_typed. constructor. apply okC_subst; [apply okS_instC |]; assumption.
Qed.

(* ---------- Progress ---------- *)

Inductive terminal : cm -> Prop :=
| Te_Lam A M : terminal (Lam A M)
| Te_TLamV M : terminal (TLamV M)
| Te_TLamC M : terminal (TLamC M)
| Te_Halt V :  terminal (Halt V)
| Te_Err :     terminal Err.

Ltac no_var := match goal with H : nth_error [] ?n = Some _ |- _ => destruct n; discriminate end.

Lemma canon_bool ℓ Σ V : ℓ ∣ Σ ∣ [] ⊢v V : TBool -> V = VTru \/ V = VFls.
Proof. intros H. inversion H; subst; auto; no_var. Qed.

Lemma canon_U ℓ Σ V B : ℓ ∣ Σ ∣ [] ⊢v V : TU B -> exists M, V = VThunk M.
Proof. intros H. inversion H; subst; eauto; no_var. Qed.

Lemma canon_prod ℓ Σ V A A' : ℓ ∣ Σ ∣ [] ⊢v V : TProd A A' -> exists V1 V2, V = VPair V1 V2.
Proof. intros H. inversion H; subst; eauto; no_var. Qed.

Lemma canon_case ℓ Σ V A : ℓ ∣ Σ ∣ [] ⊢v V : TCase A -> exists n, V = VCase n.
Proof. intros H. inversion H; subst; eauto; no_var. Qed.

Lemma canon_osum ℓ Σ V : ℓ ∣ Σ ∣ [] ⊢v V : TOSum -> exists n W, V = VInj (VCase n) W.
Proof.
  intros H. inversion H; subst; [no_var |].
  match goal with Hs : _ ∣ _ ∣ [] ⊢v _ : TCase _ |- _ => destruct (canon_case _ _ _ _ Hs) as [n ->] end.
  eauto.
Qed.

Theorem progress ℓ Σ M B :
  ℓ ∣ Σ ∣ [] ⊢c M : B -> terminal M \/ exists Σ' M', ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩.
Proof.
  remember [] as Γ. intros H. revert HeqΓ.
  induction H; intros HΓ; subst;
    repeat match goal with IH : [] = [] -> _ |- _ => specialize (IH eq_refl) end;
    try (left; constructor; fail); right;
    (* a stuck head is a typed terminal: rule out the ill-typed ones, step the rest *)
    repeat match goal with
    | IH : terminal ?M \/ _, HM : _ ∣ _ ∣ _ ⊢c ?M : _ |- _ =>
        destruct IH as [Ht | [? [? ?]]];
        [inversion Ht; subst; try (inversion HM; fail) | eexists _, _; constructor; eassumption]
    | Hv : _ ∣ _ ∣ [] ⊢v ?V : TU _ |- _ => destruct (canon_U _ _ _ _ Hv) as [? ->]; clear Hv
    | Hv : _ ∣ _ ∣ [] ⊢v ?V : TBool |- _ => destruct (canon_bool _ _ _ Hv) as [-> | ->]; clear Hv
    | Hv : _ ∣ _ ∣ [] ⊢v ?V : TProd _ _ |- _ => destruct (canon_prod _ _ _ _ _ Hv) as [? [? ->]]; clear Hv
    | Hv : _ ∣ _ ∣ [] ⊢v ?V : TOSum |- _ => destruct (canon_osum _ _ _ Hv) as [? [? ->]]; clear Hv
    | Hv : _ ∣ _ ∣ [] ⊢v ?V : TCase _ |- _ => destruct (canon_case _ _ _ _ Hv) as [? ->]; clear Hv
    end;
    try (eexists _, _; constructor; fail).
  (* rec_OSum: compare the two names *)
  match goal with |- exists _ _, ⟨_ ∣ RecOSum (VCase ?n) (VInj (VCase ?m) _) _ _⟩ ↦ ⟨_ ∣ _⟩ =>
    destruct (PeanoNat.Nat.eq_dec n m) as [-> | Hne]; eexists _, _; [apply S_Match | apply S_NoMatch, Hne] end.
Qed.

(* ---------- Outcomes of closed programs of type Obs ---------- *)

Lemma steps_typed ℓ Σ M Σ' M' :
  ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> forall B, ℓ ∣ Σ ∣ [] ⊢c M : B -> ℓ ∣ Σ' ∣ [] ⊢c M' : B.
Proof. induction 1; intros B0 HT; [exact HT | eapply IHsteps, preservation; eassumption]. Qed.

Lemma terminal_obs ℓ Σ M : ℓ ∣ Σ ∣ [] ⊢c M : TObs -> terminal M -> (exists b, M = Halt b) \/ M = Err.
Proof. intros H Ht. inversion Ht; subst; try (inversion H; fail); eauto. Qed.

(* a well-typed program of type Obs diverges exactly when it neither halts nor raises ℧ *)
Theorem diverges_iff ℓ P :
  ℓ ∣ [] ∣ [] ⊢c P : TObs -> diverges P <-> (forall b, ~ halts P b) /\ ~ errs P.
Proof.
  intros HP. split.
  - intros Hd. split.
    + intros b [Σ Hs]. destruct (Hd _ _ Hs) as [Σ'' [M'' Hst]]. inversion Hst.
    + intros [Σ Hs]. destruct (Hd _ _ Hs) as [Σ'' [M'' Hst]]. inversion Hst.
  - intros [Hh He] Σ M' Hs. pose proof (steps_typed _ _ _ _ _ Hs _ HP) as HM.
    destruct (progress _ _ _ _ HM) as [Ht | Hst]; [| exact Hst].
    exfalso. destruct (terminal_obs _ _ _ HM Ht) as [[b ->] | ->].
    + exact (Hh b (ex_intro _ Σ Hs)).
    + exact (He (ex_intro _ Σ Hs)).
Qed.

(* ---------- L terms have L types ---------- *)

(* an L term in a context of L types has an L type *)
Lemma typed_pl :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> Forall (fun A => A ∈ᵛ L) Γ -> A ∈ᵛ L) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> Forall (fun A => A ∈ᵛ L) Γ -> B ∈ᶜ L).
Proof.
  apply typed_ind; intros; try discriminate; cbn in *; auto.
  - rewrite Forall_forall in H. apply H. eapply nth_error_In. exact e.
  - apply Bool.andb_true_iff. auto.
  - apply Bool.andb_true_iff. split; [exact o | apply H; constructor; auto].
  - apply H in H1. apply Bool.andb_true_iff in H1 as [_ ?]. exact H1.
  - apply H. unfold shiftV. apply Forall_map. eapply Forall_impl; [| exact H0].
    intros A HA. exact (okV_ren L A shift id HA).
  - exact (okC_subst L B _ _ (okS_instV L A o) (H H0)).
  - apply H. unfold shiftC. apply Forall_map. eapply Forall_impl; [| exact H0].
    intros A HA. exact (okV_ren L A id shift HA).
  - exact (okC_subst L B _ _ (okS_instC L B' o) (H H0)).
  - pose proof (H H1) as HP. apply Bool.andb_true_iff in HP as [? ?]. apply H0. auto.
Qed.


(* an L term is an L_OSum term *)
Lemma typed_L_OSum :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> L_OSum ∣ Σ ∣ Γ ⊢v V : A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> L_OSum ∣ Σ ∣ Γ ⊢c M : B).
Proof. apply typed_ind; intros; try discriminate; econstructor; eauto; exact I. Qed.
