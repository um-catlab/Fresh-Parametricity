(* Type safety for L_PL and L_FPL: substitution, preservation, progress.
   Consequence: a well-typed closed program of type Obs halts with a boolean, raises ℧,
   or diverges, and diverges exactly when it does neither. *)

From Stdlib Require Import List PeanoNat Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Typing OpSem.
Import ListNotations.

(* ---------- PL types are closed under substitution ---------- *)

Definition plS (τv : nat -> vty) (τc : nat -> cty) : Prop :=
  (forall n, plV (τv n) = true) /\ (forall n, plC (τc n) = true).

Lemma plS_upV τv τc : plS τv τc -> plS (up_vty_vty τv) (up_vty_cty τc).
Proof.
  intros [Hv Hc]. unfold up_vty_vty, up_vty_cty, funcomp.
  split; [intros [|n]; cbn; [reflexivity |] | intros n]; rewrite ?(proj1 pl_ren), ?(proj2 pl_ren); auto.
Qed.

Lemma plS_upC τv τc : plS τv τc -> plS (up_cty_vty τv) (up_cty_cty τc).
Proof.
  intros [Hv Hc]. unfold up_cty_vty, up_cty_cty, funcomp.
  split; [intros n | intros [|n]; cbn; [reflexivity |]]; rewrite ?(proj1 pl_ren), ?(proj2 pl_ren); auto.
Qed.

Lemma pl_subst :
  (forall A τv τc, plS τv τc -> plV A = true -> plV (subst_vty τv τc A) = true) /\
  (forall B τv τc, plS τv τc -> plC B = true -> plC (subst_cty τv τc B) = true).
Proof.
  apply vty_cty_ind; cbn; intros; try discriminate; try reflexivity.
  - apply (proj1 H).
  - apply andb_true_iff in H2 as [? ?]. apply andb_true_iff; auto.
  - auto.
  - apply (proj2 H).
  - apply andb_true_iff in H2 as [? ?]. apply andb_true_iff; auto.
  - apply H; [apply plS_upV |]; assumption.
  - apply H; [apply plS_upC |]; assumption.
Qed.

Definition okS (L : lang) (τv : nat -> vty) (τc : nat -> cty) : Prop :=
  match L with PL => plS τv τc | FPL => True end.

Lemma okV_subst L A τv τc : okS L τv τc -> okV L A -> okV L (subst_vty τv τc A).
Proof. destruct L; cbn; [apply (proj1 pl_subst) | auto]. Qed.

Lemma okC_subst L B τv τc : okS L τv τc -> okC L B -> okC L (subst_cty τv τc B).
Proof. destruct L; cbn; [apply (proj2 pl_subst) | auto]. Qed.

Lemma okS_upV L τv τc : okS L τv τc -> okS L (up_vty_vty τv) (up_vty_cty τc).
Proof. destruct L; [apply plS_upV | auto]. Qed.

Lemma okS_upC L τv τc : okS L τv τc -> okS L (up_cty_vty τv) (up_cty_cty τc).
Proof. destruct L; [apply plS_upC | auto]. Qed.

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

Lemma typed_wk L Σ Δ V A A0 :
  L ∣ Σ ∣ Δ ⊢v V : A -> L ∣ Σ ∣ A0 :: Δ ⊢v ren_vl id id shift V : A.
Proof.
  intros H. pose proof (proj1 (typed_ren L) _ _ _ _ H id id shift (A0 :: Δ)) as H'.
  rewrite map_ren_id, rinstId'_vty in H'. apply H'. intros x. cbn.
  destruct (nth_error Δ x); cbn; [rewrite rinstId'_vty |]; reflexivity.
Qed.

Lemma typed_shiftV L Σ Δ V A :
  L ∣ Σ ∣ Δ ⊢v V : A -> L ∣ shiftV Σ ∣ shiftV Δ ⊢v ren_vl shift id id V : ren_vty shift id A.
Proof.
  intros H. apply (proj1 (typed_ren L) _ _ _ _ H). intros x. unfold shiftV. rewrite nth_error_map. reflexivity.
Qed.

Lemma typed_shiftC L Σ Δ V A :
  L ∣ Σ ∣ Δ ⊢v V : A -> L ∣ shiftC Σ ∣ shiftC Δ ⊢v ren_vl id shift id V : ren_vty id shift A.
Proof.
  intros H. apply (proj1 (typed_ren L) _ _ _ _ H). intros x. unfold shiftC. rewrite nth_error_map. reflexivity.
Qed.

(* ---------- Substitution preserves typing ---------- *)

Definition subst_ok (L : lang) (τv : nat -> vty) (τc : nat -> cty) (σ : nat -> vl)
  (Σ' : list vty) (Γ Δ : list vty) : Prop :=
  forall x A, nth_error Γ x = Some A -> L ∣ Σ' ∣ Δ ⊢v σ x : subst_vty τv τc A.

Lemma subst_ok_cons L τv τc σ Σ' Γ Δ A :
  subst_ok L τv τc σ Σ' Γ Δ ->
  subst_ok L τv τc (up_vl_vl σ) Σ' (A :: Γ) (subst_vty τv τc A :: Δ).
Proof.
  intros H [|x] B Hx; cbn in Hx.
  - injection Hx as <-. constructor. reflexivity.
  - unfold up_vl_vl, funcomp. cbn. apply typed_wk, H, Hx.
Qed.

Lemma subst_ok_shiftV L τv τc σ Σ' Γ Δ :
  subst_ok L τv τc σ Σ' Γ Δ ->
  subst_ok L (up_vty_vty τv) (up_vty_cty τc) (up_vty_vl σ) (shiftV Σ') (shiftV Γ) (shiftV Δ).
Proof.
  intros H x B Hx. unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [B0|] eqn:E; [injection Hx as <- | discriminate].
  rewrite subst_shiftV. unfold up_vty_vl, funcomp. apply typed_shiftV, H, E.
Qed.

Lemma subst_ok_shiftC L τv τc σ Σ' Γ Δ :
  subst_ok L τv τc σ Σ' Γ Δ ->
  subst_ok L (up_cty_vty τv) (up_cty_cty τc) (up_cty_vl σ) (shiftC Σ') (shiftC Γ) (shiftC Δ).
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

Lemma typed_subst L :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> forall τv τc σ Δ, okS L τv τc ->
     subst_ok L τv τc σ (map (subst_vty τv τc) Σ) Γ Δ ->
     L ∣ map (subst_vty τv τc) Σ ∣ Δ ⊢v subst_vl τv τc σ V : subst_vty τv τc A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> forall τv τc σ Δ, okS L τv τc ->
     subst_ok L τv τc σ (map (subst_vty τv τc) Σ) Γ Δ ->
     L ∣ map (subst_vty τv τc) Σ ∣ Δ ⊢c subst_cm τv τc σ M : subst_cty τv τc B).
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

Lemma okS_id L : okS L var_vty var_cty.
Proof. destruct L; [split; reflexivity | exact I]. Qed.

Lemma typed_vsubst1 L Σ Γ A M B V :
  L ∣ Σ ∣ A :: Γ ⊢c M : B -> L ∣ Σ ∣ Γ ⊢v V : A -> L ∣ Σ ∣ Γ ⊢c vsubst1 M V : B.
Proof.
  intros HM HV. pose proof (proj2 (typed_subst L) _ _ _ _ HM var_vty var_cty (scons V var_vl) Γ (okS_id L)) as H.
  rewrite map_subst_id, subst_id_cty in H. apply H.
  intros [|x] A0 Hx; cbn in Hx; rewrite subst_id_vty; [injection Hx as <-; exact HV | constructor; exact Hx].
Qed.

Lemma typed_vsubst2 L Σ Γ A A' M B V W :
  L ∣ Σ ∣ A' :: A :: Γ ⊢c M : B -> L ∣ Σ ∣ Γ ⊢v V : A -> L ∣ Σ ∣ Γ ⊢v W : A' ->
  L ∣ Σ ∣ Γ ⊢c vsubst2 M V W : B.
Proof.
  intros HM HV HW.
  pose proof (proj2 (typed_subst L) _ _ _ _ HM var_vty var_cty (scons W (scons V var_vl)) Γ (okS_id L)) as H.
  rewrite map_subst_id, subst_id_cty in H. apply H.
  intros [|[|x]] A0 Hx; cbn in Hx; rewrite subst_id_vty;
    [injection Hx as <-; exact HW | injection Hx as <-; exact HV | constructor; exact Hx].
Qed.

Lemma okS_instV L A : okV L A -> okS L (scons A var_vty) var_cty.
Proof. destruct L; [intros H; split; [intros [|n]; [exact H | reflexivity] | reflexivity] | auto]. Qed.

Lemma okS_instC L B : okC L B -> okS L var_vty (scons B var_cty).
Proof. destruct L; [intros H; split; [reflexivity | intros [|n]; [exact H | reflexivity]] | auto]. Qed.

Lemma typed_tsubstV L Σ Γ M B A :
  L ∣ shiftV Σ ∣ shiftV Γ ⊢c M : B -> okV L A -> L ∣ Σ ∣ Γ ⊢c tsubstV M A : vinst B A.
Proof.
  intros HM HA.
  assert (E : forall C, subst_vty (scons A var_vty) var_cty (ren_vty shift id C) = C).
  { intros C. rewrite renSubst_vty. apply idSubst_vty; reflexivity. }
  pose proof (proj2 (typed_subst L) _ _ _ _ HM (scons A var_vty) var_cty var_vl Γ (okS_instV L A HA)) as H.
  assert (ES : map (subst_vty (scons A var_vty) var_cty) (shiftV Σ) = Σ).
  { unfold shiftV. rewrite map_map, (map_ext _ id); [apply map_id | intros; apply E]. }
  rewrite ES in H. apply H.
  intros x C Hx. unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) eqn:Ex; [injection Hx as <- | discriminate]. rewrite E. constructor. exact Ex.
Qed.

Lemma typed_tsubstC L Σ Γ M B B' :
  L ∣ shiftC Σ ∣ shiftC Γ ⊢c M : B -> okC L B' -> L ∣ Σ ∣ Γ ⊢c tsubstC M B' : cinst B B'.
Proof.
  intros HM HB.
  assert (E : forall C, subst_vty var_vty (scons B' var_cty) (ren_vty id shift C) = C).
  { intros C. rewrite renSubst_vty. apply idSubst_vty; reflexivity. }
  pose proof (proj2 (typed_subst L) _ _ _ _ HM var_vty (scons B' var_cty) var_vl Γ (okS_instC L B' HB)) as H.
  assert (ES : map (subst_vty var_vty (scons B' var_cty)) (shiftC Σ) = Σ).
  { unfold shiftC. rewrite map_map, (map_ext _ id); [apply map_id | intros; apply E]. }
  rewrite ES in H. apply H.
  intros x C Hx. unfold shiftC in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) eqn:Ex; [injection Hx as <- | discriminate]. rewrite E. constructor. exact Ex.
Qed.

(* ---------- Allocation only extends Σ ---------- *)

Lemma typed_store L :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> forall Σ0, L ∣ Σ ++ Σ0 ∣ Γ ⊢v V : A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> forall Σ0, L ∣ Σ ++ Σ0 ∣ Γ ⊢c M : B).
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

Lemma okC_arr L A B : okC L (TArr A B) -> okC L B.
Proof. destruct L; cbn; [intros H; apply andb_true_iff in H; tauto | auto]. Qed.

Ltac inv_typed :=
  repeat match goal with
  | H : _ ∣ _ ∣ _ ⊢v VThunk _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢v VPair _ _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢v VInj _ _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢v VName _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c Lam _ _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c TLamV _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c TLamC _ : _ |- _ => inversion H; subst; clear H
  | H : _ ∣ _ ∣ _ ⊢c Err : _ |- _ => inversion H; subst; clear H
  end.

Theorem preservation L Σ M Σ' M' :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> forall Γ B, L ∣ Σ ∣ Γ ⊢c M : B -> L ∣ Σ' ∣ Γ ⊢c M' : B.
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
    econstructor; [apply IHstep; eassumption | apply (proj1 (typed_store L)); eassumption].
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

Lemma canon_bool L Σ V : L ∣ Σ ∣ [] ⊢v V : TBool -> V = VTru \/ V = VFls.
Proof. intros H. inversion H; subst; auto; no_var. Qed.

Lemma canon_U L Σ V B : L ∣ Σ ∣ [] ⊢v V : TU B -> exists M, V = VThunk M.
Proof. intros H. inversion H; subst; eauto; no_var. Qed.

Lemma canon_prod L Σ V A A' : L ∣ Σ ∣ [] ⊢v V : TProd A A' -> exists V1 V2, V = VPair V1 V2.
Proof. intros H. inversion H; subst; eauto; no_var. Qed.

Lemma canon_case L Σ V A : L ∣ Σ ∣ [] ⊢v V : TCase A -> exists n, V = VName n.
Proof. intros H. inversion H; subst; eauto; no_var. Qed.

Lemma canon_osum L Σ V : L ∣ Σ ∣ [] ⊢v V : TOSum -> exists n W, V = VInj (VName n) W.
Proof.
  intros H. inversion H; subst; [no_var |].
  match goal with Hs : _ ∣ _ ∣ [] ⊢v _ : TCase _ |- _ => destruct (canon_case _ _ _ _ Hs) as [n ->] end.
  eauto.
Qed.

Theorem progress L Σ M B :
  L ∣ Σ ∣ [] ⊢c M : B -> terminal M \/ exists Σ' M', ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩.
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
  match goal with |- exists _ _, ⟨_ ∣ RecOSum (VName ?n) (VInj (VName ?m) _) _ _⟩ ↦ ⟨_ ∣ _⟩ =>
    destruct (PeanoNat.Nat.eq_dec n m) as [-> | Hne]; eexists _, _; [apply S_Match | apply S_NoMatch, Hne] end.
Qed.

(* ---------- Outcomes of closed programs of type Obs ---------- *)

Lemma steps_typed L Σ M Σ' M' :
  ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> forall B, L ∣ Σ ∣ [] ⊢c M : B -> L ∣ Σ' ∣ [] ⊢c M' : B.
Proof. induction 1; intros B0 HT; [exact HT | eapply IHsteps, preservation; eassumption]. Qed.

Lemma terminal_obs L Σ M : L ∣ Σ ∣ [] ⊢c M : TObs -> terminal M -> (exists b, M = Halt b) \/ M = Err.
Proof. intros H Ht. inversion Ht; subst; try (inversion H; fail); eauto. Qed.

(* a well-typed program of type Obs diverges exactly when it neither halts nor raises ℧ *)
Theorem diverges_iff L P :
  L ∣ [] ∣ [] ⊢c P : TObs -> diverges P <-> (forall b, ~ halts P b) /\ ~ errs P.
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
