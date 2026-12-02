(* Derived rules of the PL logic: weakening, equality, the encoded connectives,
   and the computation relations of equality. *)

From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export PLLogic Safety.
Import ListNotations.

(* ---------- Working up to conversion ---------- *)

Lemma lconv_ctx (f : ltm -> ltm) :
  (forall e e', lstep e e' -> lstep (f e) (f e')) ->
  forall e e', lconv e e' -> lconv (f e) (f e').
Proof.
  intros Hf e e' H. induction H.
  - apply LC_Step, Hf. assumption.
  - apply LC_Refl.
  - apply LC_Sym. assumption.
  - eapply LC_Trans; eassumption.
Qed.

(* a relation applied to two values, when the relation is equality *)
Lemma eqR_conv A V W : lconv (app2 (eqR A) V W) (V =[A] W).
Proof.
  eapply LC_Trans; [apply LC_Step, LS_AppV, LS_BetaV |].
  eapply LC_Trans; [apply LC_Step, LS_BetaV |].
  unfold instP_vl. asimpl. apply LC_Refl.
Qed.

Lemma D_ConvB Γ Δ Φ φ ψ : Γ ⨾ Δ ⨾ Φ ⊩ ψ -> lconv φ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof. intros H Hc. exact (D_Conv _ _ _ _ _ H (LC_Sym _ _ Hc)). Qed.

(* ---------- Weakening by hypotheses ---------- *)

Lemma weaken Γ Δ Φ φ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ -> forall Φ', incl Φ Φ' -> Γ ⨾ Δ ⨾ Φ' ⊩ φ.
Proof.
  induction 1; intros Φ' Hi;
    try solve [econstructor; eauto using incl_map];
    try solve [econstructor; auto].
  - apply D_ImpI, IHderiv. apply incl_cons; [left; reflexivity | apply incl_tl, Hi].
Qed.

(* ---------- Substitution equations ---------- *)

Lemma subst_vl_shift V U : subst_vl var_vty var_cty (scons U var_vl) (ren_vl id id shift V) = V.
Proof. rewrite renSubst_vl. apply idSubst_vl; intros x; reflexivity. Qed.

Lemma inst_lift_ltm φ e : instP_ltm (lift_ltm φ) e = φ.
Proof. unfold instP_ltm, lift_ltm. rewrite renSubst_ltm. apply idSubst_ltm; intros x; reflexivity. Qed.

Lemma inst_vl_lift_ltm φ V : instP_vl (lift_ltm φ) V = lift_ltm (instP_vl φ V).
Proof. unfold instP_vl, lift_ltm. asimpl. reflexivity. Qed.

Lemma inst_vty_lift_ltm φ A : instP_vty (lift_ltm φ) A = lift_ltm (instP_vty φ A).
Proof. unfold instP_vty, lift_ltm. asimpl. reflexivity. Qed.

Lemma inst_cty_lift_ltm φ B : instP_cty (lift_ltm φ) B = lift_ltm (instP_cty φ B).
Proof. unfold instP_cty, lift_ltm. asimpl. reflexivity. Qed.

Lemma inst_ExV A φ ψ :
  instP_ltm ((∀ᵥ A, lift_ltm φ ⇒ var_ltm 0) ⇒ var_ltm 0) ψ = ((∀ᵥ A, φ ⇒ lift_vl ψ) ⇒ ψ).
Proof.
  unfold instP_ltm, lift_ltm, lift_vl. cbn [subst_ltm]. rewrite subst_id_vty, renSubst_ltm.
  erewrite idSubst_ltm; [reflexivity | intros [|x]; reflexivity ..].
Qed.

Lemma inst_ExTV φ ψ :
  instP_ltm (PAllTV (lift_ltm φ ⇒ var_ltm 0) ⇒ var_ltm 0) ψ = (PAllTV (φ ⇒ lift_vty ψ) ⇒ ψ).
Proof.
  unfold instP_ltm, lift_ltm, lift_vty. cbn [subst_ltm]. rewrite renSubst_ltm.
  erewrite idSubst_ltm; [reflexivity | intros [|x]; reflexivity ..].
Qed.

Lemma inst_ExTC φ ψ :
  instP_ltm (PAllTC (lift_ltm φ ⇒ var_ltm 0) ⇒ var_ltm 0) ψ = (PAllTC (φ ⇒ lift_cty ψ) ⇒ ψ).
Proof.
  unfold instP_ltm, lift_ltm, lift_cty. cbn [subst_ltm]. rewrite renSubst_ltm.
  erewrite idSubst_ltm; [reflexivity | intros [|x]; reflexivity ..].
Qed.

(* ---------- Equality: symmetry, transitivity, congruence ---------- *)

(* a value stays typed under a new variable *)
Lemma weakenV Γ A V B : Γ ⊢PLv V : B -> A :: Γ ⊢PLv ren_vl id id shift V : B.
Proof.
  intros H. pose proof (proj1 (typed_ren PL) _ _ _ _ H id id shift (A :: Γ)) as H1.
  rewrite rinstId'_vty in H1. apply H1. intros x. cbn.
  destruct (nth_error Γ x); cbn; [rewrite rinstId'_vty |]; reflexivity.
Qed.

(* Leibniz with  φ := x =_A V↑  *)
Lemma eq_sym Γ Δ Φ A V W :
  Γ ⊢PLv V : A -> Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W -> Γ ⨾ Δ ⨾ Φ ⊩ W =[A] V.
Proof.
  intros HV H.
  pose proof (D_Subst _ _ _ _ _ _ (PEq A (var_vl 0) (ren_vl id id shift V))
                ltac:(constructor; [constructor; reflexivity | apply weakenV, HV]) H) as H1.
  unfold instP_vl in H1. cbn [subst_ltm subst_vl] in H1.
  rewrite !subst_id_vty, !subst_vl_shift in H1.
  apply H1. apply D_Refl. exact HV.
Qed.

(* Leibniz with  φ := V↑ =_A x  *)
Lemma eq_trans Γ Δ Φ A U V W :
  Γ ⨾ Δ ⨾ Φ ⊩ U =[A] V -> Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W -> Γ ⊢PLv U : A -> Γ ⨾ Δ ⨾ Φ ⊩ U =[A] W.
Proof.
  intros H1 H2 HU.
  pose proof (D_Subst _ _ _ _ _ _ (PEq A (ren_vl id id shift U) (var_vl 0))
                ltac:(constructor; [apply weakenV, HU | constructor; reflexivity]) H2) as H.
  unfold instP_vl in H. cbn [subst_ltm subst_vl] in H.
  rewrite !subst_id_vty, !subst_vl_shift in H.
  exact (H H1).
Qed.

(* congruence: V = W gives c[V] = c[W] for a value c with hole var_vl 0 *)
Lemma eq_cong Γ Δ Φ A B c V W :
  A :: Γ ⊢PLv c : B ->
  Γ ⊢PLv subst_vl var_vty var_cty (scons V var_vl) c : B ->
  Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W ->
  Γ ⨾ Δ ⨾ Φ ⊩ subst_vl var_vty var_cty (scons V var_vl) c =[B]
              subst_vl var_vty var_cty (scons W var_vl) c.
Proof.
  intros Hc0 Hc H.
  pose proof (D_Subst _ _ _ _ _ _
    (PEq B (ren_vl id id shift (subst_vl var_vty var_cty (scons V var_vl) c)) c)
    ltac:(constructor; [apply weakenV, Hc | exact Hc0]) H) as H1.
  unfold instP_vl in H1. cbn [subst_ltm] in H1.
  rewrite !subst_id_vty, !subst_vl_shift in H1.
  apply H1. apply D_Refl. exact Hc.
Qed.

(* ---------- Derived rules for the encoded connectives ---------- *)

Lemma D_FalseE Γ Δ Φ φ :
  Γ ⨾ Δ ⨾ Φ ⊩ ⊥ -> Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof. intros H Hφ. exact (D_AllLE _ _ _ _ _ _ H Hφ). Qed.

Lemma D_AndI Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ∧ ψ.
Proof.
  intros Hφ Hψ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ ψ ⇒ φ ∧ ψ).
  { apply D_ImpI, D_ImpI. apply D_AllLI. cbn [map]. apply D_ImpI.
    eapply D_ImpE; [eapply D_ImpE |].
    - apply D_Hyp. left. reflexivity.
    - apply D_Hyp. right. right. left. reflexivity.
    - apply D_Hyp. right. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ (D_ImpE _ _ _ _ _ Himp Hφ) Hψ).
Qed.

Lemma D_AndE1 Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ ∧ ψ -> Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof.
  intros H Hφ. pose proof (D_AllLE _ _ _ _ _ _ H Hφ) as H1.
  change (Γ ⨾ Δ ⨾ Φ ⊩ (instP_ltm (lift_ltm φ) φ ⇒ instP_ltm (lift_ltm ψ) φ ⇒ φ) ⇒ φ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI, D_Hyp. right. left. reflexivity.
Qed.

Lemma D_AndE2 Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ ∧ ψ -> Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros H Hψ. pose proof (D_AllLE _ _ _ _ _ _ H Hψ) as H1.
  change (Γ ⨾ Δ ⨾ Φ ⊩ (instP_ltm (lift_ltm φ) ψ ⇒ instP_ltm (lift_ltm ψ) ψ ⇒ ψ) ⇒ ψ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI, D_Hyp. left. reflexivity.
Qed.

Lemma D_OrI1 Γ Δ Φ φ ψ : Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ∨ ψ.
Proof.
  intros Hφ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ φ ∨ ψ).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI, D_ImpI.
    eapply D_ImpE.
    - apply D_Hyp. right. left. reflexivity.
    - apply D_Hyp. right. right. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_OrI2 Γ Δ Φ φ ψ : Γ ⨾ Δ ⨾ Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ∨ ψ.
Proof.
  intros Hψ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ ψ ⇒ φ ∨ ψ).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI, D_ImpI.
    eapply D_ImpE.
    - apply D_Hyp. left. reflexivity.
    - apply D_Hyp. right. right. left. reflexivity. }
  exact (D_ImpE _ _ _ _ _ Himp Hψ).
Qed.

Lemma D_OrE Γ Δ Φ φ ψ χ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ ∨ ψ -> Γ ⨾ Δ ⨾ φ :: Φ ⊩ χ -> Γ ⨾ Δ ⨾ ψ :: Φ ⊩ χ -> Γ ⨾ Δ ⊢ₗ χ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ χ.
Proof.
  intros H H1 H2 Hχ. pose proof (D_AllLE _ _ _ _ _ _ H Hχ) as H0.
  change (Γ ⨾ Δ ⨾ Φ ⊩ (instP_ltm (lift_ltm φ) χ ⇒ χ) ⇒ (instP_ltm (lift_ltm ψ) χ ⇒ χ) ⇒ χ) in H0.
  rewrite !inst_lift_ltm in H0.
  exact (D_ImpE _ _ _ _ _ (D_ImpE _ _ _ _ _ H0 (D_ImpI _ _ _ _ _ H1)) (D_ImpI _ _ _ _ _ H2)).
Qed.

(* ∃ over values *)
Lemma D_ExVI Γ Δ Φ A φ V :
  Γ ⊢PLv V : A -> Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ V -> Γ ⨾ Δ ⨾ Φ ⊩ (∃ᵥ A, φ).
Proof.
  intros HV Hφ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ V ⇒ (∃ᵥ A, φ)).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI.
    eapply D_ImpE; [| apply D_Hyp; right; left; reflexivity].
    rewrite <- inst_vl_lift_ltm.
    apply (D_AllVE _ _ _ A (lift_ltm φ ⇒ var_ltm 0) V); [apply D_Hyp; left; reflexivity | exact HV]. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_ExVE Γ Δ Φ A φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ (∃ᵥ A, φ) -> A :: Γ ⨾ Δ ⨾ φ :: map lift_vl Φ ⊩ lift_vl ψ -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros H Hψ Hwf. pose proof (D_AllLE _ _ _ _ _ _ H Hwf) as H0.
  rewrite inst_ExV in H0.
  apply (D_ImpE _ _ _ _ _ H0). apply D_AllVI, D_ImpI. exact Hψ.
Qed.

(* ∃ over value types and computation types *)
Lemma D_ExTVI Γ Δ Φ φ A :
  plV A = true -> Γ ⨾ Δ ⨾ Φ ⊩ instP_vty φ A -> Γ ⨾ Δ ⨾ Φ ⊩ PExTV φ.
Proof.
  intros HA Hφ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ instP_vty φ A ⇒ PExTV φ).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI.
    eapply D_ImpE; [| apply D_Hyp; right; left; reflexivity].
    rewrite <- inst_vty_lift_ltm.
    apply (D_AllTVE _ _ _ (lift_ltm φ ⇒ var_ltm 0) A); [apply D_Hyp; left; reflexivity | exact HA]. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_ExTVE Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ PExTV φ -> shiftV Γ ⨾ shiftLV Δ ⨾ φ :: map lift_vty Φ ⊩ lift_vty ψ ->
  Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros H Hψ Hwf. pose proof (D_AllLE _ _ _ _ _ _ H Hwf) as H0.
  rewrite inst_ExTV in H0.
  apply (D_ImpE _ _ _ _ _ H0). apply D_AllTVI, D_ImpI. exact Hψ.
Qed.

Lemma D_ExTCI Γ Δ Φ φ B :
  plC B = true -> Γ ⨾ Δ ⨾ Φ ⊩ instP_cty φ B -> Γ ⨾ Δ ⨾ Φ ⊩ PExTC φ.
Proof.
  intros HB Hφ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ instP_cty φ B ⇒ PExTC φ).
  { apply D_ImpI, D_AllLI. cbn [map]. apply D_ImpI.
    eapply D_ImpE; [| apply D_Hyp; right; left; reflexivity].
    rewrite <- inst_cty_lift_ltm.
    apply (D_AllTCE _ _ _ (lift_ltm φ ⇒ var_ltm 0) B); [apply D_Hyp; left; reflexivity | exact HB]. }
  exact (D_ImpE _ _ _ _ _ Himp Hφ).
Qed.

Lemma D_ExTCE Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ PExTC φ -> shiftC Γ ⨾ shiftLC Δ ⨾ φ :: map lift_cty Φ ⊩ lift_cty ψ ->
  Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros H Hψ Hwf. pose proof (D_AllLE _ _ _ _ _ _ H Hwf) as H0.
  rewrite inst_ExTC in H0.
  apply (D_ImpE _ _ _ _ _ H0). apply D_AllTCI, D_ImpI. exact Hψ.
Qed.

(* ---------- Identity extension, one direction at a time ---------- *)

Lemma D_IffE1 Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ ⟺ ψ -> Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros H Hψ Hφ. pose proof (D_AllLE _ _ _ _ _ _ H Hψ) as H1.
  change (Γ ⨾ Δ ⨾ Φ ⊩ (instP_ltm (lift_ltm (φ ⇒ ψ)) ψ ⇒ instP_ltm (lift_ltm (ψ ⇒ φ)) ψ ⇒ ψ) ⇒ ψ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI.
  eapply D_ImpE; [apply D_Hyp; right; left; reflexivity |].
  apply (weaken _ _ _ _ Hφ). intros x Hx. right. right. exact Hx.
Qed.

Lemma D_IffE2 Γ Δ Φ φ ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ φ ⟺ ψ -> Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof.
  intros H Hφ Hψ. pose proof (D_AllLE _ _ _ _ _ _ H Hφ) as H1.
  change (Γ ⨾ Δ ⨾ Φ ⊩ (instP_ltm (lift_ltm (φ ⇒ ψ)) φ ⇒ instP_ltm (lift_ltm (ψ ⇒ φ)) φ ⇒ φ) ⇒ φ) in H1.
  rewrite !inst_lift_ltm in H1.
  apply (D_ImpE _ _ _ _ _ H1). apply D_ImpI, D_ImpI.
  eapply D_ImpE; [apply D_Hyp; left; reflexivity |].
  apply (weaken _ _ _ _ Hψ). intros x Hx. right. right. exact Hx.
Qed.

(* ---------- Computation relations: equality is one ----------
   Equality is admissible by D_AdmEq; that it is also fix-closed is derivable directly. *)

(* rewrite away substitutions and renamings of types that are pointwise the identity *)
Ltac norm_ty := repeat match goal with
  | |- context [subst_vty ?s ?t ?A] => rewrite (idSubst_vty s t (fun _ => eq_refl) (fun _ => eq_refl) A)
  | |- context [subst_cty ?s ?t ?B] => rewrite (idSubst_cty s t (fun _ => eq_refl) (fun _ => eq_refl) B)
  | |- context [ren_vty ?s ?t ?A] =>
      rewrite (extRen_vty s t id id (fun _ => eq_refl) (fun _ => eq_refl) A), rinstId'_vty
  | |- context [ren_cty ?s ?t ?B] =>
      rewrite (extRen_cty s t id id (fun _ => eq_refl) (fun _ => eq_refl) B), rinstId'_cty
  end.

Lemma lift_eqR k A : lift_vln k (eqR A) = eqR A.
Proof. unfold lift_vln, eqR. cbn [ren_ltm ren_vl]. rewrite !rinstId'_vty. reflexivity. Qed.

(* ∀-elimination, with the instance given in computed form *)
Lemma D_AllVE_eq Γ Δ Φ A φ V ψ :
  Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ A, φ -> Γ ⊢PLv V : A -> instP_vl φ V = ψ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof. intros H HV <-. exact (D_AllVE _ _ _ _ _ _ H HV). Qed.

Lemma Pointed_eq Γ Δ Φ B : plC B = true -> Γ ⨾ Δ ⨾ Φ ⊩ Pointed (eqR (TU B)).
Proof.
  intros HB. unfold Pointed. eapply D_ConvB; [| apply eqR_conv].
  apply D_Refl. constructor. constructor. exact HB.
Qed.

(* fix f = fix g from  ∀x y. x = y ⇒ f x = g y:  take y := x under the fix binder *)
Lemma FixClosed_eq Γ Δ Φ B : plC B = true -> Γ ⨾ Δ ⨾ Φ ⊩ FixClosed B B (eqR (TU B)).
Proof.
  intros HB. unfold FixClosed. rewrite !lift_eqR.
  apply D_AllVI, D_AllVI, D_ImpI.
  eapply D_ConvB; [| apply eqR_conv]. apply D_XiFix.
  { constructor; constructor; (eapply T_App; [constructor; constructor; reflexivity | constructor; reflexivity]). }
  cbn [map].
  eapply D_ConvB; [| apply LC_Sym, eqR_conv].
  match goal with |- ?G ⨾ ?D ⨾ (?h :: ?P) ⊩ _ =>
    assert (Hh : G ⨾ D ⨾ (h :: P) ⊩ h) by (apply D_Hyp; left; reflexivity) end.
  assert (E0 : lift_vl (∀ᵥ TU B, ∀ᵥ TU B, app2 (eqR (TU B)) (var_vl 1) (var_vl 0) ⇒
                 appC (eqR (TU B)) (App (Force (var_vl 3)) (var_vl 1)) (App (Force (var_vl 2)) (var_vl 0)))
             = (∀ᵥ TU B, ∀ᵥ TU B, app2 (eqR (TU B)) (var_vl 1) (var_vl 0) ⇒
                 appC (eqR (TU B)) (App (Force (var_vl 4)) (var_vl 1)) (App (Force (var_vl 3)) (var_vl 0)))).
  { unfold lift_vl, eqR, appC, app2. cbn. norm_ty. reflexivity. }
  rewrite E0 in Hh |- *.
  assert (Hz : TU B :: TU (TArr (TU B) B) :: TU (TArr (TU B) B) :: Γ ⊢PLv var_vl 0 : TU B)
    by (constructor; reflexivity).
  pose proof (D_AllVE_eq _ _ _ _ _ _
    (∀ᵥ TU B, app2 (eqR (TU B)) (var_vl 1) (var_vl 0) ⇒
       appC (eqR (TU B)) (App (Force (var_vl 3)) (var_vl 1)) (App (Force (var_vl 2)) (var_vl 0))) Hh Hz)
    as H1.
  pose proof (D_AllVE_eq _ _ _ _ _ _
    (app2 (eqR (TU B)) (var_vl 0) (var_vl 0) ⇒
       appC (eqR (TU B)) (App (Force (var_vl 2)) (var_vl 0)) (App (Force (var_vl 1)) (var_vl 0)))
    (H1 ltac:(unfold instP_vl, eqR, appC, app2; cbn; norm_ty; reflexivity)) Hz) as H2.
  apply (D_ImpE _ _ _ _ _ (H2 ltac:(unfold instP_vl, eqR, appC, app2; cbn; norm_ty; reflexivity))).
  eapply D_ConvB; [| apply eqR_conv]. apply D_Refl. exact Hz.
Qed.

Theorem CompRel_eq Γ Δ Φ B : plC B = true -> Γ ⨾ Δ ⨾ Φ ⊩ CompRel B B (eqR (TU B)).
Proof. intros HB. apply D_AndI; [apply Pointed_eq | apply D_AdmEq]; exact HB. Qed.

(* ---------- Conversion by computation ---------- *)

(* one pass: reduce inside every subterm, then contract a value β-redex at the root *)
Fixpoint par (e : ltm) : ltm :=
  match e with
  | var_ltm i => var_ltm i
  | LLamV A e => LLamV A (par e)
  | LAppV e V => match par e with LLamV _ b => instP_vl b V | e' => LAppV e' V end
  | LLamL τ e => LLamL τ (par e)
  | LAppL e e' => LAppL (par e) (par e')
  | PEq A V W => PEq A V W
  | PImp φ ψ => PImp (par φ) (par ψ)
  | PAllV A φ => PAllV A (par φ)
  | PAllL τ φ => PAllL τ (par φ)
  | PAllTV φ => PAllTV (par φ)
  | PAllTC φ => PAllTC (par φ)
  | PAdm B B' R => PAdm B B' (par R)
  end.

Lemma par_conv e : lconv e (par e).
Proof.
  induction e; cbn; try apply LC_Refl.
  - apply (lconv_ctx (LLamV v)); [intros; constructor; assumption | assumption].
  - destruct (par e) eqn:E;
      try (apply (lconv_ctx (fun x => LAppV x v)); [intros; constructor; assumption | assumption]).
    eapply LC_Trans; [apply (lconv_ctx (fun x => LAppV x v)); [intros; constructor; assumption | exact IHe] |].
    apply LC_Step, LS_BetaV.
  - apply (lconv_ctx (LLamL l)); [intros; constructor; assumption | assumption].
  - assert (H2 : lconv (LAppL (par e1) e2) (LAppL (par e1) (par e2)))
      by (apply (lconv_ctx (LAppL (par e1))); [intros; constructor; assumption | assumption]).
    assert (H1 : lconv (LAppL e1 e2) (LAppL (par e1) e2))
      by (apply (lconv_ctx (fun x => LAppL x e2)); [intros; constructor; assumption | assumption]).
    eapply LC_Trans; eassumption.
  - eapply LC_Trans; [apply (lconv_ctx (fun x => PImp x e2)); [intros; constructor; assumption | eassumption] |].
    apply (lconv_ctx (PImp (par e1))); [intros; constructor; assumption | assumption].
  - apply (lconv_ctx (PAllV v)); [intros; constructor; assumption | assumption].
  - apply (lconv_ctx (PAllL l)); [intros; constructor; assumption | assumption].
  - apply (lconv_ctx PAllTV); [intros; constructor; assumption | assumption].
  - apply (lconv_ctx PAllTC); [intros; constructor; assumption | assumption].
  - apply (lconv_ctx (PAdm c c0)); [intros; constructor; assumption | assumption].
Qed.

Definition nf (n : nat) (e : ltm) : ltm := Nat.iter n par e.

Lemma nf_conv n e : lconv e (nf n e).
Proof.
  induction n; cbn; [apply LC_Refl |]. eapply LC_Trans; [exact IHn | apply par_conv].
Qed.

Lemma D_NfI Γ Δ Φ φ n : Γ ⨾ Δ ⨾ Φ ⊩ nf n φ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (LC_Sym _ _ (nf_conv n φ))). Qed.

Lemma D_NfE Γ Δ Φ φ n : Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ nf n φ.
Proof. intros H. exact (D_Conv _ _ _ _ _ H (nf_conv n φ)). Qed.

(* ---------- A PL typechecker, by computation ---------- *)

Scheme vl_ind' := Induction for vl Sort Prop
  with cm_ind' := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind from vl_ind', cm_ind'.

Fixpoint veqb (A B : vty) : bool :=
  match A, B with
  | var_vty n, var_vty m => Nat.eqb n m
  | TBool, TBool | TOSum, TOSum => true
  | TProd A1 A2, TProd B1 B2 => andb (veqb A1 B1) (veqb A2 B2)
  | TU C, TU D => ceqb C D
  | TCase A1, TCase B1 => veqb A1 B1
  | _, _ => false
  end
with ceqb (C D : cty) : bool :=
  match C, D with
  | var_cty n, var_cty m => Nat.eqb n m
  | TObs, TObs => true
  | TArr A C1, TArr B D1 => andb (veqb A B) (ceqb C1 D1)
  | TAllV C1, TAllV D1 | TAllC C1, TAllC D1 => ceqb C1 D1
  | _, _ => false
  end.

Lemma eqb_sound : (forall A B, veqb A B = true -> A = B) /\ (forall C D, ceqb C D = true -> C = D).
Proof.
  apply vty_cty_ind; intros; [destruct B | destruct B | destruct B | destruct B | destruct B | destruct B
                              | destruct D | destruct D | destruct D | destruct D | destruct D];
    cbn in *; try discriminate; try reflexivity;
    repeat match goal with H : andb _ _ = true |- _ => apply andb_true_iff in H as [? ?] end;
    try (match goal with H : Nat.eqb _ _ = true |- _ => apply PeanoNat.Nat.eqb_eq in H; subst; reflexivity end);
    f_equal; auto.
Qed.

(* the PL type of a value or computation in Γ, if it has one (℧ is not inferred) *)
Fixpoint inferV (Γ : list vty) (V : vl) : option vty :=
  match V with
  | var_vl n => nth_error Γ n
  | VTru | VFls => Some TBool
  | VPair V W =>
      match inferV Γ V, inferV Γ W with Some A, Some A' => Some (TProd A A') | _, _ => None end
  | VThunk M => match inferC Γ M with Some B => Some (TU B) | None => None end
  | _ => None
  end
with inferC (Γ : list vty) (M : cm) : option cty :=
  match M with
  | Force V => match inferV Γ V with Some (TU B) => Some B | _ => None end
  | Lam A M =>
      if plV A then match inferC (A :: Γ) M with Some B => Some (TArr A B) | None => None end
      else None
  | App M V =>
      match inferC Γ M, inferV Γ V with
      | Some (TArr A B), Some A' => if veqb A A' then Some B else None
      | _, _ => None
      end
  | TLamV M => match inferC (shiftV Γ) M with Some B => Some (TAllV B) | None => None end
  | TAppV M A =>
      if plV A then match inferC Γ M with Some (TAllV B) => Some (vinst B A) | _ => None end
      else None
  | TLamC M => match inferC (shiftC Γ) M with Some B => Some (TAllC B) | None => None end
  | TAppC M B' =>
      if plC B' then match inferC Γ M with Some (TAllC B) => Some (cinst B B') | _ => None end
      else None
  | RecB V M N =>
      match inferV Γ V, inferC Γ M, inferC Γ N with
      | Some TBool, Some B, Some B' => if ceqb B B' then Some B else None
      | _, _, _ => None
      end
  | RecProd V M =>
      match inferV Γ V with
      | Some (TProd A A') => inferC (A' :: A :: Γ) M
      | _ => None
      end
  | Halt V => match inferV Γ V with Some TBool => Some TObs | _ => None end
  | Fix B M =>
      if plC B then
        match inferC (TU B :: Γ) M with Some B' => if ceqb B B' then Some B else None | None => None end
      else None
  | _ => None
  end.

Lemma infer_sound :
  (forall V Γ A, inferV Γ V = Some A -> Γ ⊢PLv V : A) /\
  (forall M Γ B, inferC Γ M = Some B -> Γ ⊢PLc M : B).
Proof.
  apply vl_cm_ind; intros; cbn in *; try discriminate;
    repeat match goal with
    | H : context [match inferV ?G ?V with _ => _ end] |- _ => destruct (inferV G V) eqn:?
    | H : context [match inferC ?G ?M with _ => _ end] |- _ => destruct (inferC G M) eqn:?
    | H : context [if plV ?A then _ else _] |- _ => destruct (plV A) eqn:?
    | H : context [if plC ?A then _ else _] |- _ => destruct (plC A) eqn:?
    | H : context [if veqb ?A ?B then _ else _] |- _ =>
        let E := fresh in destruct (veqb A B) eqn:E; [apply (proj1 eqb_sound) in E |]
    | H : context [if ceqb ?A ?B then _ else _] |- _ =>
        let E := fresh in destruct (ceqb A B) eqn:E; [apply (proj2 eqb_sound) in E |]
    | H : context [match ?v with var_vty _ => _ | _ => _ end] |- _ => destruct v
    | H : context [match ?c with var_cty _ => _ | _ => _ end] |- _ => destruct c
    end;
    try discriminate;
    repeat match goal with H : Some _ = Some _ |- _ => injection H as <- end; subst;
    try (econstructor; eauto; fail).
Qed.

Ltac tc := first [apply (proj1 infer_sound) | apply (proj2 infer_sound)]; vm_compute; reflexivity.

(* ---------- Formation, by computation ---------- *)

Fixpoint lteqb (τ σ : lty) : bool :=
  match τ, σ with
  | LProp, LProp => true
  | LArrV A τ, LArrV B σ => andb (veqb A B) (lteqb τ σ)
  | LArrL τ1 τ2, LArrL σ1 σ2 => andb (lteqb τ1 σ1) (lteqb τ2 σ2)
  | _, _ => false
  end.

Lemma lteqb_sound τ σ : lteqb τ σ = true -> τ = σ.
Proof.
  revert σ; induction τ; intros []; cbn; intros H; try discriminate; try reflexivity;
    apply andb_true_iff in H as [H1 H2];
    try apply (proj1 eqb_sound) in H1; try apply IHτ1 in H1; try apply IHτ in H2; try apply IHτ2 in H2;
    subst; reflexivity.
Qed.

(* the logical type of a logical term in Γ ⨾ Δ, if it has one *)
Fixpoint inferL (Γ : list vty) (Δ : list lty) (e : ltm) : option lty :=
  match e with
  | var_ltm i => nth_error Δ i
  | LLamV A e =>
      if plV A then match inferL (A :: Γ) Δ e with Some τ => Some (LArrV A τ) | None => None end
      else None
  | LAppV e V =>
      match inferL Γ Δ e, inferV Γ V with
      | Some (LArrV A τ), Some A' => if veqb A A' then Some τ else None
      | _, _ => None
      end
  | LLamL τ e =>
      if plL τ then match inferL Γ (τ :: Δ) e with Some σ => Some (LArrL τ σ) | None => None end
      else None
  | LAppL e e' =>
      match inferL Γ Δ e, inferL Γ Δ e' with
      | Some (LArrL τ σ), Some τ' => if lteqb τ τ' then Some σ else None
      | _, _ => None
      end
  | PEq A V W =>
      match inferV Γ V, inferV Γ W with
      | Some A1, Some A2 => if andb (veqb A A1) (veqb A A2) then Some LProp else None
      | _, _ => None
      end
  | PImp φ ψ =>
      match inferL Γ Δ φ, inferL Γ Δ ψ with Some LProp, Some LProp => Some LProp | _, _ => None end
  | PAllV A φ =>
      if plV A then match inferL (A :: Γ) Δ φ with Some LProp => Some LProp | _ => None end else None
  | PAllL τ φ =>
      if plL τ then match inferL Γ (τ :: Δ) φ with Some LProp => Some LProp | _ => None end else None
  | PAllTV φ => match inferL (shiftV Γ) (shiftLV Δ) φ with Some LProp => Some LProp | _ => None end
  | PAllTC φ => match inferL (shiftC Γ) (shiftLC Δ) φ with Some LProp => Some LProp | _ => None end
  | PAdm B B' R =>
      if plC B then if plC B' then
        match inferL Γ Δ R with Some τ => if lteqb τ (CRel B B') then Some LProp else None | None => None end
      else None else None
  end.

Lemma inferL_sound e : forall Γ Δ τ, inferL Γ Δ e = Some τ -> Γ ⨾ Δ ⊢ₗ e : τ.
Proof.
  induction e; intros Γ Δ τ H; cbn in H;
    repeat match goal with
    | H : context [match inferL ?G ?D ?e with _ => _ end] |- _ => destruct (inferL G D e) eqn:?
    | H : context [match inferV ?G ?V with _ => _ end] |- _ => destruct (inferV G V) eqn:?
    | H : context [if plV ?A then _ else _] |- _ => destruct (plV A) eqn:?
    | H : context [if plL ?A then _ else _] |- _ => destruct (plL A) eqn:?
    | H : context [if plC ?A then _ else _] |- _ => destruct (plC A) eqn:?
    | H : context [if veqb ?A ?B then _ else _] |- _ =>
        let E := fresh in destruct (veqb A B) eqn:E; [apply (proj1 eqb_sound) in E |]
    | H : context [if lteqb ?A ?B then _ else _] |- _ =>
        let E := fresh in destruct (lteqb A B) eqn:E; [apply lteqb_sound in E |]
    | H : context [if andb (veqb ?A ?B) (veqb ?A ?C) then _ else _] |- _ =>
        let E := fresh in destruct (veqb A B) eqn:E; [apply (proj1 eqb_sound) in E | cbn in H];
        [let E' := fresh in destruct (veqb A C) eqn:E'; [apply (proj1 eqb_sound) in E' | cbn in H] |]
    | H : context [match ?l with LProp => _ | _ => _ end] |- _ => destruct l
    | H : context [if andb true true then _ else _] |- _ => cbn in H
    end;
    try discriminate;
    repeat match goal with H : Some _ = Some _ |- _ => injection H as <- end; subst;
    repeat match goal with H : inferV _ _ = Some _ |- _ => apply (proj1 infer_sound) in H end;
    econstructor; eauto.
Qed.

Ltac ltc := apply inferL_sound; vm_compute; reflexivity.
