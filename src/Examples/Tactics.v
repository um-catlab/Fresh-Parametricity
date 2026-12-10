(* Support for proofs in the logic of Logic/Derivations.v:
   1. β-normalization of formulas, through the typed conversion of D_Conv;
   2. derived rules for the encoded connectives ∧, ∨, ⊥, ⟺ and for equality;
   3. reduction of L as equations of the equational theory, imported by D_EqC/D_EqV;
   4. tactics for concrete terms.
   Derivations follow the presupposition convention: a lemma below asks for the formation
   of a formula only where its proof needs it. For concrete terms, ftc proves it. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety Derived.
From Revive.FreshParam.Logic Require Export RelFormation.
Import ListNotations.
Local Open Scope L_scope.
Open Scope prop_scope.

(* ---------- 1. β-normalization ---------- *)

(* one pass of value β everywhere *)
Fixpoint vpar (e : ltm) : ltm :=
  match e with
  | var_ltm i => var_ltm i
  | LLamV A b => LLamV A (vpar b)
  | LAppV e1 V =>
      match vpar e1 with
      | LLamV _ b => b.[V/𝑥]ˡ
      | e1' => LAppV e1' V
      end
  | LLamL τ b => LLamL τ (vpar b)
  | LAppL e1 e2 => LAppL (vpar e1) (vpar e2)
  | PEq A V W => PEq A V W
  | PImp φ ψ => PImp (vpar φ) (vpar ψ)
  | PAllV A φ => PAllV A (vpar φ)
  | PAllL τ φ => PAllL τ (vpar φ)
  | PAllTV φ => PAllTV (vpar φ)
  | PAllTC φ => PAllTC (vpar φ)
  | PAdm B B' R => PAdm B B' (vpar R)
  end.

Lemma vpar_sound Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  ((Γ ⨾ Δ ⊢ₗ vpar e : τ) * (Γ ⨾ Δ ⊢ₗ e ≡ vpar e : τ))%type.
Proof.
  induction H; cbn [vpar];
    repeat match goal with P : prod _ _ |- _ => destruct P end.
  - split; [constructor; assumption | apply LC_Refl].
  - split; [constructor; assumption | apply LC_LamV; assumption].
  - (* e V: when e normalizes to a λ, contract *)
    match goal with T : _ ⨾ _ ⊢ₗ vpar e : _, C : _ ⨾ _ ⊢ₗ e ≡ vpar e : _ |- _ => revert T C end.
    destruct (vpar e); intros T C;
      try solve [split; [econstructor; eassumption | eapply LC_AppV; exact C]].
    pose proof (inv_LamV_ok _ _ _ _ _ T) as ok.
    destruct (inv_LamV _ _ _ _ _ T) as (σ & Tb & E). injection E as <- <-.
    split; [exact (ltyped_instV _ _ _ _ _ _ Tb ltac:(eassumption)) |].
    eapply LC_Trans; [econstructor; eassumption | eapply LC_AppV; exact C | apply LC_BetaV].
  - split; [constructor; assumption | apply LC_LamL; assumption].
  - split; [econstructor; eassumption | eapply LC_AppL; eassumption].
  - split; [constructor; assumption | apply LC_Refl].
  - split; [constructor; assumption | apply LC_Imp; assumption].
  - split; [constructor; assumption | apply LC_AllV; assumption].
  - split; [constructor; assumption | apply LC_AllL; assumption].
  - split; [constructor; assumption | apply LC_AllTV; assumption].
  - split; [constructor; assumption | apply LC_AllTC; assumption].
  - split; [constructor; assumption | apply LC_Adm; assumption].
Defined.

Definition vnf (n : nat) (e : ltm) : ltm := Nat.iter n vpar e.

Lemma vnf_sound n : forall Γ Δ e τ, Γ ⨾ Δ ⊢ₗ e : τ ->
  ((Γ ⨾ Δ ⊢ₗ vnf n e : τ) * (Γ ⨾ Δ ⊢ₗ e ≡ vnf n e : τ))%type.
Proof.
  induction n as [| n IH]; intros Γ Δ e τ H; [exact (H, LC_Refl _ _ _ _) |].
  destruct (IH _ _ _ _ H) as [T C]. destruct (vpar_sound _ _ _ _ T) as [T' C'].
  split; [exact T' | exact (LC_Trans _ _ _ _ _ _ T C C')].
Defined.

(* ---------- 2. Derived rules ---------- *)

Lemma inst_lift_ltm φ e : (φ.[↑𝑝]ˡ).[e/𝑝]ˡ = φ.
Proof.
  unfold instP_ltm, lift_ltm. rewrite renSubst_ltm. apply idSubst_ltm; reflexivity.
Qed.

Lemma inst_lift_vl φ V : (φ.[↑𝑥]ˡ).[V/𝑥]ˡ = φ.
Proof.
  unfold instP_vl, lift_vl. rewrite renSubst_ltm. apply idSubst_ltm; reflexivity.
Qed.

Lemma inst_shift_vl V0 V : subst_vl var_vty var_cty (scons V var_vl) (ren_vl id id shift V0) = V0.
Proof. rewrite renSubst_vl. apply idSubst_vl; reflexivity. Qed.

(* formation of the encoded connectives *)
Definition false_der Γ Δ : Γ ⨾ Δ ⊢ₗ ⊥ : LProp :=
  L_AllL _ _ LProp _ eq_refl (L_Var _ (LProp :: _) 0 LProp eq_refl).

Definition or_der Γ Δ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) :
  Γ ⨾ Δ ⊢ₗ (φ ∨ ψ) : LProp :=
  L_AllL _ _ LProp _ eq_refl
    (L_Imp _ _ _ _ (L_Imp _ _ _ _ (ltyped_wkL _ _ _ _ LProp Hφ) (L_Var _ (LProp :: _) 0 LProp eq_refl))
       (L_Imp _ _ _ _ (L_Imp _ _ _ _ (ltyped_wkL _ _ _ _ LProp Hψ) (L_Var _ (LProp :: _) 0 LProp eq_refl))
          (L_Var _ (LProp :: _) 0 LProp eq_refl))).

Ltac inlist := repeat first [apply in_eq | apply in_cons].

Section Derived.
Variables (Γ : list vty) (Δ : list lty) (Φ : list ltm).

(* prove the β-normal form of φ instead *)
Lemma rConvB n φ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ vnf n φ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof.
  intros F H. destruct (vnf_sound n _ _ _ _ F) as [F' C].
  exact (D_Conv _ _ _ _ _ F' H (LC_Sym _ _ _ _ _ C)).
Qed.

(* normalize a derived formula *)
Lemma rConvF n φ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ vnf n φ.
Proof. intros F H. destruct (vnf_sound n _ _ _ _ F) as [_ C]. exact (D_Conv _ _ _ _ _ F H C). Qed.

Lemma dFalseE φ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ ⊥ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof. intros F H. exact (D_AllLE _ _ _ LProp (var_ltm 0) φ (false_der _ _) H F). Qed.

Lemma dAndI φ ψ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ∧ ψ.
Proof.
  intros Fφ Fψ Hφ Hψ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ ψ ⇒ φ ∧ ψ).
  { apply D_ImpI, D_ImpI. unfold PAnd. apply D_AllLI. cbn [map]. apply D_ImpI.
    apply (D_ImpE _ _ _ (ψ.[↑𝑝]ˡ)); [exact (ltyped_wkL _ _ _ _ _ Fψ) | | apply D_Hyp; inlist].
    apply (D_ImpE _ _ _ (φ.[↑𝑝]ˡ)); [exact (ltyped_wkL _ _ _ _ _ Fφ) | |]; apply D_Hyp; inlist. }
  exact (D_ImpE _ _ _ _ _ Fψ (D_ImpE _ _ _ _ _ Fφ Himp Hφ) Hψ).
Qed.

Lemma and_inst φ ψ e :
  (((φ.[↑𝑝]ˡ) ⇒ (ψ.[↑𝑝]ˡ) ⇒ var_ltm 0) ⇒ var_ltm 0).[e/𝑝]ˡ = ((φ ⇒ ψ ⇒ e) ⇒ e).
Proof.
  change ((((φ.[↑𝑝]ˡ).[e/𝑝]ˡ ⇒ (ψ.[↑𝑝]ˡ).[e/𝑝]ˡ ⇒ e) ⇒ e) = ((φ ⇒ ψ ⇒ e) ⇒ e)).
  now rewrite !inst_lift_ltm.
Qed.

Lemma dAndE1 φ ψ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ φ ∧ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.
Proof.
  intros Fφ Fψ H.
  pose proof (D_AllLE _ _ _ LProp _ φ (and_der _ _ _ _ Fφ Fψ) H Fφ) as H1.
  rewrite and_inst in H1.
  apply (D_ImpE _ _ _ _ _ (L_Imp _ _ _ _ Fφ (L_Imp _ _ _ _ Fψ Fφ)) H1).
  apply D_ImpI, D_ImpI, D_Hyp. inlist.
Qed.

Lemma dAndE2 φ ψ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ φ ∧ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros Fφ Fψ H.
  pose proof (D_AllLE _ _ _ LProp _ ψ (and_der _ _ _ _ Fφ Fψ) H Fψ) as H1.
  rewrite and_inst in H1.
  apply (D_ImpE _ _ _ _ _ (L_Imp _ _ _ _ Fφ (L_Imp _ _ _ _ Fψ Fψ)) H1).
  apply D_ImpI, D_ImpI, D_Hyp. inlist.
Qed.

Lemma or_inst φ ψ e :
  (((φ.[↑𝑝]ˡ) ⇒ var_ltm 0) ⇒ ((ψ.[↑𝑝]ˡ) ⇒ var_ltm 0) ⇒ var_ltm 0).[e/𝑝]ˡ
  = ((φ ⇒ e) ⇒ (ψ ⇒ e) ⇒ e).
Proof.
  change ((((φ.[↑𝑝]ˡ).[e/𝑝]ˡ ⇒ e) ⇒ ((ψ.[↑𝑝]ˡ).[e/𝑝]ˡ ⇒ e) ⇒ e) = ((φ ⇒ e) ⇒ (ψ ⇒ e) ⇒ e)).
  now rewrite !inst_lift_ltm.
Qed.

Lemma dOrIL φ ψ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ∨ ψ.
Proof.
  intros Fφ Hφ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ φ ∨ ψ).
  { apply D_ImpI. unfold POr. apply D_AllLI. cbn [map]. apply D_ImpI, D_ImpI.
    apply (D_ImpE _ _ _ (φ.[↑𝑝]ˡ)); [exact (ltyped_wkL _ _ _ _ _ Fφ) | |]; apply D_Hyp; inlist. }
  exact (D_ImpE _ _ _ _ _ Fφ Himp Hφ).
Qed.

Lemma dOrIR φ ψ : Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ∨ ψ.
Proof.
  intros Fψ Hψ.
  assert (Himp : Γ ⨾ Δ ⨾ Φ ⊩ ψ ⇒ φ ∨ ψ).
  { apply D_ImpI. unfold POr. apply D_AllLI. cbn [map]. apply D_ImpI, D_ImpI.
    apply (D_ImpE _ _ _ (ψ.[↑𝑝]ˡ)); [exact (ltyped_wkL _ _ _ _ _ Fψ) | |]; apply D_Hyp; inlist. }
  exact (D_ImpE _ _ _ _ _ Fψ Himp Hψ).
Qed.

Lemma dOrE φ ψ χ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp -> Γ ⨾ Δ ⊢ₗ χ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ φ ∨ ψ -> Γ ⨾ Δ ⨾ φ :: Φ ⊩ χ -> Γ ⨾ Δ ⨾ ψ :: Φ ⊩ χ -> Γ ⨾ Δ ⨾ Φ ⊩ χ.
Proof.
  intros Fφ Fψ Fχ H H1 H2.
  pose proof (D_AllLE _ _ _ LProp _ χ (or_der _ _ _ _ Fφ Fψ) H Fχ) as H0.
  rewrite or_inst in H0.
  exact (D_ImpE _ _ _ _ _ (L_Imp _ _ _ _ Fψ Fχ)
           (D_ImpE _ _ _ _ _ (L_Imp _ _ _ _ Fφ Fχ) H0 (D_ImpI _ _ _ _ _ H1)) (D_ImpI _ _ _ _ _ H2)).
Qed.

Lemma dIffE1 φ ψ : Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
  Γ ⨾ Δ ⨾ Φ ⊩ φ ⟺ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ.
Proof.
  intros Fφ Fψ H Hφ. unfold PIff in H.
  exact (D_ImpE _ _ _ _ _ Fφ (dAndE1 _ _ (L_Imp _ _ _ _ Fφ Fψ) (L_Imp _ _ _ _ Fψ Fφ) H) Hφ).
Qed.

(* equality: symmetry, and rewriting the arguments of a relation, by Leibniz (D_Subst) *)
Lemma dEqSym A V W : Γ ⊢L_v V : A -> Γ ⊢L_v W : A ->
  Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W -> Γ ⨾ Δ ⨾ Φ ⊩ W =[A] V.
Proof.
  intros HV HW H.
  assert (E : forall V0, (PEq A (var_vl 0) (ren_vl id id shift V)).[V0/𝑥]ˡ = PEq A V0 V).
  { intros V0. unfold instP_vl. cbn [subst_ltm]. now rewrite subst_id_vty, inst_shift_vl. }
  rewrite <- E. apply (D_Subst _ _ _ A V W).
  - constructor; [constructor; reflexivity | apply typed_wk; exact HV].
  - constructor; assumption.
  - exact H.
  - rewrite E. apply D_Refl. exact HV.
Qed.

Lemma app2_inst R V1 V2 V :
  (app2 (R.[↑𝑥]ˡ) (var_vl 0) (ren_vl id id shift V2)).[V/𝑥]ˡ = app2 R V V2 /\
  (app2 (R.[↑𝑥]ˡ) (ren_vl id id shift V1) (var_vl 0)).[V/𝑥]ˡ = app2 R V1 V.
Proof.
  unfold app2, instP_vl. cbn [subst_ltm]. fold (instP_vl (R.[↑𝑥]ˡ) V).
  now rewrite inst_lift_vl, !inst_shift_vl.
Qed.

(* R V W from R V' W, given V' = V *)
Lemma dRelL A A' R V V' W : Γ ⨾ Δ ⊢ₗ R : Rel A A' ->
  Γ ⊢L_v V : A -> Γ ⊢L_v V' : A -> Γ ⊢L_v W : A' ->
  Γ ⨾ Δ ⨾ Φ ⊩ V' =[A] V -> Γ ⨾ Δ ⨾ Φ ⊩ app2 R V' W -> Γ ⨾ Δ ⨾ Φ ⊩ app2 R V W.
Proof.
  intros FR HV HV' HW E H. rewrite <- (proj1 (app2_inst R W W V)).
  apply (D_Subst _ _ _ A V' V).
  - eapply L_AppV; [eapply L_AppV; [exact (ltyped_wkV _ _ _ _ _ FR) | constructor; reflexivity] |].
    apply typed_wk. exact HW.
  - constructor; assumption.
  - exact E.
  - rewrite (proj1 (app2_inst R W W V')). exact H.
Qed.

(* R V W from R V W', given W' = W *)
Lemma dRelR A A' R V W W' : Γ ⨾ Δ ⊢ₗ R : Rel A A' ->
  Γ ⊢L_v V : A -> Γ ⊢L_v W : A' -> Γ ⊢L_v W' : A' ->
  Γ ⨾ Δ ⨾ Φ ⊩ W' =[A'] W -> Γ ⨾ Δ ⨾ Φ ⊩ app2 R V W' -> Γ ⨾ Δ ⨾ Φ ⊩ app2 R V W.
Proof.
  intros FR HV HW HW' E H. rewrite <- (proj2 (app2_inst R V V W)).
  apply (D_Subst _ _ _ A' W' W).
  - eapply L_AppV; [eapply L_AppV; [exact (ltyped_wkV _ _ _ _ _ FR) | apply typed_wk; exact HV] |].
    constructor; reflexivity.
  - constructor; assumption.
  - exact E.
  - rewrite (proj2 (app2_inst R V V W')). exact H.
Qed.
End Derived.

(* ---------- 3. Reduction of L as equations ---------- *)

(* a step of a well-typed program of L is an equation of the theory *)
Lemma step_eq Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> Σ = [] ->
  forall Γ B, Γ ⊢L_c M : B -> Σ' = [] /\ Γ ⊢L_c M ≡ M' : B.
Proof.
  induction 1; intros -> Γ B0 HT; inversion HT; subst; inv_typed;
    try discriminate; try (split; [reflexivity |]).
  - apply E_BetaU. assumption.
  - eapply E_BetaLam; eassumption.
  - apply E_BetaTV; assumption.
  - apply E_BetaTC; assumption.
  - apply E_BetaTrue; assumption.
  - apply E_BetaFalse; assumption.
  - eapply E_BetaProd; eassumption.
  - apply E_Fix; assumption.
  - match goal with Hm : ctyped _ _ _ M _ |- _ => destruct (IHstep eq_refl _ _ Hm) as [-> E] end. split; [reflexivity |]. eapply E_CongApp; [exact E | apply E_ReflV; assumption].
  - match goal with Hm : ctyped _ _ _ M _ |- _ => destruct (IHstep eq_refl _ _ Hm) as [-> E] end. split; [reflexivity |]. apply E_CongTAppV; assumption.
  - match goal with Hm : ctyped _ _ _ M _ |- _ => destruct (IHstep eq_refl _ _ Hm) as [-> E] end. split; [reflexivity |]. apply E_CongTAppC; assumption.
  - eapply E_ErrApp; eassumption.
  - apply E_ErrAppV; assumption.
  - apply E_ErrAppC; assumption.
Qed.

Lemma steps_eq Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> Σ = [] ->
  forall Γ B, Γ ⊢L_c M : B -> Γ ⊢L_c M' : B /\ Γ ⊢L_c M ≡ M' : B.
Proof.
  induction 1 as [Σ M | Σ M Σ' M' Σ'' M'' S _ IH]; intros -> Γ B HT.
  - split; [exact HT | apply E_ReflC; exact HT].
  - destruct (step_eq _ _ _ _ S eq_refl _ _ HT) as [-> E].
    pose proof (preservation L _ _ _ _ S _ _ HT) as HT'.
    destruct (IH eq_refl _ _ HT') as [T E']. split; [exact T | exact (E_TransC _ _ _ _ _ E E')].
Qed.

(* a computation relation may be checked after reducing both sides *)
Lemma dRelSteps Γ Δ Φ R B B' M M' N N' :
  Γ ⨾ Δ ⊢ₗ R : CRel B B' -> Γ ⊢L_c M : B -> Γ ⊢L_c N : B' ->
  ⟨[] ∣ M⟩ ↦* ⟨[] ∣ M'⟩ -> ⟨[] ∣ N⟩ ↦* ⟨[] ∣ N'⟩ ->
  Γ ⨾ Δ ⨾ Φ ⊩ appC R M' N' -> Γ ⨾ Δ ⨾ Φ ⊩ appC R M N.
Proof.
  intros FR TM TN SM SN H.
  destruct (steps_eq _ _ _ _ SM eq_refl _ _ TM) as [TM' EM].
  destruct (steps_eq _ _ _ _ SN eq_refl _ _ TN) as [TN' EN].
  unfold appC in *.
  eapply dRelL; [exact FR | constructor; exact TM | constructor; exact TM' | constructor; exact TN | |].
  - apply D_EqV, E_SymV, E_CongThunk, EM.
  - eapply dRelR; [exact FR | constructor; exact TM' | constructor; exact TN | constructor; exact TN' | |].
    + apply D_EqV, E_SymV, E_CongThunk, EN.
    + exact H.
Qed.

Lemma dRelStepsF Γ Δ Φ R B B' M M' N N' :
  Γ ⨾ Δ ⊢ₗ R : CRel B B' -> Γ ⊢L_c M : B -> Γ ⊢L_c N : B' ->
  ⟨[] ∣ M⟩ ↦* ⟨[] ∣ M'⟩ -> ⟨[] ∣ N⟩ ↦* ⟨[] ∣ N'⟩ ->
  Γ ⨾ Δ ⨾ Φ ⊩ appC R M N -> Γ ⨾ Δ ⨾ Φ ⊩ appC R M' N'.
Proof.
  intros FR TM TN SM SN H.
  destruct (steps_eq _ _ _ _ SM eq_refl _ _ TM) as [TM' EM].
  destruct (steps_eq _ _ _ _ SN eq_refl _ _ TN) as [TN' EN].
  unfold appC in *.
  eapply dRelL; [exact FR | constructor; exact TM' | constructor; exact TM | constructor; exact TN' | |].
  - apply D_EqV, E_CongThunk, EM.
  - eapply dRelR; [exact FR | constructor; exact TM | constructor; exact TN' | constructor; exact TN | |].
    + apply D_EqV, E_CongThunk, EN.
    + exact H.
Qed.

(* ---------- 4. Tactics for concrete terms ---------- *)

Lemma T_TAppV' ℓ Σ Γ M B A T : A ∈ᵛ ℓ -> ℓ ∣ Σ ∣ Γ ⊢c M : TAllV B -> vinst B A = T ->
  ℓ ∣ Σ ∣ Γ ⊢c TAppV M A : T.
Proof. intros ok H <-. apply T_TAppV; assumption. Qed.

Lemma T_TAppC' ℓ Σ Γ M B B' T : B' ∈ᶜ ℓ -> ℓ ∣ Σ ∣ Γ ⊢c M : TAllC B -> cinst B B' = T ->
  ℓ ∣ Σ ∣ Γ ⊢c TAppC M B' : T.
Proof. intros ok H <-. apply T_TAppC; assumption. Qed.

(* typing of concrete values and computations of L, and formation of concrete logical terms *)
Ltac tc :=
  lazymatch goal with
  | |- vtyped _ _ _ (var_vl _) _ => apply T_Var; reflexivity
  | |- vtyped _ _ _ VTru _ => apply T_True
  | |- vtyped _ _ _ VFls _ => apply T_False
  | |- vtyped _ _ _ (VPair _ _) _ => eapply T_Pair; [tc | tc]
  | |- vtyped _ _ _ (VThunk _) _ => eapply T_Thunk; tc
  | |- ctyped _ _ _ (Force _) _ => eapply T_Force; tc
  | |- ctyped _ _ _ (Lam _ _) _ => eapply T_Lam; [reflexivity | tc]
  | |- ctyped _ _ _ (App _ _) _ => eapply T_App; [tc | tc]
  | |- ctyped _ _ _ (TLamV _) _ => eapply T_TLamV; tc
  | |- ctyped _ _ _ (TAppV _ _) _ => eapply T_TAppV'; [reflexivity | tc | reflexivity]
  | |- ctyped _ _ _ (TLamC _) _ => eapply T_TLamC; tc
  | |- ctyped _ _ _ (TAppC _ _) _ => eapply T_TAppC'; [reflexivity | tc | reflexivity]
  | |- ctyped _ _ _ (RecB _ _ _) _ => eapply T_RecB; [tc | tc | tc]
  | |- ctyped _ _ _ (RecProd _ _) _ => eapply T_RecProd; [tc | tc]
  | |- ctyped _ _ _ (Halt _) _ => eapply T_Halt; tc
  | |- ctyped _ _ _ Err _ => eapply T_Err; reflexivity
  | |- ctyped _ _ _ (Fix _ _) _ => eapply T_Fix; [reflexivity | tc]
  | |- ltyped _ _ (var_ltm _) _ => apply L_Var; reflexivity
  | |- ltyped _ _ (LLamV _ _) _ => eapply L_LamV; [reflexivity | tc]
  | |- ltyped _ _ (LAppV _ _) _ => eapply L_AppV; [tc | tc]
  | |- ltyped _ _ (LLamL _ _) _ => eapply L_LamL; [reflexivity | tc]
  | |- ltyped _ _ (LAppL _ _) _ => eapply L_AppL; [tc | tc]
  | |- ltyped _ _ (PEq _ _ _) _ => eapply L_Eq; [tc | tc]
  | |- ltyped _ _ (PImp _ _) _ => eapply L_Imp; [tc | tc]
  | |- ltyped _ _ (PAllV _ _) _ => eapply L_AllV; [reflexivity | tc]
  | |- ltyped _ _ (PAllL _ _) _ => eapply L_AllL; [reflexivity | tc]
  | |- ltyped _ _ (PAllTV _) _ => eapply L_AllTV; tc
  | |- ltyped _ _ (PAllTC _) _ => eapply L_AllTC; tc
  | |- ltyped _ _ (PAdm _ _ _) _ => eapply L_Adm; [reflexivity | reflexivity | tc]
  | |- ?g => fail "tc: unexpected goal" g
  end.

(* compute the syntax of the goal: unfold the encodings and carry out substitutions *)
Ltac norm_goal := lazymatch goal with |- ?G => let G' := eval cbv in G in change G' end.
Ltac norm_hyp H := let T := type of H in let T' := eval cbv in T in change T' in H.

(* formation and typing of concrete terms *)
Ltac ftc := norm_goal; tc.

(* a reduction sequence of a concrete computation, as far as it goes *)
Ltac reduce := repeat (eapply St_step; [solve [repeat econstructor] |]); apply St_refl.

(* introduce one connective of the goal *)
Ltac intro1 :=
  norm_goal;
  lazymatch goal with
  | |- deriv _ _ _ (PAllTC _) => apply D_AllTCI
  | |- deriv _ _ _ (PAllTV _) => apply D_AllTVI
  | |- deriv _ _ _ (PAllL _ _) => apply D_AllLI
  | |- deriv _ _ _ (PAllV _ _) => apply D_AllVI
  | |- deriv _ _ _ (PImp _ _) => apply D_ImpI
  end; norm_goal.

Ltac intros_all := repeat intro1.

(* the n-th hypothesis of the sequent *)
Ltac get_hyp n H :=
  lazymatch goal with
  | |- deriv ?G ?D ?F _ =>
      pose proof (D_Hyp G D F (nth n F (var_ltm 0))
                    ltac:(apply nth_In; cbv; repeat constructor)) as H;
      norm_hyp H
  end.

(* eliminate the head connective of a hypothesis *)
Ltac replace_hyp H P := let H' := fresh in pose proof P as H'; clear H; rename H' into H; norm_hyp H.
Ltac elimV H V :=
  lazymatch type of H with deriv ?G ?D ?F (PAllV ?A ?φ) =>
    replace_hyp H (D_AllVE G D F A φ V ltac:(ftc) H ltac:(ftc)) end.
Ltac elimTV H A :=
  lazymatch type of H with deriv ?G ?D ?F (PAllTV ?φ) =>
    replace_hyp H (D_AllTVE G D F φ A ltac:(ftc) H ltac:(reflexivity)) end.
Ltac elimTC H B :=
  lazymatch type of H with deriv ?G ?D ?F (PAllTC ?φ) =>
    replace_hyp H (D_AllTCE G D F φ B ltac:(ftc) H ltac:(reflexivity)) end.
Ltac elimL H e :=
  lazymatch type of H with deriv ?G ?D ?F (PAllL ?τ ?φ) =>
    replace_hyp H (D_AllLE G D F τ φ e ltac:(ftc) H ltac:(ftc));
    lazymatch type of H with deriv _ _ _ ?ψ =>
      replace_hyp H (rConvF G D F 2 ψ ltac:(ftc) H) end end.

(* modus ponens on a hypothesis: the antecedent becomes the first goal *)
Ltac elimImp H :=
  lazymatch type of H with
  | deriv ?G ?D ?F (PImp ?a ?b) =>
      let Ha := fresh "Ha" in
      assert (Ha : deriv G D F a);
      [| pose proof (D_ImpE G D F a b ltac:(ftc) H Ha) as Hb; clear H Ha; rename Hb into H]
  end.

(* case analysis on a Boolean variable *)
Ltac indB := norm_goal; apply D_IndB; norm_goal.

Ltac trueNeFalse := apply D_TrueNeFalse.
