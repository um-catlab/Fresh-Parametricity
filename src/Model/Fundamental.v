(* The fundamental lemma: every L-typed term, erased, is related to itself.
   Semantic typing of realizers:
     Γ ⊨ M : B̲   :=   ∀ ρ well formed, γ ~ γ' at Γ.   ⟦B̲⟧ρ (γ M) (γ' M)
   where γ ~ γ' relates each variable at its type and keeps each side in the domain.
   Each typing rule of L has a compatibility lemma: the rule holds with ⊨ for ⊢, on
   realizers. Type abstraction and application are erased, so their lemmas keep the
   realizer and change only the type. The fundamental lemma is induction on typing,
   citing one compatibility lemma per rule:
     Γ ⊢L M : B̲   ⟹   Γ ⊨ ⌊M⌋ : B̲ *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export SemSubst Erase.
Import ListNotations.

Lemma fixN_step n M : UFixN (S n) M ⤳* usubst1 M (UThunk (UFixN n M)).
Proof. econstructor; [constructor | constructor]. Qed.

(* ---------- Related substitutions ---------- *)

Definition ctxRel (Γ : list vty) (ρ : REnv) (γ γ' : nat -> uv) : Prop :=
  forall x A, nth_error Γ x = Some A ->
    ⟦ A ⟧ᵛ ρ (γ x) (γ' x) /\ ⟦ A ⟧ᵛᵖ (envL ρ) (γ x) (γ x) /\ ⟦ A ⟧ᵛᵖ (envR ρ) (γ' x) (γ' x).

(* ⟦Γ⟧ ρ γ γ': the substitutions γ and γ' are related at Γ *)
Notation "⟦ Γ ⟧" := (ctxRel Γ) (at level 0, Γ at level 200, format "⟦  Γ  ⟧").

Lemma ctxRel_cons ρ Γ γ γ' A v w :
  ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛ ρ v w -> ⟦ A ⟧ᵛᵖ (envL ρ) v v -> ⟦ A ⟧ᵛᵖ (envR ρ) w w ->
  ⟦ A :: Γ ⟧ ρ (scons v γ) (scons w γ').
Proof. intros H H1 H2 H3 [|x] B E; cbn in E; [injection E as <-; auto | apply H, E]. Qed.

Lemma ctxRel_diagL ρ Γ γ γ' : ⟦ Γ ⟧ ρ γ γ' -> ⟦ Γ ⟧ (diag (envL ρ)) γ γ.
Proof.
  intros H x A E. destruct (H x A E) as (_ & HL & _). cbn.
  split; [apply (relV_diag (denV A)), HL | split; exact HL].
Qed.

Lemma ctxRel_diagR ρ Γ γ γ' : ⟦ Γ ⟧ ρ γ γ' -> ⟦ Γ ⟧ (diag (envR ρ)) γ' γ'.
Proof.
  intros H x A E. destruct (H x A E) as (_ & _ & HR). cbn.
  split; [apply (relV_diag (denV A)), HR | split; exact HR].
Qed.

Lemma ctxRel_shiftV ρ Γ γ γ' P Q R :
  ⟦ Γ ⟧ ρ γ γ' -> ⟦ shiftV Γ ⟧ (ρ ,ᵛ (P, Q, R)) γ γ'.
Proof.
  intros H x A' E. unfold shiftV in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  destruct (H x A EA) as (H1 & H2 & H3). cbn.
  split; [apply (shiftV_R A P Q R ρ), H1 | split; [apply (shiftV_P A P (envL ρ)), H2 | apply (shiftV_P A Q (envR ρ)), H3]].
Qed.

Lemma ctxRel_shiftC ρ Γ γ γ' P Q R :
  ⟦ Γ ⟧ ρ γ γ' -> ⟦ shiftC Γ ⟧ (ρ ,ᶜ (P, Q, R)) γ γ'.
Proof.
  intros H x A' E. unfold shiftC in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  destruct (H x A EA) as (H1 & H2 & H3). cbn.
  split; [apply (shiftC_R A P Q R ρ), H1 | split; [apply (shiftC_P A P (envL ρ)), H2 | apply (shiftC_P A Q (envR ρ)), H3]].
Qed.

(* substituting under one and two binders *)
Lemma usubst1_up γ M v : usubst1 (subst_uc (up_uv_uv γ) M) v = subst_uc (scons v γ) M.
Proof.
  unfold usubst1. rewrite substSubst_uc. apply ext_uc. intros [|n]; [reflexivity |].
  unfold up_uv_uv, funcomp. cbn. rewrite renSubst_uv. apply instId'_uv.
Qed.

Lemma usubst2_up γ M v w :
  usubst2 (subst_uc (up_uv_uv (up_uv_uv γ)) M) v w = subst_uc (scons w (scons v γ)) M.
Proof.
  unfold usubst2. rewrite substSubst_uc. apply ext_uc. intros [|[|n]]; [reflexivity | reflexivity |].
  unfold up_uv_uv, funcomp. cbn. rewrite !renSubst_uv. apply instId'_uv.
Qed.

(* ---------- Expansion and domains ---------- *)

Lemma ustep1 M N : M ⤳ N -> M ⤳* N.
Proof. intros H. econstructor; [exact H | constructor]. Qed.

(* the relation of a computation type is closed under expansion *)
Lemma rc_expand B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> ⟦ B ⟧ᶜᵖ (envL ρ) N N -> ⟦ B ⟧ᶜᵖ (envR ρ) N' N' ->
  ⟦ B ⟧ᶜ ρ N N' -> ⟦ B ⟧ᶜ ρ M M'.
Proof.
  intros Hρ H H' HN HN' HR. apply (closedR_expand _ _ _ _ N _ N' (relC_closed _ ρ Hρ)); try assumption;
    eapply per_expand; eassumption.
Qed.

Lemma rc_expand1 B ρ M N M' N' :
  wf ρ -> M ⤳ N -> M' ⤳ N' -> ⟦ B ⟧ᶜᵖ (envL ρ) N N -> ⟦ B ⟧ᶜᵖ (envR ρ) N' N' ->
  ⟦ B ⟧ᶜ ρ N N' -> ⟦ B ⟧ᶜ ρ M M'.
Proof. intros Hρ H H'. apply rc_expand; [exact Hρ | apply ustep1, H | apply ustep1, H']. Qed.

Lemma diag_domV A η v w : ⟦ A ⟧ᵛ (diag η) v w -> ⟦ A ⟧ᵛᵖ η v w.
Proof. apply (relV_diag (denV A)). Qed.
Lemma diag_domC B η c d : ⟦ B ⟧ᶜ (diag η) c d -> ⟦ B ⟧ᶜᵖ η c d.
Proof. apply (relC_diag (denC B)). Qed.

(* ---------- Semantic typing ---------- *)

Definition models_v (Γ : list vty) (V : uv) (A : vty) : Prop :=
  forall ρ γ γ', wf ρ -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛ ρ (subst_uv γ V) (subst_uv γ' V).
Definition models_c (Γ : list vty) (M : uc) (B : cty) : Prop :=
  forall ρ γ γ', wf ρ -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ B ⟧ᶜ ρ (subst_uc γ M) (subst_uc γ' M).

Notation "Γ ⊨v V : A" := (models_v Γ V A) (at level 70, V at next level).
Notation "Γ ⊨c M : B" := (models_c Γ M B) (at level 70, M at next level).

(* each side of a semantically typed term lies in the PER of its type *)
Lemma models_v_domL Γ V A ρ γ γ' : Γ ⊨v V : A -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛᵖ (envL ρ) (subst_uv γ V) (subst_uv γ V).
Proof. intros H HG. apply diag_domV, H; [apply wf_diag | exact (ctxRel_diagL _ _ _ _ HG)]. Qed.
Lemma models_v_domR Γ V A ρ γ γ' : Γ ⊨v V : A -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛᵖ (envR ρ) (subst_uv γ' V) (subst_uv γ' V).
Proof. intros H HG. apply diag_domV, H; [apply wf_diag | exact (ctxRel_diagR _ _ _ _ HG)]. Qed.
Lemma models_c_domL Γ M B ρ γ γ' : Γ ⊨c M : B -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ B ⟧ᶜᵖ (envL ρ) (subst_uc γ M) (subst_uc γ M).
Proof. intros H HG. apply diag_domC, H; [apply wf_diag | exact (ctxRel_diagL _ _ _ _ HG)]. Qed.
Lemma models_c_domR Γ M B ρ γ γ' : Γ ⊨c M : B -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ B ⟧ᶜᵖ (envR ρ) (subst_uc γ' M) (subst_uc γ' M).
Proof. intros H HG. apply diag_domC, H; [apply wf_diag | exact (ctxRel_diagR _ _ _ _ HG)]. Qed.

(* ---------- Compatibility: values ---------- *)

Lemma compat_var Γ n A : nth_error Γ n = Some A -> Γ ⊨v var_uv n : A.
Proof. intros E ρ γ γ' Hρ HG. apply (HG n A E). Qed.

Lemma compat_tru Γ : Γ ⊨v UTru : TBool.
Proof. intros ρ γ γ' _ _. cbn. left; split; reflexivity. Qed.

Lemma compat_fls Γ : Γ ⊨v UFls : TBool.
Proof. intros ρ γ γ' _ _. cbn. right; split; reflexivity. Qed.

Lemma compat_pair Γ V W A A' : Γ ⊨v V : A -> Γ ⊨v W : A' -> Γ ⊨v UPair V W : TProd A A'.
Proof.
  intros H1 H2 ρ γ γ' Hρ HG. cbn.
  do 4 eexists. split; [reflexivity | split; [reflexivity | split; [apply H1 | apply H2]; assumption]].
Qed.

Lemma compat_thunk Γ M B : Γ ⊨c M : B -> Γ ⊨v UThunk M : TU B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn.
  do 2 eexists. split; [reflexivity | split; [reflexivity | apply H; assumption]].
Qed.

(* ---------- Compatibility: computations ---------- *)

Lemma compat_force Γ V B : Γ ⊨v V : TU B -> Γ ⊨c UForce V : B.
Proof.
  intros HV ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as (c & d & E1 & E2 & H).
  pose proof (HV _ _ _ (wf_diag (envL ρ)) (ctxRel_diagL _ _ _ _ HG)) as (c1 & c2 & F1 & F2 & HL).
  pose proof (HV _ _ _ (wf_diag (envR ρ)) (ctxRel_diagR _ _ _ _ HG)) as (d1 & d2 & G1 & G2 & HR).
  rewrite E1 in F1, F2. injection F1 as <-. injection F2 as <-.
  rewrite E2 in G1, G2. injection G1 as <-. injection G2 as <-.
  rewrite E1, E2.
  exact (rc_expand1 B ρ _ _ _ _ Hρ (US_Force c) (US_Force d) (diag_domC _ _ _ _ HL) (diag_domC _ _ _ _ HR) H).
Qed.

Lemma compat_lam Γ A M B : (A :: Γ) ⊨c M : B -> Γ ⊨c ULam M : TArr A B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros v w Hv Hw Hr.
  apply (rc_expand1 B ρ _ _ _ _ Hρ (US_Beta _ _) (US_Beta _ _)); rewrite !usubst1_up.
  - apply diag_domC, H; [apply wf_diag |].
    apply ctxRel_cons; [exact (ctxRel_diagL _ _ _ _ HG) | apply (relV_diag (denV A)) | |]; exact Hv.
  - apply diag_domC, H; [apply wf_diag |].
    apply ctxRel_cons; [exact (ctxRel_diagR _ _ _ _ HG) | apply (relV_diag (denV A)) | |]; exact Hw.
  - apply H; [exact Hρ | apply ctxRel_cons; assumption].
Qed.

Lemma compat_app Γ M V A B : Γ ⊨c M : TArr A B -> Γ ⊨v V : A -> Γ ⊨c UApp M V : B.
Proof.
  intros HM HV ρ γ γ' Hρ HG. cbn.
  exact (HM ρ γ γ' Hρ HG _ _ (models_v_domL _ _ _ _ _ _ HV HG) (models_v_domR _ _ _ _ _ _ HV HG) (HV ρ γ γ' Hρ HG)).
Qed.

(* ΛX. M erases to M: abstraction changes only the type *)
Lemma compat_tlamV Γ M B : shiftV Γ ⊨c M : B -> Γ ⊨c M : TAllV B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR.
  apply H; [apply wf_extV; assumption | apply ctxRel_shiftV, HG].
Qed.

Lemma compat_tappV Γ M B A : Γ ⊨c M : TAllV B -> Γ ⊨c M : vinst B A.
Proof.
  intros H ρ γ γ' Hρ HG. apply (den_vinst B A ρ).
  pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1. apply H1, (relV_sat (denV A) ρ Hρ).
Qed.

Lemma compat_tlamC Γ M B : shiftC Γ ⊨c M : B -> Γ ⊨c M : TAllC B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR HC.
  apply H; [apply wf_extC; assumption | apply ctxRel_shiftC, HG].
Qed.

Lemma compat_tappC Γ M B B' : Γ ⊨c M : TAllC B -> Γ ⊨c M : cinst B B'.
Proof.
  intros H ρ γ γ' Hρ HG. apply (den_cinst B B' ρ).
  pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1.
  apply H1; [apply (relC_sat (denC B') ρ Hρ) | apply (relC_closed (denC B') ρ Hρ)].
Qed.

Lemma compat_recB Γ V M N B : Γ ⊨v V : TBool -> Γ ⊨c M : B -> Γ ⊨c N : B -> Γ ⊨c URecB V M N : B.
Proof.
  intros HV HM HN ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as H. cbn in H.
  destruct H as [[E1 E2] | [E1 E2]]; rewrite E1, E2.
  - apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecT _ _) (US_RecT _ _));
      [eapply models_c_domL | eapply models_c_domR | apply HM]; eassumption.
  - apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecF _ _) (US_RecF _ _));
      [eapply models_c_domL | eapply models_c_domR | apply HN]; eassumption.
Qed.

Lemma compat_recProd Γ V M A A' B :
  Γ ⊨v V : TProd A A' -> (A' :: A :: Γ) ⊨c M : B -> Γ ⊨c URecProd V M : B.
Proof.
  intros HV HM ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as (v1 & v2 & w1 & w2 & E1 & E2 & H1 & H2).
  pose proof (HV _ _ _ (wf_diag (envL ρ)) (ctxRel_diagL _ _ _ _ HG)) as (a1 & a2 & b1 & b2 & F1 & F2 & L1 & L2).
  pose proof (HV _ _ _ (wf_diag (envR ρ)) (ctxRel_diagR _ _ _ _ HG)) as (c1 & c2 & d1 & d2 & G1 & G2 & R1 & R2).
  rewrite E1 in F1, F2. injection F1 as <- <-. injection F2 as <- <-.
  rewrite E2 in G1, G2. injection G1 as <- <-. injection G2 as <- <-.
  pose proof L1 as L1'. pose proof L2 as L2'. pose proof R1 as R1'. pose proof R2 as R2'.
  apply diag_domV in L1, R1, L2, R2.
  rewrite E1, E2.
  apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecProd _ _ _) (US_RecProd _ _ _)); rewrite !usubst2_up.
  - apply diag_domC, HM; [apply wf_diag |].
    apply ctxRel_cons; [apply ctxRel_cons; [exact (ctxRel_diagL _ _ _ _ HG) | | |] | | |]; assumption.
  - apply diag_domC, HM; [apply wf_diag |].
    apply ctxRel_cons; [apply ctxRel_cons; [exact (ctxRel_diagR _ _ _ _ HG) | | |] | | |]; assumption.
  - apply HM; [exact Hρ |]. apply ctxRel_cons; try apply ctxRel_cons; assumption.
Qed.

Lemma compat_halt Γ V : Γ ⊨v V : TBool -> Γ ⊨c UHalt V : TObs.
Proof.
  intros HV ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as H. cbn in H.
  destruct H as [[E1 E2] | [E1 E2]]; rewrite E1, E2; apply TT_incl; eexists;
    (split; [reflexivity | split; [reflexivity |]]);
    first [left; split; reflexivity | right; split; reflexivity].
Qed.

Lemma compat_err Γ B : Γ ⊨c UErr : B.
Proof.
  intros ρ γ γ' Hρ HG. cbn.
  exact (closedR_err _ _ _ (relC_closed (denC B) ρ Hρ) (per_err _) (per_err _)).
Qed.

(* fixpoint induction: every approximant is related, so fix is *)
Lemma compat_fix Γ B M : (TU B :: Γ) ⊨c M : B -> Γ ⊨c UFix M : B.
Proof.
  intros IH ρ γ γ' Hρ HG. cbn.
  set (ML := subst_uc (up_uv_uv γ) M). set (MR := subst_uc (up_uv_uv γ') M).
  assert (Happ : forall n, ⟦ B ⟧ᶜ ρ (UFixN n ML) (UFixN n MR) /\
                           ⟦ B ⟧ᶜᵖ (envL ρ) (UFixN n ML) (UFixN n ML) /\
                           ⟦ B ⟧ᶜᵖ (envR ρ) (UFixN n MR) (UFixN n MR)).
  { induction n as [|n (H1 & H2 & H3)].
    - split; [| split]; [apply (closedR_fix0 _ _ _ _ _ (relC_closed _ ρ Hρ)) | |]; apply per_fix0.
    - assert (H2' : ⟦ B ⟧ᶜᵖ (envL ρ) (usubst1 ML (UThunk (UFixN n ML))) (usubst1 ML (UThunk (UFixN n ML)))).
      { apply diag_domC. unfold ML. rewrite !usubst1_up. apply IH; [apply wf_diag |].
        apply ctxRel_cons; [exact (ctxRel_diagL _ _ _ _ HG) | | |]; cbn; do 2 eexists;
          (split; [reflexivity | split; [reflexivity |]]);
          first [exact H2 | exact (proj2 (relC_diag (denC B) _ _ _) H2)]. }
      assert (H3' : ⟦ B ⟧ᶜᵖ (envR ρ) (usubst1 MR (UThunk (UFixN n MR))) (usubst1 MR (UThunk (UFixN n MR)))).
      { apply diag_domC. unfold MR. rewrite !usubst1_up. apply IH; [apply wf_diag |].
        apply ctxRel_cons; [exact (ctxRel_diagR _ _ _ _ HG) | | |]; cbn; do 2 eexists;
          (split; [reflexivity | split; [reflexivity |]]);
          first [exact H3 | exact (proj2 (relC_diag (denC B) _ _ _) H3)]. }
      split; [| split].
      + apply (rc_expand B ρ _ _ _ _ Hρ (fixN_step n ML) (fixN_step n MR) H2' H3').
        unfold ML, MR. rewrite !usubst1_up. apply IH; [exact Hρ |].
        apply ctxRel_cons; [exact HG | | |]; cbn; do 2 eexists; (split; [reflexivity | split; [reflexivity |]]);
          first [exact H1 | exact H2 | exact H3].
      + exact (per_expand _ _ _ _ _ (fixN_step n ML) (fixN_step n ML) H2').
      + exact (per_expand _ _ _ _ _ (fixN_step n MR) (fixN_step n MR) H3'). }
  apply (closedR_fix_approx _ _ _ _ _ (relC_closed _ ρ Hρ)); [| | intros n; apply (Happ n)];
    apply per_fix_approx; intros n; apply (Happ n).
Qed.

(* ---------- The fundamental lemma ---------- *)

Theorem fundamental :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> Γ ⊨v erv V : A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> Γ ⊨c erc M : B).
Proof.
  apply (typed_ind L); intros; cbn [erv erc]; try discriminate.
  - (* var *) apply compat_var; assumption.
  - (* true *) apply compat_tru.
  - (* false *) apply compat_fls.
  - (* pair *) apply compat_pair; assumption.
  - (* thunk *) apply compat_thunk; assumption.
  - (* force *) apply compat_force; assumption.
  - (* λ *) apply compat_lam; assumption.
  - (* app *) eapply compat_app; eassumption.
  - (* ΛX *) apply compat_tlamV; assumption.
  - (* M[A] *) apply compat_tappV; assumption.
  - (* ΛX̲ *) apply compat_tlamC; assumption.
  - (* M[B̲] *) apply compat_tappC; assumption.
  - (* rec_𝔹 *) apply compat_recB; assumption.
  - (* rec_× *) eapply compat_recProd; eassumption.
  - (* halt *) apply compat_halt; assumption.
  - (* ℧ *) apply compat_err.
  - (* fix *) apply compat_fix; assumption.
Qed.

(* a closed L computation is in the PER of its type, at every environment *)
Corollary fundamental_closed Σ M B η :
  L ∣ Σ ∣ [] ⊢c M : B -> ⟦ B ⟧ᶜᵖ η (erc M) (erc M).
Proof.
  intros H. apply (relC_diag (denC B)). rewrite <- (instId'_uc (erc M)).
  apply (proj2 fundamental _ _ _ _ H (diag η) var_uv var_uv);
    [apply wf_diag | intros [|x] A E; discriminate].
Qed.
