(* The fundamental lemma: every L-typed term, erased, is related to itself.
   Semantic equivalence of realizers:
     Γ ⊨ M ≈ N : B̲   :=   ∀ ρ well formed, γ ~ γ' at Γ.   ⟦B̲⟧ρ (γ M) (γ' N)
   where γ ~ γ' relates each variable at its type and keeps each side in the domain.
   Semantic typing is the diagonal, Γ ⊨ M : B̲ := Γ ⊨ M ≈ M : B̲.
   Each typing rule of L has a compatibility lemma: the rule holds with ≈ in place of ⊢,
   on realizers, for two terms at once. Type abstraction and application are erased, so
   their lemmas keep the realizers and change only the type. The fundamental lemma is
   induction on typing, citing one compatibility lemma per rule:
     Γ ⊢L M : B̲   ⟹   Γ ⊨ ⌊M⌋ : B̲
   The same lemmas are the congruence cases of the equational theory (EqSound.v). *)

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

(* extending a substitution related to itself at the identity environment *)
Lemma ctxRel_cons_diag η Γ γ A v :
  ⟦ Γ ⟧ (diag η) γ γ -> ⟦ A ⟧ᵛᵖ η v v -> ⟦ A :: Γ ⟧ (diag η) (scons v γ) (scons v γ).
Proof. intros H Hv. apply ctxRel_cons; [exact H | apply (relV_diag (denV A)) | |]; exact Hv. Qed.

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

(* swapping the two sides *)
Lemma ctxRel_conv ρ Γ γ γ' : ⟦ Γ ⟧ ρ γ γ' -> ⟦ Γ ⟧ (rconv ρ) γ' γ.
Proof.
  intros H x A E. destruct (H x A E) as (H1 & H2 & H3).
  split; [apply (relV_swap (denV A)), H1 | split; assumption].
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

Lemma wf_rconv ρ : wf ρ -> wf (rconv ρ).
Proof.
  intros [HV HC]. split; [intros n; apply vsat_conv, HV |].
  intros n. destruct (HC n) as [H1 H2]. split; [apply csat_conv, H1 | apply closedR_conv, H2].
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

(* ---------- Anti-reduction and domains ---------- *)

Lemma ustep1 M N : M ⤳ N -> M ⤳* N.
Proof. intros H. econstructor; [exact H | constructor]. Qed.

(* the relation of a computation type is closed under anti-reduction *)
Lemma rc_antired B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> ⟦ B ⟧ᶜᵖ (envL ρ) N N -> ⟦ B ⟧ᶜᵖ (envR ρ) N' N' ->
  ⟦ B ⟧ᶜ ρ N N' -> ⟦ B ⟧ᶜ ρ M M'.
Proof.
  intros Hρ H H' HN HN' HR. apply (closedR_antired _ _ _ _ N _ N' (relC_closed _ ρ Hρ)); try assumption;
    eapply per_antired; eassumption.
Qed.

Lemma rc_antired1 B ρ M N M' N' :
  wf ρ -> M ⤳ N -> M' ⤳ N' -> ⟦ B ⟧ᶜᵖ (envL ρ) N N -> ⟦ B ⟧ᶜᵖ (envR ρ) N' N' ->
  ⟦ B ⟧ᶜ ρ N N' -> ⟦ B ⟧ᶜ ρ M M'.
Proof. intros Hρ H H'. apply rc_antired; [exact Hρ | apply ustep1, H | apply ustep1, H']. Qed.

Lemma diag_domV A η v w : ⟦ A ⟧ᵛ (diag η) v w -> ⟦ A ⟧ᵛᵖ η v w.
Proof. apply (relV_diag (denV A)). Qed.
Lemma diag_domC B η c d : ⟦ B ⟧ᶜ (diag η) c d -> ⟦ B ⟧ᶜᵖ η c d.
Proof. apply (relC_diag (denC B)). Qed.

(* ---------- Semantic equivalence ---------- *)

Definition models_v (Γ : list vty) (V W : uv) (A : vty) : Prop :=
  forall ρ γ γ', wf ρ -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛ ρ (subst_uv γ V) (subst_uv γ' W).
Definition models_c (Γ : list vty) (M N : uc) (B : cty) : Prop :=
  forall ρ γ γ', wf ρ -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ B ⟧ᶜ ρ (subst_uc γ M) (subst_uc γ' N).

Notation "Γ ⊨v V ≈ W : A" := (models_v Γ V W A) (at level 70, V at next level, W at next level).
Notation "Γ ⊨c M ≈ N : B" := (models_c Γ M N B) (at level 70, M at next level, N at next level).
Notation "Γ ⊨v V : A" := (models_v Γ V V A) (at level 70, V at next level).
Notation "Γ ⊨c M : B" := (models_c Γ M M B) (at level 70, M at next level).

(* each side of a semantic equivalence lies in the PER of its type *)
Lemma models_v_dom Γ V W A η γ :
  Γ ⊨v V ≈ W : A -> ⟦ Γ ⟧ (diag η) γ γ ->
  ⟦ A ⟧ᵛᵖ η (subst_uv γ V) (subst_uv γ V) /\ ⟦ A ⟧ᵛᵖ η (subst_uv γ W) (subst_uv γ W).
Proof.
  intros H HG. pose proof (diag_domV _ _ _ _ (H _ _ _ (wf_diag η) HG)) as E.
  split; [exact (vdom_l _ _ _ E) | exact (vdom_r _ _ _ E)].
Qed.
Lemma models_c_dom Γ M N B η γ :
  Γ ⊨c M ≈ N : B -> ⟦ Γ ⟧ (diag η) γ γ ->
  ⟦ B ⟧ᶜᵖ η (subst_uc γ M) (subst_uc γ M) /\ ⟦ B ⟧ᶜᵖ η (subst_uc γ N) (subst_uc γ N).
Proof.
  intros H HG. pose proof (diag_domC _ _ _ _ (H _ _ _ (wf_diag η) HG)) as E.
  split; [exact (cdom_l _ _ _ E) | exact (cdom_r _ _ _ E)].
Qed.

(* the left side under γ, the right side under γ' *)
Lemma models_v_domL Γ V W A ρ γ γ' : Γ ⊨v V ≈ W : A -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛᵖ (envL ρ) (subst_uv γ V) (subst_uv γ V).
Proof. intros H HG. exact (proj1 (models_v_dom _ _ _ _ _ _ H (ctxRel_diagL _ _ _ _ HG))). Qed.
Lemma models_v_domR Γ V W A ρ γ γ' : Γ ⊨v V ≈ W : A -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ A ⟧ᵛᵖ (envR ρ) (subst_uv γ' W) (subst_uv γ' W).
Proof. intros H HG. exact (proj2 (models_v_dom _ _ _ _ _ _ H (ctxRel_diagR _ _ _ _ HG))). Qed.
Lemma models_c_domL Γ M N B ρ γ γ' : Γ ⊨c M ≈ N : B -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ B ⟧ᶜᵖ (envL ρ) (subst_uc γ M) (subst_uc γ M).
Proof. intros H HG. exact (proj1 (models_c_dom _ _ _ _ _ _ H (ctxRel_diagL _ _ _ _ HG))). Qed.
Lemma models_c_domR Γ M N B ρ γ γ' : Γ ⊨c M ≈ N : B -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ B ⟧ᶜᵖ (envR ρ) (subst_uc γ' N) (subst_uc γ' N).
Proof. intros H HG. exact (proj2 (models_c_dom _ _ _ _ _ _ H (ctxRel_diagR _ _ _ _ HG))). Qed.

(* ---------- Compatibility: values ---------- *)

Lemma compat_var Γ n A : nth_error Γ n = Some A -> Γ ⊨v var_uv n : A.
Proof. intros E ρ γ γ' Hρ HG. apply (HG n A E). Qed.

Lemma compat_tru Γ : Γ ⊨v UTru : TBool.
Proof. intros ρ γ γ' _ _. cbn. left; split; reflexivity. Qed.

Lemma compat_fls Γ : Γ ⊨v UFls : TBool.
Proof. intros ρ γ γ' _ _. cbn. right; split; reflexivity. Qed.

Lemma compat_pair Γ V V' W W' A A' :
  Γ ⊨v V ≈ V' : A -> Γ ⊨v W ≈ W' : A' -> Γ ⊨v UPair V W ≈ UPair V' W' : TProd A A'.
Proof.
  intros H1 H2 ρ γ γ' Hρ HG. cbn.
  do 4 eexists. split; [reflexivity | split; [reflexivity | split; [apply H1 | apply H2]; assumption]].
Qed.

Lemma compat_thunk Γ M N B : Γ ⊨c M ≈ N : B -> Γ ⊨v UThunk M ≈ UThunk N : TU B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn.
  do 2 eexists. split; [reflexivity | split; [reflexivity | apply H; assumption]].
Qed.

(* ---------- Compatibility: computations ---------- *)

Lemma compat_force Γ V W B : Γ ⊨v V ≈ W : TU B -> Γ ⊨c UForce V ≈ UForce W : B.
Proof.
  intros HV ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as (c & d & E1 & E2 & H).
  pose proof (HV _ _ _ (wf_diag (envL ρ)) (ctxRel_diagL _ _ _ _ HG)) as (c1 & c2 & F1 & _ & HL).
  pose proof (HV _ _ _ (wf_diag (envR ρ)) (ctxRel_diagR _ _ _ _ HG)) as (d1 & d2 & _ & G2 & HR).
  rewrite E1 in F1. injection F1 as <-. rewrite E2 in G2. injection G2 as <-.
  rewrite E1, E2.
  exact (rc_antired1 B ρ _ _ _ _ Hρ (US_Force c) (US_Force d)
           (cdom_l _ _ _ (diag_domC _ _ _ _ HL)) (cdom_r _ _ _ (diag_domC _ _ _ _ HR)) H).
Qed.

Lemma compat_lam Γ A M N B : (A :: Γ) ⊨c M ≈ N : B -> Γ ⊨c ULam M ≈ ULam N : TArr A B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros v w Hv Hw Hr.
  apply (rc_antired1 B ρ _ _ _ _ Hρ (US_Beta _ _) (US_Beta _ _)); rewrite !usubst1_up.
  - exact (proj1 (models_c_dom _ _ _ _ _ _ H (ctxRel_cons_diag _ _ _ _ _ (ctxRel_diagL _ _ _ _ HG) Hv))).
  - exact (proj2 (models_c_dom _ _ _ _ _ _ H (ctxRel_cons_diag _ _ _ _ _ (ctxRel_diagR _ _ _ _ HG) Hw))).
  - apply H; [exact Hρ | apply ctxRel_cons; assumption].
Qed.

Lemma compat_app Γ M N V W A B :
  Γ ⊨c M ≈ N : TArr A B -> Γ ⊨v V ≈ W : A -> Γ ⊨c UApp M V ≈ UApp N W : B.
Proof.
  intros HM HV ρ γ γ' Hρ HG. cbn.
  exact (HM ρ γ γ' Hρ HG _ _ (models_v_domL _ _ _ _ _ _ _ HV HG) (models_v_domR _ _ _ _ _ _ _ HV HG) (HV ρ γ γ' Hρ HG)).
Qed.

(* ΛX. M erases to M: abstraction changes only the type *)
Lemma compat_tlamV Γ M N B : shiftV Γ ⊨c M ≈ N : B -> Γ ⊨c M ≈ N : TAllV B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR.
  apply H; [apply wf_extV; assumption | apply ctxRel_shiftV, HG].
Qed.

Lemma compat_tappV Γ M N B A : Γ ⊨c M ≈ N : TAllV B -> Γ ⊨c M ≈ N : vinst B A.
Proof.
  intros H ρ γ γ' Hρ HG. apply (den_vinst B A ρ).
  pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1. apply H1, (relV_sat (denV A) ρ Hρ).
Qed.

Lemma compat_tlamC Γ M N B : shiftC Γ ⊨c M ≈ N : B -> Γ ⊨c M ≈ N : TAllC B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR HC.
  apply H; [apply wf_extC; assumption | apply ctxRel_shiftC, HG].
Qed.

Lemma compat_tappC Γ M N B B' : Γ ⊨c M ≈ N : TAllC B -> Γ ⊨c M ≈ N : cinst B B'.
Proof.
  intros H ρ γ γ' Hρ HG. apply (den_cinst B B' ρ).
  pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1.
  apply H1; [apply (relC_sat (denC B') ρ Hρ) | apply (relC_closed (denC B') ρ Hρ)].
Qed.

Lemma compat_recB Γ V V' M M' N N' B :
  Γ ⊨v V ≈ V' : TBool -> Γ ⊨c M ≈ M' : B -> Γ ⊨c N ≈ N' : B ->
  Γ ⊨c URecB V M N ≈ URecB V' M' N' : B.
Proof.
  intros HV HM HN ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as H. cbn in H.
  destruct H as [[E1 E2] | [E1 E2]]; rewrite E1, E2.
  - apply (rc_antired1 B ρ _ _ _ _ Hρ (US_RecT _ _) (US_RecT _ _));
      [eapply models_c_domL | eapply models_c_domR | apply HM]; eassumption.
  - apply (rc_antired1 B ρ _ _ _ _ Hρ (US_RecF _ _) (US_RecF _ _));
      [eapply models_c_domL | eapply models_c_domR | apply HN]; eassumption.
Qed.

Lemma compat_recProd Γ V W M N A A' B :
  Γ ⊨v V ≈ W : TProd A A' -> (A' :: A :: Γ) ⊨c M ≈ N : B -> Γ ⊨c URecProd V M ≈ URecProd W N : B.
Proof.
  intros HV HM ρ γ γ' Hρ HG. cbn.
  pose proof (HV ρ γ γ' Hρ HG) as (v1 & v2 & w1 & w2 & E1 & E2 & H1 & H2).
  pose proof (HV _ _ _ (wf_diag (envL ρ)) (ctxRel_diagL _ _ _ _ HG)) as (a1 & a2 & b1 & b2 & F1 & _ & L1 & L2).
  pose proof (HV _ _ _ (wf_diag (envR ρ)) (ctxRel_diagR _ _ _ _ HG)) as (c1 & c2 & d1 & d2 & _ & G2 & R1 & R2).
  rewrite E1 in F1. injection F1 as <- <-. rewrite E2 in G2. injection G2 as <- <-.
  apply diag_domV, vdom_l in L1. apply diag_domV, vdom_l in L2.
  apply diag_domV, vdom_r in R1. apply diag_domV, vdom_r in R2.
  rewrite E1, E2.
  apply (rc_antired1 B ρ _ _ _ _ Hρ (US_RecProd _ _ _) (US_RecProd _ _ _)); rewrite !usubst2_up.
  - apply (models_c_dom _ _ _ _ _ _ HM).
    apply ctxRel_cons_diag; [apply ctxRel_cons_diag; [exact (ctxRel_diagL _ _ _ _ HG) |] |]; assumption.
  - apply (models_c_dom _ _ _ _ _ _ HM).
    apply ctxRel_cons_diag; [apply ctxRel_cons_diag; [exact (ctxRel_diagR _ _ _ _ HG) |] |]; assumption.
  - apply HM; [exact Hρ |]. apply ctxRel_cons; try apply ctxRel_cons; assumption.
Qed.

Lemma compat_halt Γ V W : Γ ⊨v V ≈ W : TBool -> Γ ⊨c UHalt V ≈ UHalt W : TObs.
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

(* a thunk is in the PER of U B̲ when its body is in the PER of B̲ *)
Lemma per_thunk B η c : ⟦ B ⟧ᶜᵖ η c c -> ⟦ TU B ⟧ᵛᵖ η (UThunk c) (UThunk c).
Proof. intros Hc. cbn. do 2 eexists. split; [reflexivity | split; [reflexivity | exact Hc]]. Qed.

(* fixpoint induction: every approximant is related, so fix is *)
Lemma compat_fix Γ B M N : (TU B :: Γ) ⊨c M ≈ N : B -> Γ ⊨c UFix M ≈ UFix N : B.
Proof.
  intros IH ρ γ γ' Hρ HG. cbn.
  set (ML := subst_uc (up_uv_uv γ) M). set (MR := subst_uc (up_uv_uv γ') N).
  assert (Happ : forall n, ⟦ B ⟧ᶜ ρ (UFixN n ML) (UFixN n MR) /\
                           ⟦ B ⟧ᶜᵖ (envL ρ) (UFixN n ML) (UFixN n ML) /\
                           ⟦ B ⟧ᶜᵖ (envR ρ) (UFixN n MR) (UFixN n MR)).
  { induction n as [|n (H1 & H2 & H3)].
    - split; [| split]; [apply (closedR_fix0 _ _ _ _ _ (relC_closed _ ρ Hρ)) | |]; apply per_fix0.
    - assert (H2' : ⟦ B ⟧ᶜᵖ (envL ρ) (usubst1 ML (UThunk (UFixN n ML))) (usubst1 ML (UThunk (UFixN n ML)))).
      { unfold ML. rewrite !usubst1_up. apply (models_c_dom _ _ _ _ _ _ IH).
        apply ctxRel_cons_diag; [exact (ctxRel_diagL _ _ _ _ HG) | apply per_thunk, H2]. }
      assert (H3' : ⟦ B ⟧ᶜᵖ (envR ρ) (usubst1 MR (UThunk (UFixN n MR))) (usubst1 MR (UThunk (UFixN n MR)))).
      { unfold MR. rewrite !usubst1_up. apply (models_c_dom _ _ _ _ _ _ IH).
        apply ctxRel_cons_diag; [exact (ctxRel_diagR _ _ _ _ HG) | apply per_thunk, H3]. }
      split; [| split].
      + apply (rc_antired B ρ _ _ _ _ Hρ (fixN_step n ML) (fixN_step n MR) H2' H3').
        unfold ML, MR. rewrite !usubst1_up. apply IH; [exact Hρ |].
        apply ctxRel_cons; [exact HG | | apply per_thunk, H2 | apply per_thunk, H3].
        cbn; do 2 eexists; (split; [reflexivity | split; [reflexivity | exact H1]]).
      + exact (per_antired _ _ _ _ _ (fixN_step n ML) (fixN_step n ML) H2').
      + exact (per_antired _ _ _ _ _ (fixN_step n MR) (fixN_step n MR) H3'). }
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
