(* The fundamental lemma: every PL-typed term, erased, is related to itself.
     Γ ⊢PL M : B̲,  ρ well formed,  γ ~ γ' at Γ   ⟹   ⟦B̲⟧ρ (γ ⌊M⌋) (γ' ⌊M⌋)
   where γ ~ γ' relates each variable at its type and keeps each side in the domain. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export SemSubst Erase.
Import ListNotations.

Lemma fixN_step n M : UFixN (S n) M ⤳* usubst1 M (UThunk (UFixN n M)).
Proof. econstructor; [constructor | constructor]. Qed.

(* ---------- Related substitutions ---------- *)

Definition Grel (ρ : renv) (Γ : list vty) (γ γ' : nat -> uv) : Prop :=
  forall x A, nth_error Γ x = Some A ->
    tRV (semV A) ρ (γ x) (γ' x) /\ tPV (semV A) (eL ρ) (γ x) (γ x) /\ tPV (semV A) (eR ρ) (γ' x) (γ' x).

Lemma Grel_cons ρ Γ γ γ' A v w :
  Grel ρ Γ γ γ' -> tRV (semV A) ρ v w -> tPV (semV A) (eL ρ) v v -> tPV (semV A) (eR ρ) w w ->
  Grel ρ (A :: Γ) (scons v γ) (scons w γ').
Proof. intros H H1 H2 H3 [|x] B E; cbn in E; [injection E as <-; auto | apply H, E]. Qed.

Lemma Grel_diagL ρ Γ γ γ' : Grel ρ Γ γ γ' -> Grel (diag (eL ρ)) Γ γ γ.
Proof.
  intros H x A E. destruct (H x A E) as (_ & HL & _). cbn.
  split; [apply (tRV_id (semV A)), HL | split; exact HL].
Qed.

Lemma Grel_diagR ρ Γ γ γ' : Grel ρ Γ γ γ' -> Grel (diag (eR ρ)) Γ γ' γ'.
Proof.
  intros H x A E. destruct (H x A E) as (_ & _ & HR). cbn.
  split; [apply (tRV_id (semV A)), HR | split; exact HR].
Qed.

Lemma Grel_shiftV ρ Γ γ γ' P Q R :
  Grel ρ Γ γ γ' -> Grel (rconsV P Q R ρ) (shiftV Γ) γ γ'.
Proof.
  intros H x A' E. unfold shiftV in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  destruct (H x A EA) as (H1 & H2 & H3). cbn.
  split; [apply (shiftV_R A P Q R ρ), H1 | split; [apply (shiftV_P A P (eL ρ)), H2 | apply (shiftV_P A Q (eR ρ)), H3]].
Qed.

Lemma Grel_shiftC ρ Γ γ γ' P Q R :
  Grel ρ Γ γ γ' -> Grel (rconsC P Q R ρ) (shiftC Γ) γ γ'.
Proof.
  intros H x A' E. unfold shiftC in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  destruct (H x A EA) as (H1 & H2 & H3). cbn.
  split; [apply (shiftC_R A P Q R ρ), H1 | split; [apply (shiftC_P A P (eL ρ)), H2 | apply (shiftC_P A Q (eR ρ)), H3]].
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

(* ---------- The fundamental lemma ---------- *)

Lemma ustep1 M N : M ⤳ N -> M ⤳* N.
Proof. intros H. econstructor; [exact H | constructor]. Qed.

(* the relation of a computation type is closed under expansion *)
Lemma rc_expand B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> tPC (semC B) (eL ρ) N N -> tPC (semC B) (eR ρ) N' N' ->
  tRC (semC B) ρ N N' -> tRC (semC B) ρ M M'.
Proof.
  intros Hρ H H' HN HN' HR. apply (closedR_expand _ _ _ _ N _ N' (tRC_closed _ ρ Hρ)); try assumption;
    eapply per_expand; eassumption.
Qed.

Lemma rc_expand1 B ρ M N M' N' :
  wf ρ -> M ⤳ N -> M' ⤳ N' -> tPC (semC B) (eL ρ) N N -> tPC (semC B) (eR ρ) N' N' ->
  tRC (semC B) ρ N N' -> tRC (semC B) ρ M M'.
Proof. intros Hρ H H'. apply rc_expand; [exact Hρ | apply ustep1, H | apply ustep1, H']. Qed.

Lemma diag_domV A η v w : tRV (semV A) (diag η) v w -> tPV (semV A) η v w.
Proof. apply (tRV_id (semV A)). Qed.
Lemma diag_domC B η c d : tRC (semC B) (diag η) c d -> tPC (semC B) η c d.
Proof. apply (tRC_id (semC B)). Qed.

Theorem fundamental :
  (forall Σ Γ V A, PL ∣ Σ ∣ Γ ⊢v V : A -> forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' ->
     tRV (semV A) ρ (subst_uv γ (erv V)) (subst_uv γ' (erv V))) /\
  (forall Σ Γ M B, PL ∣ Σ ∣ Γ ⊢c M : B -> forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' ->
     tRC (semC B) ρ (subst_uc γ (erc M)) (subst_uc γ' (erc M))).
Proof.
  apply (typed_ind PL).
  - (* var *) intros Σ Γ n A e ρ γ γ' Hρ HG. apply (HG n A e).
  - (* true *) intros. cbn. left; split; reflexivity.
  - (* false *) intros. cbn. right; split; reflexivity.
  - (* pair *) intros Σ Γ V W A A' _ IH1 _ IH2 ρ γ γ' Hρ HG. cbn.
    do 4 eexists. split; [reflexivity | split; [reflexivity | split; [apply IH1 | apply IH2]; assumption]].
  - (* thunk *) intros Σ Γ M B _ IH ρ γ γ' Hρ HG. cbn.
    do 2 eexists. split; [reflexivity | split; [reflexivity | apply IH; assumption]].
  - (* inj *) intros; discriminate.
  - (* name *) intros; discriminate.
  - (* force *) intros Σ Γ V B _ IH ρ γ γ' Hρ HG. cbn.
    pose proof (IH ρ γ γ' Hρ HG) as (c & d & E1 & E2 & H).
    pose proof (IH _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)) as (c1 & c2 & F1 & F2 & HL).
    pose proof (IH _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)) as (d1 & d2 & G1 & G2 & HR).
    rewrite E1 in F1, F2. injection F1 as <-. injection F2 as <-.
    rewrite E2 in G1, G2. injection G1 as <-. injection G2 as <-.
    rewrite E1, E2. exact (rc_expand1 B ρ _ _ _ _ Hρ (US_Force c) (US_Force d) (diag_domC _ _ _ _ HL) (diag_domC _ _ _ _ HR) H).
  - (* λ *) intros Σ Γ A M B _ _ IH ρ γ γ' Hρ HG. cbn. intros v w Hv Hw Hr.
    apply (rc_expand1 B ρ _ _ _ _ Hρ (US_Beta _ _) (US_Beta _ _)); rewrite !usubst1_up.
    + apply diag_domC, IH; [apply wf_diag |]. apply Grel_cons; [exact (Grel_diagL _ _ _ _ HG) | apply (tRV_id (semV A)) | |]; exact Hv.
    + apply diag_domC, IH; [apply wf_diag |]. apply Grel_cons; [exact (Grel_diagR _ _ _ _ HG) | apply (tRV_id (semV A)) | |]; exact Hw.
    + apply IH; [exact Hρ | apply Grel_cons; assumption].
  - (* app *) intros Σ Γ M V A B _ IHM _ IHV ρ γ γ' Hρ HG. cbn.
    pose proof (IHV _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)) as HVL. apply diag_domV in HVL.
    pose proof (IHV _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)) as HVR. apply diag_domV in HVR.
    exact (IHM ρ γ γ' Hρ HG _ _ HVL HVR (IHV ρ γ γ' Hρ HG)).
  - (* ΛX *) intros Σ Γ M B _ IH ρ γ γ' Hρ HG. cbn. intros P Q R HR.
    apply IH; [apply wf_rconsV; assumption | apply Grel_shiftV, HG].
  - (* M[A] *) intros Σ Γ M B A _ _ IH ρ γ γ' Hρ HG. cbn [erc].
    apply (sem_vinst B A ρ). pose proof (IH ρ γ γ' Hρ HG) as H. cbn in H.
    apply H, (tRV_sat (semV A) ρ Hρ).
  - (* ΛX̲ *) intros Σ Γ M B _ IH ρ γ γ' Hρ HG. cbn. intros P Q R HR HC.
    apply IH; [apply wf_rconsC; assumption | apply Grel_shiftC, HG].
  - (* M[B̲] *) intros Σ Γ M B B' _ _ IH ρ γ γ' Hρ HG. cbn [erc].
    apply (sem_cinst B B' ρ). pose proof (IH ρ γ γ' Hρ HG) as H. cbn in H.
    apply H; [apply (tRC_sat (semC B') ρ Hρ) | apply (tRC_closed (semC B') ρ Hρ)].
  - (* rec_𝔹 *) intros Σ Γ V M N B _ IHV _ IHM _ IHN ρ γ γ' Hρ HG. cbn.
    pose proof (IHV ρ γ γ' Hρ HG) as HV. cbn in HV.
    destruct HV as [[E1 E2] | [E1 E2]]; rewrite E1, E2.
    + apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecT _ _) (US_RecT _ _)); [apply diag_domC, IHM | apply diag_domC, IHM | apply IHM];
        first [apply wf_diag | exact Hρ | exact (Grel_diagL _ _ _ _ HG) | exact (Grel_diagR _ _ _ _ HG) | exact HG].
    + apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecF _ _) (US_RecF _ _)); [apply diag_domC, IHN | apply diag_domC, IHN | apply IHN];
        first [apply wf_diag | exact Hρ | exact (Grel_diagL _ _ _ _ HG) | exact (Grel_diagR _ _ _ _ HG) | exact HG].
  - (* rec_× *) intros Σ Γ V M A A' B _ IHV _ IHM ρ γ γ' Hρ HG. cbn.
    pose proof (IHV ρ γ γ' Hρ HG) as (v1 & v2 & w1 & w2 & E1 & E2 & H1 & H2).
    pose proof (IHV _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)) as (a1 & a2 & b1 & b2 & F1 & F2 & L1 & L2).
    pose proof (IHV _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)) as (c1 & c2 & d1 & d2 & G1 & G2 & R1 & R2).
    rewrite E1 in F1, F2. injection F1 as <- <-. injection F2 as <- <-.
    rewrite E2 in G1, G2. injection G1 as <- <-. injection G2 as <- <-.
    pose proof L1 as L1'. pose proof L2 as L2'. pose proof R1 as R1'. pose proof R2 as R2'.
    apply diag_domV in L1, R1, L2, R2.
    rewrite E1, E2.
    apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecProd _ _ _) (US_RecProd _ _ _)); rewrite !usubst2_up.
    + apply diag_domC, IHM; [apply wf_diag |].
      apply Grel_cons; [apply Grel_cons; [exact (Grel_diagL _ _ _ _ HG) | | |] | | |]; assumption.
    + apply diag_domC, IHM; [apply wf_diag |].
      apply Grel_cons; [apply Grel_cons; [exact (Grel_diagR _ _ _ _ HG) | | |] | | |]; assumption.
    + apply IHM; [exact Hρ |]. apply Grel_cons; try apply Grel_cons; assumption.
  - (* halt *) intros Σ Γ V _ IHV ρ γ γ' Hρ HG. cbn.
    pose proof (IHV ρ γ γ' Hρ HG) as HV. cbn in HV.
    destruct HV as [[E1 E2] | [E1 E2]]; rewrite E1, E2; apply TT_incl; right; right; do 2 eexists;
      (split; [split; [constructor | constructor] |]); (split; [split; [constructor | constructor] |]);
      (split; [discriminate |]); (split; [discriminate |]);
      eexists; (split; [reflexivity | split; [reflexivity |]]);
      first [left; split; reflexivity | right; split; reflexivity].
  - (* ℧ *) intros Σ Γ B _ ρ γ γ' Hρ HG. cbn. exact (closedR_err _ _ _ (tRC_closed (semC B) ρ Hρ) (per_err _) (per_err _)).
  - (* fix *) intros Σ Γ B M _ _ IH ρ γ γ' Hρ HG. cbn.
    set (ML := subst_uc (up_uv_uv γ) (erc M)). set (MR := subst_uc (up_uv_uv γ') (erc M)).
    assert (Happ : forall n, tRC (semC B) ρ (UFixN n ML) (UFixN n MR) /\
                             tPC (semC B) (eL ρ) (UFixN n ML) (UFixN n ML) /\
                             tPC (semC B) (eR ρ) (UFixN n MR) (UFixN n MR)).
    { induction n as [|n (H1 & H2 & H3)].
      - split; [| split]; [apply (closedR_fix0 _ _ _ _ _ (tRC_closed _ ρ Hρ)) | |]; apply per_fix0.
      - assert (H2' : tPC (semC B) (eL ρ) (usubst1 ML (UThunk (UFixN n ML))) (usubst1 ML (UThunk (UFixN n ML)))).
        { apply diag_domC. unfold ML. rewrite !usubst1_up. apply IH; [apply wf_diag |].
          apply Grel_cons; [exact (Grel_diagL _ _ _ _ HG) | | |]; cbn; do 2 eexists;
            (split; [reflexivity | split; [reflexivity |]]);
            first [exact H2 | exact (proj2 (tRC_id (semC B) _ _ _) H2)]. }
        assert (H3' : tPC (semC B) (eR ρ) (usubst1 MR (UThunk (UFixN n MR))) (usubst1 MR (UThunk (UFixN n MR)))).
        { apply diag_domC. unfold MR. rewrite !usubst1_up. apply IH; [apply wf_diag |].
          apply Grel_cons; [exact (Grel_diagR _ _ _ _ HG) | | |]; cbn; do 2 eexists;
            (split; [reflexivity | split; [reflexivity |]]);
            first [exact H3 | exact (proj2 (tRC_id (semC B) _ _ _) H3)]. }
        split; [| split].
        + apply (rc_expand B ρ _ _ _ _ Hρ (fixN_step n ML) (fixN_step n MR) H2' H3').
          unfold ML, MR. rewrite !usubst1_up. apply IH; [exact Hρ |].
          apply Grel_cons; [exact HG | | |]; cbn; do 2 eexists; (split; [reflexivity | split; [reflexivity |]]);
            first [exact H1 | exact H2 | exact H3].
        + exact (per_expand _ _ _ _ _ (fixN_step n ML) (fixN_step n ML) H2').
        + exact (per_expand _ _ _ _ _ (fixN_step n MR) (fixN_step n MR) H3'). }
    apply (closedR_fix_approx _ _ _ _ _ (tRC_closed _ ρ Hρ)); [| | intros n; apply (Happ n)];
      apply per_fix_approx; intros n; apply (Happ n).
  - (* new *) intros; discriminate.
  - (* rec_OSum *) intros; discriminate.
Qed.

(* a closed PL computation is in the PER of its type, at every environment *)
Corollary fundamental_closed Σ M B η :
  PL ∣ Σ ∣ [] ⊢c M : B -> tPC (semC B) η (erc M) (erc M).
Proof.
  intros H. apply (tRC_id (semC B)). rewrite <- (instId'_uc (erc M)).
  apply (proj2 fundamental _ _ _ _ H); [apply wf_diag | intros [|x] A E; discriminate].
Qed.
