(* Unwinding: a run that reaches an observation uses fix only finitely often.
   ap m e e' says e' is e with some occurrences of fix x. M replaced by fixⱼ x. M' with
   j ≥ m, and everything else related structurally. Two simulations:
     forward    a run of e of L steps is matched by e' when ap L e e'
                (each step of e costs at most one unit of the budget)
     backward   a run of e' is matched by e when ap 0 e e'
                (fixⱼ only does a prefix of what fix does; on fix₀ the left stutters)
   Control and choice steps are matched step for step: related stacks give related
   escapes, abort discards both stacks, and both sides read the same script.
   An observation is related only to itself, so
     unwind_fix    plug k (fix M) observes T on s   ⟹  some plug k (fixₙ M) does
     unwind_fixN   plug k (fixₙ M) observes T on s  ⟹  plug k (fix M) does. *)

From Stdlib Require Import List Lia.
Require Import core unscoped.
From Revive.FreshParam.Realizers Require Export Execution.
Import ListNotations.

(* ---------- The approximation relation ---------- *)

Inductive apV (m : nat) : uv -> uv -> Prop :=
| AV_var n : apV m (var_uv n) (var_uv n)
| AV_Tru : apV m UTru UTru
| AV_Fls : apV m UFls UFls
| AV_Pair V V' W W' : apV m V V' -> apV m W W' -> apV m (UPair V W) (UPair V' W')
| AV_Zero : apV m UZero UZero
| AV_Succ V V' : apV m V V' -> apV m (USucc V) (USucc V')
| AV_Thunk M M' : apC m M M' -> apV m (UThunk M) (UThunk M')
with apC (m : nat) : uc -> uc -> Prop :=
| AC_Force V V' : apV m V V' -> apC m (UForce V) (UForce V')
| AC_Lam M M' : apC m M M' -> apC m (ULam M) (ULam M')
| AC_App M M' V V' : apC m M M' -> apV m V V' -> apC m (UApp M V) (UApp M' V')
| AC_RecB V V' M M' N N' :
    apV m V V' -> apC m M M' -> apC m N N' -> apC m (URecB V M N) (URecB V' M' N')
| AC_RecProd V V' M M' : apV m V V' -> apC m M M' -> apC m (URecProd V M) (URecProd V' M')
| AC_RecNat V V' M M' N N' :
    apV m V V' -> apC m M M' -> apC m N N' -> apC m (URecNat V M N) (URecNat V' M' N')
| AC_Halt V V' : apV m V V' -> apC m (UHalt V) (UHalt V')
| AC_Err : apC m UErr UErr
| AC_Fix M M' : apC m M M' -> apC m (UFix M) (UFix M')
| AC_FixN j M M' : apC m M M' -> apC m (UFixN j M) (UFixN j M')
| AC_Approx j M M' : m <= j -> apC m M M' -> apC m (UFix M) (UFixN j M')
| AC_Catch M M' : apC m M M' -> apC m (UCatch M) (UCatch M')
| AC_Abort M M' : apC m M M' -> apC m (UAbort M) (UAbort M')
| AC_Choose L L' R R' : apC m L L' -> apC m R R' -> apC m (UChoose L R) (UChoose L' R').

Scheme apV_ind' := Induction for apV Sort Prop
  with apC_ind' := Induction for apC Sort Prop.
Combined Scheme ap_ind from apV_ind', apC_ind'.

Scheme uv_ind' := Induction for uv Sort Prop
  with uc_ind' := Induction for uc Sort Prop.
Combined Scheme uv_uc_ind from uv_ind', uc_ind'.

(* everything approximates itself *)
Lemma ap_refl m : (forall V, apV m V V) /\ (forall M, apC m M M).
Proof. apply uv_uc_ind; intros; constructor; auto. Qed.

(* a smaller budget is easier to meet *)
Lemma ap_mono m :
  (forall V V', apV m V V' -> forall m', m' <= m -> apV m' V V') /\
  (forall M M', apC m M M' -> forall m', m' <= m -> apC m' M M').
Proof. apply ap_ind; intros; econstructor; eauto; lia. Qed.

Lemma ap_ren m :
  (forall V V', apV m V V' -> forall ξ, apV m (ren_uv ξ V) (ren_uv ξ V')) /\
  (forall M M', apC m M M' -> forall ξ, apC m (ren_uc ξ M) (ren_uc ξ M')).
Proof. apply ap_ind; intros; cbn; econstructor; eauto. Qed.

Definition ap_sub (m : nat) (σ σ' : nat -> uv) : Prop := forall n, apV m (σ n) (σ' n).

Lemma ap_sub_up m σ σ' : ap_sub m σ σ' -> ap_sub m (up_uv_uv σ) (up_uv_uv σ').
Proof.
  intros H [|n]; [constructor |]. unfold up_uv_uv, funcomp. cbn. apply (proj1 (ap_ren m)), H.
Qed.

Lemma ap_subst m :
  (forall V V', apV m V V' -> forall σ σ', ap_sub m σ σ' -> apV m (subst_uv σ V) (subst_uv σ' V')) /\
  (forall M M', apC m M M' -> forall σ σ', ap_sub m σ σ' -> apC m (subst_uc σ M) (subst_uc σ' M')).
Proof.
  apply ap_ind; intros; cbn;
    try (match goal with H : ap_sub _ _ _ |- _ => apply H end; fail).
  all: constructor; eauto 6 using ap_sub_up.
Qed.

Lemma ap_usubst1 m M M' V V' :
  apC m M M' -> apV m V V' -> apC m (usubst1 M V) (usubst1 M' V').
Proof.
  intros HM HV. apply (proj2 (ap_subst m) _ _ HM). intros [|n]; [exact HV | constructor].
Qed.

Lemma ap_usubst2 m M M' V V' W W' :
  apC m M M' -> apV m V V' -> apV m W W' -> apC m (usubst2 M V W) (usubst2 M' V' W').
Proof.
  intros HM HV HW. apply (proj2 (ap_subst m) _ _ HM). intros [|[|n]]; [exact HW | exact HV | constructor].
Qed.

(* terminals are related only to terminals *)
Lemma uterm_ap_l m M M' : apC m M M' -> uterm M -> uterm M'.
Proof. intros A H. inversion H; subst; inversion A; subst; constructor. Qed.

Lemma uterm_ap_r m M M' : apC m M M' -> uterm M' -> uterm M.
Proof. intros A H. inversion H; subst; inversion A; subst; constructor. Qed.

(* an observation is related only to itself *)
Lemma ap_obs T T' : obs T -> apC 0 T T' -> T' = T.
Proof.
  intros [-> | [-> | ->]] H; inversion H; subst;
    try (match goal with H : apV _ _ _ |- _ => inversion H; subst end); reflexivity.
Qed.

Lemma ap_obs_r T T' : obs T' -> apC 0 T T' -> T = T'.
Proof.
  intros [-> | [-> | ->]] H; inversion H; subst;
    try (match goal with H : apV _ _ _ |- _ => inversion H; subst end); reflexivity.
Qed.

(* ---------- Stacks and escapes ---------- *)

Definition apK (m : nat) : list uv -> list uv -> Prop := Forall2 (apV m).

Lemma apK_refl m k : apK m k k.
Proof. induction k; constructor; auto. apply ap_refl. Qed.

Lemma apK_ren m k k' : apK m k k' -> forall ξ, apK m (map (ren_uv ξ) k) (map (ren_uv ξ) k').
Proof.
  induction 1; intros ξ; cbn; constructor; [apply (proj1 (ap_ren m)), H | apply IHForall2].
Qed.

Lemma ap_plug2 m k k' : apK m k k' -> forall M M', apC m M M' -> apC m (plug k M) (plug k' M').
Proof. induction 1; cbn; intros; auto. apply IHForall2. constructor; assumption. Qed.

Lemma ap_plug m k M M' : apC m M M' -> apC m (plug k M) (plug k M').
Proof. apply ap_plug2, apK_refl. Qed.

Lemma ap_escape m k k' : apK m k k' -> apV m (escape k) (escape k').
Proof. intros H. do 3 constructor. apply ap_plug2; [apply apK_ren, H | do 2 constructor]. Qed.

(* ---------- One-step simulations ---------- *)

Ltac inv_ap := repeat match goal with
  | H : apV _ (UThunk _) _ |- _ => inversion H; subst; clear H
  | H : apV _ (UPair _ _) _ |- _ => inversion H; subst; clear H
  | H : apV _ UZero _ |- _ => inversion H; subst; clear H
  | H : apV _ (USucc _) _ |- _ => inversion H; subst; clear H
  | H : apV _ UTru _ |- _ => inversion H; subst; clear H
  | H : apV _ UFls _ |- _ => inversion H; subst; clear H
  | H : apC _ (ULam _) _ |- _ => inversion H; subst; clear H
  | H : apC _ UErr _ |- _ => inversion H; subst; clear H
  end.

(* the original takes a pure step: the approximant, with budget one higher, takes the same step *)
Lemma ap_fwd M N : M ⤳ N -> forall m M', apC (S m) M M' -> exists N', M' ⤳ N' /\ apC m N N'.
Proof.
  induction 1; intros m M0' HA; inversion HA; subst; inv_ap.
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor |]. apply ap_usubst1; eapply ap_mono; eauto.
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor |]. apply ap_usubst2; eapply ap_mono; eauto.
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor |]. apply ap_usubst1; eapply ap_mono; eauto.
  - (* fix against fix *)
    eexists; split; [constructor |]. apply ap_usubst1; [eapply ap_mono; eauto |].
    constructor. constructor. eapply ap_mono; eauto.
  - (* fix against fixⱼ, j ≥ m + 1: both unfold once *)
    destruct j as [|j]; [lia |]. eexists; split; [constructor |].
    apply ap_usubst1; [eapply ap_mono; eauto |]. constructor. apply AC_Approx; [lia |].
    eapply ap_mono; eauto.
  - eexists; split; [constructor |]. apply ap_usubst1; [eapply ap_mono; eauto |].
    constructor. constructor. eapply ap_mono; eauto.
  - eexists; split; [constructor |]. constructor. eapply ap_mono; eauto.
  - match goal with H : apC (S m) M _ |- _ => destruct (IHustep _ _ H) as [N' [Hs HN]] end.
    eexists (UApp N' _). split; [constructor; exact Hs |].
    constructor; [exact HN | eapply ap_mono; eauto].
  - eexists; split; [constructor | constructor].
Qed.

(* the approximant takes a pure step: the original takes the same step, or (on a fix₀
   loop against fix) none *)
Lemma ap_bwd M' N' : M' ⤳ N' -> forall M, apC 0 M M' -> exists N, (M ⤳ N \/ M = N) /\ apC 0 N N'.
Proof.
  induction 1; intros M0 HA; inversion HA; subst;
    repeat match goal with
    | H : apV _ _ (UThunk _) |- _ => inversion H; subst; clear H
    | H : apV _ _ (UPair _ _) |- _ => inversion H; subst; clear H
    | H : apV _ _ UZero |- _ => inversion H; subst; clear H
    | H : apV _ _ (USucc _) |- _ => inversion H; subst; clear H
    | H : apV _ _ UTru |- _ => inversion H; subst; clear H
    | H : apV _ _ UFls |- _ => inversion H; subst; clear H
    | H : apC _ _ (ULam _) |- _ => inversion H; subst; clear H
    | H : apC _ _ UErr |- _ => inversion H; subst; clear H
    end.
  - eexists; split; [left; constructor | assumption].
  - eexists; split; [left; constructor | apply ap_usubst1; assumption].
  - eexists; split; [left; constructor | assumption].
  - eexists; split; [left; constructor | assumption].
  - eexists; split; [left; constructor | apply ap_usubst2; assumption].
  - eexists; split; [left; constructor | assumption].
  - eexists; split; [left; constructor | apply ap_usubst1; assumption].
  - eexists; split; [left; constructor |]. apply ap_usubst1; [assumption |]. do 2 constructor. assumption.
  - (* fixₙ₊₁ against fixₙ₊₁ *)
    eexists; split; [left; constructor |]. apply ap_usubst1; [assumption |]. do 2 constructor. assumption.
  - (* fixₙ₊₁ against fix: fix unfolds once *)
    eexists; split; [left; constructor |]. apply ap_usubst1; [assumption |].
    constructor. apply AC_Approx; [lia | assumption].
  - (* fix₀ against fix₀: both loop *) eexists; split; [left; constructor | constructor; assumption].
  - (* fix₀ against fix: fix waits *)
    eexists; split; [right; reflexivity | apply AC_Approx; [lia | assumption]].
  - match goal with H : apC 0 ?X M |- _ => destruct (IHustep _ H) as [N [[Hs | <-] HN]] end.
    + eexists (UApp N _). split; [left; constructor; exact Hs | constructor; assumption].
    + eexists. split; [right; reflexivity | constructor; eassumption].
  - eexists; split; [left; constructor | constructor].
Qed.

(* control and choice steps are matched step for step, at the same budget *)
Lemma estep_fwd s k M s' N : estep s k M s' N ->
  forall m k' M', apK m k k' -> apC m M M' -> exists N', estep s k' M' s' N' /\ apC m N N'.
Proof.
  induction 1; intros m k' M0' K A; inversion A; subst.
  - eexists. split; [apply ES_Catch |].
    apply ap_plug2; [assumption |]. apply ap_usubst1; [assumption | apply ap_escape, K].
  - eexists. split; [apply ES_Abort | assumption].
  - eexists. split; [apply ES_Choose |].
    apply ap_plug2; [assumption |]. unfold select. destruct (hd false s); assumption.
  - match goal with HM : apC _ _ ?M1, HV : apV _ _ ?V1 |- _ =>
      destruct (IHestep m (V1 :: k') M1 (Forall2_cons _ _ HV K) HM) as (N' & E & AN) end.
    eexists. split; [apply ES_App, E | exact AN].
Qed.

Lemma estep_bwd s k' M' s' N' : estep s k' M' s' N' ->
  forall m k M, apK m k k' -> apC m M M' -> exists N, estep s k M s' N /\ apC m N N'.
Proof.
  induction 1; intros m k0 M0 K A; inversion A; subst.
  - eexists. split; [apply ES_Catch |].
    apply ap_plug2; [assumption |]. apply ap_usubst1; [assumption | apply ap_escape, K].
  - eexists. split; [apply ES_Abort | assumption].
  - eexists. split; [apply ES_Choose |].
    apply ap_plug2; [assumption |]. unfold select. destruct (hd false s); assumption.
  - match goal with HM : apC _ ?M1 _, HV : apV _ ?V1 _ |- _ =>
      destruct (IHestep m (V1 :: k0) M1 (Forall2_cons _ _ HV K) HM) as (Nl & El & ANl) end.
    eexists. split; [apply ES_App, El | exact ANl].
Qed.

Lemma step_fwd s M s' N : ⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ N ⟫ ->
  forall m M', apC (S m) M M' -> exists N', ⟪ s ∣ M' ⟫ ⟶ ⟪ s' ∣ N' ⟫ /\ apC m N N'.
Proof.
  intros H m M' A. destruct H as [s M N P | s M s' N E].
  - destruct (ap_fwd _ _ P _ _ A) as (N' & E & B). exists N'. split; [apply S_Pure, E | exact B].
  - destruct (estep_fwd _ _ _ _ _ E _ [] _ (Forall2_nil _) A) as (N' & E' & B).
    exists N'. split; [apply S_Effect, E' | eapply (proj2 (ap_mono _)); [exact B | lia]].
Qed.

Lemma step_bwd s M' s' N' : ⟪ s ∣ M' ⟫ ⟶ ⟪ s' ∣ N' ⟫ ->
  forall M, apC 0 M M' -> exists N, (⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ N ⟫ \/ (s' = s /\ M = N)) /\ apC 0 N N'.
Proof.
  intros H M A. destruct H as [s M' N' P | s M' s' N' E].
  - destruct (ap_bwd _ _ P _ A) as (N & [E | ->] & B); exists N.
    + split; [left; apply S_Pure, E | exact B].
    + split; [right; split; reflexivity | exact B].
  - destruct (estep_bwd _ _ _ _ _ E _ [] _ (Forall2_nil _) A) as (N & E' & B).
    exists N. split; [left; apply S_Effect, E' | exact B].
Qed.

(* ---------- Runs ---------- *)

(* a run of L steps of the original is matched by the approximant with budget L *)
Lemma execution_fwd L s M T : execution L s M T ->
  forall M', apC L M M' -> exists T', observes s M' T' /\ apC 0 T T'.
Proof.
  induction 1 as [s T HT | n s M s1 M1 T H E IH]; intros M' A.
  - exists M'. split; [exists 0; constructor; eapply uterm_ap_l; eassumption | exact A].
  - destruct (step_fwd _ _ _ _ H _ _ A) as (M1' & S1 & A1).
    destruct (IH _ A1) as (T' & [u F] & AT).
    exists T'. split; [exists (S u); econstructor; eassumption | exact AT].
Qed.

(* a run of the approximant is matched by the original *)
Lemma execution_bwd L s M' T' : execution L s M' T' ->
  forall M, apC 0 M M' -> exists T, observes s M T /\ apC 0 T T'.
Proof.
  induction 1 as [s T' HT | n s M' s1 M1' T' H E IH]; intros M A.
  - exists M. split; [exists 0; constructor; eapply uterm_ap_r; eassumption | exact A].
  - destruct (step_bwd _ _ _ _ H _ A) as (M1 & [S1 | [-> <-]] & A1).
    + destruct (IH _ A1) as (T & [u F] & AT).
      exists T. split; [exists (S u); econstructor; eassumption | exact AT].
    + apply IH, A1.
Qed.

(* ---------- Unwinding ---------- *)

(* an observation reached with fix is reached with some approximant fixₙ *)
Theorem unwind_fix k M s T :
  obs T -> observes s (plug k (UFix M)) T -> exists n, observes s (plug k (UFixN n M)) T.
Proof.
  intros O [n E]. exists n.
  assert (A : apC n (plug k (UFix M)) (plug k (UFixN n M)))
    by (apply ap_plug, AC_Approx; [lia | apply ap_refl]).
  destruct (execution_fwd _ _ _ _ E _ A) as (T' & F & AT).
  rewrite (ap_obs _ _ O AT) in F. exact F.
Qed.

(* and an observation reached with an approximant is reached with fix *)
Theorem unwind_fixN k n M s T :
  obs T -> observes s (plug k (UFixN n M)) T -> observes s (plug k (UFix M)) T.
Proof.
  intros O [l E].
  assert (A : apC 0 (plug k (UFix M)) (plug k (UFixN n M)))
    by (apply ap_plug, AC_Approx; [lia | apply ap_refl]).
  destruct (execution_bwd _ _ _ _ E _ A) as (T0 & F & AT).
  rewrite (ap_obs_r _ _ O AT) in F. exact F.
Qed.
