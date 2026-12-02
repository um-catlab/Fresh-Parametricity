(* Unwinding: a run that halts or raises ℧ uses fix only finitely often.
   Ap m e e' says e' is e with some occurrences of fix x. M replaced by fixⱼ x. M' with
   j ≥ m (and everything else related the same way). Running e for L steps is matched by
   running e' with m = L, and a halting run of e' (m = 0) is matched by e. *)

From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Realizers.
Import ListNotations.

Inductive apV (m : nat) : uv -> uv -> Prop :=
| AV_var n : apV m (var_uv n) (var_uv n)
| AV_Tru : apV m UTru UTru
| AV_Fls : apV m UFls UFls
| AV_Pair V V' W W' : apV m V V' -> apV m W W' -> apV m (UPair V W) (UPair V' W')
| AV_Thunk M M' : apC m M M' -> apV m (UThunk M) (UThunk M')
with apC (m : nat) : uc -> uc -> Prop :=
| AC_Force V V' : apV m V V' -> apC m (UForce V) (UForce V')
| AC_Lam M M' : apC m M M' -> apC m (ULam M) (ULam M')
| AC_App M M' V V' : apC m M M' -> apV m V V' -> apC m (UApp M V) (UApp M' V')
| AC_RecB V V' M M' N N' :
    apV m V V' -> apC m M M' -> apC m N N' -> apC m (URecB V M N) (URecB V' M' N')
| AC_RecProd V V' M M' : apV m V V' -> apC m M M' -> apC m (URecProd V M) (URecProd V' M')
| AC_Halt V V' : apV m V V' -> apC m (UHalt V) (UHalt V')
| AC_Err : apC m UErr UErr
| AC_Fix M M' : apC m M M' -> apC m (UFix M) (UFix M')
| AC_FixN j M M' : apC m M M' -> apC m (UFixN j M) (UFixN j M')
| AC_Approx j M M' : m <= j -> apC m M M' -> apC m (UFix M) (UFixN j M').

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

(* ---------- Simulations ---------- *)

Ltac inv_ap := repeat match goal with
  | H : apV _ (UThunk _) _ |- _ => inversion H; subst; clear H
  | H : apV _ (UPair _ _) _ |- _ => inversion H; subst; clear H
  | H : apV _ UTru _ |- _ => inversion H; subst; clear H
  | H : apV _ UFls _ |- _ => inversion H; subst; clear H
  | H : apC _ (ULam _) _ |- _ => inversion H; subst; clear H
  | H : apC _ UErr _ |- _ => inversion H; subst; clear H
  end.

(* the original takes a step: the approximant, with budget one higher, takes the same step *)
Lemma ap_fwd M N : M ⤳ N -> forall m M', apC (S m) M M' -> exists N', M' ⤳ N' /\ apC m N N'.
Proof.
  induction 1; intros m M0' HA; inversion HA; subst; inv_ap.
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor |]. apply ap_usubst1; eapply ap_mono; eauto.
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor | eapply (proj2 (ap_mono _)); [eassumption | lia]].
  - eexists; split; [constructor |]. apply ap_usubst2; eapply ap_mono; eauto.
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

(* the approximant takes a step: the original takes the same step, or (on a fix₀ loop) none *)
Lemma ap_bwd M' N' : M' ⤳ N' -> forall M, apC 0 M M' -> exists N, (M ⤳ N \/ M = N) /\ apC 0 N N'.
Proof.
  induction 1; intros M0 HA; inversion HA; subst;
    repeat match goal with
    | H : apV _ _ (UThunk _) |- _ => inversion H; subst; clear H
    | H : apV _ _ (UPair _ _) |- _ => inversion H; subst; clear H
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
  - eexists; split; [left; constructor |]. apply ap_usubst1; [assumption |]. do 2 constructor. assumption.
  - (* fixₙ₊₁ against fixₙ₊₁ *)
    eexists; split; [left; constructor |]. apply ap_usubst1; [assumption |]. do 2 constructor. assumption.
  - (* fixₙ₊₁ against fix: fix unfolds once *)
    eexists; split; [left; constructor |]. apply ap_usubst1; [assumption |].
    constructor. apply AC_Approx; [lia | assumption].
  - (* fix₀ loops *) eexists; split; [left; constructor | constructor; assumption].
  - eexists; split; [right; reflexivity | apply AC_Approx; [lia | assumption]].
  - match goal with H : apC 0 ?X M |- _ => destruct (IHustep _ H) as [N [[Hs | <-] HN]] end.
    + eexists (UApp N _). split; [left; constructor; exact Hs | constructor; assumption].
    + eexists. split; [right; reflexivity | constructor; eassumption].
  - eexists; split; [left; constructor | constructor].
Qed.

(* ---------- Runs ---------- *)

Inductive nsteps : nat -> uc -> uc -> Prop :=
| NS0 M : nsteps 0 M M
| NSS n M M' M'' : M ⤳ M' -> nsteps n M' M'' -> nsteps (S n) M M''.

Lemma usteps_nsteps M N : M ⤳* N -> exists n, nsteps n M N.
Proof. induction 1; [exists 0; constructor | destruct IHusteps as [n Hn]; exists (S n); econstructor; eassumption]. Qed.

Lemma nsteps_usteps n M N : nsteps n M N -> M ⤳* N.
Proof. induction 1; [constructor | econstructor; eassumption]. Qed.

(* a run of L steps of the original is a run of the approximant with budget L *)
Lemma ap_fwd_run L M T : nsteps L M T -> forall M', apC L M M' -> exists T', M' ⤳* T' /\ apC 0 T T'.
Proof.
  induction 1 as [M | L M M1 T Hs H IH]; intros M' HA.
  - exists M'. split; [constructor | eapply ap_mono; eauto; lia].
  - destruct (ap_fwd _ _ Hs L M' HA) as [M1' [Hs' HA1]].
    destruct (IH _ HA1) as [T' [Hr HT]]. exists T'. split; [econstructor; eassumption | exact HT].
Qed.

(* a run of the approximant is matched by the original *)
Lemma ap_bwd_run M' T' : M' ⤳* T' -> forall M, apC 0 M M' -> exists T, M ⤳* T /\ apC 0 T T'.
Proof.
  induction 1 as [M' | M' M1' T' Hs H IH]; intros M HA.
  - exists M. split; [constructor | exact HA].
  - destruct (ap_bwd _ _ Hs _ HA) as [M1 [[Hs1 | <-] HA1]];
      destruct (IH _ HA1) as [T [Hr HT]]; exists T; split; try exact HT;
      [econstructor; eassumption | exact Hr].
Qed.

(* ---------- Stacks and observations ---------- *)

(* a stack of arguments, applied innermost first *)
Fixpoint plug (k : list uv) (M : uc) : uc :=
  match k with [] => M | V :: k => plug k (UApp M V) end.

Lemma ap_plug m k M M' : apC m M M' -> apC m (plug k M) (plug k M').
Proof.
  revert M M'. induction k as [|V k IH]; intros M M' H; [exact H |].
  apply IH. constructor; [exact H | apply (proj1 (ap_refl m))].
Qed.

(* the observable outcomes *)
Definition obs (O : uc) : Prop := O = UHalt UTru \/ O = UHalt UFls \/ O = UErr.

Lemma ap_obs O T' : obs O -> apC 0 O T' -> T' = O.
Proof.
  intros [-> | [-> | ->]] H; inversion H; subst;
    try (match goal with H : apV _ _ _ |- _ => inversion H; subst end); reflexivity.
Qed.

Lemma ap_obs_r T O : obs O -> apC 0 T O -> T = O.
Proof.
  intros [-> | [-> | ->]] H; inversion H; subst;
    try (match goal with H : apV _ _ _ |- _ => inversion H; subst end); reflexivity.
Qed.

(* ---------- Unwinding ---------- *)

(* an outcome reached with fix is reached with some approximant fixₙ *)
Theorem unwind_fix k M O :
  obs O -> plug k (UFix M) ⇓ O -> exists n, plug k (UFixN n M) ⇓ O.
Proof.
  intros HO [H _]. destruct (usteps_nsteps _ _ H) as [L HL]. exists L.
  assert (HA : apC L (plug k (UFix M)) (plug k (UFixN L M)))
    by (apply ap_plug, AC_Approx; [lia | apply (proj2 (ap_refl L))]).
  destruct (ap_fwd_run _ _ _ HL _ HA) as [T' [Hr HT]].
  rewrite (ap_obs _ _ HO HT) in Hr. split; [exact Hr |].
  destruct HO as [-> | [-> | ->]]; constructor.
Qed.

(* and an outcome reached with an approximant is reached with fix *)
Theorem unwind_fixN k n M O :
  obs O -> plug k (UFixN n M) ⇓ O -> plug k (UFix M) ⇓ O.
Proof.
  intros HO [H _].
  assert (HA : apC 0 (plug k (UFix M)) (plug k (UFixN n M)))
    by (apply ap_plug, AC_Approx; [lia | apply (proj2 (ap_refl 0))]).
  destruct (ap_bwd_run _ _ H _ HA) as [T [Hr HT]].
  rewrite (ap_obs_r _ _ HO HT) in Hr. split; [exact Hr |].
  destruct HO as [-> | [-> | ->]]; constructor.
Qed.

(* ---------- ⊤⊤-closed relations satisfy fixpoint induction ---------- *)

(* same observable outcome *)
Definition obsEq (M M' : uc) : Prop := forall O, obs O -> (M ⇓ O <-> M' ⇓ O).

(* stacks that S cannot tell apart, and computations no such stacks tell apart *)
Definition perp (S : uc -> uc -> Prop) (k k' : list uv) : Prop :=
  forall M M', S M M' -> obsEq (plug k M) (plug k' M').
Definition TT (S : uc -> uc -> Prop) (M M' : uc) : Prop :=
  forall k k', perp S k k' -> obsEq (plug k M) (plug k' M').
Definition TTclosed (S : uc -> uc -> Prop) : Prop := forall M M', TT S M M' -> S M M'.

Lemma plug_step k M M' : M ⤳ M' -> plug k M ⤳ plug k M'.
Proof. revert M M'. induction k; intros M M' H; [exact H | apply IHk; constructor; exact H]. Qed.

Lemma plug_steps k M M' : M ⤳* M' -> plug k M ⤳* plug k M'.
Proof. induction 1; [constructor | econstructor; [apply plug_step; eassumption | assumption]]. Qed.

Lemma obsEq_steps k M M' : M ⤳* M' -> obsEq (plug k M) (plug k M').
Proof. intros H O _. apply ueval_steps, plug_steps, H. Qed.

(* a computation that steps to itself never reaches an outcome *)
Lemma loop_aux N T : N ⤳* T -> uterm T -> forall M, M ⤳ M -> N = M -> False.
Proof.
  induction 1 as [N | N N1 N2 Hs1 H1 IH]; intros HT M Hs ->.
  - exact (uterm_no_step _ _ HT Hs).
  - apply (IH HT M Hs). exact (ustep_det _ _ _ Hs1 Hs).
Qed.

Lemma loop_no_eval M T : M ⤳ M -> ~ M ⇓ T.
Proof. intros Hs [H HT]. exact (loop_aux _ _ H HT M Hs eq_refl). Qed.

(* ⊤⊤-closed relations are closed under running either side backward *)
Lemma TT_expand S M N M' N' : TTclosed S -> M ⤳* N -> M' ⤳* N' -> S N N' -> S M M'.
Proof.
  intros HS H H' HN. apply HS. intros k k' Hk O HO.
  pose proof (obsEq_steps k _ _ H O HO). pose proof (obsEq_steps k' _ _ H' O HO).
  pose proof (Hk _ _ HN O HO). tauto.
Qed.

(* fix₀ loops, so any two fix₀ are related *)
Lemma TT_fix0 S M M' : TTclosed S -> S (UFixN 0 M) (UFixN 0 M').
Proof.
  intros HS. apply HS. intros k k' _ O _. split; intros H; exfalso;
    [eapply (loop_no_eval (plug k (UFixN 0 M))) | eapply (loop_no_eval (plug k' (UFixN 0 M')))];
    try apply plug_step, US_Fix0; eassumption.
Qed.

(* fixpoint induction: if the bodies send related thunks to related computations,
   the fixpoints are related *)
Theorem TT_fixind S M M' :
  TTclosed S ->
  (forall N N', S N N' -> S (usubst1 M (UThunk N)) (usubst1 M' (UThunk N'))) ->
  S (UFix M) (UFix M').
Proof.
  intros HS Hstep.
  assert (Happ : forall n, S (UFixN n M) (UFixN n M')).
  { induction n as [|n IH]; [apply TT_fix0, HS |].
    apply (TT_expand S _ (usubst1 M (UThunk (UFixN n M))) _ (usubst1 M' (UThunk (UFixN n M')))); 
      [exact HS | econstructor; [constructor | constructor] | econstructor; [constructor | constructor] |].
    apply Hstep, IH. }
  apply HS. intros k k' Hk O HO. split; intros H.
  - destruct (unwind_fix _ _ _ HO H) as [n Hn].
    apply (unwind_fixN _ n _ _ HO). apply (Hk _ _ (Happ n) O HO), Hn.
  - destruct (unwind_fix _ _ _ HO H) as [n Hn].
    apply (unwind_fixN _ n _ _ HO). apply (Hk _ _ (Happ n) O HO), Hn.
Qed.
