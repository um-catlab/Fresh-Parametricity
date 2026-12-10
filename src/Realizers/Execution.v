(* Running realizers to an outcome, and observational equivalence.
     execution n s m T   started with script s, m reaches the terminal T in exactly n steps
     observes s m T      for some n; the bits left unread at the end are discarded
     obs T               T is an observation: halt true, halt false or ℧ (a λ is not)
     m ∼ m'              on every script, m and m' reach the same observations
   A run that diverges or gets stuck has no execution, so it observes nothing. The step
   count is kept for unwinding. The lemmas at the end are the facts about runs that the
   model uses: anti-reduction along pure steps, ℧ under a stack, fix₀ loops, and the
   behaviour of catch, abort (through an escape) and choose. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Realizers Require Export Steps.
Import ListNotations.

(* ---------- Execution ---------- *)

Inductive execution : nat -> script -> uc -> uc -> Prop :=
| E_Done s T : uterm T -> execution 0 s T T
| E_Step n s M s' M' T :
    ⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ M' ⟫ -> execution n s' M' T -> execution (S n) s M T.

Definition observes (s : script) (M T : uc) : Prop := exists n, execution n s M T.

Lemma execution_det n s M T : execution n s M T ->
  forall n' T', execution n' s M T' -> T = T'.
Proof.
  induction 1 as [s T HT | n s M s1 M1 T H1 E IH]; intros n' T' E'; inversion E'; subst.
  - reflexivity.
  - exfalso. eapply uterm_no_step; eassumption.
  - exfalso. eapply uterm_no_step; eassumption.
  - match goal with H : ⟪ s ∣ M ⟫ ⟶ ⟪ _ ∣ _ ⟫ |- _ =>
      destruct (step_det _ _ _ _ _ _ H1 H) as [<- <-] end.
    eapply IH; eassumption.
Qed.

Lemma observes_det s M T T' : observes s M T -> observes s M T' -> T = T'.
Proof. intros [n E] [n' E']. eapply execution_det; eassumption. Qed.

Lemma observes_term s T T' : uterm T -> observes s T T' -> T' = T.
Proof.
  intros HT [n E]. inversion E; subst; [reflexivity |].
  exfalso. eapply uterm_no_step; eassumption.
Qed.

(* a step neither adds nor removes outcomes *)
Lemma step_observes s M s' M' : ⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ M' ⟫ ->
  forall T, observes s M T <-> observes s' M' T.
Proof.
  intros H T. split.
  - intros [n E]. inversion E; subst.
    + exfalso. eapply uterm_no_step; eassumption.
    + match goal with H' : ⟪ s ∣ M ⟫ ⟶ ⟪ _ ∣ _ ⟫ |- _ =>
        destruct (step_det _ _ _ _ _ _ H H') as [-> ->] end.
      eexists; eassumption.
  - intros [n E]. exists (S n). econstructor; eassumption.
Qed.

(* ---------- Observations and observational equivalence ---------- *)

Definition obs (T : uc) : Prop := T = UHalt UTru \/ T = UHalt UFls \/ T = UErr.

Definition obsEq (M M' : uc) : Prop :=
  forall s T, obs T -> (observes s M T <-> observes s M' T).

Notation "M ∼ M'" := (obsEq M M') (at level 70).

Lemma obsEq_refl M : M ∼ M.
Proof. intros s T _. reflexivity. Qed.

Lemma obsEq_sym M M' : M ∼ M' -> M' ∼ M.
Proof. intros H s T HT. symmetry. apply H, HT. Qed.

Lemma obsEq_trans M M' M'' : M ∼ M' -> M' ∼ M'' -> M ∼ M''.
Proof. intros H1 H2 s T HT. rewrite (H1 s T HT). apply H2, HT. Qed.

(* a step that never reads the script gives equivalent computations *)
Lemma step_obsEq M M' : (forall s, ⟪ s ∣ M ⟫ ⟶ ⟪ s ∣ M' ⟫) -> M ∼ M'.
Proof. intros H s T _. apply step_observes, H. Qed.

(* ---------- Pure runs ---------- *)

Reserved Notation "M ⤳* M'" (at level 70).

Inductive usteps : uc -> uc -> Prop :=
| USt_refl M : M ⤳* M
| USt_step M M' M'' : M ⤳ M' -> M' ⤳* M'' -> M ⤳* M''
where "M ⤳* M'" := (usteps M M').

Lemma usteps_trans M1 M2 M3 : M1 ⤳* M2 -> M2 ⤳* M3 -> M1 ⤳* M3.
Proof. induction 1; intros H3; [exact H3 | econstructor; eauto]. Qed.

Lemma plug_usteps k M M' : M ⤳* M' -> plug k M ⤳* plug k M'.
Proof. induction 1; [constructor | econstructor; [apply plug_ustep; eassumption | assumption]]. Qed.

Lemma usteps_observes s M M' : M ⤳* M' -> forall T, observes s M T <-> observes s M' T.
Proof.
  induction 1; intros T; [reflexivity |].
  rewrite (step_observes s _ s _ (S_Pure _ _ _ H)). apply IHusteps.
Qed.

(* anti-reduction: running pure steps first, under any stack, changes nothing observable *)
Lemma usteps_obsEq k M M' : M ⤳* M' -> plug k M ∼ plug k M'.
Proof. intros H s T _. apply usteps_observes, plug_usteps, H. Qed.

(* ---------- ℧ and fix₀ ---------- *)

Lemma plug_err k : plug k UErr ⤳* UErr.
Proof.
  induction k as [|v k IH]; cbn; [constructor |].
  econstructor; [apply plug_ustep, US_ErrApp | exact IH].
Qed.

(* ℧ under any stack raises ℧, on every script *)
Lemma err_observes k s : observes s (plug k UErr) UErr.
Proof.
  apply (usteps_observes s _ _ (plug_err k)). exists 0. constructor. constructor.
Qed.

(* a computation that steps to itself on every script observes nothing *)
Lemma loop_no_observes M : (forall s, ⟪ s ∣ M ⟫ ⟶ ⟪ s ∣ M ⟫) -> forall s T, ~ observes s M T.
Proof.
  intros L s T [n E]. revert s E. induction n as [|n IH]; intros s E; inversion E; subst.
  - eapply uterm_no_step; [eassumption | apply (L s)].
  - match goal with H : ⟪ s ∣ M ⟫ ⟶ ⟪ _ ∣ _ ⟫ |- _ =>
      destruct (step_det _ _ _ _ _ _ H (L s)) as [-> ->] end.
    eapply IH; eassumption.
Qed.

(* fix₀ loops under any stack: the base case of fixpoint induction *)
Lemma fix0_no_observes k M s T : ~ observes s (plug k (UFixN 0 M)) T.
Proof.
  apply loop_no_observes. intros s'. apply S_Pure, plug_ustep, US_Fix0.
Qed.

(* ---------- Control and choice ---------- *)

Lemma subst_plug σ k M : subst_uc σ (plug k M) = plug (map (subst_uv σ) k) (subst_uc σ M).
Proof. revert M. induction k as [|v k IH]; intros M; cbn; [reflexivity | apply IH]. Qed.

Lemma subst_shift_stack V k : map (subst_uv (scons V var_uv)) (map (ren_uv shift) k) = k.
Proof.
  rewrite map_map. rewrite <- (map_id k) at 2. apply map_ext. intros w. now asimpl.
Qed.

(* catch x. M under k continues as M[escape k / x] under the same k *)
Lemma catch_obsEq k M : plug k (UCatch M) ∼ plug k (usubst1 M (escape k)).
Proof. apply step_obsEq. intros s. apply S_Effect, estep_at, ES_Catch. Qed.

(* abort M under any stack continues as M *)
Lemma abort_obsEq k M : plug k (UAbort M) ∼ M.
Proof. apply step_obsEq. intros s. apply S_Effect, estep_at, ES_Abort. Qed.

(* calling an escape for k with a thunk, under any stack h, forces the thunk under k *)
Lemma escape_obsEq h k M : plug h (UApp (UForce (escape k)) (UThunk M)) ∼ plug k M.
Proof.
  set (B := UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0)))).
  assert (Hb : usubst1 B (UThunk M) = UAbort (plug k (UForce (UThunk M)))).
  { unfold B, usubst1. cbn [subst_uc]. rewrite subst_plug, subst_shift_stack. reflexivity. }
  eapply obsEq_trans.
  { apply (usteps_obsEq h _ (usubst1 B (UThunk M))).
    econstructor; [apply US_App, US_Force |].
    econstructor; [apply US_Beta | constructor]. }
  rewrite Hb. eapply obsEq_trans; [apply abort_obsEq |].
  apply (usteps_obsEq k (UForce (UThunk M)) M).
  econstructor; [apply US_Force | constructor].
Qed.

(* choose under k reads one bit and continues with the selected branch under k *)
Lemma choose_observes s k L R T :
  observes s (plug k (UChoose L R)) T <-> observes (advance s) (plug k (select s L R)) T.
Proof. apply step_observes, S_Effect, estep_at, ES_Choose. Qed.
