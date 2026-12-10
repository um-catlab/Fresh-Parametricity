From Stdlib Require Import Relation_Operators.
Require Import unscoped Untyped.

Inductive step : ucm -> ucm -> Prop :=
| StepForce M :
    step (UForce (UThunk M)) M
| StepBeta M V :
    step (UApp (ULam M) V) (subst_ucm (scons V var_uvl) M)
| StepBindRet V N :
    step (UBind (URet V) N) (subst_ucm (scons V var_uvl) N)
| StepSplit V W M :
    (* In the body of the match, index 0 names W and index 1 names V. *)
    step (URecProd (UPair V W) M) (subst_ucm (scons W (scons V var_uvl)) M)
| StepCaseInl V M N :
    step (UCase (UInl V) M N) (subst_ucm (scons V var_uvl) M)
| StepCaseInr V M N :
    step (UCase (UInr V) M N) (subst_ucm (scons V var_uvl) N)
| StepApp M M' V :
    step M M' ->
    step (UApp M V) (UApp M' V)
| StepBind M M' N :
    step M M' ->
    step (UBind M N) (UBind M' N).

(* M returns V when M takes zero or more steps to URet V. *)
Inductive returns : ucm -> uvl -> Prop :=
| ReturnsRet V :
    returns (URet V) V
| ReturnsStep M N V :
    step M N -> returns N V -> returns M V.

Definition steps := clos_refl_trans_1n ucm step.

Lemma steps_one M N : step M N -> steps M N.
Proof. intro H. econstructor 2; [exact H | constructor]. Qed.

Lemma steps_trans M N K : steps M N -> steps N K -> steps M K.
Proof.
  induction 1 as [| x y z Hxy _ IH]; intro HK; [exact HK |].
  econstructor 2; [exact Hxy | exact (IH HK)].
Qed.

Lemma steps_app M N V : steps M N -> steps (UApp M V) (UApp N V).
Proof.
  induction 1.
  - constructor.
  - econstructor 2; [apply StepApp; eassumption | assumption].
Qed.

Lemma steps_returns M N V : steps M N -> returns N V -> returns M V.
Proof.
  induction 1; intro HV.
  - exact HV.
  - eapply ReturnsStep; eauto.
Qed.

Lemma bind_returns_steps M V K : returns M V ->
  steps (UBind M K) (subst_ucm (scons V var_uvl) K).
Proof.
  induction 1.
  - apply steps_one, StepBindRet.
  - econstructor 2; [apply StepBind; eassumption | assumption].
Qed.

Lemma step_deterministic M N N' : step M N -> step M N' -> N = N'.
Proof.
  intros H. revert N'.
  induction H; intros K HK; inversion HK; subst; try reflexivity.
  all: try match goal with
           | H : step (ULam _) _ |- _ => inversion H
           | H : step (URet _) _ |- _ => inversion H
           end.
  all: f_equal; auto.
Qed.

Lemma returns_unique M V W : returns M V -> returns M W -> V = W.
Proof.
  intros HV. revert W.
  induction HV as [V | M N V HMN HNV IH]; intros W HW.
  - inversion HW as [| ? K ? Hstep Hret]; subst.
    + reflexivity.
    + inversion Hstep.
  - inversion HW as [| ? K ? HMK HKW]; subst.
    + inversion HMN.
    + pose proof (step_deterministic M N K HMN HMK) as E.
      subst K. exact (IH W HKW).
Qed.
