(* The realizers of the PL model: untyped CBPV with booleans, pairs, ℧ and fix.
     V ::= x | true | false | (V, V) | thunk M
     M ::= force V | λx. M | M V | rec_𝔹 V {M | M} | rec_× V {x, y. M} | halt V | ℧ | fix x. M
         | fixₙ x. M   (unfolds at most n times, then loops: the approximants of fix)
   Small-step on computations, with evaluation context [·] V. A computation either
   reaches a terminal form (λ, halt, ℧), diverges, or gets stuck. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam.gen Require Export UC_syntax.

Definition usubst1 (M : uc) (V : uv) : uc := subst_uc (scons V var_uv) M.
Definition usubst2 (M : uc) (V W : uv) : uc := subst_uc (scons W (scons V var_uv)) M.

Inductive uterm : uc -> Prop :=
| UT_Lam M :  uterm (ULam M)
| UT_Halt V : uterm (UHalt V)
| UT_Err :    uterm UErr.

Reserved Notation "M ⤳ M'" (at level 70).

Inductive ustep : uc -> uc -> Prop :=
| US_Force M :      UForce (UThunk M) ⤳ M
| US_Beta M V :     UApp (ULam M) V ⤳ usubst1 M V
| US_RecT M N :     URecB UTru M N ⤳ M
| US_RecF M N :     URecB UFls M N ⤳ N
| US_RecProd V W M : URecProd (UPair V W) M ⤳ usubst2 M V W
| US_Fix M :        UFix M ⤳ usubst1 M (UThunk (UFix M))
| US_FixS n M :     UFixN (S n) M ⤳ usubst1 M (UThunk (UFixN n M))
| US_Fix0 M :       UFixN 0 M ⤳ UFixN 0 M
| US_App M M' V :   M ⤳ M' -> UApp M V ⤳ UApp M' V
| US_ErrApp V :     UApp UErr V ⤳ UErr
where "M ⤳ M'" := (ustep M M').

Reserved Notation "M ⤳* M'" (at level 70).

Inductive usteps : uc -> uc -> Prop :=
| USt_refl M : M ⤳* M
| USt_step M M' M'' : M ⤳ M' -> M' ⤳* M'' -> M ⤳* M''
where "M ⤳* M'" := (usteps M M').

(* M runs to the terminal T *)
Definition ueval (M T : uc) : Prop := M ⤳* T /\ uterm T.
Notation "M ⇓ T" := (ueval M T) (at level 70).

(* M runs forever *)
Definition udiv (M : uc) : Prop := forall M', M ⤳* M' -> exists M'', M' ⤳ M''.

(* ---------- Determinism ---------- *)

Lemma uterm_no_step T M : uterm T -> ~ T ⤳ M.
Proof. intros HT H. inversion HT; subst; inversion H. Qed.

Lemma ustep_det M M1 M2 : M ⤳ M1 -> M ⤳ M2 -> M1 = M2.
Proof.
  intros H1. revert M2. induction H1; intros M2 H2; inversion H2; subst; try reflexivity;
    try (match goal with H : ULam _ ⤳ _ |- _ => inversion H end);
    try (match goal with H : UErr ⤳ _ |- _ => inversion H end);
    try (inversion H1; fail).
  f_equal. auto.
Qed.

Lemma usteps_trans M1 M2 M3 : M1 ⤳* M2 -> M2 ⤳* M3 -> M1 ⤳* M3.
Proof. induction 1; intros H3; [exact H3 | econstructor; eauto]. Qed.

Lemma usteps_app M M' V : M ⤳* M' -> UApp M V ⤳* UApp M' V.
Proof. induction 1; [constructor | econstructor; [apply US_App; eassumption | assumption]]. Qed.

(* two runs from the same start: one is a prefix of the other *)
Lemma usteps_confluent M M1 M2 : M ⤳* M1 -> M ⤳* M2 -> M1 ⤳* M2 \/ M2 ⤳* M1.
Proof.
  intros H1. revert M2. induction H1 as [M | M M' M'' Hs H IH]; intros M2 H2; [left; exact H2 |].
  inversion H2 as [| ? M2' ? Hs2 H2']; subst; [right; econstructor; eassumption |].
  rewrite (ustep_det _ _ _ Hs Hs2) in IH. apply IH, H2'.
Qed.

Lemma ueval_det M T1 T2 : M ⇓ T1 -> M ⇓ T2 -> T1 = T2.
Proof.
  intros [H1 HT1] [H2 HT2]. destruct (usteps_confluent _ _ _ H1 H2) as [H | H].
  - inversion H as [| ? ? ? Hs]; subst; [reflexivity | exfalso; exact (uterm_no_step _ _ HT1 Hs)].
  - inversion H as [| ? ? ? Hs]; subst; [reflexivity | exfalso; exact (uterm_no_step _ _ HT2 Hs)].
Qed.

Lemma ueval_not_div M T : M ⇓ T -> ~ udiv M.
Proof. intros [H HT] Hd. destruct (Hd _ H) as [M'' Hs]. exact (uterm_no_step _ _ HT Hs). Qed.

(* ---------- Running forward and backward ---------- *)

Lemma ueval_step M M' T : M ⤳ M' -> (M ⇓ T <-> M' ⇓ T).
Proof.
  intros Hs. split.
  - intros [H HT]. inversion H as [| ? M1 ? Hs1 Hrest]; subst; [exfalso; exact (uterm_no_step _ _ HT Hs) |].
    rewrite (ustep_det _ _ _ Hs Hs1). split; assumption.
  - intros [H HT]. split; [econstructor; eassumption | exact HT].
Qed.

Lemma ueval_steps M M' T : M ⤳* M' -> (M ⇓ T <-> M' ⇓ T).
Proof. induction 1; [reflexivity | rewrite (ueval_step _ _ _ H); exact IHusteps]. Qed.

Lemma udiv_step M M' : M ⤳ M' -> (udiv M <-> udiv M').
Proof.
  intros Hs. split.
  - intros Hd M'' H. apply Hd. econstructor; eassumption.
  - intros Hd M'' H. inversion H as [| ? M1 ? Hs1 Hrest]; subst; [exists M'; exact Hs |].
    rewrite (ustep_det _ _ _ Hs1 Hs) in Hrest. exact (Hd _ Hrest).
Qed.

Lemma udiv_steps M M' : M ⤳* M' -> (udiv M <-> udiv M').
Proof. induction 1; [reflexivity | rewrite (udiv_step _ _ H); exact IHusteps]. Qed.

(* an application runs its function first *)
Lemma ueval_app_lam M V N T : M ⇓ ULam N -> (UApp M V ⇓ T <-> usubst1 N V ⇓ T).
Proof.
  intros [H _]. rewrite (ueval_steps _ _ _ (usteps_app _ _ V H)).
  apply ueval_step. constructor.
Qed.
