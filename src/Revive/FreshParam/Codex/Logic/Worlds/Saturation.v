(* Equality of payloads lives in two side worlds. A value relation selected
   at a type application is any saturated relation between their carriers.
   This gives the Leibniz laws at the dynamic sum while keeping arbitrary
   binary predicates, including the non-difunctional example in Composition. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Composition.

Definition per (P : payload) :=
  (forall x y, P x y -> P y x) /\ (forall x y z, P x y -> P y z -> P x z).
Definition between (P Q R : payload) :=
  (forall x z, R x z -> P x x /\ Q z z) /\
  (forall x y z, P x y -> R y z -> R x z) /\
  (forall x y z, R x y -> Q y z -> R x z).

Definition diagonal (n : nat) (P : nat -> payload) : world.
Proof.
  refine (World n n (fun i => if i <? n then Some (i,P i) else None) _ _).
  - intros i j R. destruct (i <? n) eqn:E; [|discriminate]. inversion 1; subst. apply Nat.ltb_lt in E. auto.
  - intros i i' j R R'. destruct (i <? n), (i' <? n); congruence.
Defined.
Lemma diag_name n P T i j : names (diagonal n P) T i j ->
  i = j /\ i < n /\ same T (P i).
Proof.
  intros (S & E & HT). change ((if i <? n then Some (i,P i) else None) = Some (j,S)) in E. destruct (i <? n) eqn:Hi; [|discriminate].
  injection E as -> <-. apply Nat.ltb_lt in Hi. auto.
Qed.
Lemma diag_intro n P i : i < n -> names (diagonal n P) (P i) i i.
Proof. intro Hi. exists (P i). split; [|firstorder]. change ((if i <? n then Some (i,P i) else None) = Some (i,P i)). apply Nat.ltb_lt in Hi. rewrite Hi. firstorder. Qed.

Definition coherent (W : world) (P Q : nat -> payload) :=
  forall i j R, lookup W i = Some (j,R) -> between (P i) (Q j) R.

Lemma at_name W P Q i j R :
  coherent W P Q -> names W R i j -> between (P i) (Q j) R.
Proof.
  intros H (T & E & HT). destruct (H _ _ _ E) as [HD [HL HR]].
  repeat split; intros.
  - eapply HD, HT; eassumption.
  - eapply HD, HT; eassumption.
  - apply HT. eapply HL; [eassumption|apply HT; assumption].
  - apply HT. eapply HR; [apply HT; eassumption|assumption].
Qed.

Theorem sums_between W P Q :
  coherent W P Q ->
  between (sums (diagonal (left_size W) P)) (sums (diagonal (right_size W) Q)) (sums W).
Proof.
  intro H. split.
  - intros x z Hxz. inversion Hxz; subst.
    match goal with D : names W ?R ?n ?m, V : ?R ?a ?b |- _ =>
      destruct (at_name _ _ _ _ _ _ H D) as [HD _];
      destruct (HD a b V) as [Hl Hr]; destruct D as (T & E & _);
      destruct (live _ _ _ _ E) as [Hn Hm] end.
    split; econstructor; try (apply diag_intro; assumption); assumption.
  - split; intros x y z Hxy Hyz; inversion Hxy; subst; inversion Hyz; subst.
    + match goal with D : names (diagonal _ _) _ _ _ |- _ =>
        destruct (diag_name _ _ _ _ _ D) as [-> [_ Eq]] end.
      match goal with D : names W _ _ _ |- _ => destruct (at_name _ _ _ _ _ _ H D) as [_ [HL _]] end.
      econstructor; [eassumption |]. eapply HL; [apply Eq; eassumption | assumption].
    + match goal with D : names (diagonal _ _) _ _ _ |- _ =>
        destruct (diag_name _ _ _ _ _ D) as [-> [_ Eq]] end.
      match goal with D : names W _ _ _ |- _ => destruct (at_name _ _ _ _ _ _ H D) as [_ [_ HR]] end.
      econstructor; [eassumption |]. eapply HR; [eassumption | apply Eq; assumption].
Qed.

Lemma sums_per n P : (forall i, i < n -> per (P i)) -> per (sums (diagonal n P)).
Proof.
  intros H; split.
  - intros a b Hs. inversion Hs; subst. match goal with D : names _ _ _ _ |- _ =>
      destruct (diag_name _ _ _ _ _ D) as [-> [Hn E]] end.
    econstructor; [apply diag_intro; exact Hn |]. eapply (proj1 (H _ Hn)), E; assumption.
  - intros a b c Hv Hw. inversion Hv; subst; inversion Hw; subst.
    repeat match goal with D : names _ _ _ _ |- _ => destruct (diag_name _ _ _ _ _ D) as [-> [? ?]] end.
    econstructor; [apply diag_intro; eassumption |].
    match goal with V : ?R ?x ?y, W : ?S ?y ?z, E : same ?R _, F : same ?S _ |- _ =>
      eapply (proj2 (H _ ltac:(eassumption))); [apply E; exact V | apply F; exact W] end.
Qed.

Definition install (n : nat) (P : nat -> payload) (T : payload) :=
  fun i => if i =? n then T else P i.

Theorem coherent_allocation W P Q L R T :
  coherent W P Q -> between L R T ->
  coherent (extend W T) (install (left_size W) P L) (install (right_size W) Q R).
Proof.
  intros H HT i j U E. cbn in E. unfold install.
  destruct (i =? left_size W) eqn:Hi.
  - injection E as <- <-. now rewrite Nat.eqb_refl.
  - destruct (live _ _ _ _ E) as [_ Hj]. replace (j =? right_size W) with false
      by (symmetry; apply Nat.eqb_neq; lia). eauto.
Qed.

Lemma discrete_allows_every_relation T : between eq_payload eq_payload T.
Proof. unfold between, eq_payload. intuition congruence. Qed.

Print Assumptions sums_between.
Print Assumptions sums_per.
Print Assumptions coherent_allocation.
