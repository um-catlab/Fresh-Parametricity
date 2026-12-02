(* Operational laws for supported, admissible computation relations. The
   finite-unfolding proof applies at arbitrary computation types, including
   quantified abstract types and arbitrary locally admissible relations. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Admissibility.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceSubst CastFix.
Import ListNotations.

Definition silent M N := forall L, path L M 0 L N.
Lemma silent_once M N : (forall L, step L M L N) -> cast_cost M=0 -> silent M N.
Proof. intros H C L. replace 0 with (cast_cost M+0) by lia. econstructor; [apply H|constructor]. Qed.
Lemma silent_done M : silent M M.
Proof. intro L; constructor. Qed.
Lemma silent_force m : silent (Force (VThunk m)) m.
Proof. apply silent_once; [intro; constructor|reflexivity]. Qed.
Lemma silent_fix B m : silent (Fix B m) (vsubst1 m (VThunk (Fix B m))).
Proof. apply silent_once; [intro;constructor|reflexivity]. Qed.
Lemma silent_steps L m a J n b K q : path L m a J n -> path J n b K q -> path L m (a+b) K q.
Proof. intros H; induction H; cbn; intros; [assumption|]. rewrite <- Nat.add_assoc; econstructor; eauto. Qed.
Lemma silent_join m n p : silent m n -> silent n p -> silent m p.
Proof. intros H K L; exact (silent_steps L m 0 L n 0 L p (H L) (K L)). Qed.

Lemma err_stack s : Forall strict s -> silent (execute s Err) Err.
Proof.
  intros H; induction H as [|k s Hk Hs IH]; [apply silent_done|].
  intro J. cbn. eapply (silent_steps J _ 0 J (execute s Err) 0); [|apply IH].
  apply under_strict; [exact Hs|]. destruct k; try contradiction;
  match goal with |- path ?L ?m 0 _ _ => eapply (path_more L m _ _ 0); [constructor|constructor] end.
Qed.
Lemma loop_stuck L B s o c : Forall strict s -> ~at_cost L (execute s (loop B)) c o.
Proof.
  intros Hs [K H]. pose proof (forget_cost _ _ _ _ _ H) as HP.
  assert (Hf : step L (execute s (loop B)) L (execute s (Force (VThunk (loop B))))).
  { apply strict_step; [exact Hs|exact (S_Fix L B (Force (var_vl 0)))]. }
  assert (Hg : step L (execute s (Force (VThunk (loop B)))) L (execute s (loop B))).
  { apply strict_step; [exact Hs|constructor]. }
  destruct (closed_cycle _ _ _ Hf Hg _ _ _ _ HP eq_refl (or_introl eq_refl)) as [H1|H1].
  - rewrite <- H1 in Hf at 1. destruct o; inversion Hf.
  - rewrite <- H1 in Hg at 1. destruct o; inversion Hg.
Qed.
Lemma support_error L : supported_c L Err.
Proof. intros f Hf; reflexivity. Qed.
Lemma support_loop L B : supported_c L (loop B).
Proof. intros f Hf; reflexivity. Qed.
Lemma support_force L m : supported_c L m -> supported_c L (Force (VThunk m)).
Proof. intros H f E; cbn; rewrite H; auto. Qed.
Lemma support_sub L m v : supported_c L m -> supported_v L v -> supported_c L (vsubst1 m v).
Proof. intros HM HV f EF. rewrite atoms_vsubst1, HM,HV; auto. Qed.
Lemma support_thunk L m : supported_c L m -> supported_v L (VThunk m).
Proof. intros H f E; cbn; f_equal; apply H,E. Qed.
Lemma support_approx L n B m : supported_c L (Fix B m) -> supported_c L (approximate n B m).
Proof.
  intros H; induction n; [apply support_loop|]. apply support_force,support_sub; [|apply support_thunk,IHn].
  intros f F; specialize (H f F); cbn in H; congruence.
Qed.

Section operations.
Context (S : site).
Definition triple (P Q : cobject S) (R : property S cm) w m n := ceq P w m m /\ ceq Q w n n /\ R w m n.
Definition testsame w m n := forall u, next w u -> forall s, legal S u s ->
  compare (rank S u) (store S u) (execute s m) (store S u) (execute s n).
Lemma same_silent w m n : silent m n -> testsame w m n.
Proof. intros H u E s [Hs _] c _ o. apply silent_prefix,under_strict; [assumption|apply H]. Qed.
Lemma same_run w m : testsame w m m.
Proof. intros u E s H; apply compare_refl. Qed.
Lemma double_replace (P : cobject S) w m n a b :
 sc S w m -> sc S w n -> testsame w m a -> testsame w n b -> ceq P w a b -> ceq P w m n.
Proof.
  intros Hm Hn Hl Hr HP. apply cclosed; [assumption|assumption|].
  intros v E s t Hs Ht K. eapply compare_trans; [apply Hl; eassumption|].
  eapply compare_trans; [apply (K v (stay v)); eapply cmono; eassumption|apply compare_sym,Hr; eassumption].
Qed.
Lemma triple_replace (P Q : cobject S) R w m n a b :
 sc S w m -> sc S w n -> testsame w m a -> testsame w n b -> monotone R ->
 locally_closed S (ceq P) (ceq Q) R w -> triple P Q R w a b -> triple P Q R w m n.
Proof.
 intros Hm Hn Hl Hr HM HC [HP [HQ HE]].
 assert (Hp : ceq P w m m) by (eapply double_replace; eassumption).
 assert (Hq : ceq Q w n n) by (eapply double_replace; eassumption).
 split; [exact Hp|split;[exact Hq|]]. apply (HC w (stay w) m n Hp Hq).
 intros v E s t Hs Ht [_ [_ K]]. eapply compare_trans; [apply Hl; eassumption|].
 eapply compare_trans; [apply (K v (stay v)); eapply HM; eassumption|apply compare_sym,Hr; eassumption].
Qed.

Lemma compare_err L s t i : Forall strict s -> Forall strict t -> compare i L (execute s Err) L (execute t Err).
Proof.
 intros Hs Ht c _ o; rewrite (silent_prefix _ _ _ _ (err_stack s Hs L)),(silent_prefix _ _ _ _ (err_stack t Ht L)); reflexivity.
Qed.
Lemma compare_loop L s t A B i : Forall strict s -> Forall strict t -> compare i L (execute s (loop A)) L (execute t (loop B)).
Proof. intros Hs Ht c _ o; split; intro H; exfalso; [exact (loop_stuck L A s o c Hs H)|exact (loop_stuck L B t o c Ht H)]. Qed.
Lemma default_pair (P Q : cobject S) (R : property S cm) w m n :
 sc S w m -> sc S w n -> locally_closed S (ceq P) (ceq Q) R w ->
 (forall v, next w v -> forall s t, legal S v s -> legal S v t ->
   passes S v m m s t /\ passes S v n n s t /\ passes S v m n s t) ->
 triple P Q R w m n.
Proof.
  intros Hm Hn Hcl H.
  assert (Hp : ceq P w m m) by (apply cclosed; [exact Hm|exact Hm|intros v E s t Hs Ht _;exact (proj1 (H v E s t Hs Ht))]).
  assert (Hq : ceq Q w n n) by (apply cclosed; [exact Hn|exact Hn|intros v E s t Hs Ht _;exact (proj1 (proj2 (H v E s t Hs Ht)))]).
  split;[exact Hp|split;[exact Hq|]]. apply (Hcl w (stay w) m n Hp Hq).
  intros v E s t Hs Ht _; exact (proj2 (proj2 (H v E s t Hs Ht))).
Qed.
Lemma triple_err (P Q : cobject S) (R : property S cm) w :
 locally_closed S (ceq P) (ceq Q) R w -> triple P Q R w Err Err.
Proof. intro H; apply default_pair; [apply support_error|apply support_error|exact H|].
 intros v E s t Hs Ht; split; [|split]; apply compare_err; tauto || apply Hs || apply Ht. Qed.
Lemma triple_loop (P Q : cobject S) (R : property S cm) w B1 B2 :
 locally_closed S (ceq P) (ceq Q) R w -> triple P Q R w (loop B1) (loop B2).
Proof. intro H; apply default_pair; [apply support_loop|apply support_loop|exact H|].
 intros v E s t Hs Ht; split; [|split]; apply compare_loop; apply Hs || apply Ht. Qed.
Lemma limit_tests (P : property S cm) w A B m n :
 (forall u, next w u -> forall i, P u (approximate i A m) (approximate i B n)) ->
 double P w (Fix A m) (Fix B n).
Proof.
 intros H u E s t Hs Ht HK c Hrank o. rewrite (fix_at_cost _ _ _ _ _ _ (strict_compatible _ (proj1 Hs))),
      (fix_at_cost _ _ _ _ _ _ (strict_compatible _ (proj1 Ht))).
 split; intros (i & Hi); exists i; apply (HK u (stay u) _ _ (H u E i) c Hrank o); exact Hi.
Qed.

Theorem fix_induction (P Q : cobject S) (R : property S cm) w B D m n :
 sc S w (Fix B m) -> sc S w (Fix D n) -> monotone R -> locally_closed S (ceq P) (ceq Q) R w ->
 (forall u, next w u -> forall a b, triple P Q R u a b ->
   triple P Q R u (vsubst1 m (VThunk a)) (vsubst1 n (VThunk b))) ->
 triple P Q R w (Fix B m) (Fix D n).
Proof.
  intros Hm Hn HM HC Hstep.
  assert (H : forall u, next w u -> forall i, triple P Q R u (approximate i B m) (approximate i D n)).
  { intros u E. assert (HU : locally_closed S (ceq P) (ceq Q) R u) by
      (intros v F; apply (HC v (follow _ _ _ E F))).
    induction i as [|i IH]; [apply triple_loop,HU|].
    eapply triple_replace; [apply support_approx; eapply sc_next; eassumption|apply support_approx; eapply sc_next; eassumption|apply same_silent,silent_force|apply same_silent,silent_force|exact HM|exact HU|].
    apply Hstep; assumption. }
  assert (HP : ceq P w (Fix B m) (Fix B m)).
  { apply cclosed; [exact Hm|exact Hm|]. apply limit_tests. intros v E i; apply (H v E i). }
  assert (HQ : ceq Q w (Fix D n) (Fix D n)).
  { apply cclosed; [exact Hn|exact Hn|]. apply limit_tests. intros v E i; apply (H v E i). }
  split; [exact HP|split;[exact HQ|]]. apply (HC w (stay w) _ _ HP HQ),from_double,limit_tests.
  intros v E i; apply (H v E i).
Qed.
End operations.
Print Assumptions fix_induction.
