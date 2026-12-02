(* Source computation types are admissible. Strict elimination can be moved
   from a pair of tested computations into the two future stacks. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceTypes.
Import ListNotations.

Lemma run_join s t m : execute (s++t) m = execute t (execute s m).
Proof. revert m; induction s; intros; cbn; auto. Qed.
Lemma legal_nil S w : legal S w [].
Proof. split; constructor. Qed.
Lemma legal_arg S w x : sv S w x -> legal S w [argument x].
Proof. intros H; split; repeat constructor; apply H. Qed.
Lemma legal_tv S w A n : n < length (store S w) -> legal S w [value_instance A;argument (VName n)].
Proof. intros H; split; repeat constructor. intros f HF; cbn. f_equal. apply HF,H. Qed.
Lemma legal_tc S w B : legal S w [comp_instance B].
Proof. split; repeat constructor. Qed.
Lemma legal_join S w s t : legal S w s -> legal S w t -> legal S w (s++t).
Proof. intros [H1 H2] [H3 H4]; split; apply Forall_app; auto. Qed.

Section closure.
Context (S : site).
Local Abbreviation semc := (comp S).
Local Abbreviation semv := (value S).
Definition comp_eq B a := semc B (diagonal S a).
Definition takes (P Q : property S cm) (u : world S) p q := forall v, next u v -> forall x y,
  P v x y -> Q v (execute p x) (execute q y).
Lemma lift_double w u R Q p q m n : next w u -> legal S u p -> legal S u q ->
  takes R Q u p q -> double R w m n -> double Q u (execute p m) (execute q n).
Proof.
  intros E Hp Hq Hrun HR v Ev s t Hs Ht HK.
  pose proof (HR v (follow _ _ _ E Ev) (p++s) (q++t)
      (legal_join _ _ _ _ (legal_next _ _ _ _ Ev Hp) Hs)
      (legal_join _ _ _ _ (legal_next _ _ _ _ Ev Hq) Ht)) as H.
  unfold passes in *. rewrite !run_join in H. apply H.
  intros r Er x y Hxy. unfold passes. rewrite !run_join. apply (HK r Er).
  apply (Hrun r (follow _ _ _ Ev Er)),Hxy.
Qed.
Lemma lift_relative w u P Q R P' Q' R' p q m n : next w u -> legal S u p -> legal S u q ->
  takes P P' u p p -> takes Q Q' u q q -> takes R R' u p q ->
  relative P Q R w m n -> relative P' Q' R' u (execute p m) (execute q n).
Proof.
  intros E Hp Hq HL HR HM HT v Ev s t Hs Ht [KL [KR KM]].
  pose proof (HT v (follow _ _ _ E Ev) (p++s) (q++t)
      (legal_join _ _ _ _ (legal_next _ _ _ _ Ev Hp) Hs)
      (legal_join _ _ _ _ (legal_next _ _ _ _ Ev Hq) Ht)) as H.
  unfold passes in *. rewrite !run_join in H. apply H. split; [|split].
  all: intros r Er x y Hxy; unfold passes; rewrite !run_join;
      first [apply (KL r Er), (HL r (follow _ _ _ Ev Er)),Hxy
            |apply (KR r Er), (HR r (follow _ _ _ Ev Er)),Hxy
            |apply (KM r Er), (HM r (follow _ _ _ Ev Er)),Hxy].
Qed.

Definition full B := forall a w m n, sc S w m -> sc S w n -> double (comp_eq B a) w m n -> comp_eq B a w m n.
Definition mixed B := forall e, lawful S e ->
 closed (comp_eq B (left S e)) (comp_eq B (right S e)) (semc B e).

Lemma specialize_v B a w m n u P i (E : next w u) (Hi : i < length (store S u)) : comp_eq (TAllV B) a w m n ->
  comp_eq B (add_v S P a) u (at_name m (vrepr P) i) (at_name n (vrepr P) i).
Proof.
  intros [_ [_ H]]. apply (proj2 (interpretation_ext S) _ _ _ _ (bind_diag_v S a P u)).
  exact (H u E P P _ (reflv S P) i i Hi Hi).
Qed.
Lemma specialize_c B a w m n u P (E : next w u) : comp_eq (TAllC B) a w m n ->
  comp_eq B (add_c S P a) u (TAppC m (crepr P)) (TAppC n (crepr P)).
Proof.
  intros [_ [_ H]]. apply (proj2 (interpretation_ext S) _ _ _ _ (bind_diag_c S a P u)).
  exact (H u E P P _ (reflc S P)).
Qed.
Lemma future_law e : lawful S e -> future_env S e.
Proof. intros [Hv Hc]. split; intro i; [apply (Hv i)|apply (Hc i)]. Qed.
Lemma takes_arg A B e u x y : lawful S e ->
 semv A (diagonal S (left S e)) u x x -> semv A (diagonal S (right S e)) u y y -> semv A e u x y ->
 takes (semc (TArr A B) e) (semc B e) u [argument x] [argument y].
Proof.
  intros HE Ha Hb Hc v E a b [_ [_ H]]. apply (H v (stay v)).
  all: eapply (proj1 (interpretation_future S)); [first [apply future_diag|apply future_law,HE]|exact E|assumption].
Qed.
Lemma takes_v B e u P Q R i j : value_span S P Q R ->
 i < length (store S u) -> j < length (store S u) ->
 takes (semc (TAllV B) e) (semc B (bind_v S P Q R e)) u
   [value_instance (vrepr P);argument (VName i)] [value_instance (vrepr Q);argument (VName j)].
Proof.
  intros HS Hi Hj v E x y [_ [_ H]]. apply (H v (stay v) P Q R HS); pose proof (store_grows S _ _ E); lia.
Qed.
Lemma takes_c B e u P Q R : comp_span S P Q R ->
 takes (semc (TAllC B) e) (semc B (bind_c S P Q R e)) u [comp_instance (crepr P)] [comp_instance (crepr Q)].
Proof. intros HS v E x y [_ [_ H]]. apply (H v (stay v) P Q R HS). Qed.
Lemma takes_v_eq B a u P i : i < length (store S u) ->
 takes (comp_eq (TAllV B) a) (comp_eq B (add_v S P a)) u
    [value_instance (vrepr P);argument (VName i)] [value_instance (vrepr P);argument (VName i)].
Proof. intros Hi v E x y H. eapply specialize_v; [apply stay|pose proof (store_grows S _ _ E); lia|exact H]. Qed.
Lemma takes_c_eq B a u P : takes (comp_eq (TAllC B) a) (comp_eq B (add_c S P a)) u
 [comp_instance (crepr P)] [comp_instance (crepr P)].
Proof. intros v E x y H. eapply specialize_c; [apply stay|exact H]. Qed.
Lemma support_run w u p m : next w u -> legal S u p -> sc S w m -> sc S u (execute p m).
Proof. intros E [_ Hs] H. apply support_execute; [assumption|eapply sc_next; eassumption]. Qed.
Lemma defined_left B a u m n : comp_eq B a u m n -> comp_eq B a u m m.
Proof. intros H. destruct (comp_per S B a u) as [Hs Ht]; eapply Ht; [exact H|apply Hs,H]. Qed.
Lemma defined_right B a u m n : comp_eq B a u m n -> comp_eq B a u n n.
Proof. intros H. destruct (comp_per S B a u) as [Hs Ht]; eapply Ht; [apply Hs,H|exact H]. Qed.
Lemma all_closure B : full B /\ mixed B.
Proof.
  induction B as [i| |A B [IH IR]|B [IH IR]|B [IH IR]].
  - split.
    + intros a w m n Hm Hn HD. split; [exact Hm|split;[exact Hn|]].
      apply cclosed; [exact Hm|exact Hn|]. intros v E s t Hs Ht HK.
      apply HD; try assumption. intros u F x y [_ [_ H]]. exact (HK u F x y H).
    + intros e HE w m n [Hm [_ HP]] [_ [Hn HQ]] HR. split; [exact Hm|split;[exact Hn|]].
      apply (proj2 (proj2 (proj2 HE i))); [exact HP|exact HQ|].
      intros u E s t Hs Ht [HL [HK HM]]. apply HR; try assumption. split; [|split].
      all: intros v F x y [_ [_ Hxy]]; first [apply (HL v F x y Hxy)|apply (HK v F x y Hxy)|apply (HM v F x y Hxy)].
  - split.
    + intros a w m n Hm Hn HD. split; [exact Hm|split;[exact Hn|]]. intros v E.
      apply (HD v E [] [] (legal_nil S v) (legal_nil S v)). intros u F x y [_ [_ H]]. apply H,stay.
    + intros e HE w m n [Hm _] [_ [Hn _]] HR. split; [exact Hm|split;[exact Hn|]]. intros v E.
      apply (HR v E [] [] (legal_nil S v) (legal_nil S v)). split; [|split].
      all: intros u F x y [_ [_ H]]; apply H,stay.
  - split.
    + intros a w m n Hm Hn HD. split; [exact Hm|split;[exact Hn|]]. intros u E x y Hx Hy Hxy.
      pose proof (proj1 (value_support S _ _ _ _ _ Hx)) as Sx.
      pose proof (proj1 (value_support S _ _ _ _ _ Hy)) as Sy.
      apply IH.
      * exact (support_run w u [argument x] m E (legal_arg S u x Sx) Hm).
      * exact (support_run w u [argument y] n E (legal_arg S u y Sy) Hn).
      * eapply (lift_double w u _ _ [argument x] [argument y]); [exact E|apply legal_arg,Sx|apply legal_arg,Sy| |exact HD].
        eapply takes_arg; [apply lawful_diag|exact Hx|exact Hy|exact Hxy].
    + intros e HE w m n Hm Hn HR. split; [exact (proj1 (comp_support S _ _ _ _ _ Hm))|split;[exact (proj1 (comp_support S _ _ _ _ _ Hn))|]].
      intros u E x y Hx Hy Hxy. apply (IR e HE).
      * exact (proj2 (proj2 Hm) u E x x Hx Hx Hx).
      * exact (proj2 (proj2 Hn) u E y y Hy Hy Hy).
      * eapply (lift_relative w u _ _ _ _ _ _ [argument x] [argument y]); [exact E| | | | | |exact HR].
        -- apply legal_arg; eapply value_support,Hx.
        -- apply legal_arg; eapply value_support,Hy.
        -- apply takes_arg; [apply lawful_diag|exact Hx|exact Hx|exact Hx].
        -- apply takes_arg; [apply lawful_diag|exact Hy|exact Hy|exact Hy].
        -- apply takes_arg; assumption.
  - split.
    + intros a w m n Hm Hn HD. split; [exact Hm|split;[exact Hn|]]. intros u E P Q R HS i j Hi Hj.
      set (p := [value_instance (vrepr P);argument (VName i)]).
      set (q := [value_instance (vrepr Q);argument (VName j)]).
      assert (Hp : legal S u p) by apply legal_tv,Hi.
      assert (Hq : legal S u q) by apply legal_tv,Hj.
      apply (IR _ (lawful_v S _ _ _ _ (lawful_diag S a) HS)).
      * apply (defined_left _ _ _ _ (execute p n)), IH; [exact (support_run _ _ p _ E Hp Hm)|exact (support_run _ _ p _ E Hp Hn)|].
        eapply (lift_double w u _ _ p p); [exact E|exact Hp|exact Hp|apply takes_v_eq,Hi|exact HD].
      * apply (defined_right _ _ _ (execute q m)), IH; [exact (support_run _ _ q _ E Hq Hm)|exact (support_run _ _ q _ E Hq Hn)|].
        eapply (lift_double w u _ _ q q); [exact E|exact Hq|exact Hq|apply takes_v_eq,Hj|exact HD].
      * eapply from_double, (lift_double w u _ _ p q); [exact E|exact Hp|exact Hq|apply takes_v; assumption|exact HD].
    + intros e HE w m n Hm Hn HR. split; [exact (proj1 (comp_support S _ _ _ _ _ Hm))|split;[exact (proj1 (comp_support S _ _ _ _ _ Hn))|]].
      intros u E P Q R HS i j Hi Hj. apply (IR _ (lawful_v S _ _ _ _ HE HS)).
      * eapply specialize_v; eassumption.
      * eapply specialize_v; eassumption.
      * eapply (lift_relative w u _ _ _ _ _ _
          [value_instance (vrepr P);argument (VName i)] [value_instance (vrepr Q);argument (VName j)]);
          [exact E|apply legal_tv,Hi|apply legal_tv,Hj|apply takes_v_eq,Hi|apply takes_v_eq,Hj|apply takes_v; assumption|exact HR].
  - split.
    + intros a w m n Hm Hn HD. split; [exact Hm|split;[exact Hn|]]. intros u E P Q R HS.
      set (p := [comp_instance (crepr P)]). set (q := [comp_instance (crepr Q)]).
      assert (Hp : legal S u p) by apply legal_tc.
      assert (Hq : legal S u q) by apply legal_tc.
      apply (IR _ (lawful_c S _ _ _ _ (lawful_diag S a) HS)).
      * apply (defined_left _ _ _ _ (execute p n)), IH; [exact (support_run _ _ p _ E Hp Hm)|exact (support_run _ _ p _ E Hp Hn)|].
        eapply (lift_double w u _ _ p p); [exact E|exact Hp|exact Hp|apply takes_c_eq|exact HD].
      * apply (defined_right _ _ _ (execute q m)), IH; [exact (support_run _ _ q _ E Hq Hm)|exact (support_run _ _ q _ E Hq Hn)|].
        eapply (lift_double w u _ _ q q); [exact E|exact Hq|exact Hq|apply takes_c_eq|exact HD].
      * eapply from_double, (lift_double w u _ _ p q); [exact E|exact Hp|exact Hq|apply takes_c; assumption|exact HD].
    + intros e HE w m n Hm Hn HR. split; [exact (proj1 (comp_support S _ _ _ _ _ Hm))|split;[exact (proj1 (comp_support S _ _ _ _ _ Hn))|]].
      intros u E P Q R HS. apply (IR _ (lawful_c S _ _ _ _ HE HS)).
      * eapply specialize_c; eassumption.
      * eapply specialize_c; eassumption.
      * eapply (lift_relative w u _ _ _ _ _ _ [comp_instance (crepr P)] [comp_instance (crepr Q)]);
          [exact E|apply legal_tc|apply legal_tc|apply takes_c_eq|apply takes_c_eq|apply takes_c; assumption|exact HR].
Qed.
Definition actual_v a A := subst_vty (fun i => vrepr (vobj S a i)) (fun i => crepr (cobj S a i)) (trV A).
Definition actual_c a B := subst_cty (fun i => vrepr (vobj S a i)) (fun i => crepr (cobj S a i)) (trC B).
Definition value_object a A := VObj S (actual_v a A) (semv A (diagonal S a))
 (proj1 (interpretation_future S) A _ (future_diag S a))
 (fun w => proj1 (value_per S A a w)) (fun w => proj2 (value_per S A a w)) (value_support S A _).
Definition comp_object a B := CObj S (actual_c a B) (comp_eq B a)
 (proj2 (interpretation_future S) B _ (future_diag S a))
 (fun w => proj1 (comp_per S B a w)) (fun w => proj2 (comp_per S B a w)) (comp_support S B _) (proj1 (all_closure B) a).
End closure.
Print Assumptions all_closure.
