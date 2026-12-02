(* A standard FPL path with its New and RecOSum redexes exposed. The number
   of silent reductions is unrestricted. The native action records the
   clock increment used by the replay machine. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth SourceClosure.
From Revive.FreshParam.Codex.Logic.Pull Require Export Machine.
Import ListNotations.

Record conf := Conf { count : nat; store : list vty; term : cm }.
Definition before c := Conf (created c) (old_heap c) (create_redex c).
Definition after c := Conf (created c) (old_heap c ++ [payload_type c]) (give c (length (old_heap c))).
Definition checking t := Conf (inspected t) (test_heap t) (cast_redex t).
Definition result t m := Conf (S (inspected t)) (test_heap t) m.

Inductive action : conf -> conf -> Prop :=
| simple n L m q : ordinary m q -> action (Conf n L m) (Conf n L q)
| alloc c : Forall strict (before_new c) -> action (before c) (after c)
| mismatched t : Forall strict (before_cast t) -> receiver t<>sender t ->
 action (checking t) (result t (execute (before_cast t) (failure t)))
| matched t : Forall strict (before_cast t) -> receiver t=sender t ->
 action (checking t) (result t (resume t (payload t))).

Definition lift_frame e z := Conf (count z) (store z) (perform e (term z)).
Definition widen_birth c e := Creation (created c) (old_heap c) (before_new c++[e]) (payload_type c) (body c).
Definition widen_test t e := Inspection (inspected t) (test_heap t) (before_cast t++[e])
 (receiver t) (sender t) (payload t) (success t) (failure t).
Lemma extended_stack e s : strict e -> Forall strict s -> Forall strict (s++[e]).
Proof. intros H HS;apply Forall_app;split;[assumption|repeat constructor;assumption]. Qed.
Lemma framed_action e z z' : strict e -> action z z' -> action (lift_frame e z) (lift_frame e z').
Proof.
 intros HS E; inversion E; subst; unfold lift_frame.
 - cbn;constructor. destruct H as [H C]. destruct e;cbn in *;contradiction || (split; [constructor;exact H|assumption]).
 - replace (Conf (count (before c)) (store (before c)) (perform e (term (before c)))) with (before (widen_birth c e))
   by (unfold before,widen_birth,create_redex;cbn;rewrite run_join;reflexivity).
   replace (Conf (count (after c)) (store (after c)) (perform e (term (after c)))) with (after (widen_birth c e))
   by (unfold after,widen_birth,give;cbn;rewrite run_join;reflexivity). constructor;apply extended_stack;assumption.
 - replace (Conf (count (checking t)) (store (checking t)) (perform e (term (checking t)))) with (checking (widen_test t e))
   by (unfold checking,widen_test,cast_redex;cbn;rewrite run_join;reflexivity).
   replace (Conf (count (result t (execute (before_cast t) (failure t)))) (store (result t (execute (before_cast t) (failure t))))
      (perform e (term (result t (execute (before_cast t) (failure t))))))
   with (result (widen_test t e) (execute (before_cast (widen_test t e)) (failure (widen_test t e))))
   by (unfold result,widen_test;cbn;rewrite run_join;reflexivity).
   apply mismatched;[apply extended_stack|];assumption.
 - replace (Conf (count (checking t)) (store (checking t)) (perform e (term (checking t)))) with (checking (widen_test t e))
   by (unfold checking,widen_test,cast_redex;cbn;rewrite run_join;reflexivity).
   replace (Conf (count (result t (resume t (payload t)))) (store (result t (resume t (payload t))))
      (perform e (term (result t (resume t (payload t))))))
   with (result (widen_test t e) (resume (widen_test t e) (payload (widen_test t e))))
   by (unfold result,resume,widen_test;cbn;rewrite run_join;reflexivity).
   apply matched;[apply extended_stack|];assumption.
Qed.

Lemma action_of_step L m K q : step L m K q -> forall n,
 action (Conf n L m) (Conf (n+cast_cost m) K q).
Proof.
 induction 1;intro clock;cbn [cast_cost] in *;rewrite ?Nat.add_0_r,?Nat.add_1_r;
   try solve [apply simple; split; [constructor|reflexivity]].
 - apply (alloc (Creation clock Σ [] A M)); constructor.
 - apply (matched (Inspection clock Σ [] n n V M N));[constructor|reflexivity].
 - apply (mismatched (Inspection clock Σ [] n m V M N));[constructor|assumption].
 - apply (framed_action (argument V) _ _ I (IHstep clock)).
 - apply (framed_action (value_instance A) _ _ I (IHstep clock)).
 - apply (framed_action (comp_instance B) _ _ I (IHstep clock)).
Qed.
Lemma grows z q : action z q -> length (store z)<=length (store q).
Proof. destruct 1;cbn;rewrite ?length_app;cbn;lia. Qed.

(* Non-escaping payloads may include arbitrary code, as long as renumbering
   every name leaves the value unchanged. *)
Definition opaque_payload x := forall f, atomsV f x=x.
Definition clean z := forall t, z=checking t -> Forall strict (before_cast t) ->
 receiver t=sender t -> opaque_payload (payload t).

Record trace := Trace {
  horizon : nat; position : nat -> conf;
  actions : forall n, n<horizon -> action (position n) (position (S n));
  support : forall n, n<=horizon -> supported_c (store (position n)) (term (position n));
  payloads : forall n, n<horizon -> clean (position n)
}.
Lemma grows_to T i j : i<=j -> j<=horizon T -> length (store (position T i)) <= length (store (position T j)).
Proof. intros E;induction E;intros H;[lia|]. eapply Nat.le_trans;[apply IHE;lia|apply grows,actions;lia]. Qed.

Lemma atoms_compose f g :
 (forall v, atomsV f (atomsV g v)=atomsV (fun n=>f (g n)) v) /\
 (forall m, atomsC f (atomsC g m)=atomsC (fun n=>f (g n)) m).
Proof. apply atom_ind;cbn;intros;congruence. Qed.
Lemma atoms_ext f g : (forall n,f n=g n) ->
 (forall v, atomsV f v=atomsV g v) /\ (forall m, atomsC f m=atomsC g m).
Proof. intro H;apply atom_ind;cbn;intros;f_equal;auto. Qed.
Definition update (f:nat->nat) i p n := if Nat.eq_dec n i then p else f n.
Lemma update_same f i p : update f i p i = p.
Proof. unfold update;destruct (Nat.eq_dec _ _);congruence. Qed.
Lemma update_other f i p n : n<>i -> update f i p n=f n.
Proof. unfold update;destruct (Nat.eq_dec _ _);congruence. Qed.
Lemma update_supported L m f p : supported_c L m ->
 atomsC (update f (length L) p) m=atomsC f m.
Proof.
 intro H. set (r := update id (length L) (S (length L))).
 assert (F : fixes L r) by (intros n Hn;unfold r;rewrite update_other by lia;reflexivity).
 assert (avoid : forall n,r n <> length L).
 { intros n;unfold r. destruct (Nat.eq_dec n (length L)) as [->|N];
   [rewrite update_same;lia|rewrite update_other by assumption;exact N]. }
 specialize (H r F). rewrite <- H. rewrite !(proj2 (atoms_compose _ _)).
 exact (proj2 (atoms_ext _ _ (fun n=>update_other f _ p (r n) (avoid n))) m).
Qed.
Definition rename_birth f c := Creation (created c) (old_heap c) (map (rename_frame f) (before_new c))
 (payload_type c) (atomsC f (body c)).
Definition rename_test f t := Inspection (inspected t) (test_heap t) (map (rename_frame f) (before_cast t))
 (f (receiver t)) (f (sender t)) (atomsV f (payload t)) (atomsC f (success t)) (atomsC f (failure t)).
Lemma at_birth f c : Forall strict (before_new c) -> atomsC f (create_redex c)=create_redex (rename_birth f c).
Proof. intros H;unfold create_redex;rewrite rename_spine by assumption;reflexivity. Qed.
Lemma after_birth f c i : Forall strict (before_new c) -> atomsC f (give c i)=give (rename_birth f c) (f i).
Proof. intros H;unfold give;rewrite rename_spine by assumption;rewrite atoms_vsubst1;reflexivity. Qed.
Lemma at_cast f t : Forall strict (before_cast t) -> atomsC f (cast_redex t)=cast_redex (rename_test f t).
Proof. intro H;unfold cast_redex;rewrite rename_spine by assumption;reflexivity. Qed.
Lemma on_success f t x : Forall strict (before_cast t) -> atomsC f (resume t x)=resume (rename_test f t) (atomsV f x).
Proof. intro H;unfold resume;rewrite rename_spine by assumption;rewrite atoms_vsubst1;reflexivity. Qed.
Lemma same_spine f g s : Forall strict s -> forall m n,
 execute (map (rename_frame f) s) m=execute (map (rename_frame g) s) n ->
 m=n /\ map (rename_frame f) s=map (rename_frame g) s.
Proof.
 induction 1;intros m n E;cbn in *;[auto|]. destruct (IHForall _ _ E) as [K T].
 destruct x;cbn in *;contradiction || (split;congruence).
Qed.
Lemma birth_ext f g c : Forall strict (before_new c) ->
 atomsC f (create_redex c)=atomsC g (create_redex c) -> rename_birth f c=rename_birth g c.
Proof.
 intros H E. unfold create_redex in E;rewrite !rename_spine in E by assumption.
 destruct (same_spine _ _ _ H _ _ E) as [K T]. cbn in K;unfold rename_birth;congruence.
Qed.
Lemma receiver_live t : Forall strict (before_cast t) -> supported_c (test_heap t) (cast_redex t) ->
 receiver t<length (test_heap t).
Proof.
 intros Hs H;destruct (Nat.lt_ge_cases (receiver t) (length (test_heap t))) as [OK|BAD];[exact OK|].
 set (r:=update id (receiver t) (S (receiver t))).
 assert (F : fixes (test_heap t) r) by (intros i Hi;unfold r;rewrite update_other by lia;reflexivity).
 specialize (H r F);unfold cast_redex in H;rewrite rename_spine in H by assumption.
 apply (f_equal active_head) in H;rewrite !head_spine in H by (assumption || apply renamed_strict,Hs).
 cbn in H. assert (K:r (receiver t)=receiver t) by congruence. unfold r in K;rewrite update_same in K;lia.
Qed.
