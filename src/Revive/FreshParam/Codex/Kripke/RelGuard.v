(* Admissibility of a quantified answer relation is relative to its
   computation domains. Every pair of errors passes its strict stack tests. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceOperations.
From Revive.FreshParam.Codex.Kripke Require Export SpanPredicates.
Section guards.
Context (S : site).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation pred := (@carrier (order S) K2).
Definition bound_relation (P Q : cobject S) (p : pred) : property S cm :=
 fun u m n => ceq P u m m /\ ceq Q u n n /\ p (VThunk m) (VThunk n) u.
Lemma bound_mono P Q p : monotone (bound_relation P Q p).
Proof. intros w u m n Hu [L [D H]]. split; [eapply cmono;eassumption|split;[eapply cmono;eassumption|eapply persists;eassumption]]. Qed.
Lemma guard_vars η P Q (p : pred) w :
 guarded S (under_two_c S η P Q) (var_cty 1) (var_cty 0) p w <->
 locally_closed S (ceq P) (ceq Q) (bound_relation P Q p) w.
Proof.
 apply local_closed_iff; [intros u _;apply variables_comp|intros u _;apply variables_comp|].
 intros u _ m n. unfold restrict_pred,bound_relation. rewrite !variables_comp. reflexivity.
Qed.
Lemma comp_guard η γ δ P Q (p : pred) w : regular δ ->
 (forcing I (under_two_c S η P Q) γ (add_logical K2 p δ) (CompRel (var_cty 1) (var_cty 0) (var_ltm 0)) w <->
   locally_closed S (ceq P) (ceq Q) (bound_relation P Q p) w).
Proof.
 intros Hr. unfold CompRel. rewrite (conjunction I J) by (apply regular_add; [intros x y u;reflexivity|assumption]).
 unfold Pointed,appC,app2,forcing. cbn [denote add_logical scons projT1 projT2 meaning model].
 rewrite transport_id. change
   (p (VThunk Err) (VThunk Err) w /\ guarded S (under_two_c S η P Q) (var_cty 1) (var_cty 0) p w <-> locally_closed S (ceq P) (ceq Q) (bound_relation P Q p) w).
 rewrite guard_vars. split; [tauto|].
 intro H. split; [apply (triple_err S P Q (bound_relation P Q p) w H)|exact H].
Qed.
Lemma span_guard (P Q : cobject S) R M : SourceSite.closed (ceq P) (ceq Q) R -> forall w,
 locally_closed S (ceq P) (ceq Q) (bound_relation P Q (predicate_comp S R M)) w.
Proof.
 intros H w u Hu m n Hm Hn HT. split; [exact Hm|split;[exact Hn|]]. apply from_thunks.
 apply (H u m n Hm Hn). intros v Hv s t Hs Ht [L [D K]]. apply HT; [exact Hv|exact Hs|exact Ht|].
 split; [exact L|split;[exact D|]]. intros z Hz a b [_ [_ HR]]. apply (K z Hz a b). exact (proj1 (from_thunks S R M a b z) HR).
Qed.
Lemma extend_answer P Q p w : locally_closed S (ceq P) (ceq Q) (bound_relation P Q p) w ->
 exists R, comp_span S P Q R /\ forall u, next w u -> forall m n, ceq P u m m -> ceq Q u n n ->
 (p (VThunk m) (VThunk n) u <-> R u m n).
Proof.
 intro HC. destruct (extend_admissible S P Q _ w (bound_mono P Q p) HC) as (R & H & E).
 exists R; split;[exact H|intros u Hu m n L D]. rewrite <- (E u Hu m n L D). unfold bound_relation. tauto.
Qed.
End guards.
Print Assumptions comp_guard.
