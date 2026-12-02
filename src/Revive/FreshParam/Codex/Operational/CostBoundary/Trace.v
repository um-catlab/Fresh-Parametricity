(* Deterministic cast traces are labeled only at native dynamic
   eliminations. Fresh allocations remain unobservable administrative steps. *)
From Stdlib Require Import List Bool Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLModel CtxEquiv OblTests.
Import ListNotations.
Fixpoint event (m:cm) : list bool := match m with
 | App n _ | TAppV n _ | TAppC n _ => event n
 | RecOSum (VName i) (VInj (VName j) _) _ _ => [Nat.eqb i j]
 | _ => [] end.
Inductive run : nat -> list vty -> cm -> list bool -> list vty -> cm -> Prop :=
| stop L m : run 0 L m [] L m
| advance k L m J n t K p : OpSem.step L m J n -> run k J n t K p ->
 run (S k) L m (event m ++ t) K p.
Lemma run_cat k L m J n t : run k L m t J n -> forall j t' K p, run j J n t' K p ->
 run (k+j) L m (t++t') K p.
Proof. induction 1;intros;cbn;[assumption|rewrite <-app_assoc;econstructor;eauto]. Qed.
Lemma counted k L m J n t : run k L m t J n -> OpSem.steps L m J n.
Proof. induction 1;eauto using OpSem.steps. Qed.
Lemma annotate L m J n : OpSem.steps L m J n -> exists k t, run k L m t J n.
Proof.
 induction 1;[exists 0,[];constructor|]. destruct IHsteps as (k & t & T);eexists _,_;econstructor;eassumption.
Qed.
Lemma step_inverse k L m t J n : run k L m t J n ->
 forall K w, OpSem.step L m K w -> to_tval n<>None ->
 exists j tail, k=S j /\ t=event m++tail /\ run j K w tail J n.
Proof.
 destruct 1;intros K0 w Hs Ht.
 - exfalso. destruct (to_tval m) eqn:E;[|contradiction].
   inversion Hs; subst; discriminate E.
 - destruct (step_det _ _ _ _ H _ _ Hs) as [<- <-];eauto 8.
Qed.
Lemma final_inv k L v t J n : run k L (of_tval v) t J n ->
 k=0 /\ t= [] /\ J=L /\ n=of_tval v.
Proof. inversion 1;subst;[auto|]. exfalso. destruct v;match goal with X:OpSem.step _ _ _ _ |- _ => inversion X end. Qed.
Lemma value_final v : to_tval (of_tval v)<>None.
Proof. destruct v;discriminate. Qed.
