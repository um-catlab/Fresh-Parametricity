(* Link the certificate to ordinary, typed FPL paths. The restriction
   concerns only redexes that can actually occur in this program. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing CastDepth Support.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Pull Require Export Coverage.
Import ListNotations.
Definition clean_from L m := forall K q, steps L m K q -> forall h, clean (Conf h K q).
Lemma typed_support L m B : FPL ∣ L ∣ [] ⊢c m : B -> supported_c L m.
Proof.
 intro H. pose proof (proj2 fpl_support _ _ _ _ H L var_vty var_cty var_vl ltac:(lia)
  ltac:(intros i Hi;cbn in Hi;lia)) as K. now rewrite (idSubst_cm _ _ _ (fun i=>eq_refl) (fun i=>eq_refl) (fun i=>eq_refl)) in K.
Qed.
Lemma path_trace L m K q : steps L m K q -> forall B, FPL ∣ L ∣ [] ⊢c m : B ->
 clean_from L m -> forall h, exists T,
 position T 0=Conf h L m /\ store (position T (horizon T))=K /\ term (position T (horizon T))=q.
Proof.
 induction 1;intros B HT Clean h.
 - exists (Trace 0 (fun _=>Conf h Σ M) ltac:(intros;lia) ltac:(intros;apply (typed_support _ _ _ HT)) ltac:(intros;lia));auto.
 - destruct (IHsteps B (preservation _ _ _ _ _ H _ _ HT) ltac:(intros J r E;apply Clean;eapply St_step;eassumption) (h+CastDepth.cast_cost M))
    as (T & Start & Last & End).
   set (p := fun i=>match i with 0=>Conf h Σ M | S j=>position T j end).
   assert (A:forall n,n<S (horizon T)->action (p n) (p (S n))).
   { intros [|i] Hi;[change (action (Conf h Σ M) (position T 0));rewrite Start;apply action_of_step,H|apply actions;lia]. }
   assert (U:forall n,n<=S (horizon T)->supported_c (store (p n)) (term (p n))).
   { intros [|i] Hi;[apply (typed_support _ _ _ HT)|apply support;lia]. }
   assert (V:forall n,n<S (horizon T)->clean (p n)).
   { intros [|i] Hi;[apply Clean;constructor|apply payloads;lia]. }
   exists (Trace (S (horizon T)) p A U V);auto.
Qed.
Theorem typed_opaque_coverage m o : [] ∣ [] ⊢FPLc m : TObs ->
 clean_from [] m -> reaches [] m o ->
 exists st, run (start m) st /\ program st=observation o.
Proof.
 intros HT HC [L E]. destruct (path_trace _ _ _ _ E _ HT HC 0) as (T & S & _ & O).
 eapply complete_for_opaque_payloads;eassumption.
Qed.
Print Assumptions typed_opaque_coverage.
