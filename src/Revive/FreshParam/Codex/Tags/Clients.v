(* Source equations can be observed by actual FPL code for allocation and
   branch selection at an abstract type of keys. The ambient PL client is
   arbitrary and can store keys, test them repeatedly and capture them in
   polymorphic or recursive thunks. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic OblTests.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Sound.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Tags Require Export Effects Instrumentation.
Import ListNotations.
Local Abbreviation H := finite_heaps.
Definition opaque_answer : cobject H.
Proof.
 refine (CObj _ TObs (fun w p q=>sc H w p /\ sc H w q) _ _ _ _ _).
 - intros w v p q E [Hp Hq];split;eapply sc_next;eassumption.
 - firstorder.
 - firstorder.
 - firstorder.
 - firstorder.
Defined.
Definition native_types := Assignment H (fun _=>atom) (fun _=>opaque_answer).
Definition signature := [compare_type;alloc_type].
Definition native_values := scons (VThunk compare_case) (scons (VThunk alloc_case) var_vl).
Lemma native_assignment w : programs (model H) native_types w signature native_values native_values.
Proof.
 intros [|[|i]] A E; [| |destruct i;discriminate]; injection E as <-.
 - apply compare_realizes; reflexivity.
 - apply alloc_realizes; reflexivity.
Qed.
Definition execute_client P := cc H native_types native_values P.
Theorem observation_transfer P Q : signature ⊢PLc Q:TObs ->
 signature ⨾ [] ⨾ [] ⊩ PEqC TObs P Q ->
 agree_observations [] (execute_client P) [] (execute_client Q).
Proof.
 intros T E. apply depth_adequate. intro r.
 exact (proj2 (proj2 (open_computations H allocate _ _ _ _ T E native_types (r,0) _ _ (native_assignment _)))
   (r,0) (stay _)).
Qed.
Print Assumptions observation_transfer.
