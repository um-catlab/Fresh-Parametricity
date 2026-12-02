(* Every finite, typed FPL observation has a bidirectional schedule. *)
From Stdlib Require Import List.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.State Require Import NativeCharts.
From Revive.FreshParam.Codex.Logic.Pull Require Import Bidirectional Charts Routing Native.
Import ListNotations.
Theorem complete m o : FPL ∣ [] ∣ [] ⊢c m:TObs -> reaches [] m o ->
 exists st, Bidirectional.run (Bidirectional.start m) st /\ Bidirectional.program st=observation o.
Proof.
 intros T R. destruct (native_walk m o T R) as (W & k & Time & Heap & Names & Begin & End).
 destruct (routing_complete W k m Time Heap Names Begin) as (d & f & Run).
 exists (at_point W d k f);split;[exact Run|apply End].
Qed.
Theorem observation_iff_schedule m o : FPL ∣ [] ∣ [] ⊢c m:TObs ->
 (reaches [] m o <-> exists st,Bidirectional.run (Bidirectional.start m) st /\
                               Bidirectional.program st=observation o).
Proof.
 intro T;split;[apply complete,T|]. intros (s & R & O).
 pose proof (Bidirectional.reflects m s o R O) as K.
 unfold erase in K. rewrite (typed_support _ _ _ T logical ltac:(intros i H;inversion H)) in K. exact K.
Qed.
Print Assumptions observation_iff_schedule.
