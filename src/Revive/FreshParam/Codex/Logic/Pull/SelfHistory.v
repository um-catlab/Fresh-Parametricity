(* The inherited responder is used again after a key reenters its own
   payload. Each transition below names the corresponding native cast. *)
From Stdlib Require Import List.
From Revive.FreshParam.Codex.Logic.Pull Require Import SelfSeal Histories.
Require Import Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax.
Import ListNotations.

Definition a := physical 0 0.
Definition i := physical 1 1.
Definition j := physical 1 2.
Definition k := physical 1 3.
Definition l := physical 1 4.
Definition c := key a.
Definition base : ledger := [(i,History c []);(a,History seed [])].
Definition d1 : ledger := (j, History c [hit0 i a]) :: base.
Definition d2 : ledger := (k, History c [hit1 i j a]) :: d1.
Definition d3 : ledger := (l, History c [hit0 k a;hit1 i j a]) :: d2.
Local Definition e C := Config C 2 [TBool;TOSum] (Halt VTru).

Theorem inherited_responders_suffice : runs (initial client) (e d3).
Proof.
 eapply more; [|apply (capture d3 (hit1 k l a) c [hit0 k a;hit1 i j a] (hit1 i j a));cbn;auto].
 eapply more; [|apply (capture d3 (hit0 l a) c [hit0 k a;hit1 i j a] (hit0 k a));cbn;auto].
 eapply more; [|apply (restart d2 (hit0 k a) c [hit1 i j a]);cbn;auto].
 eapply more; [|apply (restart d1 (hit1 i j a) c []);cbn;auto].
 eapply more; [|apply (capture d1 (hit0 j a) c [hit0 i a] (hit0 i a));cbn;auto].
 eapply more; [|apply (restart base (hit0 i a) c []);cbn;auto].
 eapply more; [|apply (generate [(a,History seed [])] c);constructor].
 eapply more; [|apply (generate [] seed);constructor]. constructor.
Qed.
Print Assumptions inherited_responders_suffice.
