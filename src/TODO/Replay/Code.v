(* The name library as realizer code, after the protocol of Slop's Codex
   (Abstraction/Conservativity/TwinCommands.v).

   Each visit to an allocation makes a new copy of the name, with its own label. A copy
   holds at most one saved item: a payload (it is "carrying") or a receiver waiting for a
   payload (it is "waiting"). The script is a list of commands (Script.v):
     create p        a new name; its first copy is labelled p
     miss s r        a match between different names: the sender's copy is s, the
                     receiver's r
     deliver s r     a match where the receiver's copy r carries the payload
     pull s r p      at a match, save the receiver and revisit r's allocation as copy p,
                     waiting
     push s p        at a match, save the payload and revisit s's allocation as copy p,
                     carrying
     take s          the sender's copy s is waiting: give the payload to the saved
                     receiver
   The code checks every label the script names against a tag, and loops on a false
   claim. Which copy carries what, and when, is a fact about the script alone; certified
   scripts (Script.v) get it right.

     alloc κ   =  kind 1:  catch here.  run empty empty
     run pay wait  =  read p.  κ (send, recv)          the dictionary of copy p
     send v kt =  kind 2:  kt (tag p)                  go on to the receiver
                  kind 3:  tag p checks s; here (run (v) empty)               push
                  kind 4:  tag p checks s; wait v                             take
     recv t some none
               =  kind 5:  t checks s; tag p checks r; none                   miss
                  kind 6:  t checks s; tag p checks r; pay some               deliver
                  kind 7:  catch esc. t checks s; tag p checks r;             pull
                           here (run empty (λx. esc (some x)))

   A payload is kept as pay : U(F X) and a waiting receiver as wait : U(X → ∀Z̲. Z̲); the
   empty ones loop. Everything except the label reader is code that would type-check in L,
   given choose and catch, so its PER proof (Good.v) is a composition of compatibility
   lemmas. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Fundamental.
From Revive.FreshParam.TODO.Replay Require Export Labels.
Import ListNotations.

(* ---------- Saved items ---------- *)

(* nothing saved: loop *)
Definition emptyPay : uv := UThunk (ULam Ω).
Definition emptyWait : uv := UThunk (ULam Ω).

(* the payload v  =  thunk (λk. k v) *)
Definition single (v : uv) : uv := UThunk (ULam (UApp (UForce (var_uv 0)) (ren_uv shift v))).

(* ---------- The dictionary of a copy ----------
   In its scope:  tag 0, wait 1, pay 2, run 3, here 4, κ 5. *)

(* send = thunk (λv. λkt. …)
   under λv. λkt:  kt 0, v 1, tag 2, wait 3, pay 4, run 5, here 6, κ 7 *)
Definition sendGo : uc := UApp (UForce (var_uv 0)) (var_uv 2).
Definition sendPush : uc :=
  UApp (UForce (var_uv 2))
       (UThunk (UApp (UForce (var_uv 6))
                     (UThunk (UApp (UApp (UForce (var_uv 5)) (single (var_uv 1))) emptyWait)))).
Definition sendTake : uc := UApp (UForce (var_uv 2)) (UThunk (UApp (UForce (var_uv 3)) (var_uv 1))).
Definition sendV : uv :=
  UThunk (ULam (ULam (UChoose Ω (UChoose Ω (UChoose sendGo (UChoose sendPush (UChoose sendTake Ω))))))).

(* recv = thunk (λt. λsome. λnone. …)
   under λt. λsome. λnone:  none 0, some 1, t 2, tag 3, wait 4, pay 5, run 6, here 7, κ 8 *)
Definition recvMiss : uc := UApp (UForce (var_uv 2)) (UThunk (UApp (UForce (var_uv 3)) (var_uv 0))).
Definition recvDeliver : uc :=
  UApp (UForce (var_uv 2))
       (UThunk (UApp (UForce (var_uv 3)) (UThunk (UApp (UForce (var_uv 5)) (var_uv 1))))).
(* under catch esc:  esc 0, none 1, some 2, t 3, tag 4, wait 5, pay 6, run 7, here 8, κ 9;
   the saved receiver λx. esc (some x) has x 0, esc 1, none 2, some 3 *)
Definition waiter : uv := UThunk (ULam (UApp (UForce (var_uv 1)) (UThunk (UApp (UForce (var_uv 3)) (var_uv 0))))).
Definition recvPull : uc :=
  UCatch (UApp (UForce (var_uv 3))
    (UThunk (UApp (UForce (var_uv 4))
      (UThunk (UApp (UForce (var_uv 8))
        (UThunk (UApp (UApp (UForce (var_uv 7)) emptyPay) waiter))))))).
Definition recvV : uv :=
  UThunk (ULam (ULam (ULam
    (UChoose Ω (UChoose Ω (UChoose Ω (UChoose Ω (UChoose Ω
      (UChoose recvMiss (UChoose recvDeliver (UChoose recvPull Ω))))))))))).

(* run = fix run. λpay. λwait. read p. κ (send, recv)
   under fix run. λpay. λwait:  wait 0, pay 1, run 2, here 3, κ 4 *)
Definition runC : uc :=
  UFix (ULam (ULam (UApp (UForce readLabel) (UThunk (ULam (UApp (UForce (var_uv 5)) (UPair sendV recvV))))))).

(* ---------- alloc ----------
   alloc = thunk (λκ. kind 1: catch here. run empty empty) *)
Definition allocV : uv :=
  UThunk (ULam (UChoose Ω (UChoose (UCatch (UApp (UApp runC emptyPay) emptyWait)) Ω))).

Lemma allocV_closed σ : subst_uv σ allocV = allocV.
Proof. reflexivity. Qed.
