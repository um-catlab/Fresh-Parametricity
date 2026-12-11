(* The name library: alloc (Code.v), its PER proof (Good.v), certified scripts
   (Script.v), and the two adequacy facts.
     complete   every native run has a certified script on which the compiled program
                reaches the same outcome: the construction of Complete.v
     reflect    an outcome the compiled program reaches on a certified script is native:
                the induction of Reflect.v, with each certified command keeping the
                invariant of Invariant.v (commands)
   Nothing here is admitted. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO Require Import Library.
From Revive.FreshParam.TODO.Replay Require Import Code Good Script Invariant Complete.
Import ListNotations.

Theorem complete P o :
  program P -> native P o ->
  exists s, certified s /\ observes s (compC (libOf allocV) P) (terminal_of o).
Proof. apply complete_proved. Qed.

Theorem commands P : program P -> command_keeps P.
Proof. apply commands_proved. Qed.

Theorem reflect P o s :
  program P -> certified s -> observes s (compC (libOf allocV) P) (terminal_of o) -> native P o.
Proof. intros HP. apply reflect_by_commands; [exact HP | exact (commands P HP)]. Qed.

Definition replay_library : library := mkLibrary allocV certified alloc_good complete reflect.
