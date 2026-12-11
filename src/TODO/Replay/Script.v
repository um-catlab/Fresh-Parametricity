(* Certified scripts: the commands of the protocol (Code.v), their bits, and the rules a
   list of commands must follow. The rules look at the script alone, never at a program.
   They follow Slop's Codex (Abstraction/Conservativity/TwinCommands.v).

   The public state is a point and a registry of copies.
     point      (tick, supply): tick counts the matches so far, supply the names allocated
     registry   one entry per copy, in label order: the point where its name was
                allocated (so its supply there is the name), and what it holds, marked with
                the point where it was saved
   Commands and their rules:
     create p      p is the next label; a new name, allocated here
     miss s r      s and r are copies of different names; one more match
     deliver s r   r carries a payload saved at this tick; one more match
     pull s r p    p is the next label, a copy of r's name that holds this receiver;
                   go back to just after that name's allocation
     push s p      p is the next label, a copy of s's name that holds this payload;
                   go back to just after that name's allocation
     take s        s holds a receiver saved at this tick; go on from where it was saved,
                   one match later
   A deterministic run has one match per tick, so a saved item used at its own tick is
   used at the match where it was saved. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Realizers Require Import Steps.
From Revive.FreshParam.TODO.Replay Require Import Labels.
Import ListNotations.

Inductive cmd : Type :=
| create (p : nat)
| miss (s r : nat)
| deliver (s r : nat)
| pull (s r p : nat)
| push (s p : nat)
| take (s : nat).

(* the kind of a command comes first; kinds start at 1, so that every command starts with
   a one and an exhausted script (which reads zeros) starts none *)
Definition bits (c : cmd) : script :=
  match c with
  | create p => enc 1 ++ enc p
  | miss s r => enc 2 ++ enc 5 ++ enc s ++ enc r
  | deliver s r => enc 2 ++ enc 6 ++ enc s ++ enc r
  | pull s r p => enc 2 ++ enc 7 ++ enc s ++ enc r ++ enc p
  | push s p => enc 3 ++ enc s ++ enc p
  | take s => enc 4 ++ enc s
  end.

Definition encode (cs : list cmd) : script := concat (map bits cs).

(* ---------- The public state ---------- *)

Record point := Point { tick : nat; supply : nat }.

Inductive holds : Type :=
| nothing
| receiver (saved : point)
| payload (saved : point).

Record copy := Copy { born : point; held : holds }.

Record state := State { now : point; registry : list copy }.

Definition initial : state := State (Point 0 0) [].

(* the name a copy belongs to *)
Definition name (d : list copy) (i : nat) : option nat :=
  option_map (fun c => supply (born c)) (nth_error d i).

(* add a copy of the name allocated at b and continue just after that allocation *)
Definition register (d : list copy) (b : point) (h : holds) : state :=
  State (Point (tick b) (S (supply b))) (d ++ [Copy b h]).

(* one more match *)
Definition next (a : point) : point := Point (S (tick a)) (supply a).

Inductive rule : state -> cmd -> state -> Prop :=
| r_create a d :
    rule (State a d) (create (length d)) (register d a nothing)
| r_miss a d s r ns nr :
    name d s = Some ns -> name d r = Some nr -> ns <> nr ->
    rule (State a d) (miss s r) (State (next a) d)
| r_deliver a d s r b u :
    nth_error d r = Some (Copy b (payload u)) -> tick u = tick a ->
    rule (State a d) (deliver s r) (State (next a) d)
| r_pull a d s r b h :
    nth_error d r = Some (Copy b h) ->
    rule (State a d) (pull s r (length d)) (register d b (receiver a))
| r_push a d s b h :
    nth_error d s = Some (Copy b h) ->
    rule (State a d) (push s (length d)) (register d b (payload a))
| r_take a d s b u :
    nth_error d s = Some (Copy b (receiver u)) -> tick u = tick a ->
    rule (State a d) (take s) (State (next u) d).

Inductive follows : state -> list cmd -> Prop :=
| f_nil a : follows a []
| f_cons a c b cs : rule a c b -> follows b cs -> follows a (c :: cs).

Definition certified (s : script) : Prop := exists cs, follows initial cs /\ s = encode cs.
