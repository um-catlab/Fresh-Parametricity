(* During a fixed native execution, each occurrence of a run-time name is a
   separate input port. Each surviving occurrence comes from one input port
   or from the single allocation. At a hit its source is on exactly one side
   of the substitution of the carried value into the success continuation. *)
From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Import Machine.
Import ListNotations.
Definition valuation := nat -> nat.
Record point := Point {
  stamp : nat; memory : list vty; names : list nat; draw : valuation -> cm
}.
Definition width z := length (names z).
Definition label z j := nth j (names z) 0.
Definition supported z := forall j, j<width z -> label z j < length (memory z).
Definition routed z w (wire:nat->nat) := forall j, j<width w ->
  wire j<width z /\ label w j=label z (wire j).
Definition route (wire:nat->nat) (f:valuation) : valuation := fun j=>f (wire j).
Definition mix (side:nat->bool) wire (f g:valuation) : valuation :=
  fun j=>if side j then g (wire j) else f (wire j).
Definition install (wire:nat->option nat) (f:valuation) p : valuation :=
  fun j=>match wire j with Some k=>f k | None=>p end.

Record birth_chart (z w:point) := BirthChart {
 new_wire : nat -> option nat;
 new_routed : forall j, j<width w ->
   match new_wire j with Some k => k<width z /\ label w j=label z k
                       | None => label w j=length (memory z) end;
 new_time : stamp w=stamp z;
 new_form : valuation -> creation;
 new_clock : forall f, created (new_form f)=stamp z;
 new_heap : forall f, old_heap (new_form f)=memory z;
 new_strict : forall f, Forall strict (before_new (new_form f));
 new_redex : forall f, create_redex (new_form f)=draw z f;
 new_memory : forall f, memory w=memory z++[payload_type (new_form f)];
 new_result : forall f p, give (new_form f) p=draw w (install new_wire f p)
}.

Record test_chart (z w:point) := TestChart {
 test_wire : nat -> nat;
 test_routed : routed z w test_wire;
 rx : nat; tx : nat;
 rx_live : rx<width z; tx_live : tx<width z;
 test_form : valuation -> inspection;
 test_clock : forall f, inspected (test_form f)=stamp z;
 test_memory : forall f, test_heap (test_form f)=memory z;
 test_strict : forall f, Forall strict (before_cast (test_form f));
 test_redex : forall f, cast_redex (test_form f)=draw z f;
 test_rx : forall f, receiver (test_form f)=f rx;
 test_tx : forall f, sender (test_form f)=f tx;
 test_after_clock : stamp w=S (stamp z);
 test_after_heap : memory w=memory z
}.

Inductive action (z w:point) : Type :=
| quiet (wiring:nat->nat) : routed z w wiring -> stamp w=stamp z -> memory w=memory z ->
    (forall f, draw z f=draw w (route wiring f) \/ ordinary (draw z f) (draw w (route wiring f))) ->
    action z w
| allocate (s:birth_chart z w) : action z w
| mismatch (s:test_chart z w) : label z (rx _ _ s)<>label z (tx _ _ s) ->
    (forall f, execute (before_cast (test_form _ _ s f)) (failure (test_form _ _ s f))=
      draw w (route (test_wire _ _ s) f)) -> action z w
| match_keys (s:test_chart z w) (side:nat->bool) : label z (rx _ _ s)=label z (tx _ _ s) ->
    (forall f g, resume (test_form _ _ s f) (payload (test_form _ _ s g))=
      draw w (mix side (test_wire _ _ s) f g)) -> action z w.

Record walk := Walk {
  pos : nat->point;
  edge : forall n, action (pos n) (pos (S n));
  live : forall n, supported (pos n)
}.

(* A finite execution can be extended with harmless identity transitions. *)
Definition stay z : action z z.
Proof.
 refine (quiet z z (fun i=>i) _ eq_refl eq_refl _);[intros i H;auto|intro f;left;reflexivity].
Defined.
