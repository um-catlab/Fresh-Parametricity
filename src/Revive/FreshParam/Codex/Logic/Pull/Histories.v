(* Replaying a receiver creates a fresh physical copy that inherits the
   complete stack of its typed responders. The copy pushes the current
   receiver on top. A later encoder may select any one of its responders. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Export Machine.
Import ListNotations.

Record history := History { birth : creation; responders : list inspection }.
Definition ledger := list (nat * history).
Record config := Config { copies : ledger; ticks:nat; memory:list vty; code:cm }.
Inductive transition : config -> config -> Prop :=
| internal d n L m m' : ordinary m m' -> transition (Config d n L m) (Config d n L m')
| generate d c : Forall strict (before_new c) ->
    let p := physical (length (old_heap c)) (length d) in
    transition (Config d (created c) (old_heap c) (create_redex c))
      (Config ((p,History c [])::d) (created c) (old_heap c++[payload_type c]) (give c p))
| miss d t : Forall strict (before_cast t) -> logical (receiver t) <> logical (sender t) ->
    transition (Config d (inspected t) (test_heap t) (cast_redex t))
      (Config d (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t)))
| restart d t c old : Forall strict (before_cast t) -> logical (receiver t)=logical (sender t) ->
    In (receiver t, History c old) d ->
    let p := physical (logical (receiver t)) (length d) in
    transition (Config d (inspected t) (test_heap t) (cast_redex t))
      (Config ((p,History c (t::old))::d) (created c) (old_heap c++[payload_type c]) (give c p))
| capture d t c old u : Forall strict (before_cast t) ->
    In (sender t, History c old) d -> In u old -> inspected t=inspected u ->
    transition (Config d (inspected t) (test_heap t) (cast_redex t))
      (Config d (S (inspected u)) (test_heap u) (resume u (payload t))).

Inductive runs st : config -> Prop :=
| done : runs st st
| more u v : runs st u -> transition u v -> runs st v.
Definition initial m := Config [] 0 [] m.

Section invariant.
Variable M : cm.
Definition sound_entry (item:nat*history) := let '(p,k) := item in
 logical p=length (old_heap (birth k)) /\ good_birth M (birth k) /\
 Forall (good_hit M (logical p)) (responders k).
Definition sound st := here M (ticks st) (memory st) (code st) /\ Forall sound_entry (copies st).
Lemma lookup d p k : Forall sound_entry d -> In (p,k) d -> sound_entry (p,k).
Proof. rewrite Forall_forall;auto. Qed.

Theorem preserves st st' : transition st st' -> sound st -> sound st'.
Proof.
 induction 1 as [d n L m m' E|d c Hs|d t Hs E|d t c old Hs E Hk|d t c old u Hs Hk Hu Time];
    intros [H Hd];cbn [ticks memory copies code] in *;split;cbn [ticks memory copies code];try exact Hd.
 - unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (ordinary_under logical m m' E L)) as K.
   unfold erase in K;rewrite atoms_cost,(proj2 E),Nat.add_0_r in K;exact K.
 - apply birth_reached;[apply logical_physical|split;assumption].
 - constructor;[|exact Hd]. unfold sound_entry;cbn. split;[apply logical_physical|split;[split;assumption|constructor]].
 - unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (native_miss t Hs E)) as K.
   rewrite (cast_meter _ Hs),Nat.add_1_r in K;exact K.
 - destruct (lookup _ _ _ Hd Hk) as [P [B _]]. apply birth_reached;[unfold p;rewrite logical_physical;exact P|exact B].
 - destruct (lookup _ _ _ Hd Hk) as [P [B Old]]. constructor;[|exact Hd].
   unfold sound_entry;cbn [birth responders];unfold p;rewrite logical_physical. split;[exact P|split;[exact B|]].
   constructor;[unfold good_hit;auto|exact Old].
 - destruct (lookup _ _ _ Hd Hk) as [_ [_ K]]. rewrite Forall_forall in K.
   destruct (K u Hu) as (Hr & Ri & Si & HK).
   assert (Same : erase (cast_redex t)=erase (cast_redex u)).
   { unfold here in *. rewrite Time in H. eapply (proj2 (unique_inspection _ _ _ _ _ H _ _ HK
       (cast_meter _ Hs) (cast_meter _ Hr))). }
   unfold here in *. rewrite (same_resume u _ _ Hr (same_payload t u Hs Hr Same)).
   pose proof (snoc _ _ _ _ _ _ _ HK (native_hit u Hr ltac:(congruence))) as J.
   now rewrite (cast_meter _ Hr),Nat.add_1_r in J.
Qed.

Lemma runs_preserve st q : runs st q -> sound st -> sound q.
Proof. induction 1;eauto using preserves. Qed.
End invariant.

Theorem reflects m st o : runs (initial m) st -> code st=observation o -> reaches [] (erase m) o.
Proof.
 intros R E. assert (H:sound (erase m) (initial m)) by (split;constructor).
 destruct (runs_preserve _ _ _ R H) as [K _];unfold here in K;rewrite E in K.
 exists (memory st). unfold erase in K;rewrite atoms_observation in K;apply forget_cost in K;exact K.
Qed.
Print Assumptions reflects.
