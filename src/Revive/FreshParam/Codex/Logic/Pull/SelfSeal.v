(* A case for the open sum can seal an already sealed copy of its own key.
   Two perfectly ordinary native matches then require the same physical sender
   to answer at two different clocks in the single-responder replay machine. *)
From Stdlib Require Import List Lia Arith.Cantor.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Import Machine.
Import ListNotations.

Definition second (i v : vl) := RecOSum i v (Halt VTru) Err.
Definition first (i a : vl) := RecOSum i (VInj i (VInj i (VInj a VTru)))
  (second (ren_vl id id shift i) (var_vl 0)) Err.
Definition inner a := New TOSum (first (var_vl 0) (ren_vl id id shift a)).
Definition client := New TBool (inner (var_vl 0)).

Lemma client_typed : FPL ∣ [] ∣ [] ⊢c client : TObs.
Proof.
  apply T_New; [reflexivity|apply T_New; [reflexivity|]].
  eapply (T_RecOSum _ _ _ _ _ _ _ TOSum); try (constructor;reflexivity).
  - eapply (T_Inj _ _ _ _ _ TOSum); [reflexivity|constructor;reflexivity|].
    eapply (T_Inj _ _ _ _ _ TOSum); [reflexivity|constructor;reflexivity|].
    eapply (T_Inj _ _ _ _ _ TBool); [reflexivity|constructor;reflexivity|constructor].
  - eapply (T_RecOSum _ _ _ _ _ _ _ TOSum); try (constructor;reflexivity).
    constructor;constructor.
Qed.

Lemma native_twice : halts client VTru.
Proof. eexists; OblTests.run. Qed.

Definition pending_zero (d:database) j := exists c t, In (j,Entry c (Some t)) d /\ inspected t=0.
Definition seed := Creation 0 [] [] TBool (inner (var_vl 0)).
Definition key a := Creation 0 [TBool] [] TOSum (first (var_vl 0) (VName a)).
Definition origin_ok c := c=seed \/ exists a, c=key a.
Definition responder_ok u := inspected u=0 ->
 exists i, logical i=1 /\ before_cast u= [] /\ test_heap u= [TBool;TOSum] /\
 success u=second (VName i) (var_vl 0).
Definition cell_ok (e:nat*entry) :=
 let '(p,k) := e in logical p=length (old_heap (origin k)) /\ origin_ok (origin k) /\
 match armed k with None=>True | Some u=>responder_ok u end.

Inductive phase (d:database) : nat -> list vty -> cm -> Prop :=
| phase_initial : phase d 0 [] client
| phase_seed a : phase d 0 [TBool] (inner (VName a))
| phase_outer i a : logical i=1 -> phase d 0 [TBool;TOSum] (first (VName i) (VName a))
| phase_inner i j a : logical i=1 -> logical j=1 -> pending_zero d j ->
  phase d 1 [TBool;TOSum] (second (VName i) (VInj (VName j) (VInj (VName a) VTru))).

Definition serial p := snd (Cantor.of_nat p).
Lemma serial_fresh i n : serial (physical i n)=n.
Proof. unfold serial, physical. now rewrite Cantor.cancel_of_to. Qed.
Definition bounded (d:database) := forall p k, In (p,k) d -> serial p<length d.
Lemma bounded_cons d i k : bounded d -> bounded ((physical i (length d),k)::d).
Proof. intros H p j [E|E]; cbn; [injection E as <- <-;rewrite serial_fresh;lia|specialize (H _ _ E);lia]. Qed.
Lemma keys_cons d i k : bounded d -> NoDup (map fst d) ->
 NoDup (map fst ((physical i (length d),k)::d)).
Proof.
 intros H HD;cbn;constructor;[|assumption]. intro E;apply in_map_iff in E.
 destruct E as ([p j] & Eq & In);cbn in Eq;subst p. specialize (H _ _ In). change (serial (physical i (length d))<length d) in H; rewrite serial_fresh in H;lia.
Qed.
Lemma same_entry (d:database) p k j : NoDup (map fst d) -> In (p,k) d -> In (p,j) d -> k=j.
Proof.
 induction d as [|[q h] d IH];cbn;intros H E F;[contradiction|].
 inversion H as [|? ? Fresh HD];subst. destruct E as [E|E], F as [F|F].
 - congruence.
 - injection E as -> ->. exfalso;apply Fresh. change (In (fst (p,j)) (map fst d));apply in_map,F.
 - injection F as -> ->. exfalso;apply Fresh. change (In (fst (p,k)) (map fst d));apply in_map,E.
 - eauto.
Qed.

Definition shell m := match m with App _ _ | TAppV _ _ | TAppC _ _ => true | _ => false end.
Lemma strict_shell s : Forall strict s -> forall m, shell (execute s m)=false -> s= [].
Proof.
 induction 1 as [|f s Hf Hs IH];intros m E;[reflexivity|]. cbn in E.
 specialize (IH _ E);subst. destruct f; cbn in *; contradiction || discriminate.
Qed.
Lemma phase_shell d n L m : phase d n L m -> shell m=false.
Proof. destruct 1;reflexivity. Qed.
Definition stable st := let d:=registry st in
 bounded d /\ NoDup (map fst d) /\ Forall cell_ok d /\ phase d (clock st) (heap st) (program st).

Lemma only_birth d c : Forall strict (before_new c) ->
 phase d (created c) (old_heap c) (create_redex c) -> origin_ok c.
Proof.
 intros S P. pose proof (strict_shell _ S _ (phase_shell _ _ _ _ P)) as E.
 destruct c as [n L s A m];cbn in E;subst s;cbn in P. inversion P;subst.
 - left;reflexivity.
 - right;eexists;reflexivity.
Qed.

Lemma deliver d c p : origin_ok c -> logical p=length (old_heap c) ->
 phase d (created c) (old_heap c++[payload_type c]) (give c p).
Proof. intros [->|[a ->]] E;[apply phase_seed|apply phase_outer,E]. Qed.

Definition hit0 i a := Inspection 0 [TBool;TOSum] [] i i
  (VInj (VName i) (VInj (VName a) VTru)) (second (VName i) (var_vl 0)) Err.
Definition hit1 i j a := Inspection 1 [TBool;TOSum] [] i j (VInj (VName a) VTru) (Halt VTru) Err.

Lemma only_cast d t : Forall strict (before_cast t) ->
 phase d (inspected t) (test_heap t) (cast_redex t) ->
 (exists i a, t=hit0 i a /\ logical i=1) \/
 (exists i j a, t=hit1 i j a /\ logical i=1 /\ logical j=1 /\ pending_zero d j).
Proof.
 intros S P. pose proof (strict_shell _ S _ (phase_shell _ _ _ _ P)) as E.
 destruct t as [n L s i j v yes no];cbn in E;subst s;cbn in P. inversion P;subst.
 - left;do 2 eexists;split;[reflexivity|assumption].
 - right;do 3 eexists;split;[reflexivity|auto].
Qed.

Lemma armed_ok d t : Forall strict (before_cast t) ->
 phase d (inspected t) (test_heap t) (cast_redex t) -> responder_ok t.
Proof.
 intros S P. destruct (only_cast _ _ S P) as [(i & a & -> & I)|(i & j & a & -> & _)].
 - intros _;exists i;auto 8.
 - discriminate.
Qed.
Lemma update_ok d i c a : bounded d -> NoDup (map fst d) -> Forall cell_ok d ->
 logical (physical i (length d))=length (old_heap c) -> origin_ok c ->
 (match a with Some u=>responder_ok u | None=>True end) ->
 bounded ((physical i (length d),Entry c a)::d) /\
 NoDup (map fst ((physical i (length d),Entry c a)::d)) /\
 Forall cell_ok ((physical i (length d),Entry c a)::d).
Proof.
 intros Hd HN HC El Birth Arm. split;[apply bounded_cons,Hd|split;[apply keys_cons;assumption|]].
 constructor;[exact (conj El (conj Birth Arm))|assumption].
Qed.
Lemma get_cell (d:database) p k : Forall cell_ok d -> In (p,k) d -> cell_ok (p,k).
Proof. rewrite Forall_forall;auto. Qed.

Lemma preserve st st' : move st st' -> stable st -> stable st'.
Proof.
 intros M;destruct M as [d n L m x [Step Cost]|d c S|d t S NE|d t c old S EQ Found|d t c u S EQ Found Clock];
  intros (B & D & C & P);unfold stable;cbn [registry clock heap program] in *.
 - exfalso. inversion P;subst; cbn [cast_cost first second] in Cost;try discriminate;
   inversion Step.
 - pose proof (only_birth _ _ S P) as Born.
   destruct (update_ok _ _ _ None B D C (logical_physical _ _) Born I) as (Bd & Du & Ce).
   split;[exact Bd|split;[exact Du|split;[exact Ce|apply deliver;[assumption|apply logical_physical]]]].
 - destruct (only_cast _ _ S P) as [(i & a & -> & I)|(i & j & a & -> & I & J & _)];
     cbn in NE;congruence.
 - destruct (get_cell _ _ _ C Found) as (Align & Born & _).
   assert (Pos : logical p=length (old_heap c)) by (unfold p;rewrite logical_physical;exact Align).
   destruct (update_ok _ _ _ (Some t) B D C Pos Born (armed_ok _ _ S P)) as (Bd & Du & Ce).
   split;[exact Bd|split;[exact Du|split;[exact Ce|apply deliver;assumption]]].
 - split;[exact B|split;[exact D|split;[exact C|]]].
   destruct (only_cast _ _ S P) as [(i & a & -> & I)|(i & j & a & -> & I & J & c' & t' & F & T)].
   + destruct (get_cell _ _ _ C Found) as [_ [_ Arm]].
     cbn [armed] in Arm. cbn [inspected hit0] in Clock.
     destruct (Arm ltac:(symmetry;exact Clock)) as (k & K & Stack & Heap & Branch).
     unfold resume. rewrite Stack,Heap,Branch,<-Clock. apply phase_inner;try assumption.
     exists c,u;auto.
   + cbn [sender inspected hit1] in Found, Clock.
     pose proof (same_entry _ _ _ _ D Found F) as E;injection E as _ E;subst u;lia.
Qed.

Theorem no_schedule_halts st : Machine.run (start client) st -> forall v, program st<>Halt v.
Proof.
 intros R. assert (I:stable (start client)) by (repeat split;constructor || (intros p k [])).
 assert (E:stable st) by (induction R;eauto using preserve).
 destruct E as (_ & _ & _ & P). destruct st as [d n L m];cbn in P|-*;inversion P;subst;intros v E;discriminate.
Qed.
Print Assumptions no_schedule_halts.
