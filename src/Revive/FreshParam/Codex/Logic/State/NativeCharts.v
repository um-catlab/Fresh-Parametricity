(* Every actual finite typed FPL execution determines a charted walk.
   The chart tracks individual variable occurrences and uses no requirement
   on the names, functions or nested injections carried by a matched sum. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Import Native Charts.
From Revive.FreshParam.Codex.Logic.State Require Import Coordinates.
Import ListNotations.

Definition node (z:conf) := Point (count z) (store z) (labelsC (term z)) (paintC (term z)).
Lemma map_width g q : length (labelsC (atomsC g q))=length (labelsC q).
Proof. rewrite (proj2 (labels_map g)),map_length;reflexivity. Qed.
Lemma image_routed n L m h K v q : atomsC (owner m) q=v -> bounded q (length (labelsC m)) ->
 routed (node (Conf n L m)) (node (Conf h K v)) (owner q).
Proof.
 intros <- B j. change (j<length (labelsC (atomsC (owner m) q)) ->
 owner q j < length (labelsC m) /\ owner (atomsC (owner m) q) j=owner m (owner q j)).
 rewrite map_width;intro J;split;[apply owner_bound;assumption|apply owner_map,J].
Qed.
Definition new_source c j :=
 let k:=owner (newborn c) j in if Nat.eq_dec k (old_width c) then None else Some k.
Lemma install_new c f p j : install (new_source c) f p j=
 extend_birth c f p (owner (newborn c) j).
Proof. unfold install,new_source,extend_birth,update;destruct (Nat.eq_dec _ _);reflexivity. Qed.
Definition new_chart c (St:Forall strict (before_new c)) : birth_chart (node (before c)) (node (after c)).
Proof.
 refine (BirthChart (node (before c)) (node (after c)) (new_source c) _ eq_refl (birth_at c) _ _ _ _ _ _).
 - intros j J. change (j<length (labelsC (give c (length (old_heap c))))) in J.
   rewrite <-(newborn_native _ St),map_width in J.
   pose proof (owner_bound _ _ _ (newborn_bounded _ St) J) as B.
   unfold new_source. destruct (Nat.eq_dec (owner (newborn c) j) (old_width c)) as [E|N].
   + change (owner (give c (length (old_heap c))) j=length (old_heap c)).
     rewrite <-(newborn_native _ St),owner_map,E by assumption. unfold extend_birth;apply update_same.
   + change (owner (newborn c) j < old_width c /\ owner (give c (length (old_heap c))) j=owner (create_redex c) (owner (newborn c) j)).
     split;[lia|]. rewrite <-(newborn_native _ St),owner_map by assumption. apply update_other,N.
 - reflexivity.
 - reflexivity.
 - intro f;apply birth_strict,St.
 - intro f;apply birth_draw,St.
 - reflexivity.
 - intros f p. change (give (birth_at c f) p=paintC (give c (length (old_heap c))) (install (new_source c) f p)).
   rewrite <-(birth_polynomial _ _ _ St),<-(newborn_native _ St).
   transitivity (paintC (atomsC (extend_birth c (owner (create_redex c)) (length (old_heap c))) (newborn c))
       (fun j=>extend_birth c f p (owner (newborn c) j))).
   + symmetry;apply recolor_result.
   + apply paintC_ext;intros j J;symmetry;apply install_new.
Defined.

Definition chart_for_test t v q (St:Forall strict (before_cast t))
  (E:atomsC (owner (cast_redex t)) q=v) (B:bounded q (length (labelsC (cast_redex t)))) :
 test_chart (node (checking t)) (node (result t v)).
Proof.
 refine (TestChart (node (checking t)) (node (result t v)) (owner q) _ 0 1 _ _ (test_at t) _ _ _ _ _ _ eq_refl eq_refl).
 - apply image_routed;assumption.
 - change (0<length (labelsC (cast_redex t))). pose proof (two_labels _ St);lia.
 - apply two_labels,St.
 - reflexivity.
 - reflexivity.
 - intro f;apply test_strict,St.
 - intro f;apply test_draw,St.
 - reflexivity.
 - reflexivity.
Defined.

Lemma native_charts z z' : Traces.action z z' -> inhabited (Charts.action (node z) (node z')).
Proof.
 intros A;destruct A as [n L m v O|c St|t St NE|t St EQ].
 - destruct (ordinary_positions _ _ O) as (q & Step & Out & B).
   constructor;apply (quiet _ _ (owner q) (image_routed _ _ _ _ _ _ _ Out B) eq_refl eq_refl).
   intro f;right. change (ordinary (atomsC f (enumerate m)) (paintC v (route (owner q) f))).
   subst v;unfold route;rewrite recolor_result. split;[apply ordinary_under,Step|rewrite atoms_cost;apply Step].
 - constructor;exact (allocate _ _ (new_chart _ St)).
 - set (z:=execute (before_cast t) (failure t)).
   set (s:=chart_for_test t z (missed t) St (miss_native t St) (miss_bounded t St)).
   constructor;apply (mismatch _ _ s).
   + change (owner (cast_redex t) 0<>owner (cast_redex t) 1);rewrite receiver_label,sender_label by assumption;assumption.
   + intro f;change (execute (before_cast (test_at t f)) (failure (test_at t f))=paintC z (route (owner (missed t)) f)).
     unfold z,route;rewrite <-(miss_native t St),recolor_result;apply eq_sym,miss_polynomial,St.
 - set (v:=resume t (payload t)).
   set (s:=chart_for_test t v (opened t) St (open_native t St) (open_bounded t St)).
   constructor;apply (match_keys _ _ s (fun j=>in_payload t (owner (opened t) j))).
   + change (owner (cast_redex t) 0=owner (cast_redex t) 1);rewrite receiver_label,sender_label by assumption;assumption.
   + intros f g. change (resume (test_at t f) (payload (test_at t g))=
       paintC v (fun j=>merged t f g (owner (opened t) j))).
     unfold v;rewrite <-(open_native t St),recolor_result;apply resume_merge,St.
Qed.

Lemma typed_live z B : FPL ∣ store z ∣ [] ⊢c term z:B -> supported (node z).
Proof.
 intros T j J;apply owner_bound;[apply bounded_iff;exact (typed_support _ _ _ T)|exact J].
Qed.
Definition stationary z (H:supported z) : walk := Walk (fun _=>z) (fun _=>stay z) (fun _=>H).
Definition add_point z W (A:Charts.action z (pos W 0)) (H:supported z) : walk.
Proof.
 refine (Walk (fun i=>match i with 0=>z | S j=>pos W j end) _ _).
 - intros [|j];[exact A|exact (edge W j)].
 - intros [|j];[exact H|apply live].
Defined.
Lemma chart_run L m K q : steps L m K q -> forall B, FPL ∣ L ∣ [] ⊢c m:B -> forall h,
 exists W k h', pos W 0=node (Conf h L m) /\ pos W k=node (Conf h' K q).
Proof.
 induction 1;intros B T h.
 - exists (stationary (node (Conf h Σ M)) (typed_live (Conf h Σ M) B T)),0,h. auto.
 - pose proof (preservation _ _ _ _ _ H _ _ T) as T'.
   destruct (IHsteps B T' (h+cast_cost M)) as (W & k & h' & Start & End).
   destruct (native_charts _ _ (action_of_step _ _ _ _ H h)) as [A].
   rewrite <-Start in A.
   exists (add_point _ W A (typed_live (Conf h Σ M) B T)),(S k),h';split;[reflexivity|exact End].
Qed.
Theorem native_walk m o : FPL ∣ [] ∣ [] ⊢c m:TObs -> reaches [] m o ->
 exists W k, stamp (pos W 0)=0 /\ memory (pos W 0)= [] /\ names (pos W 0)= [] /\
   (forall f, draw (pos W 0) f=m) /\ (forall f, draw (pos W k) f=observation o).
Proof.
 intros T [L Run]. destruct (chart_run _ _ _ _ Run _ T 0) as (W & k & h & Start & End).
 pose proof (typed_live (Conf 0 [] m) TObs T) as HS.
 assert (No:labelsC m= []) by (destruct (labelsC m) as [|p ps] eqn:E;[reflexivity|];
    specialize (HS 0);change (0<length (labelsC m) -> owner m 0<0) in HS;
    rewrite E in HS;cbn in HS;lia).
 exists W,k;rewrite Start,End;cbn [node stamp memory names draw count store term].
 split;[reflexivity|split;[reflexivity|split;[exact No|split]]].
 - intros f;rewrite <-(paintC_owner m) at 2;apply paintC_ext;rewrite No;cbn;lia.
 - destruct o;reflexivity.
Qed.
Print Assumptions native_walk.
