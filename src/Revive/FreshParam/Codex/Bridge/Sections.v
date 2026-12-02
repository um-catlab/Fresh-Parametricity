(* A saved relation need not be functional. Its related pairs can themselves
   serve as the elements of a setoid, with equality given by equality at
   each endpoint. This permits both family-level encoders and decoders.
   Transporting arbitrary HOL propositions between the endpoints is stronger. *)
From Stdlib Require Import List Relations RelationClasses.
Require Import Revive.gen.core Revive.FreshParam.Syntax.
Import ListNotations.

Section families.
Variable I : Type.
Definition family := I -> vl.
Record space := Space {
  objects : family -> Prop;
  equal : family -> family -> Prop;
  equal_symmetric : forall a b, equal a b -> equal b a;
  equal_transitive : forall a b c, equal a b -> equal b c -> equal a c;
  equal_domain : forall a, equal a a <-> objects a
}.
Definition setoid_section (accept : family -> Prop)
 (component : I -> vl -> vl -> Prop)
 (symm : forall i a b, component i a b -> component i b a)
 (trans : forall i a b c, component i a b -> component i b c -> component i a c)
 (dom : forall a, accept a -> forall i, component i (a i) (a i)) : space.
Proof.
 refine (Space accept (fun a b=>accept a /\ accept b /\ forall i, component i (a i) (b i)) _ _ _).
 - intros a b [Ha [Hb H]]. split;[exact Hb|split;[exact Ha|]]. intros i; apply symm,H.
 - intros a b c [Ha [Hb H]] [_ [Hc H']];split;[exact Ha|split;[exact Hc|]].
   intros i;eapply trans;[apply H|apply H'].
 - intro a. split;[intros [H _];exact H|intros H;repeat split;try assumption;apply dom,H].
Defined.

Variable saved_type : nat -> space.
Variable key : nat -> I -> nat.
Variable key_injective : forall i j k, key j i = key k i -> j=k.
Variable replica : I.

Definition inj j (x : family) := fun i=>VInj (VName (key j i)) (x i).
Definition encoded j (x y : family) := forall i, x i = inj j y i.
Definition sum_objects (x : family) := exists j p, encoded j x p /\ objects (saved_type j) p.
Definition sum_equal (x y : family) := exists j p q,
 encoded j x p /\ encoded j y q /\ equal (saved_type j) p q.
Lemma encoded_unique j k x p q : encoded j x p -> encoded k x q ->
 j=k /\ (forall i, p i=q i).
Proof.
 intros H K. assert (E:forall i, key j i = key k i /\ p i = q i).
 { intro i. specialize (H i);specialize (K i); unfold inj in H,K. rewrite H in K;injection K;auto. }
 split;[eapply (key_injective replica),E|apply E].
Qed.

(* Families of raw runtime values are intentionally left unquotiented. An
   extensionality assumption on the chosen payload equality suffices. *)
Definition extensional X := forall a a' b b', (forall i, a i=a' i) -> (forall i, b i=b' i) ->
  equal X a b -> equal X a' b'.
Variable saved_ext : forall j, extensional (saved_type j).

Lemma sum_per : (forall a b, sum_equal a b -> sum_equal b a) /\
 (forall a b c, sum_equal a b -> sum_equal b c -> sum_equal a c) /\
 (forall a, sum_equal a a <-> sum_objects a).
Proof.
 split.
 - intros a b (j & p & q & Ha & Hb & H). exists j,q,p. split;[exact Hb|split;[exact Ha|apply equal_symmetric,H]].
 - split.
   + intros a b c (j & p & q & Ha & Hb & Hpq) (k & q' & r & Hb' & Hc & Hqr).
     destruct (encoded_unique _ _ _ _ _ Hb Hb') as [<- E]. exists j,p,r.
     split;[exact Ha|split;[exact Hc|]]. eapply equal_transitive;[exact Hpq|].
     eapply saved_ext;[intro i;symmetry;apply E|reflexivity|exact Hqr].
   + intro a;split.
     * intros (j & p & q & Hp & Hq & E). exists j,p. split;[exact Hp|apply equal_domain].
       eapply equal_transitive;[exact E|apply equal_symmetric,E].
     * intros (j & p & Hp & H). exists j,p,p. repeat split;try exact Hp;apply equal_domain,H.
Qed.
Definition open_sum := Space sum_objects sum_equal (proj1 sum_per) (proj1 (proj2 sum_per)) (proj2 (proj2 sum_per)).
Lemma materialize j x y : equal (saved_type j) x y -> equal open_sum (inj j x) (inj j y).
Proof. intro H;exists j,x,y;repeat split;try reflexivity;assumption. Qed.
Theorem project j x y : equal open_sum x y ->
 (exists p q, encoded j x p /\ encoded j y q /\ equal (saved_type j) p q) \/
 (forall i p, x i <> VInj (VName (key j i)) p) /\ (forall i q, y i <> VInj (VName (key j i)) q).
Proof.
 intros (k & p & q & Hx & Hy & E). destruct (PeanoNat.Nat.eq_dec j k) as [->|H].
 - left;exists p,q;auto.
 - right; split;intros i v Eq; [rewrite Hx in Eq|rewrite Hy in Eq];unfold inj in Eq;
     injection Eq as K _; apply H; symmetry; eapply key_injective,K.
Qed.
End families.

Section equality.
Variables A B : Type.
Variables (L : A -> A -> Prop) (R : B -> B -> Prop) (edge : A -> B -> Prop).
Definition equality_natural := forall a a' b b', edge a b -> edge a' b' -> (L a a' <-> R b b').
Definition left_unique := forall a a' b b', edge a b -> edge a' b' -> R b b' -> L a a'.
Definition right_unique := forall a a' b b', edge a b -> edge a' b' -> L a a' -> R b b'.
Theorem transport_HOL_equality : equality_natural <-> left_unique /\ right_unique.
Proof.
 unfold equality_natural,left_unique,right_unique. split.
 - intros E;split;intros a a' b b' H K;apply (E _ _ _ _ H K).
 - intros [EL ER] a a' b b' H K;split;[apply (ER _ _ _ _ H K)|apply (EL _ _ _ _ H K)].
Qed.
End equality.

Example full_boolean_edge :
 ~ equality_natural bool bool eq eq (fun _ _=>True).
Proof. intros E. discriminate (proj2 (E true false true true I I) eq_refl). Qed.
Print Assumptions project.
Print Assumptions full_boolean_edge.
