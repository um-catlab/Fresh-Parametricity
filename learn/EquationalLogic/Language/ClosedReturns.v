From Stdlib Require Import PeanoNat Peano_dec Eqdep_dec.
Require Import Untyped.
From Language Require Import Scoping OpSem.

Definition closed_returns (M : ClosedComp) (V : ClosedVal) : Prop :=
  returns (proj1_sig M) (proj1_sig V).

Local Fixpoint uvl_eq_dec (v w : uvl) {struct v} : {v = w} + {v <> w}
with ucm_eq_dec (m k : ucm) {struct m} : {m = k} + {m <> k}.
Proof. all: decide equality; apply Nat.eq_dec. Defined.

Scheme scoped_vl_ind' := Induction for scoped_vl Sort Prop
  with scoped_cm_ind' := Induction for scoped_cm Sort Prop.
Combined Scheme scoped_ind from scoped_vl_ind', scoped_cm_ind'.

(* At a fixed depth, the syntax determines its scoping derivation.
   In the variable case this uses uniqueness of proofs of the index bound. *)
Local Lemma scoped_package_ext :
  (forall n v (p : scoped_vl n v) w (q : scoped_vl n w), v = w ->
     existT _ v p = existT _ w q) /\
  (forall n m (p : scoped_cm n m) k (q : scoped_cm n k), m = k ->
     existT _ m p = existT _ k q).
Proof.
  apply scoped_ind; intros until q; intro Hterm; destruct q; try discriminate Hterm.
  all: inversion Hterm; clear Hterm; subst; f_equal; f_equal; try apply le_unique.
  all: first [apply (inj_pair2_eq_dec _ uvl_eq_dec)
             |apply (inj_pair2_eq_dec _ ucm_eq_dec)]; auto.
Qed.

Lemma closed_val_ext (V W : ClosedVal) : proj1_sig V = proj1_sig W -> V = W.
Proof.
  destruct V as [v p], W as [w q]. cbn. intros <-.
  f_equal. apply (inj_pair2_eq_dec _ uvl_eq_dec).
  apply (proj1 scoped_package_ext). reflexivity.
Qed.

Lemma closed_comp_ext (M N : ClosedComp) : proj1_sig M = proj1_sig N -> M = N.
Proof.
  destruct M as [m p], N as [n q]. cbn. intros <-.
  f_equal. apply (inj_pair2_eq_dec _ ucm_eq_dec).
  apply (proj2 scoped_package_ext). reflexivity.
Qed.

Lemma closed_returns_unique M V W :
  closed_returns M V -> closed_returns M W -> V = W.
Proof.
  intros HV HW. apply closed_val_ext. eapply returns_unique; eassumption.
Qed.
