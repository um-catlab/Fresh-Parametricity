From Stdlib Require Import Morphisms RelationClasses.
Require Import unscoped UCBPV Scoping PER.
From SetoidVersion Require Export BetaConversion.

(* On raw terms, value_eq and comp_eq are β-conversion under all constructors.
   These six equations generate the theory. *)
Lemma beta_force m : comp_eq (UForce (UThunk m)) m.
Proof. apply cv_step, pc_beta_force, (proj2 par_refl). Qed.

Lemma beta_app m v :
  comp_eq (UApp (ULam m) v) (subst_ucm (scons v var_uvl) m).
Proof. apply cv_step, pc_beta_app; apply par_refl. Qed.

Lemma beta_bind v k :
  comp_eq (UBind (URet v) k) (subst_ucm (scons v var_uvl) k).
Proof. apply cv_step, pc_beta_bind; apply par_refl. Qed.

Lemma beta_recprod v w k :
  comp_eq (URecProd (UPair v w) k) (subst_ucm (scons w (scons v var_uvl)) k).
Proof. apply cv_step, pc_beta_split; apply par_refl. Qed.

Lemma beta_case_inl v m n :
  comp_eq (UCase (UInl v) m n) (subst_ucm (scons v var_uvl) m).
Proof. apply cv_step, pc_beta_inl; apply par_refl. Qed.

Lemma beta_case_inr v m n :
  comp_eq (UCase (UInr v) m n) (subst_ucm (scons v var_uvl) n).
Proof. apply cv_step, pc_beta_inr; apply par_refl. Qed.

(* A closed term carries a scoping proof. Its setoid equality compares
   the underlying syntax up to β-conversion. *)
Definition closed_value_eq (v w : ClosedVal) : Prop :=
  value_eq (proj1_sig v) (proj1_sig w).

Definition closed_comp_eq (m n : ClosedComp) : Prop :=
  comp_eq (proj1_sig m) (proj1_sig n).

#[export] Instance closed_value_equivalence : Equivalence closed_value_eq.
Proof.
  split.
  - intro v. apply cv_refl.
  - intros v w. apply cv_sym.
  - intros u v w. apply cv_trans.
Qed.

#[export] Instance closed_comp_equivalence : Equivalence closed_comp_eq.
Proof.
  split.
  - intro m. apply cv_refl.
  - intros m n. apply cv_sym.
  - intros m n p. apply cv_trans.
Qed.

Definition closed_ret (v : ClosedVal) : ClosedComp :=
  exist closed_cm (URet (proj1_sig v)) (S_Ret 0 _ (proj2_sig v)).

Local Infix "≈v" := closed_value_eq (at level 70).
Local Infix "≈c" := closed_comp_eq (at level 70).

Lemma closed_ret_injective V W : closed_ret V ≈c closed_ret W -> V ≈v W.
Proof. apply ret_injective. Qed.

(* A PER on a setoid gives the same proposition up to iff when either
   argument is replaced by an equivalent representative. *)
Record SetoidPER {D : Type} (equiv : D -> D -> Prop) := {
  per :> PER D;
  per_proper : Proper (equiv ==> equiv ==> iff) (related per)
}.
#[export] Existing Instance per_proper.

Definition VPER := SetoidPER closed_value_eq.
Definition CPER := SetoidPER closed_comp_eq.

Definition den_TF' (R : VPER) (M N : ClosedComp) : Prop :=
  exists V W : ClosedVal,
    M ≈c closed_ret V /\ N ≈c closed_ret W /\ R V W.

Definition den_TF_per (R : VPER) : PER ClosedComp.
Proof.
  refine {| related := den_TF' R |}.
  - intros M N (V & W & HM & HN & HVW).
    exists W, V. repeat split; try assumption. exact (rsym R HVW).
  - intros M N P (V & W & HM & HNW & HVW) (W' & X & HNW' & HP & HWX).
    (* N is equal to both ret W and ret W'. Return injectivity identifies
       the two middle witnesses up to value equality. *)
    assert (E : W ≈v W').
    { apply closed_ret_injective. transitivity N; [symmetry|]; assumption. }
    setoid_rewrite <- E in HWX.
    exists V, X. repeat split; try assumption. exact (rtrans R HVW HWX).
Defined.

Definition den_TF (R : VPER) : CPER.
Proof.
  refine {| per := den_TF_per R |}.
  intros M M' HMM' N N' HNN'. change (den_TF' R M N <-> den_TF' R M' N').
  unfold den_TF'. setoid_rewrite HMM'. setoid_rewrite HNN'. reflexivity.
Defined.

Lemma den_TF_ret (R : VPER) (V W : ClosedVal) :
  den_TF R (closed_ret V) (closed_ret W) <-> R V W.
Proof.
  split.
  - intros (V' & W' & HV & HW & HR).
    apply closed_ret_injective in HV, HW.
    setoid_rewrite HV. setoid_rewrite HW. exact HR.
  - intro HR. exists V, W. split; [reflexivity|]. split; [reflexivity|exact HR].
Qed.

Definition closed_thunk (m : ClosedComp) : ClosedVal :=
  exist closed_vl (UThunk (proj1_sig m)) (S_Thunk 0 _ (proj2_sig m)).

Lemma closed_beta_force m : closed_force (closed_thunk m) ≈c m.
Proof. apply beta_force. Qed.

Example den_TF_force_thunk (R : VPER) (V W : ClosedVal) :
  R V W -> den_TF R (closed_force (closed_thunk (closed_ret V))) (closed_ret W).
Proof.
  intro HR. setoid_rewrite closed_beta_force. apply den_TF_ret. exact HR.
Qed.
