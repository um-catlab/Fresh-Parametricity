Require Import Untyped.

Inductive scoped_vl : nat -> uvl -> Prop :=
| S_Var n x :
    x < n ->
    scoped_vl n (var_uvl x)
| S_Unit n :
    scoped_vl n UUnit
| S_Pair n v w :
    scoped_vl n v ->
    scoped_vl n w ->
    scoped_vl n (UPair v w)
| S_Thunk n m :
    scoped_cm n m ->
    scoped_vl n (UThunk m)
| S_Inl n v :
    scoped_vl n v ->
    scoped_vl n (UInl v)
| S_Inr n v :
    scoped_vl n v ->
    scoped_vl n (UInr v)

with scoped_cm : nat -> ucm -> Prop :=
| S_Force n v :
    scoped_vl n v ->
    scoped_cm n (UForce v)
| S_Lam n m :
    scoped_cm (S n) m ->
    scoped_cm n (ULam m)
| S_App n m v :
    scoped_cm n m ->
    scoped_vl n v ->
    scoped_cm n (UApp m v)
| S_Ret n v :
    scoped_vl n v ->
    scoped_cm n (URet v)
| S_Bind n m k :
    scoped_cm n m ->
    scoped_cm (S n) k ->
    scoped_cm n (UBind m k)
| S_RecProd n v m :
    scoped_vl n v ->
    scoped_cm (S (S n)) m ->
    scoped_cm n (URecProd v m)
| S_Case n v m k :
    scoped_vl n v ->
    scoped_cm (S n) m ->
    scoped_cm (S n) k ->
    scoped_cm n (UCase v m k).

Definition closed_vl (v : uvl) : Prop := scoped_vl 0 v.
Definition closed_cm (m : ucm) : Prop := scoped_cm 0 m.

Definition ClosedVal  := { v : uvl | closed_vl v }.
Definition ClosedComp := { m : ucm | closed_cm m }.
Definition ClosingSub := nat -> ClosedVal.


Definition closed_pair (v w : ClosedVal) : ClosedVal :=
  exist closed_vl (UPair (proj1_sig v) (proj1_sig w))
    (S_Pair 0 _ _ (proj2_sig v) (proj2_sig w)).


Definition closed_inl (v : ClosedVal) : ClosedVal :=
  exist closed_vl (UInl (proj1_sig v)) (S_Inl 0 _ (proj2_sig v)).

Definition closed_inr (v : ClosedVal) : ClosedVal :=
  exist closed_vl (UInr (proj1_sig v)) (S_Inr 0 _ (proj2_sig v)).

Definition closed_force (v : ClosedVal) : ClosedComp :=
    exist closed_cm (UForce (proj1_sig v)) (S_Force 0 _ (proj2_sig v)).

Definition closed_app (m : ClosedComp) (v : ClosedVal) : ClosedComp :=
  exist closed_cm
    (UApp (proj1_sig m) (proj1_sig v))
    (S_App 0 _ _ (proj2_sig m) (proj2_sig v)).