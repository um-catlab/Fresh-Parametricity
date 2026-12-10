Require Import core unscoped Syntax.

(* Substitutions and renamings used by the equational theory and the logic. *)

(* [V/x] for the most recent value variable. *)
Definition inst1 (V : vl) (M : cm) : cm :=
  subst_cm var_vty (scons V var_vl) M.

(* [V/x, W/y] for RecProd: var 0 is the second component. *)
Definition inst2 (V W : vl) (M : cm) : cm :=
  subst_cm var_vty (scons W (scons V var_vl)) M.

(* [A/X] for the most recent type variable. *)
Definition instT (A : vty) (M : cm) : cm :=
  subst_cm (scons A var_vty) var_vl M.

(* Weaken by one value variable. *)
Definition wkV (M : cm) : cm := ren_cm id shift M.

(* Weaken by one type variable. *)
Definition wkT (M : cm) : cm := ren_cm shift id M.

(* Swap value variables 0 and 1. *)
Definition swap01 : nat -> nat := scons 1 (scons 0 (fun i => S (S i))).

(* Under RecProd's two binders, replace z by (x, y). *)
Definition pair_sub : nat -> vl :=
  scons (VPair (var_vl 1) (var_vl 0)) (fun i => var_vl (S (S i))).

(* Under a case branch's binder, replace z by f x, for f = VInl or VInr. *)
Definition inj_sub (f : vl -> vl) : nat -> vl :=
  scons (f (var_vl 0)) (fun i => var_vl (S i)).
