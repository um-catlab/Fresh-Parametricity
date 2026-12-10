From Stdlib Require Import List.
Require Import unscoped.
Require Export Syntax.
Import ListNotations.

(* Γ lists the types of value variables, innermost first.
   Free type variables are implicit. *)
Reserved Notation "Γ ⊢v V : A" (at level 70, V at next level).
Reserved Notation "Γ ⊢c M : B" (at level 70, M at next level).

Inductive vtyped : list vty -> vl -> vty -> Prop :=
| T_Var Γ n A :
    nth_error Γ n = Some A ->
    Γ ⊢v var_vl n : A
| T_Unit Γ :
    Γ ⊢v VUnit : TUnit
| T_Pair Γ V W A A' :
    Γ ⊢v V : A ->
    Γ ⊢v W : A' ->
    Γ ⊢v VPair V W : TProd A A'
| T_Thunk Γ M B :
    Γ ⊢c M : B ->
    Γ ⊢v VThunk M : TU B
| T_Inl Γ V A A' :
    Γ ⊢v V : A ->
    Γ ⊢v VInl V : TSum A A'
| T_Inr Γ V A A' :
    Γ ⊢v V : A' ->
    Γ ⊢v VInr V : TSum A A'
with ctyped : list vty -> cm -> cty -> Prop :=
| T_Force Γ V B :
    Γ ⊢v V : TU B ->
    Γ ⊢c Force V : B
| T_Lam Γ A M B :
    A :: Γ ⊢c M : B ->
    Γ ⊢c Lam A M : TArr A B
| T_App Γ M V A B :
    Γ ⊢c M : TArr A B ->
    Γ ⊢v V : A ->
    Γ ⊢c App M V : B
| T_TLamV Γ M B :
    map (ren_vty S) Γ ⊢c M : B ->
    Γ ⊢c TLamV M : TAllV B
| T_TAppV Γ M B A :
    Γ ⊢c M : TAllV B ->
    Γ ⊢c TAppV M A : subst_cty (scons A var_vty) B
| T_Ret Γ V A :
    Γ ⊢v V : A ->
    Γ ⊢c Ret V : TF A
| T_Bind Γ M N A B :
    Γ ⊢c M : TF A ->
    A :: Γ ⊢c N : B ->
    Γ ⊢c Bind M N : B
| T_RecProd Γ V M A A' B :
    Γ ⊢v V : TProd A A' ->
    A' :: A :: Γ ⊢c M : B ->
    Γ ⊢c RecProd V M : B
| T_Case Γ V M N A A' B :
    Γ ⊢v V : TSum A A' ->
    A :: Γ ⊢c M : B ->
    A' :: Γ ⊢c N : B ->
    Γ ⊢c Case V M N : B
where "Γ ⊢v V : A" := (vtyped Γ V A)
  and "Γ ⊢c M : B" := (ctyped Γ M B).
