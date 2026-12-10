From Stdlib Require Import List.
Require Import unscoped.
From Language Require Export Typing.
Import ListNotations.

(* Well-formed logical terms.

     Γ ; Δ ⊢l e : τ

   Γ lists the types of value variables and Δ the logical types of logical
   variables, innermost first. As in Typing.v, free type variables are
   implicit. A proposition is a logical term of type LProp.

   The judgment lives in Type, not Prop: the denotation of a logical term
   (LogicDenotation.v) is defined by recursion on its typing derivation,
   and a Prop derivation cannot be eliminated into Type. *)

Reserved Notation "Γ ; Δ ⊢l e : τ"
  (at level 70, Δ at next level, e at next level).

Inductive ltyped : list vty -> list lty -> ltm -> lty -> Type :=
| L_Var Γ Δ n τ :
    nth_error Δ n = Some τ ->
    Γ ; Δ ⊢l var_ltm n : τ
(* λ and application over values *)
| L_LamV Γ Δ A e τ :
    A :: Γ ; Δ ⊢l e : τ ->
    Γ ; Δ ⊢l LLamV A e : LArrV A τ
| L_AppV Γ Δ e V A τ :
    Γ ; Δ ⊢l e : LArrV A τ ->
    Γ ⊢v V : A ->
    Γ ; Δ ⊢l LAppV e V : τ
(* λ and application over logical terms *)
| L_LamL Γ Δ τ e σ :
    Γ ; τ :: Δ ⊢l e : σ ->
    Γ ; Δ ⊢l LLamL τ e : LArrL τ σ
| L_AppL Γ Δ e e' τ σ :
    Γ ; Δ ⊢l e : LArrL τ σ ->
    Γ ; Δ ⊢l e' : τ ->
    Γ ; Δ ⊢l LAppL e e' : σ
(* Propositions *)
| L_Eq Γ Δ A V W :
    Γ ⊢v V : A ->
    Γ ⊢v W : A ->
    Γ ; Δ ⊢l PEq A V W : LProp
| L_Imp Γ Δ φ ψ :
    Γ ; Δ ⊢l φ : LProp ->
    Γ ; Δ ⊢l ψ : LProp ->
    Γ ; Δ ⊢l PImp φ ψ : LProp
| L_AllV Γ Δ A φ :
    A :: Γ ; Δ ⊢l φ : LProp ->
    Γ ; Δ ⊢l PAllV A φ : LProp
| L_AllL Γ Δ τ φ :
    Γ ; τ :: Δ ⊢l φ : LProp ->
    Γ ; Δ ⊢l PAllL τ φ : LProp
(* Under a type binder, the types in Γ and Δ are shifted. *)
| L_AllT Γ Δ φ :
    map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l φ : LProp ->
    Γ ; Δ ⊢l PAllT φ : LProp
where "Γ ; Δ ⊢l e : τ" := (ltyped Γ Δ e τ).
