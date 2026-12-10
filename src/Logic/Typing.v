(* Formation of logical terms, Γ ⨾ Δ ⊢ₗ e : τ, and their β-conversion.
   Γ types the value variables and Δ the logical variables. Only types of L appear. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Logic Require Export Syntax.
Import ListNotations.

(* ---------- Formation ---------- *)

(* the logical types built from types of L *)
Fixpoint plL (τ : lty) : bool :=
  match τ with
  | LProp => true
  | LArrV A τ => plV A && plL τ
  | LArrL τ σ => plL τ && plL σ
  end.

(* τ ∈ˡ ℓ: τ is a logical type over ℓ. The logic is over L; at L_OSum every τ is one *)
Definition okL (ℓ : lang) (τ : lty) : Prop := match ℓ with L => plL τ = true | L_OSum => True end.
Notation "τ ∈ˡ ℓ" := (okL ℓ τ) (at level 70, no associativity).

Reserved Notation "Γ ⨾ Δ ⊢ₗ e : τ" (at level 70, Δ at next level, e at next level).

Inductive ltyped : list vty -> list lty -> ltm -> lty -> Prop :=
| L_Var Γ Δ i τ :
    nth_error Δ i = Some τ ->
    Γ ⨾ Δ ⊢ₗ var_ltm i : τ
| L_LamV Γ Δ A e τ :
    A ∈ᵛ L -> A :: Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ⊢ₗ LLamV A e : LArrV A τ
| L_AppV Γ Δ A e V τ :
    Γ ⨾ Δ ⊢ₗ e : LArrV A τ -> Γ ⊢L_v V : A ->
    Γ ⨾ Δ ⊢ₗ LAppV e V : τ
| L_LamL Γ Δ τ e σ :
    τ ∈ˡ L -> Γ ⨾ τ :: Δ ⊢ₗ e : σ ->
    Γ ⨾ Δ ⊢ₗ LLamL τ e : LArrL τ σ
| L_AppL Γ Δ τ σ e e' :
    Γ ⨾ Δ ⊢ₗ e : LArrL τ σ -> Γ ⨾ Δ ⊢ₗ e' : τ ->
    Γ ⨾ Δ ⊢ₗ LAppL e e' : σ
| L_Eq Γ Δ A V W :
    Γ ⊢L_v V : A -> Γ ⊢L_v W : A ->
    Γ ⨾ Δ ⊢ₗ (V =[A] W) : LProp
| L_Imp Γ Δ φ ψ :
    Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
    Γ ⨾ Δ ⊢ₗ (φ ⇒ ψ) : LProp
| L_AllV Γ Δ A φ :
    A ∈ᵛ L -> A :: Γ ⨾ Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ᵥ A, φ) : LProp
| L_AllL Γ Δ τ φ :
    τ ∈ˡ L -> Γ ⨾ τ :: Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ₗ τ, φ) : LProp
| L_AllTV Γ Δ φ :
    shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ PAllTV φ : LProp
| L_AllTC Γ Δ φ :
    shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ PAllTC φ : LProp
| L_Adm Γ Δ B B' R :
    B ∈ᶜ L -> B' ∈ᶜ L -> Γ ⨾ Δ ⊢ₗ R : CRel B B' ->
    Γ ⨾ Δ ⊢ₗ PAdm B B' R : LProp
where "Γ ⨾ Δ ⊢ₗ e : τ" := (ltyped Γ Δ e τ).

(* ---------- β-conversion of logical terms ---------- *)

(* β for value abstraction only: β for a logical abstraction applied to an argument of the
   wrong logical type changes the meaning, so untyped conversion would be unsound *)
Inductive lstep : ltm -> ltm -> Prop :=
| LS_BetaV A e V :     lstep (LAppV (LLamV A e) V) (e.[V/𝑥]ˡ)
| LS_LamV A e e' :     lstep e e' -> lstep (LLamV A e) (LLamV A e')
| LS_AppV e e' V :     lstep e e' -> lstep (LAppV e V) (LAppV e' V)
| LS_LamL τ e e' :     lstep e e' -> lstep (LLamL τ e) (LLamL τ e')
| LS_AppL1 e1 e1' e2 : lstep e1 e1' -> lstep (LAppL e1 e2) (LAppL e1' e2)
| LS_AppL2 e1 e2 e2' : lstep e2 e2' -> lstep (LAppL e1 e2) (LAppL e1 e2')
| LS_Imp1 φ φ' ψ :     lstep φ φ' -> lstep (φ ⇒ ψ) (φ' ⇒ ψ)
| LS_Imp2 φ ψ ψ' :     lstep ψ ψ' -> lstep (φ ⇒ ψ) (φ ⇒ ψ')
| LS_AllV A φ φ' :     lstep φ φ' -> lstep (∀ᵥ A, φ) (∀ᵥ A, φ')
| LS_AllL τ φ φ' :     lstep φ φ' -> lstep (∀ₗ τ, φ) (∀ₗ τ, φ')
| LS_AllTV φ φ' :      lstep φ φ' -> lstep (PAllTV φ) (PAllTV φ')
| LS_AllTC φ φ' :      lstep φ φ' -> lstep (PAllTC φ) (PAllTC φ')
| LS_Adm B B' R R' :   lstep R R' -> lstep (PAdm B B' R) (PAdm B B' R').

Inductive lconv : ltm -> ltm -> Prop :=
| LC_Step e e' :       lstep e e' -> lconv e e'
| LC_Refl e :          lconv e e
| LC_Sym e e' :        lconv e e' -> lconv e' e
| LC_Trans e e' e'' :  lconv e e' -> lconv e' e'' -> lconv e e''.

