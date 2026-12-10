(* Formation of logical terms, Γ ⨾ Δ ⊢ₗ e : τ, and their typed β-conversion, Γ ⨾ Δ ⊢ₗ e ≡ e' : τ.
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

(* The judgment lives in Type, not Prop: the meaning of a logical term in the model
   (Model/LogicDen.v) is defined by recursion on its formation derivation, and a Prop
   derivation cannot be eliminated into Type. Its premises about L (value typing, ∈ᵛ L,
   nth_error) stay in Prop; the meaning ignores them. *)
Inductive ltyped : list vty -> list lty -> ltm -> lty -> Type :=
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

(* ---------- Conversion of logical terms ---------- *)

(* Typed β-conversion, Γ ⨾ Δ ⊢ₗ e ≡ e' : τ, for value and logical abstraction.
   The judgment presupposes that both sides have type τ, and each rule keeps this true from
   the conclusion up to its premises, so every term in a derivation is well formed. The one
   term that disappears is the middle term of transitivity, so that is the one typing
   premise. Value arguments and equations V =[A] W are not converted: equality of programs
   is a proposition (D_EqV, D_EqC), not a conversion. *)

Reserved Notation "Γ ⨾ Δ ⊢ₗ e ≡ e' : τ" (at level 70, Δ at next level, e at next level, e' at next level).

Inductive lconv : list vty -> list lty -> ltm -> ltm -> lty -> Prop :=
(* equivalence *)
| LC_Refl Γ Δ e τ :
    Γ ⨾ Δ ⊢ₗ e ≡ e : τ
| LC_Sym Γ Δ e e' τ :
    Γ ⨾ Δ ⊢ₗ e ≡ e' : τ ->
    Γ ⨾ Δ ⊢ₗ e' ≡ e : τ
| LC_Trans Γ Δ e e' e'' τ :
    Γ ⨾ Δ ⊢ₗ e' : τ ->
    Γ ⨾ Δ ⊢ₗ e ≡ e' : τ -> Γ ⨾ Δ ⊢ₗ e' ≡ e'' : τ ->
    Γ ⨾ Δ ⊢ₗ e ≡ e'' : τ
(* β *)
| LC_BetaV Γ Δ A e V τ :
    Γ ⨾ Δ ⊢ₗ LAppV (LLamV A e) V ≡ e.[V/𝑥]ˡ : τ
| LC_BetaL Γ Δ τ e e' σ :
    Γ ⨾ Δ ⊢ₗ LAppL (LLamL τ e) e' ≡ e.[e'/𝑝]ˡ : σ
(* congruence *)
| LC_LamV Γ Δ A e e' τ :
    A :: Γ ⨾ Δ ⊢ₗ e ≡ e' : τ ->
    Γ ⨾ Δ ⊢ₗ LLamV A e ≡ LLamV A e' : LArrV A τ
| LC_AppV Γ Δ A e e' V τ :
    Γ ⨾ Δ ⊢ₗ e ≡ e' : LArrV A τ ->
    Γ ⨾ Δ ⊢ₗ LAppV e V ≡ LAppV e' V : τ
| LC_LamL Γ Δ τ e e' σ :
    Γ ⨾ τ :: Δ ⊢ₗ e ≡ e' : σ ->
    Γ ⨾ Δ ⊢ₗ LLamL τ e ≡ LLamL τ e' : LArrL τ σ
| LC_AppL Γ Δ τ σ e1 e1' e2 e2' :
    Γ ⨾ Δ ⊢ₗ e1 ≡ e1' : LArrL τ σ -> Γ ⨾ Δ ⊢ₗ e2 ≡ e2' : τ ->
    Γ ⨾ Δ ⊢ₗ LAppL e1 e2 ≡ LAppL e1' e2' : σ
| LC_Imp Γ Δ φ φ' ψ ψ' :
    Γ ⨾ Δ ⊢ₗ φ ≡ φ' : LProp -> Γ ⨾ Δ ⊢ₗ ψ ≡ ψ' : LProp ->
    Γ ⨾ Δ ⊢ₗ (φ ⇒ ψ) ≡ (φ' ⇒ ψ') : LProp
| LC_AllV Γ Δ A φ φ' :
    A :: Γ ⨾ Δ ⊢ₗ φ ≡ φ' : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ᵥ A, φ) ≡ (∀ᵥ A, φ') : LProp
| LC_AllL Γ Δ τ φ φ' :
    Γ ⨾ τ :: Δ ⊢ₗ φ ≡ φ' : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ₗ τ, φ) ≡ (∀ₗ τ, φ') : LProp
| LC_AllTV Γ Δ φ φ' :
    shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ ≡ φ' : LProp ->
    Γ ⨾ Δ ⊢ₗ PAllTV φ ≡ PAllTV φ' : LProp
| LC_AllTC Γ Δ φ φ' :
    shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ ≡ φ' : LProp ->
    Γ ⨾ Δ ⊢ₗ PAllTC φ ≡ PAllTC φ' : LProp
| LC_Adm Γ Δ B B' R R' :
    Γ ⨾ Δ ⊢ₗ R ≡ R' : CRel B B' ->
    Γ ⨾ Δ ⊢ₗ PAdm B B' R ≡ PAdm B B' R' : LProp
where "Γ ⨾ Δ ⊢ₗ e ≡ e' : τ" := (lconv Γ Δ e e' τ).
