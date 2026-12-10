From Stdlib Require Import List.
Require Import core unscoped.
From Language Require Import Typing.
From EqTheory Require Import EqTheory.
From LogicDeep Require Export LogicTyping.
Import ListNotations.

(* Derivations of the logic.

     Γ ; Δ ; Φ ⊢p φ

   Φ lists the hypotheses. Free type variables are implicit, as in
   LogicTyping.v. The rules follow the notes (§4.4), cut down to the
   fragment, plus one rule that imports the equational theory. *)

(* ---- Substitutions on logical terms ------------------------------ *)

(* φ[V/x] for the most recent value variable. *)
Definition linstV (V : vl) (φ : ltm) : ltm := subst_ltm var_vty (scons V var_vl) var_ltm φ.

(* φ[e/p] for the most recent logical variable. *)
Definition linstL (e : ltm) (φ : ltm) : ltm := subst_ltm var_vty var_vl (scons e var_ltm) φ.

(* φ[A/X] for the most recent type variable. *)
Definition linstT (A : vty) (φ : ltm) : ltm := subst_ltm (scons A var_vty) var_vl var_ltm φ.

(* Weaken by one value, logical or type variable. *)
Definition lwkV (φ : ltm) : ltm := ren_ltm id shift id φ.
Definition lwkL (φ : ltm) : ltm := ren_ltm id id shift φ.
Definition lwkT (φ : ltm) : ltm := ren_ltm shift id id φ.

(* ---- Conversion --------------------------------------------------- *)

(* Typed conversion (Decisions.md D6).

     Γ ; Δ ⊢l e ≡ e' : τ

   As for derivations, the judgment presupposes that both sides have
   type τ, and each rule keeps this true from the conclusion up to its
   premises. The only term that disappears is the middle term of
   transitivity, so that is the only typing premise. *)

Reserved Notation "Γ ; Δ ⊢l e ≡ e' : τ"
  (at level 70, Δ at next level, e at next level, e' at next level).

Inductive lconv : list vty -> list lty -> ltm -> ltm -> lty -> Prop :=
(* Equivalence *)
| LC_Refl Γ Δ e τ :
    Γ ; Δ ⊢l e ≡ e : τ
| LC_Sym Γ Δ e e' τ :
    Γ ; Δ ⊢l e ≡ e' : τ ->
    Γ ; Δ ⊢l e' ≡ e : τ
| LC_Trans Γ Δ e e' e'' τ :
    Γ ; Δ ⊢l e' : τ ->
    Γ ; Δ ⊢l e ≡ e' : τ ->
    Γ ; Δ ⊢l e' ≡ e'' : τ ->
    Γ ; Δ ⊢l e ≡ e'' : τ
(* β *)
| LC_BetaV Γ Δ A e V τ :
    Γ ; Δ ⊢l LAppV (LLamV A e) V ≡ linstV V e : τ
| LC_BetaL Γ Δ τ e e' σ :
    Γ ; Δ ⊢l LAppL (LLamL τ e) e' ≡ linstL e' e : σ
(* Congruence *)
| LC_LamV Γ Δ A e e' τ :
    A :: Γ ; Δ ⊢l e ≡ e' : τ ->
    Γ ; Δ ⊢l LLamV A e ≡ LLamV A e' : LArrV A τ
| LC_AppV Γ Δ A e e' V τ :
    Γ ; Δ ⊢l e ≡ e' : LArrV A τ ->
    Γ ; Δ ⊢l LAppV e V ≡ LAppV e' V : τ
| LC_LamL Γ Δ τ e e' σ :
    Γ ; τ :: Δ ⊢l e ≡ e' : σ ->
    Γ ; Δ ⊢l LLamL τ e ≡ LLamL τ e' : LArrL τ σ
| LC_AppL Γ Δ τ σ e1 e1' e2 e2' :
    Γ ; Δ ⊢l e1 ≡ e1' : LArrL τ σ ->
    Γ ; Δ ⊢l e2 ≡ e2' : τ ->
    Γ ; Δ ⊢l LAppL e1 e2 ≡ LAppL e1' e2' : σ
| LC_Imp Γ Δ φ φ' ψ ψ' :
    Γ ; Δ ⊢l φ ≡ φ' : LProp ->
    Γ ; Δ ⊢l ψ ≡ ψ' : LProp ->
    Γ ; Δ ⊢l PImp φ ψ ≡ PImp φ' ψ' : LProp
| LC_AllV Γ Δ A φ φ' :
    A :: Γ ; Δ ⊢l φ ≡ φ' : LProp ->
    Γ ; Δ ⊢l PAllV A φ ≡ PAllV A φ' : LProp
| LC_AllL Γ Δ τ φ φ' :
    Γ ; τ :: Δ ⊢l φ ≡ φ' : LProp ->
    Γ ; Δ ⊢l PAllL τ φ ≡ PAllL τ φ' : LProp
| LC_AllT Γ Δ φ φ' :
    map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l φ ≡ φ' : LProp ->
    Γ ; Δ ⊢l PAllT φ ≡ PAllT φ' : LProp
where "Γ ; Δ ⊢l e ≡ e' : τ" := (lconv Γ Δ e e' τ).

(* ---- Derivations -------------------------------------------------- *)

Reserved Notation "Γ ; Δ ; Φ ⊢p φ"
  (at level 70, Δ at next level, Φ at next level, φ at next level).

(* Every sequent in a derivation is well formed: φ and each hypothesis in
   Φ have type LProp (notes §4.4). This is a presupposition: we only ask
   whether Φ ⊢p φ when the sequent is well formed, and each rule keeps it
   true from the conclusion up to its premises. So a rule carries a typing
   premise only for a formula that appears above the line but not below:
   the formula an elimination or a conversion leaves out. Introductions
   and axioms need none. *)
Inductive deriv : list vty -> list lty -> list ltm -> ltm -> Prop :=
(* Structural *)
| D_Hyp Γ Δ Φ φ :
    In φ Φ ->
    Γ ; Δ ; Φ ⊢p φ
| D_Conv Γ Δ Φ φ ψ :
    Γ ; Δ ⊢l φ : LProp ->
    Γ ; Δ ; Φ ⊢p φ ->
    Γ ; Δ ⊢l φ ≡ ψ : LProp ->
    Γ ; Δ ; Φ ⊢p ψ
(* Implication *)
| D_ImpI Γ Δ Φ φ ψ :
    Γ ; Δ ; φ :: Φ ⊢p ψ ->
    Γ ; Δ ; Φ ⊢p PImp φ ψ
| D_ImpE Γ Δ Φ φ ψ :
    Γ ; Δ ⊢l φ : LProp ->
    Γ ; Δ ; Φ ⊢p PImp φ ψ ->
    Γ ; Δ ; Φ ⊢p φ ->
    Γ ; Δ ; Φ ⊢p ψ
(* ∀ over values *)
| D_AllVI Γ Δ Φ A φ :
    A :: Γ ; Δ ; map lwkV Φ ⊢p φ ->
    Γ ; Δ ; Φ ⊢p PAllV A φ
| D_AllVE Γ Δ Φ A φ V :
    A :: Γ ; Δ ⊢l φ : LProp ->
    Γ ; Δ ; Φ ⊢p PAllV A φ ->
    Γ ⊢v V : A ->
    Γ ; Δ ; Φ ⊢p linstV V φ
(* ∀ over logical terms *)
| D_AllLI Γ Δ Φ τ φ :
    Γ ; τ :: Δ ; map lwkL Φ ⊢p φ ->
    Γ ; Δ ; Φ ⊢p PAllL τ φ
| D_AllLE Γ Δ Φ τ φ e :
    Γ ; τ :: Δ ⊢l φ : LProp ->
    Γ ; Δ ; Φ ⊢p PAllL τ φ ->
    Γ ; Δ ⊢l e : τ ->
    Γ ; Δ ; Φ ⊢p linstL e φ
(* ∀ over value types: Γ, Δ and Φ are shifted under the binder. *)
| D_AllTI Γ Δ Φ φ :
    map (ren_vty S) Γ ; map (ren_lty S) Δ ; map lwkT Φ ⊢p φ ->
    Γ ; Δ ; Φ ⊢p PAllT φ
| D_AllTE Γ Δ Φ φ A :
    map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l φ : LProp ->
    Γ ; Δ ; Φ ⊢p PAllT φ ->
    Γ ; Δ ; Φ ⊢p linstT A φ
(* Equality *)
| D_EqRefl Γ Δ Φ A V :
    Γ ; Δ ; Φ ⊢p PEq A V V
| D_EqSubst Γ Δ Φ A φ V W :
    A :: Γ ; Δ ⊢l φ : LProp ->
    Γ ⊢v V : A -> Γ ⊢v W : A ->
    Γ ; Δ ; Φ ⊢p PEq A V W ->
    Γ ; Δ ; Φ ⊢p linstV V φ ->
    Γ ; Δ ; Φ ⊢p linstV W φ
(* The equational theory, as axioms. Computations enter as thunks. *)
| D_EqAxV Γ Δ Φ A V W :
    Γ ⊢v V ≡ W : A ->
    Γ ; Δ ; Φ ⊢p PEq A V W
| D_EqAxC Γ Δ Φ B M N :
    Γ ⊢c M ≡ N : B ->
    Γ ; Δ ; Φ ⊢p PEq (TU B) (VThunk M) (VThunk N)
where "Γ ; Δ ; Φ ⊢p φ" := (deriv Γ Δ Φ φ).
