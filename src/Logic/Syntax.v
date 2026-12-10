(* The logic's syntax: binders, derived connectives, notation and computation relations.
   The constructors of logical types and terms are in Language/FP.sig:
     τ ::= Prop | A → τ | τ → τ                                       logical types
     e, φ ::= p | λx:A. e | e V | λp:τ. e | e e'                       logical terms
            | V =_A W | φ ⇒ ψ | ∀x:A. φ | ∀p:τ. φ | ∀X. φ | ∀X̲. φ    (propositions: type Prop)
            | Adm_{B̲,B̲'}(R)
   The logic quantifies over values only. A computation enters as a thunk:
     M =_B̲ N  :=  thunk M =_{U B̲} thunk N        CRel(B̲, B̲') := U B̲ → U B̲' → Prop
   A computation relation relates ℧ to ℧ and is admissible (CompRel).
   Terms and types of L are written with Language/Notation.v. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export EqTheory.
Import ListNotations.

(* ---------- Binders: shifting and instantiation ---------- *)

Definition lift_vl  (e : ltm) : ltm := ren_ltm id id shift id e.
Definition lift_vty (e : ltm) : ltm := ren_ltm shift id id id e.
Definition lift_cty (e : ltm) : ltm := ren_ltm id shift id id e.
Definition lift_ltm (e : ltm) : ltm := ren_ltm id id id shift e.

(* past k value binders *)
Definition lift_vln (k : nat) (e : ltm) : ltm := ren_ltm id id (fun n => k + n) id e.

(* logical contexts under a value or computation type binder *)
Definition shiftLV (Δ : list lty) : list lty := map (ren_lty shift id) Δ.
Definition shiftLC (Δ : list lty) : list lty := map (ren_lty id shift) Δ.

(* instantiate the innermost variable of one sort: e[V/x], e[A/X], e[B̲/X̲], e[e'/p] *)
Definition instP_vl  (e : ltm) (V : vl)  : ltm := subst_ltm var_vty var_cty (scons V var_vl) var_ltm e.
Definition instP_vty (e : ltm) (A : vty) : ltm := subst_ltm (scons A var_vty) var_cty var_vl var_ltm e.
Definition instP_cty (e : ltm) (B : cty) : ltm := subst_ltm var_vty (scons B var_cty) var_vl var_ltm e.
Definition instP_ltm (e : ltm) (e' : ltm) : ltm := subst_ltm var_vty var_cty var_vl (scons e' var_ltm) e.

(* ---------- Encoded connectives ---------- *)

Definition PFalse : ltm := PAllL LProp (var_ltm 0).
Definition PAnd (φ ψ : ltm) : ltm :=
  PAllL LProp (PImp (PImp (lift_ltm φ) (PImp (lift_ltm ψ) (var_ltm 0))) (var_ltm 0)).
Definition POr (φ ψ : ltm) : ltm :=
  PAllL LProp (PImp (PImp (lift_ltm φ) (var_ltm 0)) (PImp (PImp (lift_ltm ψ) (var_ltm 0)) (var_ltm 0))).
Definition PExV (A : vty) (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllV A (PImp (lift_ltm φ) (var_ltm 0))) (var_ltm 0)).
Definition PExTV (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllTV (PImp (lift_ltm φ) (var_ltm 0))) (var_ltm 0)).
Definition PExTC (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllTC (PImp (lift_ltm φ) (var_ltm 0))) (var_ltm 0)).
(* inside, q = var_ltm 0 is the witness and p = var_ltm 1 *)
Definition PExL (τ : lty) (φ : ltm) : ltm :=
  PAllL LProp (PImp (PAllL τ (PImp (ren_ltm id id id (up_ren shift) φ) (var_ltm 1))) (var_ltm 0)).

Definition PTrue : ltm := PImp PFalse PFalse.
Definition PNot (φ : ltm) : ltm := PImp φ PFalse.
Definition PIff (φ ψ : ltm) : ltm := PAnd (PImp φ ψ) (PImp ψ φ).

(* relations, and computations through thunks *)
Definition Rel (A A' : vty) : lty := LArrV A (LArrV A' LProp).
Definition CRel (B B' : cty) : lty := Rel (U B) (U B').
Definition app2 (R : ltm) (V W : vl) : ltm := LAppV (LAppV R V) W.
Definition appC (R : ltm) (M N : cm) : ltm := app2 R (thunk M) (thunk N).
Definition PEqC (B : cty) (M N : cm) : ltm := PEq (U B) (thunk M) (thunk N).

(* ---------- Notation ---------- *)

Declare Scope prop_scope.
Delimit Scope prop_scope with P.
Bind Scope prop_scope with ltm.

Notation "⊥" := PFalse : prop_scope.
Notation "⊤" := PTrue : prop_scope.
Notation "¬ φ" := (PNot φ) (at level 75, right associativity) : prop_scope.
Notation "φ ∧ ψ" := (PAnd φ ψ) (at level 80, right associativity) : prop_scope.
Notation "φ ∨ ψ" := (POr φ ψ) (at level 85, right associativity) : prop_scope.
Notation "φ ⇒ ψ" := (PImp φ ψ) (at level 90, right associativity) : prop_scope.
Notation "φ ⟺ ψ" := (PIff φ ψ) (at level 95, no associativity) : prop_scope.
Notation "V =[ A ] W" := (PEq A V W) (at level 70, W at next level) : prop_scope.
Notation "M =ᶜ[ B ] N" := (PEqC B M N) (at level 70, N at next level) : prop_scope.
(* ∀x:A. φ, ∃x:A. φ: the bound value variable is var_vl 0 *)
Notation "∀ᵥ A , φ" := (PAllV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ᵥ A , φ" := (PExV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
(* ∀p:τ. φ, ∃p:τ. φ: the bound logical variable is var_ltm 0 *)
Notation "∀ₗ τ , φ" := (PAllL τ φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ₗ τ , φ" := (PExL τ φ) (at level 97, φ at level 97, right associativity) : prop_scope.

Open Scope prop_scope.

(* ---------- Computation relations ---------- *)

(* R relates ℧ to ℧ *)
Definition Pointed (R : ltm) : ltm := appC R ℧ ℧.

(* R is closed under fix:  ∀f g. (∀x y. R x y ⇒ R (f x) (g y)) ⇒ R (fix f) (fix g),
   with f : U(U B̲ → B̲), g : U(U B̲' → B̲'), and fix f := fix x. (force f) x *)
Definition FixClosed (B B' : cty) (R : ltm) : ltm :=
  ∀ᵥ U (U B → B), ∀ᵥ U (U B' → B'),
    (∀ᵥ U B, ∀ᵥ U B',
       app2 (lift_vln 4 R) #1 #0 ⇒ appC (lift_vln 4 R) (force #3 · #1) (force #2 · #0)) ⇒
    appC (lift_vln 2 R) (μ B, force #2 · #0) (μ B', force #1 · #0).

Definition CompRel (B B' : cty) (R : ltm) : ltm := Pointed R ∧ PAdm B B' R.

(* substitution into a logical term for the innermost variable of each sort, and weakening *)
Notation "φ .[ V / '𝑥' ]ˡ" := (instP_vl φ V)
  (at level 2, left associativity, V at level 30, format "φ .[ V / 𝑥 ]ˡ") : prop_scope.
Notation "φ .[ A / '𝑋' ]ˡ" := (instP_vty φ A)
  (at level 2, left associativity, A at level 30, format "φ .[ A / 𝑋 ]ˡ") : prop_scope.
Notation "φ .[ B / '𝑋̲' ]ˡ" := (instP_cty φ B)
  (at level 2, left associativity, B at level 30, format "φ .[ B / 𝑋̲ ]ˡ") : prop_scope.
Notation "φ .[ e / '𝑝' ]ˡ" := (instP_ltm φ e)
  (at level 2, left associativity, e at level 30, format "φ .[ e / 𝑝 ]ˡ") : prop_scope.
Notation "φ .[ ↑ '𝑥' ]ˡ" := (lift_vl φ) (at level 2, left associativity, format "φ .[ ↑ 𝑥 ]ˡ") : prop_scope.
Notation "φ .[ ↑ '𝑋' ]ˡ" := (lift_vty φ) (at level 2, left associativity, format "φ .[ ↑ 𝑋 ]ˡ") : prop_scope.
Notation "φ .[ ↑ '𝑋̲' ]ˡ" := (lift_cty φ) (at level 2, left associativity, format "φ .[ ↑ 𝑋̲ ]ˡ") : prop_scope.
Notation "φ .[ ↑ '𝑝' ]ˡ" := (lift_ltm φ) (at level 2, left associativity, format "φ .[ ↑ 𝑝 ]ˡ") : prop_scope.
