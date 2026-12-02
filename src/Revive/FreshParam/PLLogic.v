(* PL: the Plotkin–Abadi logic over L_PL, as a higher-order logic.
     τ ::= Prop | A → τ | τ → τ                                       logical types
     e, φ ::= p | λx:A. e | e V | λp:τ. e | e e'                       logical terms
            | V =_A W | φ ⇒ ψ | ∀x:A. φ | ∀p:τ. φ | ∀X. φ | ∀X̲. φ    (propositions: type Prop)
   The logic quantifies over values only. A computation enters as a thunk:
     M =_B̲ N  :=  thunk M =_{U B̲} thunk N        CRel(B̲, B̲') := U B̲ → U B̲' → Prop
   A computation relation is a value relation on thunks that relates ℧ to ℧ and is
   admissible (CompRel). Admissibility is a primitive predicate Adm, as in Linear
   Abadi–Plotkin logic: equality is admissible, type formers preserve it (D_CompRel), and
   it licenses fixpoint induction (D_FixInd). The relational ∀X̲ quantifies over CompRel.
   Judgments:  Γ ⨾ Δ ⊢ₗ e : τ   (formation)    Γ ⨾ Δ ⨾ Φ ⊩ φ   (derivations)
   Γ types the value variables, Δ the logical variables, Φ lists hypotheses. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Typing.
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
Definition CRel (B B' : cty) : lty := Rel (TU B) (TU B').
Definition app2 (R : ltm) (V W : vl) : ltm := LAppV (LAppV R V) W.
Definition appC (R : ltm) (M N : cm) : ltm := app2 R (VThunk M) (VThunk N).
Definition PEqC (B : cty) (M N : cm) : ltm := PEq (TU B) (VThunk M) (VThunk N).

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
(* ∀x:A. φ, ∃x:A. φ: the bound value variable is var_vl 0 *)
Notation "∀ᵥ A , φ" := (PAllV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ᵥ A , φ" := (PExV A φ) (at level 97, φ at level 97, right associativity) : prop_scope.
(* ∀p:τ. φ, ∃p:τ. φ: the bound logical variable is var_ltm 0 *)
Notation "∀ₗ τ , φ" := (PAllL τ φ) (at level 97, φ at level 97, right associativity) : prop_scope.
Notation "∃ₗ τ , φ" := (PExL τ φ) (at level 97, φ at level 97, right associativity) : prop_scope.

Open Scope prop_scope.

(* ---------- Computation relations ---------- *)

(* R relates ℧ to ℧ *)
Definition Pointed (R : ltm) : ltm := appC R Err Err.

(* R is closed under fix:  ∀f g. (∀x y. R x y ⇒ R (f x) (g y)) ⇒ R (fix f) (fix g),
   with f : U(U B̲ → B̲), g : U(U B̲' → B̲'), and fix f := fix x. (force f) x *)
Definition FixClosed (B B' : cty) (R : ltm) : ltm :=
  ∀ᵥ TU (TArr (TU B) B), ∀ᵥ TU (TArr (TU B') B'),
    (∀ᵥ TU B, ∀ᵥ TU B',
       app2 (lift_vln 4 R) (var_vl 1) (var_vl 0) ⇒
       appC (lift_vln 4 R) (App (Force (var_vl 3)) (var_vl 1)) (App (Force (var_vl 2)) (var_vl 0))) ⇒
    appC (lift_vln 2 R) (Fix B (App (Force (var_vl 2)) (var_vl 0)))
                        (Fix B' (App (Force (var_vl 1)) (var_vl 0))).

Definition CompRel (B B' : cty) (R : ltm) : ltm := Pointed R ∧ PAdm B B' R.

(* ---------- Formation ---------- *)

Fixpoint plL (τ : lty) : bool :=
  match τ with
  | LProp => true
  | LArrV A τ => plV A && plL τ
  | LArrL τ σ => plL τ && plL σ
  end.

Reserved Notation "Γ ⨾ Δ ⊢ₗ e : τ" (at level 70, Δ at next level, e at next level).

Inductive ltyped : list vty -> list lty -> ltm -> lty -> Prop :=
| L_Var Γ Δ i τ :
    nth_error Δ i = Some τ ->
    Γ ⨾ Δ ⊢ₗ var_ltm i : τ
| L_LamV Γ Δ A e τ :
    plV A = true -> A :: Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ⊢ₗ LLamV A e : LArrV A τ
| L_AppV Γ Δ A e V τ :
    Γ ⨾ Δ ⊢ₗ e : LArrV A τ -> Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⊢ₗ LAppV e V : τ
| L_LamL Γ Δ τ e σ :
    plL τ = true -> Γ ⨾ τ :: Δ ⊢ₗ e : σ ->
    Γ ⨾ Δ ⊢ₗ LLamL τ e : LArrL τ σ
| L_AppL Γ Δ τ σ e e' :
    Γ ⨾ Δ ⊢ₗ e : LArrL τ σ -> Γ ⨾ Δ ⊢ₗ e' : τ ->
    Γ ⨾ Δ ⊢ₗ LAppL e e' : σ
| L_Eq Γ Δ A V W :
    Γ ⊢PLv V : A -> Γ ⊢PLv W : A ->
    Γ ⨾ Δ ⊢ₗ (V =[A] W) : LProp
| L_Imp Γ Δ φ ψ :
    Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ ψ : LProp ->
    Γ ⨾ Δ ⊢ₗ (φ ⇒ ψ) : LProp
| L_AllV Γ Δ A φ :
    plV A = true -> A :: Γ ⨾ Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ᵥ A, φ) : LProp
| L_AllL Γ Δ τ φ :
    plL τ = true -> Γ ⨾ τ :: Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ (∀ₗ τ, φ) : LProp
| L_AllTV Γ Δ φ :
    shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ PAllTV φ : LProp
| L_AllTC Γ Δ φ :
    shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⊢ₗ PAllTC φ : LProp
| L_Adm Γ Δ B B' R :
    plC B = true -> plC B' = true -> Γ ⨾ Δ ⊢ₗ R : CRel B B' ->
    Γ ⨾ Δ ⊢ₗ PAdm B B' R : LProp
where "Γ ⨾ Δ ⊢ₗ e : τ" := (ltyped Γ Δ e τ).

(* ---------- β-conversion of logical terms ---------- *)

(* β for value abstraction only: β for a logical abstraction applied to an argument of the
   wrong logical type changes the meaning, so untyped conversion would be unsound *)
Inductive lstep : ltm -> ltm -> Prop :=
| LS_BetaV A e V :     lstep (LAppV (LLamV A e) V) (instP_vl e V)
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

(* ---------- Relational interpretation of PL types ---------- *)

(* each value type variable X ↦ (vL X, vR X, vRel X : Rel (vL X) (vR X)),
   each computation type variable X̲ ↦ (cL X̲, cR X̲, cRel X̲ : CRel (cL X̲) (cR X̲)) *)
Record renv := REnv {
  vL : nat -> vty; vR : nat -> vty; vRel : nat -> ltm;
  cL : nat -> cty; cR : nat -> cty; cRel : nat -> ltm }.

(* the two sides of a type under ρ *)
Definition tLV (ρ : renv) (A : vty) : vty := subst_vty (vL ρ) (cL ρ) A.
Definition tRV (ρ : renv) (A : vty) : vty := subst_vty (vR ρ) (cR ρ) A.
Definition tLC (ρ : renv) (B : cty) : cty := subst_cty (vL ρ) (cL ρ) B.
Definition tRC (ρ : renv) (B : cty) : cty := subst_cty (vR ρ) (cR ρ) B.

Definition sh2 (n : nat) : nat := S (S n).

(* ρ under k new value binders *)
Definition envV (k : nat) (ρ : renv) : renv :=
  REnv (vL ρ) (vR ρ) (fun n => lift_vln k (vRel ρ n)) (cL ρ) (cR ρ) (fun n => lift_vln k (cRel ρ n)).

(* ρ under ∀Y. ∀Z. ∀R : Rel Y Z, with X ↦ (Y, Z, R): Y = var_vty 1, Z = var_vty 0, R = var_ltm 0 *)
Definition extV (ρ : renv) : renv := REnv
  (scons (var_vty 1) (fun n => ren_vty sh2 id (vL ρ n)))
  (scons (var_vty 0) (fun n => ren_vty sh2 id (vR ρ n)))
  (scons (var_ltm 0) (fun n => ren_ltm sh2 id id shift (vRel ρ n)))
  (fun n => ren_cty sh2 id (cL ρ n)) (fun n => ren_cty sh2 id (cR ρ n))
  (fun n => ren_ltm sh2 id id shift (cRel ρ n)).

(* ρ under ∀Y̲. ∀Z̲. ∀R : CRel Y̲ Z̲, with X̲ ↦ (Y̲, Z̲, R) *)
Definition extC (ρ : renv) : renv := REnv
  (fun n => ren_vty id sh2 (vL ρ n)) (fun n => ren_vty id sh2 (vR ρ n))
  (fun n => ren_ltm id sh2 id shift (vRel ρ n))
  (scons (var_cty 1) (fun n => ren_cty id sh2 (cL ρ n)))
  (scons (var_cty 0) (fun n => ren_cty id sh2 (cR ρ n)))
  (scons (var_ltm 0) (fun n => ren_ltm id sh2 id shift (cRel ρ n))).

(* equality at A:  λx:A. λy:A. x =_A y *)
Definition eqR (A : vty) : ltm := LLamV A (LLamV A (var_vl 1 =[A] var_vl 0)).

(* the identity environment: every type variable is itself, related by equality *)
Definition eqEnv : renv :=
  REnv var_vty var_vty (fun X => eqR (var_vty X)) var_cty var_cty (fun X => eqR (TU (var_cty X))).

(* relV A ρ : Rel (tLV ρ A) (tRV ρ A);  relC B̲ ρ : CRel (tLC ρ B̲) (tRC ρ B̲) *)
Fixpoint relV (A : vty) (ρ : renv) {struct A} : ltm :=
  match A with
  | var_vty X => vRel ρ X
  | TBool => eqR TBool
  | TProd A1 A2 =>
      (* λp q. ∃x1 x2 y1 y2. p = (x1, x2) ∧ q = (y1, y2) ∧ A1 x1 y1 ∧ A2 x2 y2;
         p = 5, q = 4, x1 = 3, x2 = 2, y1 = 1, y2 = 0 *)
      LLamV (tLV ρ (TProd A1 A2)) (LLamV (tRV ρ (TProd A1 A2))
        (∃ᵥ tLV ρ A1, ∃ᵥ tLV ρ A2, ∃ᵥ tRV ρ A1, ∃ᵥ tRV ρ A2,
           (var_vl 5 =[tLV ρ (TProd A1 A2)] VPair (var_vl 3) (var_vl 2)) ∧
           (var_vl 4 =[tRV ρ (TProd A1 A2)] VPair (var_vl 1) (var_vl 0)) ∧
           app2 (relV A1 (envV 6 ρ)) (var_vl 3) (var_vl 1) ∧
           app2 (relV A2 (envV 6 ρ)) (var_vl 2) (var_vl 0)))
  | TU B => relC B ρ
  | TCase A1 => eqR (tLV ρ (TCase A1))       (* not a PL type *)
  | TOSum => eqR TOSum                       (* not a PL type *)
  end
with relC (B : cty) (ρ : renv) {struct B} : ltm :=
  match B with
  | var_cty X => cRel ρ X
  | TObs => eqR (TU TObs)
  | TArr A B1 =>
      (* λf g. ∀v w. A v w ⇒ B̲ (f v) (g w);  f = 3, g = 2, v = 1, w = 0 *)
      LLamV (TU (tLC ρ (TArr A B1))) (LLamV (TU (tRC ρ (TArr A B1)))
        (∀ᵥ tLV ρ A, ∀ᵥ tRV ρ A,
           app2 (relV A (envV 4 ρ)) (var_vl 1) (var_vl 0) ⇒
           appC (relC B1 (envV 4 ρ)) (App (Force (var_vl 3)) (var_vl 1))
                                     (App (Force (var_vl 2)) (var_vl 0))))
  | TAllV B1 =>
      (* λf g. ∀Y Z. ∀R : Rel Y Z. B̲[X ↦ (Y, Z, R)] (f[Y]) (g[Z]) *)
      LLamV (TU (tLC ρ (TAllV B1))) (LLamV (TU (tRC ρ (TAllV B1)))
        (PAllTV (PAllTV (∀ₗ Rel (var_vty 1) (var_vty 0),
           appC (relC B1 (extV (envV 2 ρ))) (TAppV (Force (var_vl 1)) (var_vty 1))
                                            (TAppV (Force (var_vl 0)) (var_vty 0))))))
  | TAllC B1 =>
      (* λf g. ∀Y̲ Z̲. ∀R : CRel Y̲ Z̲. CompRel R ⇒ B̲[X̲ ↦ (Y̲, Z̲, R)] (f[Y̲]) (g[Z̲]) *)
      LLamV (TU (tLC ρ (TAllC B1))) (LLamV (TU (tRC ρ (TAllC B1)))
        (PAllTC (PAllTC (∀ₗ CRel (var_cty 1) (var_cty 0),
           CompRel (var_cty 1) (var_cty 0) (var_ltm 0) ⇒
           appC (relC B1 (extC (envV 2 ρ))) (TAppC (Force (var_vl 1)) (var_cty 1))
                                            (TAppC (Force (var_vl 0)) (var_cty 0))))))
  end.

(* ---------- Derivations ---------- *)

Reserved Notation "Γ ⨾ Δ ⨾ Φ ⊩ φ" (at level 70, Δ at next level, Φ at next level, φ at level 98).

Inductive deriv : list vty -> list lty -> list ltm -> ltm -> Prop :=
| D_Hyp Γ Δ Φ φ :
    In φ Φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ
| D_Conv Γ Δ Φ φ ψ :
    Γ ⨾ Δ ⨾ Φ ⊩ φ -> lconv φ ψ ->
    Γ ⨾ Δ ⨾ Φ ⊩ ψ
(* implication *)
| D_ImpI Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ φ :: Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ ψ
| D_ImpE Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ
(* ∀ over values *)
| D_AllVI Γ Δ Φ A φ :
    A :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ A, φ
| D_AllVE Γ Δ Φ A φ V :
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ A, φ -> Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ V
(* ∀ over logical terms *)
| D_AllLI Γ Δ Φ τ φ :
    Γ ⨾ τ :: Δ ⨾ map lift_ltm Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ₗ τ, φ
| D_AllLE Γ Δ Φ τ φ e :
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ₗ τ, φ -> Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ⨾ Φ ⊩ instP_ltm φ e
(* ∀ over value types and computation types *)
| D_AllTVI Γ Δ Φ φ :
    shiftV Γ ⨾ shiftLV Δ ⨾ map lift_vty Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTV φ
| D_AllTVE Γ Δ Φ φ A :
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTV φ -> plV A = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ instP_vty φ A
| D_AllTCI Γ Δ Φ φ :
    shiftC Γ ⨾ shiftLC Δ ⨾ map lift_cty Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTC φ
| D_AllTCE Γ Δ Φ φ B :
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTC φ -> plC B = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ instP_cty φ B
(* equality of values: reflexivity and Leibniz substitution *)
| D_Refl Γ Δ Φ A V :
    Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ V =[A] V
| D_Subst Γ Δ Φ A V W φ :
    A :: Γ ⨾ Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W -> Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ V ->
    Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ W
(* the equational theory of L_PL: β *)
| D_BetaU Γ Δ Φ M B :
    Γ ⊢PLc M : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (Force (VThunk M)) M
| D_BetaLam Γ Δ Φ A M V B :
    A :: Γ ⊢PLc M : B -> Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (App (Lam A M) V) (vsubst1 M V)
| D_BetaTV Γ Δ Φ M B A :
    shiftV Γ ⊢PLc M : B -> plV A = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (vinst B A) (TAppV (TLamV M) A) (tsubstV M A)
| D_BetaTC Γ Δ Φ M B B' :
    shiftC Γ ⊢PLc M : B -> plC B' = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (cinst B B') (TAppC (TLamC M) B') (tsubstC M B')
| D_BetaTrue Γ Δ Φ M N B :
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (RecB VTru M N) M
| D_BetaFalse Γ Δ Φ M N B :
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (RecB VFls M N) N
| D_BetaProd Γ Δ Φ V W M A A' B :
    Γ ⊢PLv V : A -> Γ ⊢PLv W : A' -> A' :: A :: Γ ⊢PLc M : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (RecProd (VPair V W) M) (vsubst2 M V W)
| D_Fix Γ Δ Φ B M :
    plC B = true -> TU B :: Γ ⊢PLc M : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (Fix B M) (vsubst1 M (VThunk (Fix B M)))
(* η, and pairs are pairs *)
| D_EtaU Γ Δ Φ V B :
    Γ ⊢PLv V : TU B ->
    Γ ⨾ Δ ⨾ Φ ⊩ VThunk (Force V) =[TU B] V
| D_EtaArr Γ Δ Φ M A B :
    Γ ⊢PLc M : TArr A B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TArr A B) M (Lam A (App (ren_cm id id shift M) (var_vl 0)))
| D_EtaTV Γ Δ Φ M B :
    Γ ⊢PLc M : TAllV B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TAllV B) M (TLamV (TAppV (ren_cm shift id id M) (var_vty 0)))
| D_EtaTC Γ Δ Φ M B :
    Γ ⊢PLc M : TAllC B ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TAllC B) M (TLamC (TAppC (ren_cm id shift id M) (var_cty 0)))
| D_SurjPair Γ Δ Φ V A A' :
    Γ ⊢PLv V : TProd A A' ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∃ᵥ A, ∃ᵥ A', (ren_vl id id sh2 V =[TProd A A'] VPair (var_vl 1) (var_vl 0))
(* congruence in computation positions: Leibniz only substitutes values, so a computation
   inside a computation needs its own rule, one per position *)
| D_CongApp Γ Δ Φ A B M N V :
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TArr A B) M N -> Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (App M V) (App N V)
| D_CongTAppV Γ Δ Φ B M N A :
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TAllV B) M N -> plV A = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (vinst B A) (TAppV M A) (TAppV N A)
| D_CongTAppC Γ Δ Φ B M N B' :
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TAllC B) M N -> plC B' = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (cinst B B') (TAppC M B') (TAppC N B')
| D_CongRecB Γ Δ Φ V M M' N N' B :
    Γ ⊢PLv V : TBool -> Γ ⨾ Δ ⨾ Φ ⊩ PEqC B M M' -> Γ ⨾ Δ ⨾ Φ ⊩ PEqC B N N' ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (RecB V M N) (RecB V M' N')
(* congruence under binders, for well-typed bodies *)
| D_XiLam Γ Δ Φ A B M N :
    A :: Γ ⨾ Δ ⊢ₗ PEqC B M N : LProp ->
    A :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩ PEqC B M N ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TArr A B) (Lam A M) (Lam A N)
| D_XiTLamV Γ Δ Φ B M N :
    shiftV Γ ⨾ shiftLV Δ ⊢ₗ PEqC B M N : LProp ->
    shiftV Γ ⨾ shiftLV Δ ⨾ map lift_vty Φ ⊩ PEqC B M N ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TAllV B) (TLamV M) (TLamV N)
| D_XiTLamC Γ Δ Φ B M N :
    shiftC Γ ⨾ shiftLC Δ ⊢ₗ PEqC B M N : LProp ->
    shiftC Γ ⨾ shiftLC Δ ⨾ map lift_cty Φ ⊩ PEqC B M N ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (TAllC B) (TLamC M) (TLamC N)
| D_XiProd Γ Δ Φ V M N A A' B :
    Γ ⊢PLv V : TProd A A' ->
    A' :: A :: Γ ⨾ Δ ⨾ map (fun φ => lift_vl (lift_vl φ)) Φ ⊩ PEqC B M N ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (RecProd V M) (RecProd V N)
| D_XiFix Γ Δ Φ B M N :
    TU B :: Γ ⨾ Δ ⊢ₗ PEqC B M N : LProp ->
    TU B :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩ PEqC B M N ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (Fix B M) (Fix B N)
(* ℧ propagates through evaluation contexts *)
| D_ErrApp Γ Δ Φ V A B :
    plC (TArr A B) = true -> Γ ⊢PLv V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC B (App Err V) Err
| D_ErrAppV Γ Δ Φ A B :
    plC (TAllV B) = true -> plV A = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (vinst B A) (TAppV Err A) Err
| D_ErrAppC Γ Δ Φ B B' :
    plC (TAllC B) = true -> plC B' = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PEqC (cinst B B') (TAppC Err B') Err
(* booleans *)
| D_IndB Γ Δ Φ φ :
    Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ VTru -> Γ ⨾ Δ ⨾ Φ ⊩ instP_vl φ VFls ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ TBool, φ
| D_TrueNeFalse Γ Δ Φ :
    Γ ⨾ Δ ⨾ Φ ⊩ ¬ (VTru =[TBool] VFls)
(* parametricity: identity extension, at value and computation types *)
| D_IdExtV Γ Δ Φ A V W :
    Γ ⊢PLv V : A -> Γ ⊢PLv W : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ app2 (relV A eqEnv) V W ⟺ V =[A] W
| D_IdExtC Γ Δ Φ B M N :
    Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ appC (relC B eqEnv) M N ⟺ PEqC B M N
(* admissibility: equality is admissible, and it licenses fixpoint induction *)
| D_AdmEq Γ Δ Φ B :
    plC B = true ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAdm B B (eqR (TU B))
| D_FixInd Γ Δ Φ B B' R :
    Γ ⨾ Δ ⨾ Φ ⊩ PAdm B B' R ->
    Γ ⨾ Δ ⨾ Φ ⊩ FixClosed B B' R
(* computation types are algebras: their relations relate ℧ to ℧ and are admissible
   whenever the relations for their computation type variables are *)
| D_CompRel Γ Δ Φ B ρ :
    plC B = true ->
    (forall X, Γ ⨾ Δ ⊢ₗ vRel ρ X : Rel (vL ρ X) (vR ρ X)) ->
    (forall X, Γ ⨾ Δ ⊢ₗ cRel ρ X : CRel (cL ρ X) (cR ρ X)) ->
    (forall X, Γ ⨾ Δ ⨾ Φ ⊩ CompRel (cL ρ X) (cR ρ X) (cRel ρ X)) ->
    Γ ⨾ Δ ⨾ Φ ⊩ CompRel (tLC ρ B) (tRC ρ B) (relC B ρ)
where "Γ ⨾ Δ ⨾ Φ ⊩ φ" := (deriv Γ Δ Φ φ).
