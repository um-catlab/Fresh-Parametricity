(* Derivations, Γ ⨾ Δ ⨾ Φ ⊩ φ, where Φ lists the hypotheses. Identity extension and the
   admissibility rules mention the relational interpretation of types, defined first.
   Admissibility is a primitive predicate, as in Linear Abadi–Plotkin logic: equality is
   admissible, type formers preserve it (D_CompRel), and it licenses fixpoint induction
   (D_FixInd). The relational ∀X̲ quantifies over computation relations. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Logic Require Export Typing.
Import ListNotations.
Local Open Scope L_scope.  (* for types in contexts, such as U B :: Γ *)

(* ---------- Relational interpretation of types ---------- *)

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
Definition eqR (A : vty) : ltm := LLamV A (LLamV A (#1 =[A] #0)).

(* the identity environment: every type variable is itself, related by equality *)
Definition eqEnv : renv :=
  REnv var_vty var_vty (fun X => eqR (#ᵛ X)) var_cty var_cty (fun X => eqR (U (#ᶜ X))).

(* relV A ρ : Rel (tLV ρ A) (tRV ρ A);  relC B̲ ρ : CRel (tLC ρ B̲) (tRC ρ B̲) *)
Fixpoint relV (A : vty) (ρ : renv) {struct A} : ltm :=
  match A with
  | var_vty X => vRel ρ X
  | TBool => eqR 𝔹
  | TProd A1 A2 =>
      (* λp q. ∃x1 x2 y1 y2. p = (x1, x2) ∧ q = (y1, y2) ∧ A1 x1 y1 ∧ A2 x2 y2;
         p = 5, q = 4, x1 = 3, x2 = 2, y1 = 1, y2 = 0 *)
      LLamV (tLV ρ (A1 × A2)) (LLamV (tRV ρ (A1 × A2))
        (∃ᵥ tLV ρ A1, ∃ᵥ tLV ρ A2, ∃ᵥ tRV ρ A1, ∃ᵥ tRV ρ A2,
           (#5 =[tLV ρ (A1 × A2)] ⦅#3, #2⦆) ∧
           (#4 =[tRV ρ (A1 × A2)] ⦅#1, #0⦆) ∧
           app2 (relV A1 (envV 6 ρ)) #3 #1 ∧
           app2 (relV A2 (envV 6 ρ)) #2 #0))
  | TU B => relC B ρ
  | TCase A1 => eqR (tLV ρ (TCase A1))       (* not a type of L *)
  | TOSum => eqR TOSum                       (* not a type of L *)
  end
with relC (B : cty) (ρ : renv) {struct B} : ltm :=
  match B with
  | var_cty X => cRel ρ X
  | TObs => eqR (U Obs)
  | TArr A B1 =>
      (* λf g. ∀v w. A v w ⇒ B̲ (f v) (g w);  f = 3, g = 2, v = 1, w = 0 *)
      LLamV (U (tLC ρ (A → B1))) (LLamV (U (tRC ρ (A → B1)))
        (∀ᵥ tLV ρ A, ∀ᵥ tRV ρ A,
           app2 (relV A (envV 4 ρ)) #1 #0 ⇒
           appC (relC B1 (envV 4 ρ)) (force #3 · #1) (force #2 · #0)))
  | TAllV B1 =>
      (* λf g. ∀Y Z. ∀R : Rel Y Z. B̲[X ↦ (Y, Z, R)] (f[Y]) (g[Z]) *)
      LLamV (U (tLC ρ (∀ᵛ B1))) (LLamV (U (tRC ρ (∀ᵛ B1)))
        (PAllTV (PAllTV (∀ₗ Rel (#ᵛ 1) (#ᵛ 0),
           appC (relC B1 (extV (envV 2 ρ))) (force #1 ·ᵛ #ᵛ 1) (force #0 ·ᵛ #ᵛ 0)))))
  | TAllC B1 =>
      (* λf g. ∀Y̲ Z̲. ∀R : CRel Y̲ Z̲. CompRel R ⇒ B̲[X̲ ↦ (Y̲, Z̲, R)] (f[Y̲]) (g[Z̲]) *)
      LLamV (U (tLC ρ (∀ᶜ B1))) (LLamV (U (tRC ρ (∀ᶜ B1)))
        (PAllTC (PAllTC (∀ₗ CRel (#ᶜ 1) (#ᶜ 0),
           CompRel (#ᶜ 1) (#ᶜ 0) (var_ltm 0) ⇒
           appC (relC B1 (extC (envV 2 ρ))) (force #1 ·ᶜ #ᶜ 1) (force #0 ·ᶜ #ᶜ 0)))))
  end.

(* ---------- Derivations ---------- *)

Reserved Notation "Γ ⨾ Δ ⨾ Φ ⊩ φ" (at level 70, Δ at next level, Φ at next level, φ at level 98).

(* Presupposition. A sequent Γ ⨾ Δ ⨾ Φ ⊩ φ is presupposed well formed: φ and every
   hypothesis in Φ are propositions in Γ ⨾ Δ. Validity (Model/LogicSound.v) quantifies over
   their formation derivations instead of asking for them. Each rule keeps this true from
   its conclusion up to its premises, so a rule carries a formation premise only for a
   formula or term above the line that does not appear below it: a formula that disappears
   (the φ of ⇒E, the ∀ eliminated by ∀E, the equation of a congruence on an eliminator, the
   admissibility of D_FixInd and of each relation in D_CompRel). What appears below is well
   formed by presupposition; a premise that weakens the context or substitutes into a formula
   of the conclusion is well formed by the formation lemmas of Logic/TypingSubst.v. *)

Inductive deriv : list vty -> list lty -> list ltm -> ltm -> Prop :=
| D_Hyp Γ Δ Φ φ :
    In φ Φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ
(* conversion: φ must be well formed, since the typed conversion presupposes both sides are *)
| D_Conv Γ Δ Φ φ ψ :
    Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⊢ₗ φ ≡ ψ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ ψ
(* implication *)
| D_ImpI Γ Δ Φ φ ψ :  Γ ⨾ Δ ⨾ φ :: Φ ⊩ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ ψ
| D_ImpE Γ Δ Φ φ ψ :
    Γ ⨾ Δ ⊢ₗ φ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ ⇒ ψ -> Γ ⨾ Δ ⨾ Φ ⊩ φ -> Γ ⨾ Δ ⨾ Φ ⊩ ψ
(* ∀ over values *)
| D_AllVI Γ Δ Φ A φ :
    A :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ A, φ
| D_AllVE Γ Δ Φ A φ V :
    Γ ⨾ Δ ⊢ₗ (∀ᵥ A, φ) : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ A, φ -> Γ ⊢L_v V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ.[V/𝑥]ˡ
(* ∀ over logical terms *)
| D_AllLI Γ Δ Φ τ φ :
    Γ ⨾ τ :: Δ ⨾ map lift_ltm Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ₗ τ, φ
| D_AllLE Γ Δ Φ τ φ e :
    Γ ⨾ Δ ⊢ₗ (∀ₗ τ, φ) : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ₗ τ, φ -> Γ ⨾ Δ ⊢ₗ e : τ ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ.[e/𝑝]ˡ
(* ∀ over value types and computation types *)
| D_AllTVI Γ Δ Φ φ :
    shiftV Γ ⨾ shiftLV Δ ⨾ map lift_vty Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTV φ
| D_AllTVE Γ Δ Φ φ A :
    Γ ⨾ Δ ⊢ₗ PAllTV φ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTV φ -> A ∈ᵛ L ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ.[A/𝑋]ˡ
| D_AllTCI Γ Δ Φ φ :
    shiftC Γ ⨾ shiftLC Δ ⨾ map lift_cty Φ ⊩ φ ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTC φ
| D_AllTCE Γ Δ Φ φ B :
    Γ ⨾ Δ ⊢ₗ PAllTC φ : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAllTC φ -> B ∈ᶜ L ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ.[B/𝑋̲]ˡ
(* equality of values: reflexivity and Leibniz substitution *)
| D_Refl Γ Δ Φ A V :
    Γ ⊢L_v V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ V =[A] V
| D_Subst Γ Δ Φ A V W φ :
    A :: Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ ⨾ Δ ⊢ₗ (V =[A] W) : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W -> Γ ⨾ Δ ⨾ Φ ⊩ φ.[V/𝑥]ˡ ->
    Γ ⨾ Δ ⨾ Φ ⊩ φ.[W/𝑥]ˡ
(* the equational theory of L (Language/EqTheory.v) *)
| D_EqV Γ Δ Φ A V W :
    Γ ⊢L_v V ≡ W : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ V =[A] W
| D_EqC Γ Δ Φ B M N :
    Γ ⊢L_c M ≡ N : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ M =ᶜ[B] N
(* pairs are pairs *)
| D_SurjPair Γ Δ Φ V A A' :
    Γ ⊢L_v V : A × A' ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∃ᵥ A, ∃ᵥ A', (V.[↑𝑥, 𝑦]ᵛ =[A × A'] ⦅#1, #0⦆)
(* congruence in computation positions: Leibniz only substitutes values, so a computation
   inside a computation needs its own rule, one per position *)
| D_CongApp Γ Δ Φ A B M N V :
    Γ ⨾ Δ ⊢ₗ (M =ᶜ[A → B] N) : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ M =ᶜ[A → B] N -> Γ ⊢L_v V : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ M · V =ᶜ[B] N · V
| D_CongTAppV Γ Δ Φ B M N A :
    Γ ⨾ Δ ⊢ₗ (M =ᶜ[∀ᵛ B] N) : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ M =ᶜ[∀ᵛ B] N -> A ∈ᵛ L ->
    Γ ⨾ Δ ⨾ Φ ⊩ M ·ᵛ A =ᶜ[B.[A/𝑋]] N ·ᵛ A
| D_CongTAppC Γ Δ Φ B M N B' :
    Γ ⨾ Δ ⊢ₗ (M =ᶜ[∀ᶜ B] N) : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ M =ᶜ[∀ᶜ B] N -> B' ∈ᶜ L ->
    Γ ⨾ Δ ⨾ Φ ⊩ M ·ᶜ B' =ᶜ[B.[B'/𝑋̲]] N ·ᶜ B'
| D_CongRecB Γ Δ Φ V M M' N N' B :
    Γ ⊢L_v V : 𝔹 -> Γ ⨾ Δ ⨾ Φ ⊩ M =ᶜ[B] M' -> Γ ⨾ Δ ⨾ Φ ⊩ N =ᶜ[B] N' ->
    Γ ⨾ Δ ⨾ Φ ⊩ (ifᵇ V then M else N) =ᶜ[B] (ifᵇ V then M' else N')
(* congruence under binders, for well-typed bodies *)
| D_XiLam Γ Δ Φ A B M N :
    A :: Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp ->
    A :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩ M =ᶜ[B] N ->
    Γ ⨾ Δ ⨾ Φ ⊩ (λ A, M) =ᶜ[A → B] (λ A, N)
| D_XiTLamV Γ Δ Φ B M N :
    shiftV Γ ⨾ shiftLV Δ ⊢ₗ (M =ᶜ[B] N) : LProp ->
    shiftV Γ ⨾ shiftLV Δ ⨾ map lift_vty Φ ⊩ M =ᶜ[B] N ->
    Γ ⨾ Δ ⨾ Φ ⊩ (Λᵛ M) =ᶜ[∀ᵛ B] (Λᵛ N)
| D_XiTLamC Γ Δ Φ B M N :
    shiftC Γ ⨾ shiftLC Δ ⊢ₗ (M =ᶜ[B] N) : LProp ->
    shiftC Γ ⨾ shiftLC Δ ⨾ map lift_cty Φ ⊩ M =ᶜ[B] N ->
    Γ ⨾ Δ ⨾ Φ ⊩ (Λᶜ M) =ᶜ[∀ᶜ B] (Λᶜ N)
| D_XiProd Γ Δ Φ V M N A A' B :
    Γ ⊢L_v V : A × A' ->
    A' :: A :: Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp ->
    A' :: A :: Γ ⨾ Δ ⨾ map (fun φ => φ.[↑𝑥]ˡ.[↑𝑥]ˡ) Φ ⊩ M =ᶜ[B] N ->
    Γ ⨾ Δ ⨾ Φ ⊩ (unpair V in M) =ᶜ[B] (unpair V in N)
| D_XiFix Γ Δ Φ B M N :
    U B :: Γ ⨾ Δ ⊢ₗ (M =ᶜ[B] N) : LProp ->
    U B :: Γ ⨾ Δ ⨾ map lift_vl Φ ⊩ M =ᶜ[B] N ->
    Γ ⨾ Δ ⨾ Φ ⊩ (μ B, M) =ᶜ[B] (μ B, N)
(* booleans *)
| D_IndB Γ Δ Φ φ :
    Γ ⨾ Δ ⨾ Φ ⊩ φ.[VTru/𝑥]ˡ -> Γ ⨾ Δ ⨾ Φ ⊩ φ.[VFls/𝑥]ˡ ->
    Γ ⨾ Δ ⨾ Φ ⊩ ∀ᵥ 𝔹, φ
| D_TrueNeFalse Γ Δ Φ :
    Γ ⨾ Δ ⨾ Φ ⊩ ¬ (VTru =[𝔹] VFls)
(* parametricity: identity extension, at value and computation types *)
| D_IdExtV Γ Δ Φ A V W :
    Γ ⊢L_v V : A -> Γ ⊢L_v W : A ->
    Γ ⨾ Δ ⨾ Φ ⊩ app2 (relV A eqEnv) V W ⟺ V =[A] W
| D_IdExtC Γ Δ Φ B M N :
    Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
    Γ ⨾ Δ ⨾ Φ ⊩ appC (relC B eqEnv) M N ⟺ M =ᶜ[B] N
(* admissibility: equality is admissible, and it licenses fixpoint induction *)
| D_AdmEq Γ Δ Φ B :
    B ∈ᶜ L ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAdm B B (eqR (U B))
| D_FixInd Γ Δ Φ B B' R :
    Γ ⨾ Δ ⊢ₗ PAdm B B' R : LProp ->
    Γ ⨾ Δ ⨾ Φ ⊩ PAdm B B' R ->
    Γ ⨾ Δ ⨾ Φ ⊩ FixClosed B B' R
(* computation types are algebras: their relations relate ℧ to ℧ and are admissible
   whenever the relations for their computation type variables are *)
| D_CompRel Γ Δ Φ B ρ :
    B ∈ᶜ L ->
    (forall X, Γ ⨾ Δ ⊢ₗ vRel ρ X : Rel (vL ρ X) (vR ρ X)) ->
    (forall X, Γ ⨾ Δ ⊢ₗ cRel ρ X : CRel (cL ρ X) (cR ρ X)) ->
    (forall X, Γ ⨾ Δ ⊢ₗ CompRel (cL ρ X) (cR ρ X) (cRel ρ X) : LProp) ->
    (forall X, Γ ⨾ Δ ⨾ Φ ⊩ CompRel (cL ρ X) (cR ρ X) (cRel ρ X)) ->
    Γ ⨾ Δ ⨾ Φ ⊩ CompRel (tLC ρ B) (tRC ρ B) (relC B ρ)
where "Γ ⨾ Δ ⨾ Φ ⊩ φ" := (deriv Γ Δ Φ φ).
