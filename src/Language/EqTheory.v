(* The equational theory of L.

     Γ ⊢L_v V ≡ W : A        Γ ⊢L_c M ≡ N : B̲

   An equivalence, closed under every constructor of L, with β for every type former and
   for μ, η for U, →, ∀ᵛ and ∀ᶜ, and ℧ propagating through the elimination forms of
   computations. Each axiom types the pieces of its left-hand side; that both sides are
   well typed is a lemma, not a premise. The logic imports the theory with one rule for
   values and one for computations (D_EqV, D_EqC). *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export Typing Notation.
Import ListNotations.
Local Open Scope L_scope.  (* for types in contexts, such as U B :: Γ *)

Reserved Notation "Γ ⊢L_v V ≡ W : A" (at level 70, V at next level, W at next level).
Reserved Notation "Γ ⊢L_c M ≡ N : B" (at level 70, M at next level, N at next level).

Inductive veq : list vty -> vl -> vl -> vty -> Prop :=
(* equivalence *)
| E_ReflV Γ V A :
    Γ ⊢L_v V : A ->
    Γ ⊢L_v V ≡ V : A
| E_SymV Γ V W A :
    Γ ⊢L_v V ≡ W : A ->
    Γ ⊢L_v W ≡ V : A
| E_TransV Γ V V' W A :
    Γ ⊢L_v V ≡ V' : A -> Γ ⊢L_v V' ≡ W : A ->
    Γ ⊢L_v V ≡ W : A
(* congruence *)
| E_CongPair Γ V V' W W' A A' :
    Γ ⊢L_v V ≡ V' : A -> Γ ⊢L_v W ≡ W' : A' ->
    Γ ⊢L_v ⦅V, W⦆ ≡ ⦅V', W'⦆ : A × A'
| E_CongThunk Γ M N B :
    Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_v thunk M ≡ thunk N : U B
(* η *)
| E_EtaU Γ V B :
    Γ ⊢L_v V : U B ->
    Γ ⊢L_v thunk (force V) ≡ V : U B

with ceq : list vty -> cm -> cm -> cty -> Prop :=
(* equivalence *)
| E_ReflC Γ M B :
    Γ ⊢L_c M : B ->
    Γ ⊢L_c M ≡ M : B
| E_SymC Γ M N B :
    Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_c N ≡ M : B
| E_TransC Γ M M' N B :
    Γ ⊢L_c M ≡ M' : B -> Γ ⊢L_c M' ≡ N : B ->
    Γ ⊢L_c M ≡ N : B
(* congruence *)
| E_CongForce Γ V W B :
    Γ ⊢L_v V ≡ W : U B ->
    Γ ⊢L_c force V ≡ force W : B
| E_CongLam Γ A M N B :
    A ∈ᵛ L -> A :: Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_c (λ A, M) ≡ (λ A, N) : (A → B)
| E_CongApp Γ M N V W A B :
    Γ ⊢L_c M ≡ N : (A → B) -> Γ ⊢L_v V ≡ W : A ->
    Γ ⊢L_c M · V ≡ N · W : B
| E_CongTLamV Γ M N B :
    shiftV Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_c (Λᵛ M) ≡ (Λᵛ N) : (∀ᵛ B)
| E_CongTAppV Γ M N B A :
    A ∈ᵛ L -> Γ ⊢L_c M ≡ N : (∀ᵛ B) ->
    Γ ⊢L_c M ·ᵛ A ≡ N ·ᵛ A : B.[A/𝑋]
| E_CongTLamC Γ M N B :
    shiftC Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_c (Λᶜ M) ≡ (Λᶜ N) : (∀ᶜ B)
| E_CongTAppC Γ M N B B' :
    B' ∈ᶜ L -> Γ ⊢L_c M ≡ N : (∀ᶜ B) ->
    Γ ⊢L_c M ·ᶜ B' ≡ N ·ᶜ B' : B.[B'/𝑋̲]
| E_CongRecB Γ V V' M M' N N' B :
    Γ ⊢L_v V ≡ V' : 𝔹 -> Γ ⊢L_c M ≡ M' : B -> Γ ⊢L_c N ≡ N' : B ->
    Γ ⊢L_c (ifᵇ V then M else N) ≡ (ifᵇ V' then M' else N') : B
| E_CongRecProd Γ V W M N A A' B :
    Γ ⊢L_v V ≡ W : A × A' -> A' :: A :: Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_c (unpair V in M) ≡ (unpair W in N) : B
| E_CongHalt Γ V W :
    Γ ⊢L_v V ≡ W : 𝔹 ->
    Γ ⊢L_c halt V ≡ halt W : Obs
| E_CongFix Γ B M N :
    B ∈ᶜ L -> U B :: Γ ⊢L_c M ≡ N : B ->
    Γ ⊢L_c (μ B, M) ≡ (μ B, N) : B
(* β *)
| E_BetaU Γ M B :
    Γ ⊢L_c M : B ->
    Γ ⊢L_c force (thunk M) ≡ M : B
| E_BetaLam Γ A M V B :
    A :: Γ ⊢L_c M : B -> Γ ⊢L_v V : A ->
    Γ ⊢L_c (λ A, M) · V ≡ M.[V/𝑥]ᶜ : B
| E_BetaTV Γ M B A :
    shiftV Γ ⊢L_c M : B -> A ∈ᵛ L ->
    Γ ⊢L_c (Λᵛ M) ·ᵛ A ≡ M.[A/𝑋]ᶜ : B.[A/𝑋]
| E_BetaTC Γ M B B' :
    shiftC Γ ⊢L_c M : B -> B' ∈ᶜ L ->
    Γ ⊢L_c (Λᶜ M) ·ᶜ B' ≡ M.[B'/𝑋̲]ᶜ : B.[B'/𝑋̲]
| E_BetaTrue Γ M N B :
    Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
    Γ ⊢L_c (ifᵇ VTru then M else N) ≡ M : B
| E_BetaFalse Γ M N B :
    Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
    Γ ⊢L_c (ifᵇ VFls then M else N) ≡ N : B
| E_BetaProd Γ V W M A A' B :
    Γ ⊢L_v V : A -> Γ ⊢L_v W : A' -> A' :: A :: Γ ⊢L_c M : B ->
    Γ ⊢L_c (unpair ⦅V, W⦆ in M) ≡ M.[V, W/𝑥, 𝑦]ᶜ : B
| E_Fix Γ B M :
    B ∈ᶜ L -> U B :: Γ ⊢L_c M : B ->
    Γ ⊢L_c (μ B, M) ≡ M.[thunk (μ B, M)/𝑥]ᶜ : B
(* η *)
| E_EtaArr Γ M A B :
    Γ ⊢L_c M : (A → B) ->
    Γ ⊢L_c M ≡ (λ A, M.[↑𝑥]ᶜ · #0) : (A → B)
| E_EtaTV Γ M B :
    Γ ⊢L_c M : (∀ᵛ B) ->
    Γ ⊢L_c M ≡ (Λᵛ M.[↑𝑋]ᶜ ·ᵛ #ᵛ 0) : (∀ᵛ B)
| E_EtaTC Γ M B :
    Γ ⊢L_c M : (∀ᶜ B) ->
    Γ ⊢L_c M ≡ (Λᶜ M.[↑𝑋̲]ᶜ ·ᶜ #ᶜ 0) : (∀ᶜ B)
(* ℧ propagates through the elimination forms of computations *)
| E_ErrApp Γ V A B :
    (A → B) ∈ᶜ L -> Γ ⊢L_v V : A ->
    Γ ⊢L_c ℧ · V ≡ ℧ : B
| E_ErrAppV Γ A B :
    (∀ᵛ B) ∈ᶜ L -> A ∈ᵛ L ->
    Γ ⊢L_c ℧ ·ᵛ A ≡ ℧ : B.[A/𝑋]
| E_ErrAppC Γ B B' :
    (∀ᶜ B) ∈ᶜ L -> B' ∈ᶜ L ->
    Γ ⊢L_c ℧ ·ᶜ B' ≡ ℧ : B.[B'/𝑋̲]

where "Γ ⊢L_v V ≡ W : A" := (veq Γ V W A)
  and "Γ ⊢L_c M ≡ N : B" := (ceq Γ M N B).

Scheme veq_ind' := Induction for veq Sort Prop
  with ceq_ind' := Induction for ceq Sort Prop.
Combined Scheme eq_ind from veq_ind', ceq_ind'.
