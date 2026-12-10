From Stdlib Require Import List.
Require Import core unscoped Typing.

(* The equational theory of 𝓛.

     Γ ⊢v V ≡ W : A        Γ ⊢c M ≡ N : B

   The rules follow the paper's object-language rules (β, η, congruence),
   restricted to this fragment: no Bool, fix, error, ∀ over computation
   types, or Obs. The fragment has F and binary sums, so we add their β
   and η laws. We also add Levy's commuting conversions for bind
   (associativity, and moving bind under λ and Λ).

   Each axiom types the pieces of its left-hand side. That both sides are
   well typed is a lemma, not a premise. *)

Reserved Notation "Γ ⊢v V ≡ W : A"
  (at level 70, V at next level, W at next level).
Reserved Notation "Γ ⊢c M ≡ N : B"
  (at level 70, M at next level, N at next level).

(* Substitutions and renamings used by the rules. *)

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

Inductive veq : list vty -> vl -> vl -> vty -> Prop :=
(* Equivalence *)
| E_ReflV Γ V A :
    Γ ⊢v V : A ->
    Γ ⊢v V ≡ V : A
| E_SymV Γ V W A :
    Γ ⊢v V ≡ W : A ->
    Γ ⊢v W ≡ V : A
| E_TransV Γ U V W A :
    Γ ⊢v U ≡ V : A ->
    Γ ⊢v V ≡ W : A ->
    Γ ⊢v U ≡ W : A
(* Congruence *)
| E_CongPair Γ V V' W W' A A' :
    Γ ⊢v V ≡ V' : A ->
    Γ ⊢v W ≡ W' : A' ->
    Γ ⊢v VPair V W ≡ VPair V' W' : TProd A A'
| E_CongThunk Γ M N B :
    Γ ⊢c M ≡ N : B ->
    Γ ⊢v VThunk M ≡ VThunk N : TU B
| E_CongInl Γ V W A A' :
    Γ ⊢v V ≡ W : A ->
    Γ ⊢v VInl V ≡ VInl W : TSum A A'
| E_CongInr Γ V W A A' :
    Γ ⊢v V ≡ W : A' ->
    Γ ⊢v VInr V ≡ VInr W : TSum A A'
(* η *)
| E_EtaU Γ V B :
    Γ ⊢v V : TU B ->
    Γ ⊢v VThunk (Force V) ≡ V : TU B
| E_EtaUnit Γ V :
    Γ ⊢v V : TUnit ->
    Γ ⊢v V ≡ VUnit : TUnit

with ceq : list vty -> cm -> cm -> cty -> Prop :=
(* Equivalence *)
| E_ReflC Γ M B :
    Γ ⊢c M : B ->
    Γ ⊢c M ≡ M : B
| E_SymC Γ M N B :
    Γ ⊢c M ≡ N : B ->
    Γ ⊢c N ≡ M : B
| E_TransC Γ L M N B :
    Γ ⊢c L ≡ M : B ->
    Γ ⊢c M ≡ N : B ->
    Γ ⊢c L ≡ N : B
(* Congruence *)
| E_CongForce Γ V W B :
    Γ ⊢v V ≡ W : TU B ->
    Γ ⊢c Force V ≡ Force W : B
| E_CongLam Γ A M N B :
    A :: Γ ⊢c M ≡ N : B ->
    Γ ⊢c Lam A M ≡ Lam A N : TArr A B
| E_CongApp Γ M N V W A B :
    Γ ⊢c M ≡ N : TArr A B ->
    Γ ⊢v V ≡ W : A ->
    Γ ⊢c App M V ≡ App N W : B
| E_CongTLamV Γ M N B :
    map (ren_vty shift) Γ ⊢c M ≡ N : B ->
    Γ ⊢c TLamV M ≡ TLamV N : TAllV B
| E_CongTAppV Γ M N B A :
    Γ ⊢c M ≡ N : TAllV B ->
    Γ ⊢c TAppV M A ≡ TAppV N A : subst_cty (scons A var_vty) B
| E_CongRet Γ V W A :
    Γ ⊢v V ≡ W : A ->
    Γ ⊢c Ret V ≡ Ret W : TF A
| E_CongBind Γ M M' N N' A B :
    Γ ⊢c M ≡ M' : TF A ->
    A :: Γ ⊢c N ≡ N' : B ->
    Γ ⊢c Bind M N ≡ Bind M' N' : B
| E_CongRecProd Γ V W M N A A' B :
    Γ ⊢v V ≡ W : TProd A A' ->
    A' :: A :: Γ ⊢c M ≡ N : B ->
    Γ ⊢c RecProd V M ≡ RecProd W N : B
| E_CongCase Γ V W M M' N N' A A' B :
    Γ ⊢v V ≡ W : TSum A A' ->
    A :: Γ ⊢c M ≡ M' : B ->
    A' :: Γ ⊢c N ≡ N' : B ->
    Γ ⊢c Case V M N ≡ Case W M' N' : B
(* β *)
| E_BetaU Γ M B :
    Γ ⊢c M : B ->
    Γ ⊢c Force (VThunk M) ≡ M : B
| E_BetaLam Γ A M V B :
    A :: Γ ⊢c M : B ->
    Γ ⊢v V : A ->
    Γ ⊢c App (Lam A M) V ≡ inst1 V M : B
| E_BetaTV Γ M B A :
    map (ren_vty shift) Γ ⊢c M : B ->
    Γ ⊢c TAppV (TLamV M) A ≡ instT A M : subst_cty (scons A var_vty) B
| E_BetaF Γ V N A B :
    Γ ⊢v V : A ->
    A :: Γ ⊢c N : B ->
    Γ ⊢c Bind (Ret V) N ≡ inst1 V N : B
| E_BetaProd Γ V W M A A' B :
    Γ ⊢v V : A ->
    Γ ⊢v W : A' ->
    A' :: A :: Γ ⊢c M : B ->
    Γ ⊢c RecProd (VPair V W) M ≡ inst2 V W M : B
| E_BetaInl Γ V M N A A' B :
    Γ ⊢v V : A ->
    A :: Γ ⊢c M : B ->
    A' :: Γ ⊢c N : B ->
    Γ ⊢c Case (VInl V) M N ≡ inst1 V M : B
| E_BetaInr Γ V M N A A' B :
    Γ ⊢v V : A' ->
    A :: Γ ⊢c M : B ->
    A' :: Γ ⊢c N : B ->
    Γ ⊢c Case (VInr V) M N ≡ inst1 V N : B
(* η *)
| E_EtaArr Γ M A B :
    Γ ⊢c M : TArr A B ->
    Γ ⊢c M ≡ Lam A (App (wkV M) (var_vl 0)) : TArr A B
| E_EtaTV Γ M B :
    Γ ⊢c M : TAllV B ->
    Γ ⊢c M ≡ TLamV (TAppV (wkT M) (var_vty 0)) : TAllV B
| E_EtaF Γ M A :
    Γ ⊢c M : TF A ->
    Γ ⊢c M ≡ Bind M (Ret (var_vl 0)) : TF A
| E_EtaProd Γ V M A A' B :
    Γ ⊢v V : TProd A A' ->
    TProd A A' :: Γ ⊢c M : B ->
    Γ ⊢c RecProd V (subst_cm var_vty pair_sub M) ≡ inst1 V M : B
| E_EtaSum Γ V M A A' B :
    Γ ⊢v V : TSum A A' ->
    TSum A A' :: Γ ⊢c M : B ->
    Γ ⊢c Case V (subst_cm var_vty (inj_sub VInl) M) (subst_cm var_vty (inj_sub VInr) M)
       ≡ inst1 V M : B
(* Commuting conversions for bind *)
| E_BindAssoc Γ M N K A A' B :
    Γ ⊢c M : TF A ->
    A :: Γ ⊢c N : TF A' ->
    A' :: Γ ⊢c K : B ->
    Γ ⊢c Bind (Bind M N) K
       ≡ Bind M (Bind N (ren_cm id (upRen_vl_vl shift) K)) : B
| E_BindLam Γ M N A A' B :
    Γ ⊢c M : TF A ->
    A' :: A :: Γ ⊢c N : B ->
    Γ ⊢c Bind M (Lam A' N)
       ≡ Lam A' (Bind (wkV M) (ren_cm id swap01 N)) : TArr A' B
| E_BindTLamV Γ M N A B :
    Γ ⊢c M : TF A ->
    map (ren_vty shift) (A :: Γ) ⊢c N : B ->
    Γ ⊢c Bind M (TLamV N) ≡ TLamV (Bind (wkT M) N) : TAllV B

where "Γ ⊢v V ≡ W : A" := (veq Γ V W A)
  and "Γ ⊢c M ≡ N : B" := (ceq Γ M N B).

Scheme veq_mut := Induction for veq Sort Prop
with   ceq_mut := Induction for ceq Sort Prop.
Combined Scheme eq_mut from veq_mut, ceq_mut.
