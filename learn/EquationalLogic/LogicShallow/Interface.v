From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Typing.
From EqTheory Require Import EqTheory.
Import ListNotations.

(* The logic of LogicDeep/ as an interface. A model is an instance of
   ParamLogic; a theorem is a proof generic over every instance.

   Quantifiers range over the instance's own domain, not over 𝓛 syntax
   (Decisions.md D7). The instance supplies semantic values Val and
   computations Comp, semantic value and computation types Ty and CTy,
   their equalities pEq and pEqC, and the operations that the relational
   interpretation (RelInterp.v) needs. 𝓛 syntax enters through the
   interpretations tyV, tyC of types and vI, cI of terms, under a type
   environment η and a value environment γ. Binders, substitution, typing
   of logical terms and β are Rocq's own. A sequent Φ ⊩ φ has a list of
   hypotheses, as in LogicDeep/LogicRules.v. *)

Class ParamLogic := {
  PROP : Type;
  entails : list PROP -> PROP -> Prop;

  pPure : Prop -> PROP;
  pImp : PROP -> PROP -> PROP;
  pAll : forall {T : Type}, (T -> PROP) -> PROP;

  (* ---- The semantic domain ---- *)
  Val : Type;
  Comp : Type;
  Ty : Type;
  CTy : Type;
  pEq : Ty -> Val -> Val -> PROP;
  pEqC : CTy -> Comp -> Comp -> PROP;

  (* Operations on the domain. tapp takes the type argument; a model may
     ignore it. *)
  vpair : Val -> Val -> Val;
  vinl : Val -> Val;
  vinr : Val -> Val;
  cforce : Val -> Comp;
  capp : Comp -> Val -> Comp;
  ctapp : Comp -> Ty -> Comp;
  cret : Val -> Comp;

  (* Interpretation of 𝓛 types and terms. *)
  tyV : (nat -> Ty) -> vty -> Ty;
  tyC : (nat -> Ty) -> cty -> CTy;
  vI : (nat -> Ty) -> (nat -> Val) -> vl -> Val;
  cI : (nat -> Ty) -> (nat -> Val) -> cm -> Comp;

  (* ---- Structural ---- *)
  l_hyp : forall Φ φ, In φ Φ -> entails Φ φ;
  l_weaken : forall Φ Φ' φ, incl Φ Φ' -> entails Φ φ -> entails Φ' φ;

  (* ---- Intuitionistic higher-order logic ---- *)
  l_imp_intro : forall Φ φ ψ, entails (φ :: Φ) ψ -> entails Φ (pImp φ ψ);
  l_imp_elim : forall Φ φ ψ, entails Φ (pImp φ ψ) -> entails Φ φ -> entails Φ ψ;
  l_all_intro : forall T Φ (P : T -> PROP),
      (forall x, entails Φ (P x)) -> entails Φ (pAll P);
  l_all_elim : forall T Φ (P : T -> PROP) x, entails Φ (pAll P) -> entails Φ (P x);
  l_pure_intro : forall Φ (Q : Prop), Q -> entails Φ (pPure Q);
  l_pure_elim : forall Φ (Q : Prop) ψ,
      entails Φ (pPure Q) -> (Q -> entails Φ ψ) -> entails Φ ψ;

  (* ---- Equality ---- *)
  l_eq_sym : forall Φ T v w, entails Φ (pEq T v w) -> entails Φ (pEq T w v);
  l_eq_trans : forall Φ T u v w,
      entails Φ (pEq T u v) -> entails Φ (pEq T v w) -> entails Φ (pEq T u w);
  l_eqC_sym : forall Φ T M N, entails Φ (pEqC T M N) -> entails Φ (pEqC T N M);
  l_eqC_trans : forall Φ T M N K,
      entails Φ (pEqC T M N) -> entails Φ (pEqC T N K) -> entails Φ (pEqC T M K);
  (* ret respects equality. *)
  l_ret_resp : forall Φ η A v w,
      entails Φ (pEq (tyV η A) v w) -> entails Φ (pEqC (tyC η (TF A)) (cret v) (cret w));

  (* ---- Types ---- *)
  ty_var : forall η i, tyV η (var_vty i) = η i;

  (* ---- Terms ---- *)
  (* The fundamental lemma: a typed value maps related environments to
     related values. *)
  l_fund : forall Φ Γ V A η γ γ',
      Γ ⊢v V : A ->
      (forall i B, nth_error Γ i = Some B -> entails Φ (pEq (tyV η B) (γ i) (γ' i))) ->
      entails Φ (pEq (tyV η A) (vI η γ V) (vI η γ' V));
  (* The equational theory. Computation equations enter through
     E_CongThunk (Derived.v). *)
  l_eq_ax : forall Φ Γ V W A η γ γ',
      Γ ⊢v V ≡ W : A ->
      (forall i B, nth_error Γ i = Some B -> entails Φ (pEq (tyV η B) (γ i) (γ' i))) ->
      entails Φ (pEq (tyV η A) (vI η γ V) (vI η γ' W));
  (* The interpretation commutes with the eliminators. *)
  cI_force : forall η γ V, cI η γ (Force V) = cforce (vI η γ V);
  cI_app : forall η γ M V, cI η γ (App M V) = capp (cI η γ M) (vI η γ V);
  cI_tapp : forall η γ M A, cI η γ (TAppV M A) = ctapp (cI η γ M) (tyV η A);
  cI_ret : forall η γ V, cI η γ (Ret V) = cret (vI η γ V)
}.

Arguments pAll {_ T} _.

Notation "Φ ⊩ φ" := (entails Φ φ) (at level 70).
Notation "φ ⇒ ψ" := (pImp φ ψ) (at level 55, right associativity).

(* γ and γ' are related at Γ under η. *)
Definition ctx_rel {L : ParamLogic} Φ (Γ : list vty) η (γ γ' : nat -> Val) : Prop :=
  forall i B, nth_error Γ i = Some B -> Φ ⊩ pEq (tyV η B) (γ i) (γ' i).
