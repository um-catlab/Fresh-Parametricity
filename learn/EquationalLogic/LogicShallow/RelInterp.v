From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Typing.
From LogicShallow Require Export Derived.
Import ListNotations.

(* The relational interpretation of types (notes §7.2), restricted to this
   fragment: Unit, ×, +, U, →, F, and ∀ over value types. It is a Rocq
   function by recursion on types, generic over the instance.

   Everything ranges over the instance's domain (Decisions.md D7). A
   relation environment gives each type variable X a left type, a right
   type and a relation between values. relV A ρ relates values of
   tyV (rL ρ) A and tyV (rR ρ) A; relC B ρ relates computations. *)

Section RelInterp.
Context {L : ParamLogic}.

Definition VRelP : Type := Val -> Val -> PROP.

Record renv := REnv {
  rL : nat -> Ty;
  rR : nat -> Ty;
  rRel : nat -> VRelP
}.

Definition rcons (Y Z : Ty) (R : VRelP) (ρ : renv) : renv :=
  REnv (scons Y (rL ρ)) (scons Z (rR ρ)) (scons R (rRel ρ)).

(* ∃ and ∀ over the values of a semantic type. *)
Definition pExIn (T : Ty) (P : Val -> PROP) : PROP := pEx (fun v => pAnd (pIn T v) (P v)).
Definition pAllIn (T : Ty) (P : Val -> PROP) : PROP := pAll (fun v => pIn T v ⇒ P v).

(* R respects equality at Y on the left and at Z on the right. *)
Definition RespRel (Y Z : Ty) (R : VRelP) : Prop :=
  (forall w, Resp Y (fun v => R v w)) /\ (forall v, Resp Z (fun w => R v w)).

Fixpoint relV (ρ : renv) (A : vty) {struct A} : VRelP :=
  match A with
  | var_vty i => rRel ρ i
  | TUnit => fun p q => pEq (tyV (rL ρ) TUnit) p q
  | TProd A1 A2 => fun p q =>
      pExIn (tyV (rL ρ) A1) (fun x1 => pExIn (tyV (rL ρ) A2) (fun x2 =>
      pExIn (tyV (rR ρ) A1) (fun y1 => pExIn (tyV (rR ρ) A2) (fun y2 =>
        pAnd (pEq (tyV (rL ρ) (TProd A1 A2)) p (vpair x1 x2))
        (pAnd (pEq (tyV (rR ρ) (TProd A1 A2)) q (vpair y1 y2))
        (pAnd (relV ρ A1 x1 y1) (relV ρ A2 x2 y2)))))))
  | TSum A1 A2 => fun p q =>
      pOr
        (pExIn (tyV (rL ρ) A1) (fun x => pExIn (tyV (rR ρ) A1) (fun y =>
           pAnd (pEq (tyV (rL ρ) (TSum A1 A2)) p (vinl x))
           (pAnd (pEq (tyV (rR ρ) (TSum A1 A2)) q (vinl y)) (relV ρ A1 x y)))))
        (pExIn (tyV (rL ρ) A2) (fun x => pExIn (tyV (rR ρ) A2) (fun y =>
           pAnd (pEq (tyV (rL ρ) (TSum A1 A2)) p (vinr x))
           (pAnd (pEq (tyV (rR ρ) (TSum A1 A2)) q (vinr y)) (relV ρ A2 x y)))))
  | TU B => fun f g => relC ρ B (cforce f) (cforce g)
  end
with relC (ρ : renv) (B : cty) {struct B} : Comp -> Comp -> PROP :=
  match B with
  | TArr A B => fun M N =>
      pAllIn (tyV (rL ρ) A) (fun v => pAllIn (tyV (rR ρ) A) (fun w =>
        relV ρ A v w ⇒ relC ρ B (capp M v) (capp N w)))
  | TAllV B => fun M N =>
      pAll (fun Y : Ty => pAll (fun Z : Ty => pAll (fun R : VRelP =>
        pPure (RespRel Y Z R) ⇒ relC (rcons Y Z R ρ) B (ctapp M Y) (ctapp N Z))))
  (* The language is total, so a computation of type F A returns. *)
  | TF A => fun M N =>
      pExIn (tyV (rL ρ) A) (fun v => pExIn (tyV (rR ρ) A) (fun w =>
        pAnd (pEqC (tyC (rL ρ) (TF A)) M (cret v))
        (pAnd (pEqC (tyC (rR ρ) (TF A)) N (cret w)) (relV ρ A v w))))
  end.

(* The identity environment at η: X ↦ (η X, η X, =_{η X}). *)
Definition idEnv (η : nat -> Ty) : renv := REnv η η (fun i => pEq (η i)).

(* ---- Rules for the value quantifiers ----------------------------- *)

Lemma l_exin_intro Φ T P v : Φ ⊩ pIn T v -> Φ ⊩ P v -> Φ ⊩ pExIn T P.
Proof. intros Hv H. apply (l_ex_intro _ _ v). apply l_and_intro; assumption. Qed.

Lemma l_exin_elim Φ T P χ :
  Φ ⊩ pExIn T P -> (forall v, P v :: pIn T v :: Φ ⊩ χ) -> Φ ⊩ χ.
Proof.
  intros H K. apply (l_ex_elim _ _ _ H). intro v.
  apply (l_cut _ (pIn T v)); [exact (l_and_elim1 _ _ _ (l_hyp0 _ _)) |].
  apply (l_cut _ (P v)); [exact (l_and_elim2 _ _ _ (l_weaken1 _ _ _ (l_hyp0 _ _))) |].
  apply (l_weaken (P v :: pIn T v :: Φ)); [| exact (K v)].
  intros x [<- | [<- | Hx]]; [left | right; left | right; right; right]; auto.
Qed.

Lemma l_allin_elim Φ T P v : Φ ⊩ pAllIn T P -> Φ ⊩ pIn T v -> Φ ⊩ P v.
Proof. intros H Hv. exact (l_imp_elim _ _ _ (l_all_elim _ _ _ v H) Hv). Qed.

End RelInterp.

(* ---- Identity extension ------------------------------------------ *)

Section IdExt.
Context {L : ParamLogic}.

(* An instance satisfies identity extension (notes §7.3) when the
   relational interpretation at the identity environment is equality. *)
Class ParamLogicIE : Prop := {
  l_idext : forall Φ η A v w, Φ ⊩ pIff (relV (idEnv η) A v w) (pEq (tyV η A) v w)
}.

End IdExt.
