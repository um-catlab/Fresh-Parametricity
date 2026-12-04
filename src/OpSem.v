(* Operational semantics of L and L_OSum, shared.
   A configuration ⟨Σ ∣ M⟩ pairs a computation with the types of the case names allocated
   so far; new allocates name |Σ|. Evaluation contexts are [·] V, [·][A], [·][B̲].
   Programs of type Obs halt with a boolean, raise ℧, or diverge.
   L programs never allocate. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.FreshParam Require Export Syntax.
Import ListNotations.

Reserved Notation "⟨ Σ ∣ M ⟩ ↦ ⟨ Σ' ∣ M' ⟩" (at level 70, Σ at level 0, Σ' at level 0).

Inductive step : list vty -> cm -> list vty -> cm -> Prop :=
| S_Force Σ M :         ⟨Σ ∣ Force (VThunk M)⟩ ↦ ⟨Σ ∣ M⟩
| S_Beta Σ A M V :      ⟨Σ ∣ App (Lam A M) V⟩ ↦ ⟨Σ ∣ vsubst1 M V⟩
| S_BetaV Σ M A :       ⟨Σ ∣ TAppV (TLamV M) A⟩ ↦ ⟨Σ ∣ tsubstV M A⟩
| S_BetaC Σ M B :       ⟨Σ ∣ TAppC (TLamC M) B⟩ ↦ ⟨Σ ∣ tsubstC M B⟩
| S_RecTrue Σ M N :     ⟨Σ ∣ RecB VTru M N⟩ ↦ ⟨Σ ∣ M⟩
| S_RecFalse Σ M N :    ⟨Σ ∣ RecB VFls M N⟩ ↦ ⟨Σ ∣ N⟩
| S_RecProd Σ V W M :   ⟨Σ ∣ RecProd (VPair V W) M⟩ ↦ ⟨Σ ∣ vsubst2 M V W⟩
| S_Fix Σ B M :         ⟨Σ ∣ Fix B M⟩ ↦ ⟨Σ ∣ vsubst1 M (VThunk (Fix B M))⟩
| S_New Σ A M :         ⟨Σ ∣ New A M⟩ ↦ ⟨(Σ ++ [A]) ∣ vsubst1 M (VCase (length Σ))⟩
| S_Match Σ n V M N :   ⟨Σ ∣ RecOSum (VCase n) (VInj (VCase n) V) M N⟩ ↦ ⟨Σ ∣ vsubst1 M V⟩
| S_NoMatch Σ n m V M N :
    n <> m ->           ⟨Σ ∣ RecOSum (VCase n) (VInj (VCase m) V) M N⟩ ↦ ⟨Σ ∣ N⟩
| S_App Σ Σ' M M' V :   ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ ∣ App M V⟩ ↦ ⟨Σ' ∣ App M' V⟩
| S_AppV Σ Σ' M M' A :  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ ∣ TAppV M A⟩ ↦ ⟨Σ' ∣ TAppV M' A⟩
| S_AppC Σ Σ' M M' B :  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ ∣ TAppC M B⟩ ↦ ⟨Σ' ∣ TAppC M' B⟩
| S_ErrApp Σ V :        ⟨Σ ∣ App Err V⟩ ↦ ⟨Σ ∣ Err⟩
| S_ErrAppV Σ A :       ⟨Σ ∣ TAppV Err A⟩ ↦ ⟨Σ ∣ Err⟩
| S_ErrAppC Σ B :       ⟨Σ ∣ TAppC Err B⟩ ↦ ⟨Σ ∣ Err⟩
| S_Unpack Σ A0 B A A' V M :
                        ⟨Σ ∣ Unpack A0 B (VPack A A' V) M⟩ ↦ ⟨Σ ∣ unpack_subst M A' V⟩
where "⟨ Σ ∣ M ⟩ ↦ ⟨ Σ' ∣ M' ⟩" := (step Σ M Σ' M').

Reserved Notation "⟨ Σ ∣ M ⟩ ↦* ⟨ Σ' ∣ M' ⟩" (at level 70, Σ at level 0, Σ' at level 0).

Inductive steps : list vty -> cm -> list vty -> cm -> Prop :=
| St_refl Σ M : ⟨Σ ∣ M⟩ ↦* ⟨Σ ∣ M⟩
| St_step Σ M Σ' M' Σ'' M'' :
    ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ' ∣ M'⟩ ↦* ⟨Σ'' ∣ M''⟩ -> ⟨Σ ∣ M⟩ ↦* ⟨Σ'' ∣ M''⟩
where "⟨ Σ ∣ M ⟩ ↦* ⟨ Σ' ∣ M' ⟩" := (steps Σ M Σ' M').

(* outcomes of a closed program, started with nothing allocated *)
Definition halts (M : cm) (b : vl) : Prop := exists Σ, ⟨[] ∣ M⟩ ↦* ⟨Σ ∣ Halt b⟩.
Definition errs (M : cm) : Prop := exists Σ, ⟨[] ∣ M⟩ ↦* ⟨Σ ∣ Err⟩.
Definition diverges (M : cm) : Prop :=
  forall Σ M', ⟨[] ∣ M⟩ ↦* ⟨Σ ∣ M'⟩ -> exists Σ'' M'', ⟨Σ ∣ M'⟩ ↦ ⟨Σ'' ∣ M''⟩.
