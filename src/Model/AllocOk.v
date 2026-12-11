(* What the model asks of a name library (Compile.v): its alloc is a closed realizer in the
   PER of Alloc. A library is good for the heap Σ when, besides, the realizer of each
   run-time case name σₙ is closed and in the PER of Dict ⦇Σ(n)⦈. Programs start from the
   empty heap, so only alloc matters to them (LogicOSum.v); the run-time names matter in
   Replay's intermediate states.
   Also here: a closed realizer of a type is semantically typed in any context, and running
   a computation of type F A with a continuation, M [B̲] K, is compatible. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToL.
From Revive.FreshParam.Model Require Export Compile Fundamental.
Import ListNotations.

(* a realizer with no free variables *)
Definition closed_uv (v : uv) : Prop := forall σ, subst_uv σ v = v.

Lemma closed_ren a ξ : closed_uv a -> ren_uv ξ a = a.
Proof. intros H. rewrite rinstInst'_uv. apply H. Qed.

(* alloc is closed and lies in the PER of Alloc *)
Definition alloc_ok (a : uv) : Prop := closed_uv a /\ forall ρ, wf ρ -> ⟦ Alloc ⟧ᵛ ρ a a.

Definition lib_ok (l : lib) (Σ : list vty) : Prop :=
  alloc_ok (lalloc l) /\
  forall n A, nth_error Σ n = Some A ->
    closed_uv (lcase l n) /\ forall ρ, wf ρ -> ⟦ Dict ⦇A⦈ᵛ ⟧ᵛ ρ (lcase l n) (lcase l n).

Lemma models_closed Γ v A : closed_uv v -> (forall ρ, wf ρ -> ⟦ A ⟧ᵛ ρ v v) -> Γ ⊨v v : A.
Proof. intros Hc H ρ γ γ' Hρ _. rewrite !Hc. apply H, Hρ. Qed.

(* running a computation of type F A with a continuation:  M [B̲] K *)
Lemma compat_bind Γ M M' K K' A B :
  Γ ⊨c M ≈ M' : FTy A -> Γ ⊨v K ≈ K' : TU (TArr A B) -> Γ ⊨c UApp M K ≈ UApp M' K' : B.
Proof.
  intros HM HK. pose proof (compat_tappC _ _ _ _ B HM) as H. rewrite FTy_inst in H.
  exact (compat_app _ _ _ _ _ _ _ H HK).
Qed.
