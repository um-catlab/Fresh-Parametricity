(* Contextual equivalence in L_OSum from a logic proof, using the name library built in
   Replay/. The library's alloc, its PER proof, reflection and completeness are all proved,
   so Print Assumptions logic_ctx_equiv is closed. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToL CtxEquiv.
From Revive.FreshParam.TODO Require Export Library.
From Revive.FreshParam.TODO.Replay Require Import Instance.
Import ListNotations.

Definition the_library : library := replay_library.

(* the end result: a logic proof of M = N gives contextual equivalence in L_OSum *)
Corollary logic_ctx_equiv Γ M N B :
  Forall (fun A => A ∈ᵛ L) Γ -> Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
  Γ ⨾ [] ⨾ [] ⊩ M =ᶜ[B] N -> Γ ⊢L_OSum M ≅ N : B.
Proof. exact (deriv_ctx_equiv the_library Γ M N B). Qed.
