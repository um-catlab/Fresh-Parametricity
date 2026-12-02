(* Every observer at a wrapped interface agrees on exactly those first-order
   observations reached before any dynamic name match, even if one run
   would execute a match and the other would not. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy CtxEquiv Translate.
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam.Codex.Bridge Require Import Adapters Literal.
From Revive.FreshParam.Codex.Operational.NoMatch Require Export Shape.
Import ListNotations.

Lemma fixed_boundary s d B G M : G ⊢PLc M:B ->
 fixedC (cplug (boundary_context s d B) M).
Proof.
 intros HM. cbn. apply rapp;[apply rlam,(proj2 adapt_fixed),rforce,rvar|apply rthunk].
 exact (proj2 (source_rel native) _ _ _ _ HM).
Qed.

Theorem wrapped_zero_contextual B M N : plC B=true ->
 [] ⊢PL M ≅ N:B -> zero_equiv [] (trC B) (WG [] B (trc M)) (WG [] B (trc N)).
Proof.
 intros HB E. destruct E as [HM [HN EQ]].
 pose proof (literal_zero [] _ _ _ (Forall_nil _) HB (conj HM (conj HN EQ))) as HL.
 pose proof (zero_cong _ _ _ _ HL _ _ _ (boundary_typed false true [] B HB)) as HC.
 pose proof (native_zero _ _ _ _ (fixed_boundary false true _ _ _ HM) (translated_fixed _ _ _ HM)
  (wrapped_is_boundary _ _ HM HB)) as EM.
 pose proof (native_zero _ _ _ _ (fixed_boundary false true _ _ _ HN) (translated_fixed _ _ _ HN)
  (wrapped_is_boundary _ _ HN HB)) as EN.
 intros C T o;rewrite <-(EM C T o), <-(EN C T o). apply HC,T.
Qed.
Corollary wrapped_zero B M N : [] ⊢PLc M:B -> [] ⊢PLc N:B -> plC B=true ->
 [] ⨾ [] ⨾ [] ⊩ PEqC B M N ->
 zero_equiv [] (trC B) (WG [] B (trc M)) (WG [] B (trc N)).
Proof. intros HM HN HB E. apply wrapped_zero_contextual;[assumption|apply adequacy;assumption]. Qed.
Print Assumptions wrapped_zero.
