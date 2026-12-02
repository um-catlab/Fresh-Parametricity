(* At a closed source observation, the target stack relation is complete for
   equality of source outcomes. This lets a source observation proof discharge
   a method obligation inside the target existential abstraction theorem. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy PLRules Translate CtxEquiv.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Logic Require Import Marked.
From Revive.FreshParam.Codex.Bridge Require Import Observation TTCompat TTOpen WrapperSubst.
Import ListNotations.

Lemma ground_witness_change M N ζ ξ S x : [] ⊢PLc M : TObs -> [] ⊢PLc N : TObs ->
  same_outcome M N -> witnesses S (comp ζ (trc M)) x -> witnesses S (comp ξ (trc N)) x.
Proof.
  intros HM HN [Hb He] (S' & y & Hy & Hxy).
  destruct Hxy as [[-> ->]|(b & -> & -> & Hbool)].
  - assert (ground_outcome S (comp ζ (trc M)) None) as Hm by (exists S'; exact Hy).
    apply (proj1 (translated_ground_outcome _ _ _ _ S None HM)) in Hm.
    apply (proj1 He) in Hm. apply (proj2 (translated_ground_outcome _ (tv ξ) (WrapperSubst.tc ξ) (val ξ) S None HN)) in Hm.
    destruct Hm as (K & Hk). exists K,TVErr. split; [exact Hk|by left].
  - assert (ground_outcome S (comp ζ (trc M)) (Some b)) as Hm by (exists S'; exact Hy).
    apply (proj1 (translated_ground_outcome _ _ _ _ S (Some b) HM)) in Hm.
    apply (proj1 (Hb b)) in Hm. apply (proj2 (translated_ground_outcome _ (tv ξ) (WrapperSubst.tc ξ) (val ξ) S (Some b) HN)) in Hm.
    destruct Hm as (K & Hk). exists K,(TVHalt b). split; [exact Hk|right;exists b;auto].
Qed.

Lemma observation_suffix S m L n K z : ⟨S ∣ m⟩ ↦* ⟨L ∣ n⟩ ->
  ⟨S ∣ m⟩ ↦* ⟨K ∣ z⟩ -> terminal z -> ⟨L ∣ n⟩ ↦* ⟨K ∣ z⟩.
Proof.
  intros H1 H2 Hz. destruct (to_path _ _ _ _ H1) as [i Hi], (to_path _ _ _ _ H2) as [j Hj].
  destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hj Hz) as [k [_ Hk]]. exact (from_path _ _ _ _ _ Hk).
Qed.
Lemma runs_agree m n : ⟨[] ∣ m⟩ ↦* ⟨[] ∣ n⟩ -> same_outcome m n.
Proof.
  intro H. split; [intro b|]; split; intros [K Hk]; exists K.
  all: first [eapply observation_suffix; [exact H|exact Hk|constructor] | eapply steps_trans; eassumption].
Qed.
Lemma compare_after m n m' n' : same_outcome m n ->
  ⟨[] ∣ m⟩ ↦* ⟨[] ∣ m'⟩ -> ⟨[] ∣ n⟩ ↦* ⟨[] ∣ n'⟩ -> same_outcome m' n'.
Proof.
  intros [Hb He] Hl Hr. destruct (runs_agree _ _ Hl) as [Bl El], (runs_agree _ _ Hr) as [Br Er].
  split; [intro b; rewrite <- Bl, <- Br; apply Hb|now rewrite <- El, <- Er].
Qed.

Section stack_relation.
Context `{fplG Σ}.
Lemma ground_related M N δ ζ ξ : [] ⊢PLc M : TObs -> [] ⊢PLc N : TObs ->
  same_outcome M N -> ⊢ tC false TObs δ (comp ζ (trc M)) (comp ξ (trc N)).
Proof.
  intros HM HN Hobs. iPoseProof (proj2 translated_fundamental _ _ _ _ HM) as "#H".
  iSpecialize ("H" $! δ ζ ξ with "[]").
  { iIntros "!>" ([|i] A Hi); discriminate. }
  iIntros "!>" (s t) "%E". injection E as -> ->. cbn [run].
  iSpecialize ("H" $! [] [] with "[]"); [done|].
  iIntros (ρ σ Hbound) "Hs". iApply (wp_wand with "[Hs]").
  { iApply ("H" with "[%] Hs"). exact Hbound. }
  iIntros (x) "%Hx". iPureIntro. exact (ground_witness_change M N ξ ξ σ x HM HN Hobs Hx).
Qed.
End stack_relation.
Print Assumptions ground_related.
