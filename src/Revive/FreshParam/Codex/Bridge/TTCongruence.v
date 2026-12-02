(* Contextual equivalence of wrapped translations after plugging into any
   source program context. This is a congruence and composes equations
   established independently by the binary stack model. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate PLRules CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import TTOpen TTSound.

Section compatibility.
Context `{fplG Σ}.
Ltac relv := iApply (proj1 translated_fundamental); eassumption.
Ltac relc := iApply (proj2 translated_fundamental); eassumption.
Ltac ihc := match goal with IH : bi_emp_valid _ |- _ => iApply IH end.
Lemma translated_context Γ B M N : (⊢ qC false Γ (trc M) (trc N) B) →
  (∀ C Γ' B', PL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' →
     ⊢ qC false Γ' (trc (cplug C M)) (trc (cplug C N)) B') ∧
  (∀ C Γ' A', PL ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' →
     ⊢ qV false Γ' (trv (vplug C M)) (trv (vplug C N)) A').
Proof.
  intros HMN. apply (ctx_typed_ind PL Γ B); intros; try discriminate; cbn [cplug vplug trc trv].
  - exact HMN.
  - iApply q_force; ihc.
  - iApply q_lam; ihc.
  - iApply q_app; [ihc | relv].
  - iApply q_app; [relc | ihc].
  - iApply q_tr_tlamV; ihc.
  - iApply q_tr_tappV; ihc.
  - iApply q_tlamC; ihc.
  - iApply q_tappC; ihc.
  - iApply q_recB; [ihc | relc | relc].
  - iApply q_recB; [relv | ihc | relc].
  - iApply q_recB; [relv | relc | ihc].
  - iApply q_recPair; [ihc | relc].
  - iApply q_recPair; [relv | ihc].
  - iApply q_halt; ihc.
  - iApply q_fix; ihc.
  - iApply q_pair; [ihc | relv].
  - iApply q_pair; [relv | ihc].
  - iApply q_thunk; ihc.
Qed.
End compatibility.

(* Every context can close whatever free variables and abstract types it
   binds. At its *outer* interface we apply the actual boundary WG. *)
Definition wrapped_in_context Γ B M N := ∀ C Γ' B',
  PL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' →
  Forall (fun X => plV X = true) Γ' → plC B' = true →
  map trV Γ' ⊢FPL WG Γ' B' (trc (cplug C M)) ≅ WG Γ' B' (trc (cplug C N)) : trC B'.

Theorem fresh_contextual Γ B M N :
  Γ ⊢PLc M : B → Γ ⊢PLc N : B →
  (∀ Σ `{fplG Σ}, ⊢ qC false Γ (trc M) (trc N) B) →
  (∀ Σ `{fplG Σ}, ⊢ qC false Γ (trc N) (trc M) B) →
  wrapped_in_context Γ B M N.
Proof.
  intros HM HN H1 H2 C Γ' B' HC HG HB. apply wrapped_contextual; [done|done| | | |].
  - apply (proj1 (plug_typed _ _ _ _ HM) _ _ _ HC).
  - apply (proj1 (plug_typed _ _ _ _ HN) _ _ _ HC).
  - intros Σ HG'. apply (proj1 (translated_context _ _ _ _ (H1 Σ HG')) _ _ _ HC).
  - intros Σ HG'. apply (proj1 (translated_context _ _ _ _ (H2 Σ HG')) _ _ _ HC).
Qed.
Lemma wrapped_refl Γ B M : Γ ⊢PLc M : B → wrapped_in_context Γ B M M.
Proof.
  intros HM. apply fresh_contextual; try assumption; intros; iApply (proj2 translated_fundamental _ _ _ _ HM).
Qed.
Lemma wrapped_sym Γ B M N :
  wrapped_in_context Γ B M N → wrapped_in_context Γ B N M.
Proof. intros H C Γ' B' HC HG HB. apply ctx_equiv_sym, H; assumption. Qed.
Lemma wrapped_trans Γ B M N P :
  wrapped_in_context Γ B M N → wrapped_in_context Γ B N P → wrapped_in_context Γ B M P.
Proof.
  intros H1 H2 C Γ' B' HC HG HB. eapply ctx_equiv_trans; [apply H1|apply H2]; assumption.
Qed.
Lemma wrapped_cong Γ B M N C Γ' B' :
  wrapped_in_context Γ B M N → PL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' →
  wrapped_in_context Γ' B' (cplug C M) (cplug C N).
Proof.
  intros H HC D Γ'' B'' HD HG HB. rewrite <-(proj1 (plug_comp C M)), <-(proj1 (plug_comp C N)).
  apply H; [exact (proj1 (comp_typed _ _ _ _ _ _ HC) _ _ _ HD)|done|done].
Qed.
Lemma wrapped_hole Γ B M N :
  wrapped_in_context Γ B M N → Forall (fun X => plV X = true) Γ → plC B = true →
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
Proof. intros H HG HB. exact (H CHole _ _ (CT_Hole _ _ _) HG HB). Qed.

Print Assumptions fresh_contextual.
