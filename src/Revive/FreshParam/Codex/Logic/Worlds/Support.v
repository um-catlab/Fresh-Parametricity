(* Substitution into typed syntax needs support only at the free variables of
   the typing context. The substitution may assign unrelated names elsewhere. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing.
Import ListNotations.

Definition bounded L (Γ : list vty) γ := forall i, i < length Γ -> supported_v L (γ i).
Lemma bounded_vl L Γ A γ : bounded L Γ γ -> bounded L (A::Γ) (up_vl_vl γ).
Proof.
 intros H [|i] Hi f F; [reflexivity|]. unfold up_vl_vl,funcomp; cbn.
 rewrite (proj1 (atoms_ren f)),H; [reflexivity|cbn in Hi; lia|exact F].
Qed.
Lemma bounded_tv L Γ γ : bounded L Γ γ -> bounded L (shiftV Γ) (up_vty_vl γ).
Proof. intros H i Hi f F. unfold up_vty_vl,funcomp. rewrite (proj1 (atoms_ren f)), H; [reflexivity|unfold shiftV in Hi; rewrite length_map in Hi; exact Hi|exact F]. Qed.
Lemma bounded_tc L Γ γ : bounded L Γ γ -> bounded L (shiftC Γ) (up_cty_vl γ).
Proof. intros H i Hi f F. unfold up_cty_vl,funcomp. rewrite (proj1 (atoms_ren f)), H; [reflexivity|unfold shiftC in Hi; rewrite length_map in Hi; exact Hi|exact F]. Qed.

Lemma fpl_support :
 (forall Σ Γ v A, FPL ∣ Σ ∣ Γ ⊢v v : A -> forall L tv tc γ, length Σ <= length L -> bounded L Γ γ ->
    supported_v L (subst_vl tv tc γ v)) /\
 (forall Σ Γ m B, FPL ∣ Σ ∣ Γ ⊢c m : B -> forall L tv tc γ, length Σ <= length L -> bounded L Γ γ ->
    supported_c L (subst_cm tv tc γ m)).
Proof.
 apply typed_ind; intros until γ; intros Hlen Hγ f F; cbn.
 all: try solve [reflexivity].
 all: try solve [eapply Hγ; [apply nth_error_Some; congruence|exact F]].
 all: try solve [f_equal; apply F; assert (n < length Σ) by (apply nth_error_Some;congruence); lia].
 all: f_equal; first [eapply (H L) | eapply (H0 L) | eapply (H1 L) | eapply (H2 L) | eapply (H3 L) | apply F];
     eauto using bounded_vl,bounded_tv,bounded_tc;
     try (unfold shiftV, shiftC; rewrite length_map; exact Hlen).
Qed.

Lemma no_source_names :
 (forall Σ Γ v A, PL ∣ Σ ∣ Γ ⊢v v : A -> Γ ⊢PLv v : A) /\
 (forall Σ Γ m B, PL ∣ Σ ∣ Γ ⊢c m : B -> Γ ⊢PLc m : B).
Proof. apply typed_ind; intros; try discriminate; econstructor; eassumption. Qed.
Lemma bounded_map L Γ γ : bounded L Γ γ -> bounded L (map trV Γ) γ.
Proof. intros H i Hi. apply H; rewrite length_map in Hi; assumption. Qed.
Lemma source_support_v Σ Γ v A L tv tc γ : PL ∣ Σ ∣ Γ ⊢v v : A -> bounded L Γ γ ->
 supported_v L (subst_vl tv tc γ (trv v)).
Proof. intros T H. eapply (proj1 fpl_support); [apply (proj1 tr_typed), (proj1 no_source_names _ _ _ _ T)|cbn;lia|apply bounded_map,H]. Qed.
Lemma source_support_c Σ Γ m B L tv tc γ : PL ∣ Σ ∣ Γ ⊢c m : B -> bounded L Γ γ ->
 supported_c L (subst_cm tv tc γ (trc m)).
Proof. intros T H. eapply (proj2 fpl_support); [apply (proj2 tr_typed), (proj2 no_source_names _ _ _ _ T)|cbn;lia|apply bounded_map,H]. Qed.
