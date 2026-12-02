(* The predicates of PL respect the program equalities of the concrete
   fresh-application model, at every world of an allocatable site. *)
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Kripke Require Export SiteModel.

Section adapter.
Context (S : site).
Lemma program_bindings η w Γ γ δ : programs (model S) η w Γ γ δ ->
  bindings S Γ (diagonal S η) w γ δ.
Proof.
  intros H i A E. pose proof (H i A E) as Hxy. destruct (value_per S A η w) as [Hs Ht].
  split; [eapply Ht; [exact Hxy|apply Hs,Hxy]|split; [eapply Ht; [apply Hs,Hxy|exact Hxy]|exact Hxy]].
Qed.
Lemma term_value (HA : allocatable S) Γ V A : Γ ⊢PLv V : A -> forall η w γ δ, programs (model S) η w Γ γ δ ->
 eq_v S η A w (program_value S η γ V) (program_value S η δ V).
Proof. intros H η w γ δ HG.
 exact (proj1 (fundamental S HA) _ _ _ _ H (diagonal S η) w γ δ (lawful_diag S η) (program_bindings η w Γ γ δ HG)).
Qed.
Lemma term_computation (HA : allocatable S) Γ M B : Γ ⊢PLc M : B -> forall η w γ δ, programs (model S) η w Γ γ δ ->
 eq_c S η B w (cc S η γ M) (cc S η δ M).
Proof. intros H η w γ δ HG.
 exact (proj2 (fundamental S HA) _ _ _ _ H (diagonal S η) w γ δ (lawful_diag S η) (program_bindings η w Γ γ δ HG)).
Qed.
Definition extensional (HA : allocatable S) : extensional_basis (model S).
Proof.
  constructor.
  - intros η A x y w; apply (proj1 (value_per S A η w)).
  - intros η A x y z w; apply (proj2 (value_per S A η w)).
  - exact (term_value HA).
  - intros P η A x y w; apply (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (drop_sidev S η P)) w).
  - intros P η A x y w; apply (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (drop_sidec S η P)) w).
  - apply guarded_respects.
Defined.
End adapter.
Print Assumptions extensional.
