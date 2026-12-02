(* Every derivation of the current PL calculus holds in the fresh-application
   model at every world. This includes the unrestricted conversion and
   fixpoint-induction rules and both heterogeneous universal types. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Kripke Require Export ParametricityRules ProgramRules.
Import ListNotations.

Section soundness.
Context (S : site) (HA : allocatable S).
Local Abbreviation I := (model S).
Local Abbreviation E := (extensional S HA).
Local Abbreviation J := (concrete_reindexing S).
Local Abbreviation T := (concrete_specialization S).

Theorem sound Γ Δ Φ φ : Γ ⨾ Δ ⨾ Φ ⊩ φ -> valid I Γ Δ Φ φ.
Proof.
 induction 1.
 - intros η w γ δ Hr HG HD HF. apply HF,H.
 - eapply (conversion I E J); eassumption.
 - apply implication_intro; assumption.
 - eapply implication_elim; eassumption.
 - apply (all_values_intro I J); assumption.
 - eapply (all_values_elim I E J); eassumption.
 - apply (all_logicals_intro I J); assumption.
 - eapply (all_logicals_elim I E J T); eassumption.
 - apply (all_vtypes_intro I E J T); assumption.
 - eapply (all_vtypes_elim I J T); eassumption.
 - apply (all_ctypes_intro I E J T); assumption.
 - eapply (all_ctypes_elim I J T); eassumption.
 - eapply (equality_reflexive I E); eassumption.
 - eapply (equality_substitute I E J); eassumption.
 - eapply beta_thunk; eassumption.
 - eapply beta_arrow; eassumption.
 - eapply beta_value_type; eassumption.
 - eapply beta_computation_type; eassumption.
 - apply (beta_boolean S HA Γ Δ Φ M N B true); assumption.
 - apply (beta_boolean S HA Γ Δ Φ M N B false); assumption.
 - eapply beta_pair; eassumption.
 - eapply beta_fixpoint; eassumption.
 - eapply eta_thunk; eassumption.
 - eapply eta_arrow; eassumption.
 - eapply eta_value_type; eassumption.
 - eapply eta_comp_type; eassumption.
 - eapply pair_surjective; eassumption.
 - eapply cong_argument; eassumption.
 - eapply cong_value_type; eassumption.
 - eapply cong_comp_type; eassumption.
 - eapply cong_boolean; eassumption.
 - eapply xi_arrow; eassumption.
 - eapply xi_value_type; eassumption.
 - eapply xi_comp_type; eassumption.
 - eapply xi_pair; eassumption.
 - eapply xi_fix; eassumption.
 - eapply error_arrow; eassumption.
 - eapply error_value_type; eassumption.
 - eapply error_comp_type; eassumption.
 - eapply boolean_induction; eassumption.
 - apply true_false.
 - eapply idext_value; eassumption.
 - eapply idext_comp; eassumption.
 - eapply adm_equality; eassumption.
 - eapply relation_fix; eassumption.
 - eapply computation_relation; eassumption.
Qed.

(* Different environment values may appear on the two sides. The right
   program's typing supplies its stability under an equal substitution. *)
Theorem open_computations Γ M N B : Γ ⊢PLc N:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
 forall η w γ γ', programs I η w Γ γ γ' ->
 eq_c S η B w (cc S η γ M) (cc S η γ' N).
Proof.
 intros TN D η w γ γ' HG. pose (δ := fun _ : nat=>@existT lsk (@carrier (order S)) KProp (@absurd (order S))).
 assert (G : programs I η w Γ γ γ).
 { intros i A K. pose proof (HG i A K) as H. destruct (value_per S A η w) as [Hs Ht].
   eapply Ht; [exact H|apply Hs,H]. }
 assert (H : forcing I η γ δ (PEqC B M N) w).
 { apply (sound _ _ _ _ D); [intros i u; reflexivity|exact G|intros [|i] τ K;discriminate|intros q []]. }
 eapply (ctrans S (SourceClosure.comp_object S η B) w); [apply (proj1 (eval_peqc S _ _ _ _ _ _ _) H)|
 exact (term_computation S HA Γ N B TN η w γ γ' HG)].
Qed.
End soundness.
Print Assumptions sound.
Print Assumptions open_computations.
