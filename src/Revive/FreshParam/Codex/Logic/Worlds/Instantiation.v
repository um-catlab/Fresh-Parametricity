(* A quantified type can be specialized to any interpreted PL type in the
   current world. Outside that world its relation is unconstrained. This
   realizes local saturation and closure as global quantifier witnesses. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Export Substitution ProgramLaws.

Section instantiation.
Context (G : geometry).
Implicit Types (e : valuation G) (w : binary G).
Definition local {X} w (S : relation X) : binary_rel G X := fun u x y => u = w -> S x y.
Lemma local_at {X} w (S : relation X) : equivalent (local w S w) S.
Proof. intros x y; unfold local; tauto. Qed.
Definition vr_at A e w := local w (value G A e w).
Definition cr_at B e w := local w (computation G B e w).

Lemma inst_v_sat A e w : valid_at G e w ->
  vsat G (object_v G (left_a G e) A) (object_v G (right_a G e) A) (vr_at A e w).
Proof.
  intros H u. destruct (proj1 (interpret_saturation G) A e w H) as [Hl Hr].
  split; intros x y z Hxy Hyz ->; [eapply Hl | eapply Hr]; eauto; apply Hxy || apply Hyz; reflexivity.
Qed.
Lemma inst_c_sat B e w : valid_at G e w ->
  csat G (object_c G (left_a G e) B) (object_c G (right_a G e) B) (cr_at B e w).
Proof.
  intros H u. destruct (proj2 (interpret_saturation G) B e w H) as [Hl Hr].
  split; intros x y z Hxy Hyz ->; [eapply Hl | eapply Hr]; eauto; apply Hxy || apply Hyz; reflexivity.
Qed.
Lemma inst_c_closed B e w : domains_closed_at G e w ->
  cclosed G (object_c G (left_a G e) B) (object_c G (right_a G e) B) (cr_at B e w).
Proof.
  intros H u m n Hm Hn HR ->. apply (proj2 (computation_closure G B) e w H); try assumption.
  intros s t Hs Ht [HP [HQ Hst]]. apply HR; try assumption.
  split; [exact HP | split; [exact HQ |]]. intros x y Hxy. apply Hst,Hxy,eq_refl.
Qed.

Definition specialize_v e w A := bind_v G (object_v G (left_a G e) A) (object_v G (right_a G e) A) (vr_at A e w) e.
Definition specialize_c e w B := bind_c G (object_c G (left_a G e) B) (object_c G (right_a G e) B) (cr_at B e w) e.
Lemma sub_at_v e w A : sub_match G (scons A var_vty) var_cty e (specialize_v e w A) w.
Proof.
  split; [|split; [|split]].
  1,2: split; [intros [|i] x y; [reflexivity|] | intros i x y]; unfold unary_v, unary_c; cbn; rewrite id_src; reflexivity.
  - intros [|i] x y; [symmetry; apply local_at | reflexivity].
  - intros i x y; reflexivity.
Qed.
Lemma sub_at_c e w B : sub_match G var_vty (scons B var_cty) e (specialize_c e w B) w.
Proof.
  split; [|split; [|split]].
  1,2: split; [intros i x y | intros [|i] x y; [reflexivity|]]; unfold unary_v, unary_c; cbn; rewrite id_src; reflexivity.
  - intros i x y; reflexivity.
  - intros [|i] x y; [symmetry; apply local_at | reflexivity].
Qed.
Theorem vinst_sem B A e w m n :
  computation G (vinst B A) e w m n <-> computation G B (specialize_v e w A) w m n.
Proof. apply (proj2 (interpret_sub G) B _ _ _ _ _ (sub_at_v e w A)). Qed.
Theorem cinst_sem B A e w m n :
  computation G (cinst B A) e w m n <-> computation G B (specialize_c e w A) w m n.
Proof. apply (proj2 (interpret_sub G) B _ _ _ _ _ (sub_at_c e w A)). Qed.
End instantiation.

Print Assumptions vinst_sem.
Print Assumptions cinst_sem.
