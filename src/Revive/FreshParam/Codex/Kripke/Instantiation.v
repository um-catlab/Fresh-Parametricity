(* Renaming and instantiation for the logical and program quantifiers.
   Type arguments choose their ordinary semantic object, including the
   runtime type passed to a freshly instantiated target program. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Kripke Require Export Kinds.
Import ListNotations.

Section instantiation.
Context {F : frame} (I : basis F) (J : reindexing I).
Local Notation car := (@carrier F).
Local Notation equal := (@same F).
Local Notation ctx := (environment I).
Local Notation ty := (types I).
Local Notation va := (vals I).
Local Notation lg := (logs I).
Local Notation ev := (eval I).

Definition revar a b c d := Sub (funcomp var_vty a) (funcomp var_cty b) (funcomp var_vl c) (funcomp var_ltm d).
Lemma rename e a b c d l r :
  matching I J (funcomp var_vty a) (funcomp var_cty b) (ty l) (ty r) ->
  (forall i, va l (c i) = va r i) -> (forall i, aligned (lg l (d i)) (lg r i)) ->
  forall t, equal t (ev l (ren_ltm a b c d e) t) (ev r e t).
Proof.
  intros HM HV HL t. rewrite rinstInst'_ltm. apply (substitution_semantics I e (revar a b c d) l r).
  apply (variable_comparison I J). split; [split; [exact HM|]|].
  - intro i. change (meaning I (ty l) (va l) (var_vl (c i)) = va r i). rewrite (var_program I J). apply HV.
  - intro i. exists (d i). split; [reflexivity|apply HL].
Qed.
Record type_specialization := Specializes {
  shift_value : forall η P, matching I J (funcomp var_vty shift) (funcomp var_cty id) (add_value I P η) η;
  shift_comp : forall η P, matching I J (funcomp var_vty id) (funcomp var_cty shift) (add_comp I P η) η;
  instance_value : forall η A, plV A = true -> exists P, matching I J (scons A var_vty) var_cty η (add_value I P η);
  instance_comp : forall η B, plC B = true -> exists P, matching I J var_vty (scons B var_cty) η (add_comp I P η)
}.
Context (T : type_specialization).
Lemma eval_weak_x e z x t : regular (lg z) ->
  equal t (ev (at_value I z x) (lift_vl e) t) (ev z e t).
Proof. intro H. apply rename; [apply ident|reflexivity|intro;apply aligned_refl,H]. Qed.
Lemma eval_weak_l e z k x t : regular (lg z) ->
  equal t (ev (at_logical I z k x) (lift_ltm e) t) (ev z e t).
Proof. intro H. apply rename; [apply ident|reflexivity|intro i;exact (aligned_refl _ i H)]. Qed.
Lemma eval_weak_V e z P t : regular (lg z) ->
  equal t (ev (at_V I z P) (lift_vty e) t) (ev z e t).
Proof. intro H. apply rename; [apply shift_value,T|reflexivity|intro;apply aligned_refl,H]. Qed.
Lemma eval_weak_C e z P t : regular (lg z) ->
  equal t (ev (at_C I z P) (lift_cty e) t) (ev z e t).
Proof. intro H. apply rename; [apply shift_comp,T|reflexivity|intro;apply aligned_refl,H]. Qed.

Definition fit s l r := raw_fit I J s l r /\ regular (lg l) /\
  (forall i, skof (kinds (lg l)) (sl s i) = kinds (lg r) i) /\
  (forall i t, equal t (ev l (sl s i) t) (ev r (var_ltm i) t)).
Lemma full_comparison : forall s l r, fit s l r -> comparison I s l r.
Proof.
  cofix IH. intros s l r [Hr [Hw [Hk Hd]]]. destruct Hr as [Ht Hv] eqn:E. constructor.
  - exact Hk.
  - exact Hd.
  - intro V. eapply subst_program; eassumption.
  - intros A x y w. eapply object_eq,Ht.
  - intros B B' P Q Eq w. eapply object_adm; eassumption.
  - intro x. apply IH. split; [apply raw_x;split;assumption|]. split; [exact Hw|]. split.
    + intro i. change (skof (kinds (lg l)) (lift_vl (sl s i)) = kinds (lg r) i).
      unfold lift_vl. rewrite skof_ren. apply Hk.
    + intros i t. eapply same_trans; [exact (eval_weak_x (sl s i) l x t Hw)|exact (Hd i t)].
  - intros k x y Hxy. apply IH. split; [apply raw_l;split;assumption|].
    split; [apply regular_add; [eapply same_trans; [exact Hxy|apply same_sym,Hxy]|exact Hw]|]. split.
    + intros [|i]; [reflexivity|]. change (skof (kinds (add_logical k x (lg l))) (lift_ltm (sl s i)) = kinds (lg r) i).
      unfold lift_ltm. rewrite skof_ren. apply Hk.
    + intros [|i] t; [apply same_transport,Hxy|].
      eapply same_trans; [exact (eval_weak_l (sl s i) l k x t Hw)|exact (Hd i t)].
  - intro P. apply IH. split; [apply raw_V;split;assumption|]. split; [exact Hw|]. split.
    + intro i. change (skof (kinds (lg l)) (lift_vty (sl s i)) = kinds (lg r) i).
      unfold lift_vty. rewrite skof_ren. apply Hk.
    + intros i t. eapply same_trans; [exact (eval_weak_V (sl s i) l P t Hw)|exact (Hd i t)].
  - intro P. apply IH. split; [apply raw_C;split;assumption|]. split; [exact Hw|]. split.
    + intro i. change (skof (kinds (lg l)) (lift_cty (sl s i)) = kinds (lg r) i).
      unfold lift_cty. rewrite skof_ren. apply Hk.
    + intros i t. eapply same_trans; [exact (eval_weak_C (sl s i) l P t Hw)|exact (Hd i t)].
Qed.

Lemma instantiate_logical Γ Δ e τ φ η γ δ t :
  Γ ⨾ Δ ⊢ₗ e : τ -> sorted Δ δ -> regular δ ->
  equal t (denote I η γ δ (instP_ltm φ e) t)
          (denote I η γ (add_logical (sk τ) (denote I η γ δ e (sk τ)) δ) φ t).
Proof.
  intros He Hs Hr. set (z := Env I η γ δ).
  apply (substitution_semantics I φ (Sub var_vty var_cty var_vl (scons e var_ltm))
    z (at_logical I z (sk τ) (denote I η γ δ e (sk τ)))).
  apply full_comparison. split; [split; [apply ident|intro i;apply var_program,J]|].
  split; [exact Hr|]. split.
  - intros [|i]; [apply skof_typed with (Γ:=Γ) (Δ:=Δ); assumption|reflexivity].
  - intros [|i] u.
    + exact (typed_transport I J _ _ _ _ He η γ δ u Hs Hr).
    + cbn [ev eval denote]. apply same_transport,Hr.
Qed.
Lemma instantiate_typeV φ η γ δ A P t : regular δ ->
  matching I J (scons A var_vty) var_cty η (add_value I P η) ->
  equal t (denote I η γ δ (instP_vty φ A) t) (denote I (add_value I P η) γ δ φ t).
Proof.
  intros Hr Hm. apply (substitution_semantics I φ (Sub (scons A var_vty) var_cty var_vl var_ltm)
    (Env I η γ δ) (Env I (add_value I P η) γ δ)).
  apply (variable_comparison I J). split; [split; [exact Hm|intro; apply var_program,J]|].
  intro i. exists i. split; [reflexivity|apply aligned_refl,Hr].
Qed.
Lemma instantiate_typeC φ η γ δ B P t : regular δ ->
  matching I J var_vty (scons B var_cty) η (add_comp I P η) ->
  equal t (denote I η γ δ (instP_cty φ B) t) (denote I (add_comp I P η) γ δ φ t).
Proof.
  intros Hr Hm. apply (substitution_semantics I φ (Sub var_vty (scons B var_cty) var_vl var_ltm)
    (Env I η γ δ) (Env I (add_comp I P η) γ δ)).
  apply (variable_comparison I J). split; [split; [exact Hm|intro; apply var_program,J]|].
  intro i. exists i. split; [reflexivity|apply aligned_refl,Hr].
Qed.
End instantiation.
Print Assumptions instantiate_logical.
