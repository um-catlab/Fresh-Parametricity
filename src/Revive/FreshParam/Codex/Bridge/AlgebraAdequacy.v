(* Reconstruct every closed FPL observation test in the actual PL syntax,
   using one abstract type D and one term variable at the generator type. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Erase CtxEquiv.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra NativeAlgebra AlgebraSimulation Run.
Import ListNotations.

Lemma embed_typed :
  (forall S Γ x A, PL ∣ S ∣ Γ ⊢v x : A -> FPL ∣ S ∣ Γ ⊢v x : A) /\
  (forall S Γ m B, PL ∣ S ∣ Γ ⊢c m : B -> FPL ∣ S ∣ Γ ⊢c m : B).
Proof. apply typed_ind; intros; try discriminate; econstructor; eauto; exact I. Qed.

Definition arguments := scons native (fun i => key TBool (VName i)).
Definition instantiate p := subst_cm (scons dynamic var_vty) var_cty arguments p.
Definition insert_native p := subst_cm var_vty var_cty arguments p.
Lemma instantiated_generator : subst_vty (scons dynamic var_vty) var_cty abstract_generator = generator.
Proof. reflexivity. Qed.
Lemma load_typed p : [abstract_generator] ⊢PLc p : TObs -> [] ∣ [] ⊢FPLc instantiate p : TObs.
Proof.
 intros H. apply (proj2 (typed_subst FPL) _ _ _ _ (proj2 embed_typed _ _ _ _ H)
         (scons dynamic var_vty) var_cty arguments [] I).
 intros [|[|i]] A E;try discriminate. injection E as <-. rewrite instantiated_generator. apply native_typed.
Qed.
Lemma inserted_typed p : [] ∣ [generator] ⊢FPLc p : TObs -> [] ∣ [] ⊢FPLc insert_native p : TObs.
Proof.
 intros H. eapply Translate.typed_csubst; [|exact H].
 intros [|[|i]] A E; try discriminate. injection E as <-. apply native_typed.
Qed.

Lemma shape_code :
 (forall x, ordinaryV x -> forall t, encV (value t x) = encV x) /\
 (forall m, ordinaryC m -> forall t, encC (comp t m) = encC m).
Proof.
 apply ord_ind; cbn [ordinaryV ordinaryC value comp encV encC]; intros; try contradiction;
 repeat match goal with H : _ /\ _ |- _ => destruct H end;
 repeat match goal with H : _ -> forall _, _ = _ |- _ => rewrite H by assumption end; reflexivity.
Qed.
Lemma extracted_code p : ordinaryC p -> start (insert_native p) = start (instantiate (comp schematic p)).
Proof.
 intros Ho. unfold start,insert_native,instantiate.
 pose (ρ := fun i => encV (arguments i) var_uv).
 assert (D : realizes arguments ρ var_uv) by (intro i; reflexivity).
 rewrite <-(proj2 (proj2 source_sub _ _ _ _) _ _ D),<-(proj2 (proj2 source_sub _ _ _ _) _ _ D).
 now rewrite (proj2 shape_code _ Ho).
Qed.
Lemma observation_sim M P : [] ∣ [] ⊢FPLc M : TObs -> lowerC (compiler_env []) M P ->
 agree_observations [] M [] (insert_native P).
Proof.
 intros HM HP. apply native_adequacy; [exact HM|reflexivity|].
 rewrite <-(instId'_cm M) at 1.
 eapply (proj2 (lower_installed _) _ _ HP 0).
 - exact (proj2 (bounded_typing FPL) _ _ _ _ HM).
 - intros i Hi;lia.
 - split; [reflexivity|]. intros i. exists TBool. reflexivity.
Qed.

Definition observation_code (o : observed) := match o with yes => UHalt UTru | no => UHalt UFls | error => UErr end.
Lemma code_outcome M o : [] ∣ [] ⊢FPLc M : TObs -> (reaches [] M o <-> start M ⇓ observation_code o).
Proof.
 intro H. destruct o; [exact (Run.adequacy _ _ H (or_introl eq_refl))|
 exact (Run.adequacy _ _ H (or_intror (or_introl eq_refl)))|exact (Run.adequacy _ _ H (or_intror (or_intror eq_refl)))].
Qed.

Theorem single_generator_factorization M : [] ∣ [] ⊢FPLc M : TObs ->
 exists P, lowerC (compiler_env []) M P /\ ordinaryC P /\
  [abstract_generator] ⊢PLc comp schematic P : TObs /\
  [] ∣ [] ⊢FPLc instantiate (comp schematic P) : TObs /\
  agree_observations [] M [] (instantiate (comp schematic P)).
Proof.
 intros HM. destruct (proj2 lower_typed _ _ _ _ HM _ _ _ (backend_scope []) (backend_ok [])) as (P & HP & HT).
 assert (Ho := proj2 (lowered_ordinary _) _ _ HP (basic_ordinary [])).
 pose proof (proj2 abstract_typed _ _ _ _ HT Ho _ basic_pl) as Habs.
 pose proof (load_typed _ Habs) as Hload. exists P. split;[exact HP|split;[exact Ho|split;[exact Habs|split;[exact Hload|]]]].
 intro o. rewrite (observation_sim _ _ HM HP o),(code_outcome _ o (inserted_typed _ HT)),
     (code_outcome _ o Hload),(extracted_code P Ho). reflexivity.
Qed.
Print Assumptions single_generator_factorization.
