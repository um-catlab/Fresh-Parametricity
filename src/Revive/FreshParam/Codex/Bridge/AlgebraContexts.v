(* A context has one compiled test, uniformly in the code used for its hole.
   A meta-level unary function is needed because a case dispatcher weakens its
   handler code under three administrative method and payload binders. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Erase.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra NativeAlgebra AlgebraAdequacy.
Import ListNotations.

Lemma scope_env_wk Γ A : wk (compiler_env Γ) = compiler_env (A :: Γ).
Proof. reflexivity. Qed.
Lemma scope_env_V Γ : polyV (compiler_env Γ) = compiler_env (shiftV Γ).
Proof. unfold compiler_env,shiftV. rewrite length_map. reflexivity. Qed.
Lemma scope_env_C Γ : polyC (compiler_env Γ) = compiler_env (shiftC Γ).
Proof. unfold compiler_env,shiftC. rewrite length_map. reflexivity. Qed.
Lemma backend_V Γ : shiftV (backend Γ) = backend (shiftV Γ).
Proof.
 unfold shiftV,backend. rewrite map_app,!map_map. f_equal. apply map_ext. intro x. symmetry. apply (proj1 convert_ren).
Qed.
Lemma backend_C Γ : shiftC (backend Γ) = backend (shiftC Γ).
Proof.
 unfold shiftC,backend. rewrite map_app,!map_map. f_equal. apply map_ext. intro x. symmetry. apply (proj1 convert_ren).
Qed.
Definition supplies Γ B P := [] ∣ backend Γ ⊢FPLc P : convertC B.
Definition uniformC Γ B C Δ D H :=
 (forall M P, lowerC (compiler_env Γ) M P -> lowerC (compiler_env Δ) (cplug C M) (H P)) /\
 (forall P, supplies Γ B P -> supplies Δ D (H P)).
Definition uniformV Γ B C Δ A H :=
 (forall M P, lowerC (compiler_env Γ) M P -> lowerV (compiler_env Δ) (vplug C M) (H P)) /\
 (forall P, supplies Γ B P -> [] ∣ backend Δ ⊢FPLv H P : convertV A).

Lemma basic_value Γ v A : [] ∣ Γ ⊢FPLv v : A ->
  exists x, lowerV (compiler_env Γ) v x /\ [] ∣ backend Γ ⊢FPLv x : convertV A.
Proof. intros H. exact (proj1 lower_typed _ _ _ _ H _ _ _ (backend_scope Γ) (backend_ok Γ)). Qed.
Lemma basic_computation Γ m B : [] ∣ Γ ⊢FPLc m : B ->
  exists p, lowerC (compiler_env Γ) m p /\ supplies Γ B p.
Proof. intros H. exact (proj2 lower_typed _ _ _ _ H _ _ _ (backend_scope Γ) (backend_ok Γ)). Qed.

Ltac collect_code :=
 repeat match goal with
 | IH : exists h, uniformC _ _ _ _ _ h |- _ =>
     let h := fresh "h" in let hL := fresh "hL" in let hT := fresh "hT" in destruct IH as (h & hL & hT)
 | IH : exists h, uniformV _ _ _ _ _ h |- _ =>
     let h := fresh "h" in let hL := fresh "hL" in let hT := fresh "hT" in destruct IH as (h & hL & hT)
 | HT : [] ∣ ?Γ ⊢FPLv ?v : ?A |- _ =>
     let x := fresh "x" in let xl := fresh "xl" in let xt := fresh "xt" in
        destruct (basic_value _ _ _ HT) as (x & xl & xt); clear HT; revert xl xt
 | HT : [] ∣ ?Γ ⊢FPLc ?m : ?B |- _ =>
     let p := fresh "p" in let pl := fresh "pl" in let pt := fresh "pt" in
        destruct (basic_computation _ _ _ HT) as (p & pl & pt);clear HT; revert pl pt
 end.

Local Hint Constructors lowerV lowerC : ctx_alg.
Local Hint Resolve dispatch_typed pack_typed generate_typed : ctx_alg.
Local Hint Constructors vtyped ctyped : ctx_alg.
Ltac wrap_cases :=
 split; intros; unfold supplies in *; cbn [cplug vplug convertV convertC] in *;
 try solve [eauto 7 with ctx_alg]; shelve.

Theorem uniform_context Γ B :
 (forall C Δ D, FPL ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> exists H, uniformC Γ B C Δ D H) /\
 (forall C Δ A, FPL ∣ Γ ⊢ B ⇝v C : Δ ⊢ A -> exists H, uniformV Γ B C Δ A H).
Proof.
 apply ctx_typed_ind; intros; collect_code; intros.
 - exists (fun p => p);wrap_cases.
 - exists (fun p => Force (h p));wrap_cases.
 - exists (fun p => Lam (convertV A) (h p));wrap_cases.
 - exists (fun p => App (h p) x);wrap_cases.
 - exists (fun q => App p (h q));wrap_cases.
 - exists (fun p => TLamV (h p));wrap_cases.
 - exists (fun p => TAppV (h p) (convertV A));wrap_cases.
 - exists (fun p => TLamC (h p));wrap_cases.
 - exists (fun p => TAppC (h p) (convertC B1));wrap_cases.
 - exists (fun q => RecB (h q) p0 p);wrap_cases.
 - exists (fun q => RecB x (h q) p);wrap_cases.
 - exists (fun q => RecB x p (h q));wrap_cases.
 - exists (fun q => RecProd (h q) p);wrap_cases.
 - exists (fun q => RecProd x (h q));wrap_cases.
 - exists (fun q => Halt (h q));wrap_cases.
 - exists (fun q => Fix (convertC B') (h q));wrap_cases.
 - exists (fun q => generate (allocator (compiler_env Γ')) (convertV A) (convertC B') (h q));wrap_cases.
 - exists (fun q => dispatch (convertV A) (convertC B') (h q) x p0 p);wrap_cases.
 - exists (fun q => dispatch (convertV A) (convertC B') x (h q) p0 p);wrap_cases.
 - exists (fun q => dispatch (convertV A) (convertC B') x0 x (h q) p);wrap_cases.
 - exists (fun q => dispatch (convertV A) (convertC B') x0 x p (h q));wrap_cases.
 - exists (fun q => VPair (h q) x);wrap_cases.
 - exists (fun q => VPair x (h q));wrap_cases.
 - exists (fun q => VThunk (h q));wrap_cases.
 - exists (fun q => pack (h q) x);wrap_cases.
 - exists (fun q => pack x (h q));wrap_cases.
 Unshelve. all: first [
   solve [constructor; rewrite scope_env_V; auto] |
   solve [constructor; rewrite backend_V; auto] |
   solve [rewrite convert_vinst; eapply T_TAppV; [exact I|auto]] |
   solve [constructor; rewrite scope_env_C; auto] |
   solve [constructor; rewrite backend_C; auto] |
   solve [rewrite convert_cinst; eapply T_TAppC; [exact I|auto]] |
   solve [apply generate_typed; [apply (proj1 (backend_ok _))|auto]] ].
Qed.

Definition component Γ B M P := lowerC (compiler_env Γ) M P /\ supplies Γ B P.
Lemma component_exists Γ B M : [] ∣ Γ ⊢FPLc M : B -> exists P, component Γ B M P.
Proof. apply basic_computation. Qed.
Definition run_algebra (H : cm -> cm) P := instantiate (comp schematic (H P)).
Theorem context_factorization Γ B C : ctx_typed FPL C Γ B ->
 exists H : cm -> cm, forall M P, [] ∣ Γ ⊢FPLc M : B -> component Γ B M P ->
   [abstract_generator] ⊢PLc comp schematic (H P) : TObs /\
   [] ∣ [] ⊢FPLc run_algebra H P : TObs /\
   agree_observations [] (cplug C M) [] (run_algebra H P).
Proof.
 intro HC. destruct (proj1 (uniform_context Γ B) _ _ _ HC) as (H & HL & HT).
 exists H. intros M P HM [Hm Hp]. assert (Ht := HT P Hp). assert (Hl := HL _ _ Hm).
 assert (Ho := proj2 (lowered_ordinary _) _ _ Hl (basic_ordinary [])).
 pose proof (proj2 abstract_typed _ _ _ _ Ht Ho _ basic_pl) as Habs.
 pose proof (load_typed _ Habs) as Hload. split;[exact Habs|split;[exact Hload|]].
 pose proof (proj1 (plug_typed _ _ _ _ HM) _ _ _ HC) as HCm.
 intro o. rewrite (observation_sim _ _ HCm Hl o),(code_outcome _ o (inserted_typed _ Ht)).
 unfold run_algebra. rewrite (code_outcome _ o Hload),(extracted_code _ Ho). reflexivity.
Qed.
Print Assumptions context_factorization.
