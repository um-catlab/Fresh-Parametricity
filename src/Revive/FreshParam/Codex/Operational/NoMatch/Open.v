(* Arbitrary open source terms, all native observers, all types, exact
   zero-match observations. The ordinary PL proof supplies the binary
   pure relation inside the open boundary, including its free variables. *)
From Stdlib Require Import List Bool Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy PLLogic Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Adapters OpenAdapters RealizerTest.
From Revive.FreshParam.Codex.Operational.NoMatch Require Import BinaryAdapters Shape.
Import ListNotations.

Lemma adapted_variables_compatible Γ src dst :
 forall pre tail M N B,
 biC (pre ++ map (viewV src) Γ ++ tail) B M N ->
 biC (pre ++ map (viewV dst) Γ ++ tail) B
  (adapt_vars dst src (length pre) Γ M) (adapt_vars dst src (length pre) Γ N).
Proof.
 induction Γ as [|A Γ IH];intros pre tail M N B H;[exact H|].
 cbn [adapt_vars map] in *. change (pre ++ (viewV dst A :: map (viewV dst) Γ) ++ tail) with (pre ++ ([viewV dst A] ++ (map (viewV dst) Γ ++ tail))).
 rewrite app_assoc. replace (S (length pre)) with (length (pre ++ [viewV dst A])) by (rewrite length_app;cbn;lia).
 apply IH. rewrite <-app_assoc;cbn [app]. unfold adapt_var. eapply (proj1 adapters_compatible);[apply variable,lookup_spot|].
 eapply bi_cren;[|exact H]. intro i;unfold swap0. destruct (Nat.eqb_spec i (length pre)) as [->|Hn].
 - cbn. symmetry;apply lookup_spot.
 - cbn;apply lookup_replaced,Hn.
Qed.
Lemma adapt_vars_fixed Γ s d k m : fixedC m -> fixedC (adapt_vars s d k Γ m).
Proof. revert k m;induction Γ;cbn;intros;[assumption|apply IHΓ]. unfold adapt_var.
 apply (proj1 adapt_fixed);[constructor|apply fixed_ren;assumption]. Qed.
Lemma open_boundary_fixed Γ B m : Γ ⊢PLc m:B -> fixedC (boundary_program false Γ B m).
Proof. intro H;apply adapt_vars_fixed,(proj2 adapt_fixed). exact (proj2 (source_rel native) _ _ _ _ H). Qed.

Lemma sem_contextual G B M N : G ⊢PLc M:B -> G ⊢PLc N:B -> cequiv G M N B -> G ⊢PL M ≅ N:B.
Proof.
 intros HM HN E;split;[exact HM|split;[exact HN|]]. intros C T.
 pose proof (proj1 (ctx_cong _ _ _ _ E) C [] TObs T) as H.
 set (η := PEnv (fun _ => boolPER) (fun _ => obsC)).
 pose proof (H (diag η) var_uv var_uv (wf_diag _) ltac:(intros [|i] A F;discriminate)) as Obs.
 rewrite !instId'_uc in Obs. apply same_outcome_erase;[exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ T)|
 exact (proj1 (plug_typed _ _ _ _ HN) _ _ _ T)|exact (Obs [] [] perp_obs)].
Qed.
Lemma pure_inside Γ B M N : Forall (fun A => plV A=true) Γ -> plC B=true ->
 Γ ⊢PLc M:B -> Γ ⊢PLc N:B -> cequiv Γ M N B -> biC Γ B M N.
Proof.
 intros HG HB HM HN E;exists M,N. unfold cg,Compatible.cc; rewrite (source_context _ HG).
 assert (X:tC pure B=B) by (apply (proj2 source_types),HB). rewrite X.
 split; [exact (proj2 (source_rel pure) _ _ _ _ HM)|]. split;[exact (proj2 (source_rel pure) _ _ _ _ HN)|auto].
Qed.
Lemma erased_boundary Γ B M N : biC Γ B M N -> biC (map trV Γ) (trC B)
 (boundary_program false Γ B M) (boundary_program false Γ B N).
Proof.
 intro R. unfold boundary_program. pose proof (adapted_variables_compatible Γ false true [] []
  (adaptC false true B M) (adaptC false true B N) (trC B)) as A.
 cbn [length app] in A;rewrite !app_nil_r in A;apply A. 
 change (map (viewV false) Γ) with (map id Γ);rewrite map_id.
 apply (proj2 adapters_compatible B false true _ _ _ R).
Qed.

Theorem open_wrapped_zero Γ B M N :
 Forall (fun A => plV A=true) Γ -> plC B=true -> Γ ⊢PLc M:B -> Γ ⊢PLc N:B ->
 Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
 zero_equiv (map trV Γ) (trC B) (WG Γ B (trc M)) (WG Γ B (trc N)).
Proof.
 intros HG HB HM HN D. pose proof (pure_inside _ _ _ _ HG HB HM HN (proof_cequiv _ _ _ _ HN D)) as L.
 destruct (erased_boundary _ _ _ _ L) as (p & q & R & S & TP & TQ & E).
 assert (Cut := compare_zero pure _ _ _ _ _ _ _ _ (raw_boundary_typed _ _ _ HG HB HM)
    (raw_boundary_typed _ _ _ HG HB HN) R S eq_refl eq_refl (sem_contextual _ _ _ _ TP TQ E)).
 pose proof (native_zero _ _ _ _ (open_boundary_fixed _ _ _ HM) (translated_fixed _ _ _ HM)
   (wrapped_is_open_boundary _ _ _ HG HB HM)) as LM.
 pose proof (native_zero _ _ _ _ (open_boundary_fixed _ _ _ HN) (translated_fixed _ _ _ HN)
   (wrapped_is_open_boundary _ _ _ HG HB HN)) as LN.
 intros C T o;rewrite <-(LM C T o),<-(LN C T o);exact (Cut C T o).
Qed.
Print Assumptions open_wrapped_zero.
