(* Installing a source equation in a tag-observing context includes the
   whole open adapter, with value-variable conversion in the reverse direction. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Translate CtxEquiv OblTests.
From Revive.FreshParam.Codex.Tags Require Export Transfer.
From Revive.FreshParam.Codex.Bridge Require Import Adapters.
Import ListNotations.

Lemma rename_family G D m B a c r :
 (forall i, nth_error D (r i) = option_map (ren_vty a c) (nth_error G i)) ->
 family_c G m B -> family_c D (fun b=>ren_cm a c r (m b)) (ren_cty a c B).
Proof.
 intros E T. eapply pointwise_f.
 - apply (sub_f G D m B a c (fun _ i=>var_vl (r i)));[exact T|]. intros i A K;apply var_f;rewrite E,K;reflexivity.
 - intro b; rewrite rinstInst'_cm;reflexivity.
Qed.
Lemma rename_terms G D m B r : (forall i, nth_error D (r i)=nth_error G i) -> family_c G m B ->
 family_c D (fun b=>ren_cm id id r (m b)) B.
Proof. intros E T. rewrite <-(rinstId'_cty B) at 1. eapply rename_family;[|exact T]. intro i;rewrite E;destruct (nth_error G i);cbn;[rewrite rinstId'_vty|];reflexivity. Qed.
Lemma substitute_values G D m B σ : family_c G m B ->
 (forall i A, nth_error G i=Some A -> family_v D (fun b=>σ b i) A) ->
 family_c D (fun b=>subst_cm var_vty var_cty (σ b) (m b)) B.
Proof. intros T E. rewrite <-(rinstId'_cty B) at 1. apply (sub_f G D m B id id σ);[exact T|].
 intros i A K;rewrite rinstId'_vty;apply (E i A K). Qed.
Lemma substitute_one G A m B v : family_c (A::G) m B -> family_v G v A ->
 family_c G (fun b=>vsubst1 (m b) (v b)) B.
Proof. intros T V;apply (substitute_values (A::G) G m B (fun b=>scons (v b) var_vl));[assumption|].
 intros [|i] X K;cbn in K;[injection K as <-;assumption|apply var_f;exact K]. Qed.
Lemma introduce_family tag G B m : family_c (inner_env tag G) m (viewC tag B) ->
 family_c G (fun b=>introV tag (m b)) (viewC tag (TAllV B)).
Proof. intro T;destruct tag;cbn in *;repeat constructor;assumption. Qed.
Lemma eliminate_family added called G B m : family_c G m (viewC called (TAllV B)) ->
 family_c (inner_env added G) (fun b=>elimV added called (m b)) (viewC called B).
Proof.
 intro T;destruct called.
 - change (family_c G m (TAllV (TArr (TCase (var_vty 0)) (trC B)))) in T.
   destruct added;cbn [elimV inner_env viewC].
   all: apply new_f; eapply (app_f _ _ _ (TCase (var_vty 0)));[|apply var_f;reflexivity].
   all: rewrite <-(vinst_ren_up (trC B));change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC B)) (var_vty 0)))
       with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC B))) (var_vty 0)).
   all: apply specv_f; eapply (rename_family G _ m (TAllV (TArr (TCase (var_vty 0)) (trC B))) shift id);[intro i;cbn;unfold shiftV;now rewrite nth_error_map|exact T].
 - change (family_c G m (TAllV B)) in T. destruct added;cbn [elimV inner_env viewC];rewrite <-(vinst_ren_up B).
   all: apply specv_f;eapply (rename_family G _ m (TAllV B) shift id);[intro i;cbn;unfold shiftV;now rewrite nth_error_map|exact T].
Qed.
Lemma adapters_family :
 (forall A src dst G v k B, plV A = true -> family_v G v (viewV src A) ->
   family_c (viewV dst A :: G) k B -> family_c G (fun b=>adaptV src dst A (v b) (k b)) B) /\
 (forall B src dst G m, plC B = true -> family_c G m (viewC src B) ->
   family_c G (fun b=>adaptC src dst B (m b)) (viewC dst B)).
Proof.
 apply vty_cty_ind;intros; cbn [adaptV adaptC] in *; rewrite ?viewV_pair,?viewV_thunk,?viewC_arr,?viewC_allC in *;
 cbn [plV plC] in *;try discriminate.
 - destruct src,dst;eapply substitute_one;eassumption.
 - destruct src,dst;eapply substitute_one;eassumption.
 - apply Bool.andb_true_iff in H1 as [HA HB]. eapply prod_f;[eassumption|].
   eapply H;[exact HA|apply var_f;reflexivity|]. eapply H0;[exact HB|apply var_f;reflexivity|].
   eapply substitute_values; [eassumption|]. intros [|i] X E;cbn in E.
   + injection E as <-. apply pair_f;apply var_f;reflexivity.
   + apply var_f;exact E.
 - eapply substitute_one;[eassumption|]. apply thunk_f. eapply H;[assumption|eapply force_f;eassumption].
 - destruct src,dst;assumption.
 - destruct src,dst;assumption.
 - apply Bool.andb_true_iff in H1 as [HA HB]. apply lam_f. eapply H;[exact HA|apply var_f;reflexivity|].
   eapply H0;[exact HB|]. eapply app_f;[|apply var_f;reflexivity]. eapply rename_terms;[reflexivity|eassumption].
 - apply introduce_family. eapply H;[assumption|apply eliminate_family;assumption].
 - apply allc_f. eapply H;[assumption|]. rewrite <-(cinst_ren_up (viewC src c)). apply specc_f.
   eapply (rename_family _ _ _ (TAllC (viewC src c)) id shift);[intro i;unfold shiftC;now rewrite nth_error_map|eassumption].
Qed.

From Revive.FreshParam.Codex.Bridge Require Import OpenAdapters.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
Lemma vars_family Γ src dst : forall pre tail M B,
 family_c (pre++map (viewV src) Γ++tail) M B -> Forall (fun A=>plV A=true) Γ ->
 family_c (pre++map (viewV dst) Γ++tail) (fun b=>adapt_vars dst src (length pre) Γ (M b)) B.
Proof.
 induction Γ as [|A Γ IH];intros pre tail M B T HG;[exact T|]. inversion HG as [|? ? HA Hrest];subst.
 cbn [adapt_vars map] in *. change (family_c (pre ++ [viewV dst A] ++ map (viewV dst) Γ ++ tail)
  (fun b=>adapt_vars dst src (S (length pre)) Γ (adapt_var dst src (length pre) A (M b))) B).
 rewrite (app_assoc pre [viewV dst A]). replace (S (length pre)) with (length (pre++[viewV dst A])) by (rewrite length_app;cbn;lia).
 apply IH;[|exact Hrest]. rewrite <-app_assoc;cbn [app]. unfold adapt_var.
 eapply (proj1 adapters_family);[exact HA|apply var_f,lookup_spot|].
 eapply rename_terms;[|exact T]. intro i;unfold swap0.
 destruct (Nat.eqb_spec i (length pre)) as [->|Hn].
 - cbn;symmetry;apply lookup_spot.
 - cbn;apply lookup_replaced,Hn.
Qed.
Lemma boundary_family Γ B F : Forall (fun A=>plV A=true) Γ -> plC B=true -> family_c Γ F B ->
 family_c (map trV Γ) (fun b=>boundary_program false Γ B (F b)) (trC B).
Proof.
 intros HG HB T. unfold boundary_program.
 pose proof (proj2 adapters_family B false true Γ F HB T) as E.
 pose proof (vars_family Γ false true [] [] (fun b=>adaptC false true B (F b)) (trC B)) as V.
 cbn [length app] in V. rewrite !app_nil_r in V. apply V;[|exact HG].
 change (family_c (map id Γ) (fun b=>adaptC false true B (F b)) (trC B)) . rewrite map_id;exact E.
Qed.

(* The premise about C is typing in the tag-inspection calculus, with one
   hole. This formulation also permits harmless structural substitutions in
   the observer. It refers only to the syntactic derivations in Language.v. *)
Definition tag_observer Γ B (C : cctx) := ctx_typed FPL C Γ B /\
 forall F, family_c Γ F B -> family_c [] (fun b=>cplug C (F b)) TObs.
Lemma boundary_outcome Γ B M C : Forall (fun A=>plV A=true) Γ -> plC B=true -> Γ ⊢PLc M:B ->
 ctx_typed FPL C (map trV Γ) (trC B) ->
 agree_observations [] (cplug C (boundary_program false Γ B M)) [] (cplug C (WG Γ B (trc M))).
Proof.
 intros HG HB T K. destruct (proj2 (proj2 (wrapped_is_open_boundary Γ B M HG HB T)) C K) as [Hb He].
 intros [| |];[apply Hb|apply Hb|apply He].
Qed.
Theorem wrapped_tag_transfer Γ B M N C : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 Γ ⊢PLc M:B -> Γ ⊢PLc N:B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
 tag_observer (map trV Γ) (trC B) C ->
 agree_observations [] (cplug C (WG Γ B (trc M))) [] (cplug C (WG Γ B (trc N))).
Proof.
 intros HG HB TM TN D [TC K] o.
 rewrite <-(boundary_outcome _ _ _ _ HG HB TM TC o), <-(boundary_outcome _ _ _ _ HG HB TN TC o).
 exact (tag_observations _ (K _ (boundary_family _ _ _ HG HB (eq_f _ _ _ _ TM TN D))) o).
Qed.
Print Assumptions wrapped_tag_transfer.
