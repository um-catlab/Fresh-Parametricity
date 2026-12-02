From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Import FreshElimination SourceOperations.
From Revive.FreshParam.Codex.Kripke Require Export RelGuard RelUniversalValue RelProduct RelArrow.
Import ListNotations.
Section universal.
Context (S : site).
Local Notation I := (model S).
Local Notation CC := (SourceTypes.comp S).
Local Notation pred := (@carrier (order S) K2).
Local Notation VC := (CRel (var_cty 1) (var_cty 0)).
Local Notation guard := (CompRel (var_cty 1) (var_cty 0) (var_ltm 0)).
Local Notation EV := (denote I).
Lemma quantify_c η γ δ w φ : regular δ ->
 (forcing I η γ δ (PAllTC (PAllTC (PAllL VC (PImp guard φ)))) w <->
 forall u, next w u -> forall P Q (p : pred), at_comps S P Q u p ->
 locally_closed S (ceq P) (ceq Q) (bound_relation S P Q p) u ->
 forcing I (under_two_c S η P Q) γ (add_logical K2 p δ) φ u).
Proof.
 intro Hr. split.
 - intros H u Hu P Q p HG HC. apply (H u Hu P Logic.I u (stay u) Q Logic.I u (stay u)
   (existT _ K2 p) (proj2 (cgood S η P Q u p) HG) u (stay u)). apply comp_guard;assumption.
 - intros H u Hu P _ v Hv Q _ t Ht [k p] [Hk [Hx Hp]] z Hz Hguard. cbn in Hk. subst k.
   apply (H z (follow _ _ _ Hu (follow _ _ _ Hv (follow _ _ _ Ht Hz)))).
   + eapply (cgood S η). split; [reflexivity|split; [exact Hx|]]. eapply respects_future; eassumption.
   + apply (comp_guard S η γ δ P Q p z Hr),Hguard.
Qed.
Lemma agreement_universal_comp B : AC S B -> AC S (TAllC B).
Proof.
 intros IH ρ η γ δ e w m n Hr He K L D.
 set (g:=added γ [VThunk n;VThunk m]). set (ρ':=envV 2 ρ).
 change (forcing I η g δ (PAllTC (PAllTC (PAllL VC (PImp guard
    (appC (relC B (extC ρ')) (TAppC (Force (var_vl 1)) (var_cty 1))
                            (TAppC (Force (var_vl 0)) (var_cty 0))))))) w <-> CC (TAllC B) e w m n).
 rewrite quantify_c by exact Hr.
 pose proof (tracks_added S _ _ _ _ _ _ [VThunk n;VThunk m] Hr K) as KT.
 pose proof (force_domain S _ _ _ _ L) as L'. pose proof (force_domain S _ _ _ _ D) as D'.
 assert (dom : forall u, next w u -> forall P Q,
   eq_c S (add_c S P (left S e)) B u (TAppC (wrapped_force m) (crepr P)) (TAppC (wrapped_force m) (crepr P)) /\
   eq_c S (add_c S Q (right S e)) B u (TAppC (wrapped_force n) (crepr Q)) (TAppC (wrapped_force n) (crepr Q))).
 { intros u Hu P Q. split; eapply specialize_c; eassumption. }
 rewrite <- (force_equivalent S _ _ _ _ _ He L D).
 split.
 - intros H. split; [apply L'|split;[apply D'|]]. intros u Hu P Q R [M [HS HC]].
   set (p:=predicate_comp S R M). specialize (H u Hu P Q p (comp_span_good S P Q R M HS u) (span_guard S P Q R M HC u)).
   pose proof (tracks_ext_c S ρ' η g δ e u P Q p R Hr (tracks_later S _ _ _ _ _ _ _ Hu KT)
     (fun z _ a b _ _ => from_thunks S R M a b z)) as K'.
   destruct (dom u Hu P Q) as [HL HR].
   exact (proj1 (IH _ _ _ _ _ _ _ _ (regular_add _ _ _ (predicates_regular S p) Hr)
     (lawful_c S _ _ _ _ He (conj M (conj HS HC))) K' HL HR) H).
 - intros [_ [_ H]] u Hu P Q p HG HC. destruct (extend_answer S P Q p u HC) as (R & HS & HR).
   pose proof (tracks_ext_c S ρ' η g δ e u P Q p R Hr (tracks_later S _ _ _ _ _ _ _ Hu KT) HR) as K'.
   destruct (dom u Hu P Q) as [HL HD]. exact (proj2 (IH _ _ _ _ _ _ _ _ (regular_add _ _ _ (predicates_regular S p) Hr)
     (lawful_c S _ _ _ _ He HS) K' HL HD) (H u Hu P Q R HS)).
Qed.
Theorem agreement (HA : allocatable S) : (forall A, AV S A) /\ (forall B, AC S B).
Proof.
 apply vty_cty_ind; auto using agreement_value_var,agreement_bool,agreement_product,
   agreement_thunk,agreement_case,agreement_osum,agreement_comp_var,agreement_obs,
   agreement_arrow,agreement_universal_value,agreement_universal_comp.
Qed.
End universal.
Print Assumptions agreement.
