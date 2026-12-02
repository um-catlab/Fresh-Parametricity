(* At any closed computation interface the current wrapped translation is
   the literal PL term behind an ordinary, definable FPL boundary context.
   Consequently a model proving robustness of the literal inclusion suffices. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import TTSound MixedConversion WrapperSubst.
Require Revive.FreshParam.Codex.Bridge.AlgebraAdequacy.

Definition boundary_context (src dst : bool) B :=
 CAppR (Lam (TU (viewC src B)) (adaptC src dst B (Force (var_vl 0)))) (VCThunk CHole).
Lemma boundary_typed src dst Γ B : plC B = true ->
 FPL ∣ Γ ⊢ viewC src B ⇝c boundary_context src dst B : Γ ⊢ viewC dst B.
Proof.
 intro Hb. eapply CT_AppR;[|apply VCT_Thunk,CT_Hole].
 apply T_Lam;[exact I|]. apply (proj2 adapters_typed);[exact Hb|]. apply T_Force,T_Var;reflexivity.
Qed.
Lemma boundary_step src dst B ζ M :
 pure_steps (comp ζ (cplug (boundary_context src dst B) M))
  (comp (push ζ (VThunk (comp ζ M))) (adaptC src dst B (Force (var_vl 0)))).
Proof. econstructor; [intros;apply S_Beta|]. rewrite sub_vl1. constructor. Qed.

Section relation.
Context `{fplG Σ}.
Lemma empty_environment d δ γ γ' : ⊢ present_G d [] δ γ γ'.
Proof. iIntros "!>" ([|i] A Hi);discriminate. Qed.
Lemma expose_left B M : [] ⊢PLc M : B -> plC B = true ->
 ⊢ qC true [] (cplug (boundary_context false true B) M) (WG [] B (trc M)) (trC B).
Proof.
 intros Hm Hb. iIntros "!>" (δ ζ ξ) "_".
 cbn [WG Wvars]. rewrite -(proj2 old_wrapper B (trc M)).
 iApply (TT_expand _ _ _ _ _ (boundary_step false true B ζ M) (PS_refl _)).
 iApply (proj2 adapter_conversion B Hb left_literal public δ (push ζ (VThunk (comp ζ M))) ξ
       (Force (var_vl 0)) (trc M)).
 iApply (TT_expand _ _ _ (comp ζ M) (comp ξ (trc M)) (TTBoundary.pure_force _) (PS_refl _)).
 iApply (proj1 (proj2 raw_translated _ _ _ _ Hm) $! δ ζ ξ with "[]"). iApply empty_environment.
Qed.
Lemma expose_right B M : [] ⊢PLc M : B -> plC B = true ->
 ⊢ qC true [] (WG [] B (trc M)) (cplug (boundary_context false true B) M) (trC B).
Proof.
 intros Hm Hb. iIntros "!>" (δ ζ ξ) "_".
 cbn [WG Wvars]. rewrite -(proj2 old_wrapper B (trc M)).
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (boundary_step false true B ξ M)).
 iApply (proj2 adapter_conversion B Hb right_literal public δ ζ (push ξ (VThunk (comp ξ M)))
       (trc M) (Force (var_vl 0))).
 iApply (TT_expand _ _ _ (comp ζ (trc M)) (comp ξ M) (PS_refl _) (TTBoundary.pure_force _)).
 iApply (proj2 (proj2 raw_translated _ _ _ _ Hm) $! δ ζ ξ with "[]"). iApply empty_environment.
Qed.
End relation.

Theorem wrapped_is_boundary B M : [] ⊢PLc M : B -> plC B = true ->
 [] ⊢FPL cplug (boundary_context false true B) M ≅ WG [] B (trc M) : trC B.
Proof.
 intros Hm Hb. apply native_sound.
 - exact (proj1 (plug_typed _ _ _ _ (proj2 AlgebraAdequacy.embed_typed _ _ _ _ Hm)) _ _ _ (boundary_typed false true [] B Hb)).
 - exact (trW_typed [] M B Hm).
 - intros;apply expose_left;assumption.
 - intros;apply expose_right;assumption.
Qed.

Theorem literal_suffices B M N : [] ⊢PLc M : B -> [] ⊢PLc N : B -> plC B = true ->
 [] ⊢FPL M ≅ N : B -> [] ⊢FPL WG [] B (trc M) ≅ WG [] B (trc N) : trC B.
Proof.
 intros HM HN Hb H. eapply ctx_equiv_trans;[apply ctx_equiv_sym,wrapped_is_boundary; eassumption|].
 eapply ctx_equiv_trans; [|apply wrapped_is_boundary;eassumption].
 exact (ctx_equiv_cong _ _ _ _ _ _ _ _ H (boundary_typed false true [] B Hb)).
Qed.
Print Assumptions wrapped_is_boundary.
Print Assumptions literal_suffices.
