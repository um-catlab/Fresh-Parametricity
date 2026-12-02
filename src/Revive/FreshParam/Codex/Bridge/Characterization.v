(* Contextual equivalence of wrapped programs is exactly contextual
   equivalence of the literal embeddings, at arbitrary closed interfaces. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import Literal Reentry TTSound MixedConversion TTBoundary WrapperSubst.

Definition signature (tag : bool) := if tag then public else literal.
Section back.
Context `{fplG Σ}.
Lemma native_face tag B δ m n : bc (signature tag) B δ m n = tC true (viewC tag B) δ m n.
Proof. destruct tag;reflexivity. Qed.
Lemma sides tag : left_case (signature tag) = tag /\ right_case (signature tag) = tag.
Proof. destruct tag;split;reflexivity. Qed.
Lemma context_realizes_left src dst B M : plC B=true -> [] ∣ [] ⊢FPLc M : viewC src B ->
 ⊢ qC true [] (cplug (boundary_context src dst B) M) (adaptC src dst B M) (viewC dst B).
Proof.
 intros HB HM. iIntros "!>" (δ ζ ξ) "_".
 iApply (TT_expand _ _ _ _ _ (boundary_step src dst B ζ M) (PS_refl _)).
 pose proof (proj2 adapter_conversion B HB (signature src) (signature dst) δ
   (push ζ (VThunk (comp ζ M))) ξ (Force (var_vl 0)) M) as Hc.
 rewrite !native_face (proj1 (sides src)) (proj2 (sides src)) (proj1 (sides dst)) (proj2 (sides dst)) in Hc.
 iApply Hc.
 iApply (TT_expand _ _ _ _ _ (TTBoundary.pure_force _) (PS_refl _)).
 iApply (ttfund_c _ _ _ HM $! δ ζ ξ with "[]"). iIntros "!>" ([|i] A Hi);discriminate.
Qed.
Lemma context_realizes_right src dst B M : plC B=true -> [] ∣ [] ⊢FPLc M : viewC src B ->
 ⊢ qC true [] (adaptC src dst B M) (cplug (boundary_context src dst B) M) (viewC dst B).
Proof.
 intros HB HM. iIntros "!>" (δ ζ ξ) "_".
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (boundary_step src dst B ξ M)).
 pose proof (proj2 adapter_conversion B HB (signature src) (signature dst) δ
   ζ (push ξ (VThunk (comp ξ M))) M (Force (var_vl 0))) as Hc.
 rewrite !native_face (proj1 (sides src)) (proj2 (sides src)) (proj1 (sides dst)) (proj2 (sides dst)) in Hc.
 iApply Hc.
 iApply (TT_expand _ _ _ _ _ (PS_refl _) (TTBoundary.pure_force _)).
 iApply (ttfund_c _ _ _ HM $! δ ζ ξ with "[]"). iIntros "!>" ([|i] A Hi);discriminate.
Qed.
End back.
Lemma context_realizes_adapter src dst B M : plC B=true -> [] ∣ [] ⊢FPLc M : viewC src B ->
 [] ⊢FPL cplug (boundary_context src dst B) M ≅ adaptC src dst B M : viewC dst B.
Proof.
 intros HB HM. apply native_sound.
 - eapply (proj1 (plug_typed _ _ _ _ HM)),boundary_typed,HB.
 - eapply (proj2 adapters_typed);eassumption.
 - intros;apply context_realizes_left;assumption.
 - intros;apply context_realizes_right;assumption.
Qed.

Theorem closed_characterization B M N : [] ⊢PLc M : B -> [] ⊢PLc N : B -> plC B=true ->
 ([] ⊢FPL WG [] B (trc M) ≅ WG [] B (trc N) : trC B <-> [] ⊢FPL M ≅ N : B).
Proof.
 intros HM HN HB. split;[|apply literal_suffices;assumption]. intro H.
 assert (Ym := ordinary_reentry [] B M ltac:(constructor) HB HM).
 assert (Yn := ordinary_reentry [] B N ltac:(constructor) HB HN).
 assert (Em := context_realizes_adapter true false B _ HB (trW_typed [] M B HM)).
 assert (En := context_realizes_adapter true false B _ HB (trW_typed [] N B HN)).
 eapply ctx_equiv_trans;[apply ctx_equiv_sym,Ym|].
 eapply ctx_equiv_trans;[apply ctx_equiv_sym,Em|].
 eapply ctx_equiv_trans;[exact (ctx_equiv_cong _ _ _ _ _ _ _ _ H (boundary_typed true false [] B HB))|].
 eapply ctx_equiv_trans;[exact En|exact Yn].
Qed.
Print Assumptions closed_characterization.
