(* From the logic to L_OSum contexts, in the model:
     Γ ⨾ [] ⨾ [] ⊩ M =ᶜ[B̲] N   ⟹   for every L_OSum context C : Γ ⊢ B̲ ⇝ ⊢ Obs and every
                                   library good for the empty heap,
                                   ⌊C[M]⌋⁺ and ⌊C[N]⌋⁺ are related at Obs.
   L_OSum is L plus a free alloc : Alloc. C translates into an L context C' with alloc
   free (Language/ToLCtx.v), and the rest is L's own model:
     C ⇝ C'                                   C' : Δ ⊢ B̲ ⇝ alloc : Alloc ⊢ Obs, its hole at a
                                              renaming ξ that embeds Γ, alloc in Δ
                                              (toL_ctx_exists, toL_ctx_typed)
     Γ ⊨ ⌊M⌋ ≈ ⌊N⌋ : B̲                         the logic (deriv_models)
     Δ ⊨ ⌊Mξ⌋ ≈ ⌊Nξ⌋ : B̲                       weakened into the hole (models_hole); M is a
                                              term of L, so it translates to Mξ (toL_L)
     alloc : Alloc ⊨ ⌊C'[Mξ]⌋ ≈ ⌊C'[Nξ]⌋ : Obs   through C', an L context (ctx_congruence_L)
     ⊨ ⌊C[M]⌋⁺ ≈ ⌊C[N]⌋⁺ : Obs                 C[M] ⇝ C'[Mξ] (plug_toL); erasing it with the
                                              library's alloc is ⌊C[M]⌋⁺, and that alloc is
                                              in the PER of Alloc (models_compile)
   Nothing here depends on how the library works, only on its type: any realizer of
   Alloc will do. That the library behaves like the names of L_OSum is adequacy. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToL ToLCtx CtxEquiv.
From Revive.FreshParam.Model Require Export LogicSound AllocOk.
From Revive.FreshParam.Model Require Import ToLErase Congruence.
Import ListNotations.

(* an L term in Γ, renamed into the context Δ of a translated context's hole *)
Lemma models_hole Γ Δ ξ M N B :
  Forall (fun A => A ∈ᵛ L) Γ -> embeds ξ Γ Δ ->
  Γ ⊨c erc M ≈ erc N : B -> Δ ⊨c erc (ren_cm id id ξ M) ≈ erc (ren_cm id id ξ N) : B.
Proof.
  intros HΓ Hξ H. rewrite !(proj2 erase_ren). apply (models_renC Γ); [| exact H].
  intros x A E. rewrite (embeds_var _ _ _ _ _ Hξ E), (proj1 toL_id A); [reflexivity |].
  rewrite Forall_forall in HΓ. apply HΓ. eapply nth_error_In. exact E.
Qed.

Theorem deriv_ctx l Γ M N B C :
  lib_ok l [] -> Forall (fun A => A ∈ᵛ L) Γ ->
  Γ ⊢L_c M : B -> Γ ⊢L_c N : B -> Γ ⨾ [] ⨾ [] ⊩ M =ᶜ[B] N ->
  ctx_typed L_OSum C Γ B ->
  [] ⊨c compC l (cplug C M) ≈ compC l (cplug C N) : TObs.
Proof.
  intros [Ha _] HΓ HM HN D HC.
  (* C translates to an L context C', with alloc free and its hole at ξ *)
  destruct (proj1 (toL_ctx_exists Γ B) _ _ _ HC id) as (ξ & C' & HC').
  destruct (proj1 (toL_ctx_typed Γ B ξ) _ _ _ _ _ HC' _ embeds_closed) as (Δ & Hξ & HT).
  rewrite (proj2 toL_id B (proj2 typed_pl _ _ _ _ HM HΓ)) in HT.
  (* M and N, renamed by ξ, fill it *)
  apply (models_compile l _ (cplug C' (ren_cm id id ξ M)) _ (cplug C' (ren_cm id id ξ N)) TObs);
    [exact Ha | exact (proj1 (plug_toL _ _ _ _ _ (proj2 toL_L _ _ _ _ HM ξ)) _ _ _ _ _ HC')
    | exact (proj1 (plug_toL _ _ _ _ _ (proj2 toL_L _ _ _ _ HN ξ)) _ _ _ _ _ HC') |].
  exact (proj1 (ctx_congruence_L _ _ _ _ (models_hole _ _ _ _ _ _ HΓ Hξ (deriv_models Γ M N B HM HN D)))
           _ _ _ HT).
Qed.

(* the two compiled programs, as they are: related in the PER of Obs *)
Corollary deriv_ctx_obs l Γ M N B C :
  lib_ok l [] -> Forall (fun A => A ∈ᵛ L) Γ ->
  Γ ⊢L_c M : B -> Γ ⊢L_c N : B -> Γ ⨾ [] ⨾ [] ⊩ M =ᶜ[B] N ->
  ctx_typed L_OSum C Γ B ->
  forall η, ⟦ TObs ⟧ᶜᵖ η (compC l (cplug C M)) (compC l (cplug C N)).
Proof.
  intros Hl HΓ HM HN D HC η.
  pose proof (deriv_ctx l Γ M N B C Hl HΓ HM HN D HC (diag η) var_uv var_uv (wf_diag η)) as H.
  rewrite !instId'_uc in H. apply (diag_domC TObs η), H. intros [|x] A E; discriminate E.
Qed.
