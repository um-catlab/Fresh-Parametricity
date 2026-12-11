(* Semantic typing of the realizers' effects, as compatibility lemmas next to those of L
   (Model/Fundamental.v). The name library is realizer code built with these effects, so its
   PER proof is a composition of compatibility lemmas.
     choose:  M ≈ M' : B̲,  N ≈ N' : B̲   ⟹   choose M N ≈ choose M' N' : B̲
              both sides read the same bit of the same script, so take the same branch
     catch:   x : U (U B̲ → C̲) ⊢ M ≈ M' : B̲   ⟹   catch x. M ≈ catch x. M' : B̲
              for any C̲. The escape of a test's stack takes a thunk of B̲ and runs it under
              that stack, whatever stack it is called from: two escapes of a test's two
              stacks are related, at every result type C̲. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Fundamental EqSound.
Import ListNotations.

(* ---------- choose ---------- *)

Lemma choose_obsEq k k' L L' R R' :
  plug k L ∼ plug k' L' -> plug k R ∼ plug k' R' -> plug k (UChoose L R) ∼ plug k' (UChoose L' R').
Proof.
  intros HL HR s T HT. rewrite !choose_observes. unfold select.
  destruct (hd false s); [apply HR | apply HL]; exact HT.
Qed.

Lemma TTr_choose P Q S L L' R R' :
  TTr P Q S L L' -> TTr P Q S R R' -> TTr P Q S (UChoose L R) (UChoose L' R').
Proof. intros HL HR k k' Hk. apply choose_obsEq; [apply HL | apply HR]; exact Hk. Qed.

Lemma per_choose (P : CPER) L L' R R' : P L L' -> P R R' -> P (UChoose L R) (UChoose L' R').
Proof.
  intros HL HR. apply cper_closed. intros k k' Hk. apply choose_obsEq; apply Hk; assumption.
Qed.

Lemma compat_choose Γ M M' N N' B :
  Γ ⊨c M ≈ M' : B -> Γ ⊨c N ≈ N' : B -> Γ ⊨c UChoose M N ≈ UChoose M' N' : B.
Proof.
  intros HM HN ρ γ γ' Hρ HG. cbn [subst_uc].
  apply (relC_closed (denC B) ρ Hρ).
  - apply per_choose; eapply models_c_domL; eassumption.
  - apply per_choose; eapply models_c_domR; eassumption.
  - apply TTr_choose; apply TTr_incl; [apply HM | apply HN]; assumption.
Qed.

(* ---------- catch ---------- *)

(* a computation PER contains what its own tests cannot separate *)
Lemma per_of_TTr (P : CPER) c d : TTr P P P c d -> P c d.
Proof.
  intros H. apply cper_closed. apply (TTr_id P (cper_sym P) (cper_trans P)).
  revert H. apply TTr_sides; intros; apply TT_incl; assumption.
Qed.

(* the body of an escape, applied to a thunk, runs the thunk under the escape's stack *)
Lemma escape_body_obsEq h k M :
  plug h (UApp (ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0))))) (UThunk M)) ∼ plug k M.
Proof.
  eapply obsEq_trans; [| apply (escape_obsEq h k M)].
  apply obsEq_sym, (usteps_obsEq h). apply ustep1. apply US_App, US_Force.
Qed.

(* the escapes of a test's two stacks are related at U (U B̲ → C̲), for every C̲ *)
Lemma escape_rel ρ B C k k' :
  wf ρ -> dperp (⟦ B ⟧ᶜᵖ (envL ρ)) (⟦ B ⟧ᶜᵖ (envR ρ)) (⟦ B ⟧ᶜ ρ) k k' ->
  ⟦ TU (TArr (TU B) C) ⟧ᵛ ρ (escape k) (escape k').
Proof.
  intros Hρ (_ & _ & Hk). cbn. do 2 eexists. split; [reflexivity | split; [reflexivity |]].
  intros v w _ _ (c & d & -> & -> & Hcd).
  (* both sides run the thunks under k and k', whatever the stack *)
  assert (E : forall h h', plug h (UApp (ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0))))) (UThunk c))
                         ∼ plug h' (UApp (ULam (UAbort (plug (map (ren_uv shift) k') (UForce (var_uv 0))))) (UThunk d))).
  { intros h h'. eapply obsEq_trans; [apply escape_body_obsEq |].
    eapply obsEq_trans; [apply Hk, Hcd | apply obsEq_sym, escape_body_obsEq]. }
  (* each side alone does not depend on the stack either *)
  assert (EL : forall h h', plug h (UApp (ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0))))) (UThunk c))
                          ∼ plug h' (UApp (ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0))))) (UThunk c))).
  { intros h h'. eapply obsEq_trans; [apply escape_body_obsEq | apply obsEq_sym, escape_body_obsEq]. }
  assert (ER : forall h h', plug h (UApp (ULam (UAbort (plug (map (ren_uv shift) k') (UForce (var_uv 0))))) (UThunk d))
                          ∼ plug h' (UApp (ULam (UAbort (plug (map (ren_uv shift) k') (UForce (var_uv 0))))) (UThunk d))).
  { intros h h'. eapply obsEq_trans; [apply escape_body_obsEq | apply obsEq_sym, escape_body_obsEq]. }
  apply (relC_closed (denC C) ρ Hρ).
  - apply cper_closed. intros h h' _. apply EL.
  - apply cper_closed. intros h h' _. apply ER.
  - intros h h' _. apply E.
Qed.

(* the core of catch: a test's two stacks give related escapes, so the bodies run related *)
Lemma catch_TTr Γ M M' B C ρ γ γ' :
  (TU (TArr (TU B) C) :: Γ) ⊨c M ≈ M' : B -> wf ρ -> ⟦ Γ ⟧ ρ γ γ' ->
  TTr (⟦ B ⟧ᶜᵖ (envL ρ)) (⟦ B ⟧ᶜᵖ (envR ρ)) (⟦ B ⟧ᶜ ρ)
      (UCatch (subst_uc (up_uv_uv γ) M)) (UCatch (subst_uc (up_uv_uv γ') M')).
Proof.
  intros H Hρ HG k k' Hk.
  eapply obsEq_trans; [apply catch_obsEq |]. eapply obsEq_trans; [| apply obsEq_sym, catch_obsEq].
  rewrite !usubst1_up. destruct Hk as (HkL & HkR & Hkk). apply Hkk. apply H; [exact Hρ |].
  apply ctxRel_cons; [exact HG | exact (escape_rel ρ B C k k' Hρ (conj HkL (conj HkR Hkk))) | |].
  - apply diag_domV. apply (escape_rel (diag (envL ρ)) B C k k (wf_diag _)).
    refine (conj HkL (conj HkL _)). eapply perp_anti; [| exact HkL]. intros c d. apply (relC_diag (denC B)).
  - apply diag_domV. apply (escape_rel (diag (envR ρ)) B C k' k' (wf_diag _)).
    refine (conj HkR (conj HkR _)). eapply perp_anti; [| exact HkR]. intros c d. apply (relC_diag (denC B)).
Qed.

Lemma compat_catch Γ M M' B C :
  (TU (TArr (TU B) C) :: Γ) ⊨c M ≈ M' : B -> Γ ⊨c UCatch M ≈ UCatch M' : B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn [subst_uc].
  apply (relC_closed (denC B) ρ Hρ).
  - apply per_of_TTr. eapply TTr_mono; [intros c d; apply (relC_diag (denC B) (envL ρ)) |].
    exact (catch_TTr Γ M M B C (diag (envL ρ)) γ γ ((eq_transC _ _ _ _ _ H (eq_symC _ _ _ _ H))) (wf_diag _) (ctxRel_diagL _ _ _ _ HG)).
  - apply per_of_TTr. eapply TTr_mono; [intros c d; apply (relC_diag (denC B) (envR ρ)) |].
    exact (catch_TTr Γ M' M' B C (diag (envR ρ)) γ' γ' ((eq_transC _ _ _ _ _ (eq_symC _ _ _ _ H) H)) (wf_diag _) (ctxRel_diagR _ _ _ _ HG)).
  - exact (catch_TTr Γ M M' B C ρ γ γ' H Hρ HG).
Qed.
