(* Erasing a translation (Language/ToLTerm.v) gives the compilation (Compile.v):
     Γ ⊢ M ⇝[ξ] M' : B̲   ⟹   ⌊M'⌋ with alloc := a  =  ⌊M⌋⁺   for the library l whose alloc is a
   Erasure drops the type applications, so the types the derivation chose for new and
   rec_OSum do not matter, and the library code of ToLTerm.v erases to that of Compile.v.
   In general M' is under the renaming ξ, so the statement substitutes: σ sends variable
   ξ n to τ n, for each variable n of Γ, and alloc's variable to a. Then σ applied to ⌊M'⌋
   is τ applied to ⌊M⌋⁺ (agree, below). a must be closed, as Compile.v uses it under binders.

   With it, a closed program is related to another in the model when the erasures of
   their translations are, in the context alloc : Alloc, and alloc is good (models_compile). *)

From Stdlib Require Import List Lia.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToLTerm.
From Revive.FreshParam.Model Require Export AllocOk.
Import ListNotations.

(* ---------- Substitutions that agree ---------- *)

(* σ, read through ξ, is τ on the first k variables, and a at alloc (variable k) *)
Definition agree (k : nat) (ξ : nat -> nat) (σ τ : nat -> uv) (a : uv) : Prop :=
  (forall n, n < k -> σ (ξ n) = τ n) /\ σ (ξ k) = a.

(* under a binder of both *)
Lemma agree_up k ξ σ τ a :
  closed_uv a -> agree k ξ σ τ a -> agree (S k) (up_ren ξ) (up_uv_uv σ) (up_uv_uv τ) a.
Proof.
  intros Ha [H1 H2]. split.
  - intros [|n] Hn; [reflexivity |]. cbn. unfold funcomp. rewrite H1 by lia. reflexivity.
  - cbn. unfold funcomp. rewrite H2. apply closed_ren, Ha.
Qed.

(* past a binder of the library code, which the compilation renames past *)
Lemma agree_skip k ξ σ τ a :
  closed_uv a -> agree k ξ σ τ a -> agree k (funcomp shift ξ) (up_uv_uv σ) (funcomp (ren_uv shift) τ) a.
Proof.
  intros Ha [H1 H2]. split.
  - intros n Hn. cbn. unfold funcomp. rewrite H1 by exact Hn. reflexivity.
  - cbn. unfold funcomp. rewrite H2. apply closed_ren, Ha.
Qed.

Lemma agree_sh2 k ξ σ τ a :
  closed_uv a -> agree k ξ σ τ a ->
  agree k (funcomp sh2 ξ) (up_uv_uv (up_uv_uv σ)) (funcomp (ren_uv shift) (funcomp (ren_uv shift) τ)) a.
Proof. intros Ha H. exact (agree_skip _ _ _ _ _ Ha (agree_skip _ _ _ _ _ Ha H)). Qed.

Lemma agree_sh3 k ξ σ τ a :
  closed_uv a -> agree k ξ σ τ a ->
  agree k (funcomp sh3 ξ) (up_uv_uv (up_uv_uv (up_uv_uv σ)))
    (funcomp (ren_uv shift) (funcomp (ren_uv shift) (funcomp (ren_uv shift) τ))) a.
Proof. intros Ha H. exact (agree_skip _ _ _ _ _ Ha (agree_sh2 _ _ _ _ _ Ha H)). Qed.

Lemma agree_var k ξ σ τ a n : agree k ξ σ τ a -> n < k -> σ (ξ n) = τ n.
Proof. intros [H _]. apply H. Qed.

Lemma length_shiftV Γ : length (shiftV Γ) = length Γ.
Proof. apply length_map. Qed.

Lemma length_shiftC Γ : length (shiftC Γ) = length Γ.
Proof. apply length_map. Qed.

(* ---------- The library code erases to the compiled library code ---------- *)

Lemma erase_inj σ τ s' V' s V :
  subst_uv σ (erv s') = subst_uv τ s ->
  subst_uv (up_uv_uv (up_uv_uv σ)) (erv V') = subst_uv (funcomp (ren_uv shift) (funcomp (ren_uv shift) τ)) V ->
  subst_uv σ (erv (injT s' V')) = subst_uv τ (injU s V).
Proof. intros Hs HV. cbn. rewrite Hs, HV, renSubst_uv. reflexivity. Qed.

Lemma erase_new σ τ k a A B M' M :
  σ k = a -> closed_uv a ->
  subst_uc (up_uv_uv σ) (erc M') = subst_uc (up_uv_uv τ) M ->
  subst_uc σ (erc (newT (var_vl k) A B M')) = subst_uc τ (newU a M).
Proof. intros E Ha HM. cbn. rewrite E, HM, Ha. reflexivity. Qed.

Lemma erase_match σ τ s' V' A B M' N' s V M N :
  subst_uv σ (erv s') = subst_uv τ s ->
  subst_uv (up_uv_uv (up_uv_uv σ)) (erv V') = subst_uv (funcomp (ren_uv shift) (funcomp (ren_uv shift) τ)) V ->
  subst_uc (up_uv_uv (up_uv_uv (up_uv_uv (up_uv_uv σ)))) (erc M') =
    subst_uc (up_uv_uv (funcomp (ren_uv shift) (funcomp (ren_uv shift) (funcomp (ren_uv shift) τ)))) M ->
  subst_uc (up_uv_uv (up_uv_uv (up_uv_uv σ))) (erc N') =
    subst_uc (funcomp (ren_uv shift) (funcomp (ren_uv shift) (funcomp (ren_uv shift) τ))) N ->
  subst_uc σ (erc (matchT s' V' A B M' N')) = subst_uc τ (recOSumU s V M N).
Proof.
  intros Hs HV HM HN. cbn. rewrite Hs, HV, HM, HN, renSubst_uv, !renSubst_uc.
  erewrite (ext_uc (funcomp _ (up_ren sh3))); [reflexivity | intros [|n]; reflexivity].
Qed.

(* ---------- Erasure ---------- *)

Theorem erase_toL l :
  closed_uv (lalloc l) ->
  (forall ξ Γ V V' A, Γ ⊢v V ⇝[ξ] V' : A -> forall σ τ, agree (length Γ) ξ σ τ (lalloc l) ->
     subst_uv σ (erv V') = subst_uv τ (compV l V)) /\
  (forall ξ Γ M M' B, Γ ⊢c M ⇝[ξ] M' : B -> forall σ τ, agree (length Γ) ξ σ τ (lalloc l) ->
     subst_uc σ (erc M') = subst_uc τ (compC l M)).
Proof.
  intros Ha. apply tr_ind; intros; cbn [erv erc compV compC length] in *;
    rewrite ?length_shiftV, ?length_shiftC in *.
  - (* var *) cbn. eapply agree_var; [eassumption |]. apply nth_error_Some. congruence.
  - (* true *) reflexivity.
  - (* false *) reflexivity.
  - (* pair *) cbn. f_equal; auto.
  - (* thunk *) cbn. f_equal; auto.
  - (* inj *) apply erase_inj; [apply H | apply H0, agree_sh2]; assumption.
  - (* force *) cbn. f_equal; auto.
  - (* λ *) cbn. f_equal. apply H, agree_up; assumption.
  - (* app *) cbn. f_equal; auto.
  - (* ΛX *) auto.
  - (* M[A] *) auto.
  - (* ΛX̲ *) auto.
  - (* M[B̲] *) auto.
  - (* rec_𝔹 *) cbn. f_equal; auto.
  - (* rec_× *) cbn. f_equal; [apply H | apply H0, agree_up, agree_up]; assumption.
  - (* halt *) cbn. f_equal; auto.
  - (* ℧ *) reflexivity.
  - (* fix *) cbn. f_equal. apply H, agree_up; assumption.
  - (* new *) apply erase_new; [apply H0 | exact Ha | apply H, agree_up; assumption].
  - (* rec_OSum *)
    apply erase_match; [apply H | apply H0, agree_sh2 | apply H1, agree_up, agree_sh3 | apply H2, agree_sh3];
      assumption.
Qed.

(* ---------- In the model ---------- *)

(* the hole for alloc, filled by a good alloc *)
Lemma ctxRel_alloc ρ γ γ' a :
  wf ρ -> alloc_ok a -> ⟦ [] ⟧ ρ γ γ' -> ⟦ [Alloc] ⟧ ρ (scons a γ) (scons a γ').
Proof.
  intros Hρ [_ Ha] HG. apply ctxRel_cons; [exact HG | apply Ha, Hρ | |];
    apply diag_domV, Ha, wf_diag.
Qed.

(* closed programs are related when the erasures of their translations are, given alloc *)
Theorem models_compile l P P' Q Q' B B' :
  alloc_ok (lalloc l) ->
  [] ⊢c P ⇝[id] P' : B -> [] ⊢c Q ⇝[id] Q' : B ->
  [Alloc] ⊨c erc P' ≈ erc Q' : B' ->
  [] ⊨c compC l P ≈ compC l Q : B'.
Proof.
  intros Ha HP HQ H ρ γ γ' Hρ HG.
  assert (Hag : forall γ, agree 0 id (scons (lalloc l) γ) γ (lalloc l)) by (split; [intros n Hn; lia | reflexivity]).
  rewrite <- (proj2 (erase_toL l (proj1 Ha)) _ _ _ _ _ HP _ _ (Hag γ)),
          <- (proj2 (erase_toL l (proj1 Ha)) _ _ _ _ _ HQ _ _ (Hag γ')).
  apply H; [exact Hρ | apply ctxRel_alloc; assumption].
Qed.
