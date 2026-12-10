(* Soundness of the equational theory of L in the model: equal terms, erased, are
   semantically equivalent.
     Γ ⊢L M ≡ N : B̲   ⟹   Γ ⊨ ⌊M⌋ ≈ ⌊N⌋ : B̲
   By induction on the derivation, citing one lemma per rule:
     reflexivity     the fundamental lemma
     symmetry        swap the two sides of the environment (eq_sym)
     transitivity    the relation of a type is closed under its right PER (eq_trans)
     congruence      the compatibility lemmas of Fundamental.v
     β, μ, ℧         anti-reduction: the left side steps to the right (eq_beta_…, eq_fix,
                     eq_err_app)
     η               for U and →, anti-reduction (eq_eta_…); for ∀ the two sides erase to
                     the same realizer *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import EqTheory.
From Revive.FreshParam.Model Require Export Fundamental.
Import ListNotations.

(* ---------- Substitution ---------- *)

Lemma subst_usubst1 γ M V : subst_uc γ (usubst1 M V) = subst_uc (scons (subst_uv γ V) γ) M.
Proof. unfold usubst1. rewrite substSubst_uc. apply ext_uc. intros [|n]; reflexivity. Qed.

Lemma subst_usubst2 γ M V W :
  subst_uc γ (usubst2 M V W) = subst_uc (scons (subst_uv γ W) (scons (subst_uv γ V) γ)) M.
Proof. unfold usubst2. rewrite substSubst_uc. apply ext_uc. intros [|[|n]]; reflexivity. Qed.

(* semantic substitution: a semantically typed term for the innermost variable *)
Lemma models_subst1 Γ A M V B : (A :: Γ) ⊨c M : B -> Γ ⊨v V : A -> Γ ⊨c usubst1 M V : B.
Proof.
  intros HM HV ρ γ γ' Hρ HG. rewrite !subst_usubst1. apply HM; [exact Hρ |].
  apply ctxRel_cons; [exact HG | apply HV; assumption | eapply models_v_domL | eapply models_v_domR]; eassumption.
Qed.

Lemma models_subst2 Γ A A' M V W B :
  (A' :: A :: Γ) ⊨c M : B -> Γ ⊨v V : A -> Γ ⊨v W : A' -> Γ ⊨c usubst2 M V W : B.
Proof.
  intros HM HV HW ρ γ γ' Hρ HG. rewrite !subst_usubst2. apply HM; [exact Hρ |].
  apply ctxRel_cons; [apply ctxRel_cons; [exact HG | | |] | | |];
    first [apply HV | apply HW | eapply models_v_domL | eapply models_v_domR]; eassumption.
Qed.

(* ---------- Anti-reduction ---------- *)

Lemma models_antired Γ M M' N N' B :
  (forall γ, subst_uc γ M ⤳* subst_uc γ M') -> (forall γ, subst_uc γ N ⤳* subst_uc γ N') ->
  Γ ⊨c M' ≈ N' : B -> Γ ⊨c M ≈ N : B.
Proof.
  intros HM HN H ρ γ γ' Hρ HG.
  exact (rc_antired B ρ _ _ _ _ Hρ (HM γ) (HN γ')
           (models_c_domL _ _ _ _ _ _ _ H HG) (models_c_domR _ _ _ _ _ _ _ H HG) (H _ _ _ Hρ HG)).
Qed.

(* the left side takes one step to the right one *)
Lemma models_antired_step Γ M N B :
  (forall γ, subst_uc γ M ⤳ subst_uc γ N) -> Γ ⊨c N : B -> Γ ⊨c M ≈ N : B.
Proof.
  intros Hs H. apply (models_antired _ _ N _ N); [intros γ; apply ustep1, Hs | intros γ; constructor | exact H].
Qed.

(* ---------- Equivalence ---------- *)

Lemma eq_symV Γ V W A : Γ ⊨v V ≈ W : A -> Γ ⊨v W ≈ V : A.
Proof.
  intros H ρ γ γ' Hρ HG.
  exact (proj1 (relV_swap (denV A) ρ _ _) (H _ _ _ (wf_rconv _ Hρ) (ctxRel_conv _ _ _ _ HG))).
Qed.

Lemma eq_symC Γ M N B : Γ ⊨c M ≈ N : B -> Γ ⊨c N ≈ M : B.
Proof.
  intros H ρ γ γ' Hρ HG.
  exact (proj1 (relC_swap (denC B) ρ _ _) (H _ _ _ (wf_rconv _ Hρ) (ctxRel_conv _ _ _ _ HG))).
Qed.

Lemma eq_transV Γ V V' W A : Γ ⊨v V ≈ V' : A -> Γ ⊨v V' ≈ W : A -> Γ ⊨v V ≈ W : A.
Proof.
  intros H1 H2 ρ γ γ' Hρ HG. destruct (relV_sat (denV A) ρ Hρ) as [_ Hr].
  apply (Hr _ _ (subst_uv γ' V')); [exact (H1 _ _ _ Hρ HG) |].
  exact (diag_domV _ _ _ _ (H2 _ _ _ (wf_diag _) (ctxRel_diagR _ _ _ _ HG))).
Qed.

Lemma eq_transC Γ M M' N B : Γ ⊨c M ≈ M' : B -> Γ ⊨c M' ≈ N : B -> Γ ⊨c M ≈ N : B.
Proof.
  intros H1 H2 ρ γ γ' Hρ HG. destruct (relC_sat (denC B) ρ Hρ) as [_ Hr].
  apply (Hr _ _ (subst_uc γ' M')); [exact (H1 _ _ _ Hρ HG) |].
  exact (diag_domC _ _ _ _ (H2 _ _ _ (wf_diag _) (ctxRel_diagR _ _ _ _ HG))).
Qed.

(* ---------- β, μ and ℧ ---------- *)

Lemma eq_beta_force Γ M B : Γ ⊨c M : B -> Γ ⊨c UForce (UThunk M) ≈ M : B.
Proof. apply models_antired_step. intros γ. exact (US_Force (subst_uc γ M)). Qed.

Lemma eq_beta_lam Γ A M V B :
  (A :: Γ) ⊨c M : B -> Γ ⊨v V : A -> Γ ⊨c UApp (ULam M) V ≈ usubst1 M V : B.
Proof.
  intros HM HV. apply models_antired_step; [| exact (models_subst1 _ _ _ _ _ HM HV)].
  intros γ. rewrite subst_usubst1, <- usubst1_up. exact (US_Beta _ _).
Qed.

Lemma eq_beta_true Γ M N B : Γ ⊨c M : B -> Γ ⊨c URecB UTru M N ≈ M : B.
Proof. apply models_antired_step. intros γ. exact (US_RecT _ _). Qed.

Lemma eq_beta_false Γ M N B : Γ ⊨c N : B -> Γ ⊨c URecB UFls M N ≈ N : B.
Proof. apply models_antired_step. intros γ. exact (US_RecF _ _). Qed.

Lemma eq_beta_prod Γ A A' M V W B :
  (A' :: A :: Γ) ⊨c M : B -> Γ ⊨v V : A -> Γ ⊨v W : A' ->
  Γ ⊨c URecProd (UPair V W) M ≈ usubst2 M V W : B.
Proof.
  intros HM HV HW. apply models_antired_step; [| exact (models_subst2 _ _ _ _ _ _ _ HM HV HW)].
  intros γ. rewrite subst_usubst2, <- usubst2_up. exact (US_RecProd _ _ _).
Qed.

Lemma eq_fix Γ B M : (TU B :: Γ) ⊨c M : B -> Γ ⊨c UFix M ≈ usubst1 M (UThunk (UFix M)) : B.
Proof.
  intros HM. apply models_antired_step; [| exact (models_subst1 _ _ _ _ _ HM (compat_thunk _ _ _ _ (compat_fix _ _ _ _ HM)))].
  intros γ. rewrite subst_usubst1, <- usubst1_up. exact (US_Fix _).
Qed.

Lemma eq_err_app Γ V B : Γ ⊨c UApp UErr V ≈ UErr : B.
Proof. apply models_antired_step; [intros γ; exact (US_ErrApp _) | apply compat_err]. Qed.

(* ---------- η ---------- *)

Lemma eq_eta_u Γ V B : Γ ⊨v V : TU B -> Γ ⊨v UThunk (UForce V) ≈ V : TU B.
Proof.
  intros HV ρ γ γ' Hρ HG.
  pose proof (HV ρ γ γ' Hρ HG) as (c & d & E1 & E2 & H).
  pose proof (HV _ _ _ (wf_diag (envL ρ)) (ctxRel_diagL _ _ _ _ HG)) as (c1 & c2 & F1 & _ & HL).
  pose proof (HV _ _ _ (wf_diag (envR ρ)) (ctxRel_diagR _ _ _ _ HG)) as (d1 & d2 & _ & G2 & HR).
  rewrite E1 in F1. injection F1 as <-. rewrite E2 in G2. injection G2 as <-.
  cbn. rewrite E1, E2. do 2 eexists. split; [reflexivity | split; [reflexivity |]].
  exact (rc_antired B ρ _ _ _ _ Hρ (ustep1 _ _ (US_Force c)) (USt_refl d)
           (cdom_l _ _ _ (diag_domC _ _ _ _ HL)) (cdom_r _ _ _ (diag_domC _ _ _ _ HR)) H).
Qed.

(* λx. M x, applied, steps to M applied *)
Lemma eta_lam_step γ M w :
  UApp (subst_uc γ (ULam (UApp (ren_uc shift M) (var_uv 0)))) w ⤳ UApp (subst_uc γ M) w.
Proof.
  assert (E : usubst1 (subst_uc (up_uv_uv γ) (UApp (ren_uc shift M) (var_uv 0))) w = UApp (subst_uc γ M) w).
  { rewrite usubst1_up. simpl. rewrite renSubst_uc. reflexivity. }
  rewrite <- E. exact (US_Beta _ _).
Qed.

Lemma eq_eta_arr Γ M A B :
  Γ ⊨c M : TArr A B -> Γ ⊨c M ≈ ULam (UApp (ren_uc shift M) (var_uv 0)) : TArr A B.
Proof.
  intros HM ρ γ γ' Hρ HG v w Hv Hw Hr.
  apply (rc_antired B ρ _ (UApp (subst_uc γ M) v) _ (UApp (subst_uc γ' M) w) Hρ
           (USt_refl _) (ustep1 _ _ (eta_lam_step γ' M w))).
  - exact (models_c_domL _ _ _ _ _ _ _ HM HG v v Hv Hv Hv).
  - exact (models_c_domR _ _ _ _ _ _ _ HM HG w w Hw Hw Hw).
  - exact (HM ρ γ γ' Hρ HG v w Hv Hw Hr).
Qed.

(* ---------- Soundness ---------- *)

Theorem eq_sound :
  (forall Γ V W A, Γ ⊢L_v V ≡ W : A -> Γ ⊨v erv V ≈ erv W : A) /\
  (forall Γ M N B, Γ ⊢L_c M ≡ N : B -> Γ ⊨c erc M ≈ erc N : B).
Proof.
  apply eq_ind; intros; cbn [erv erc].
  (* values *)
  - (* refl *) eapply (proj1 fundamental); eassumption.
  - (* sym *) apply eq_symV; assumption.
  - (* trans *) eapply eq_transV; eassumption.
  - (* pair *) apply compat_pair; assumption.
  - (* thunk *) apply compat_thunk; assumption.
  - (* η U *) apply eq_eta_u. eapply (proj1 fundamental); eassumption.
  (* computations *)
  - (* refl *) eapply (proj2 fundamental); eassumption.
  - (* sym *) apply eq_symC; assumption.
  - (* trans *) eapply eq_transC; eassumption.
  - (* force *) apply compat_force; assumption.
  - (* λ *) apply compat_lam; assumption.
  - (* app *) eapply compat_app; eassumption.
  - (* ΛX *) apply compat_tlamV; assumption.
  - (* M[A] *) apply compat_tappV; assumption.
  - (* ΛX̲ *) apply compat_tlamC; assumption.
  - (* M[B̲] *) apply compat_tappC; assumption.
  - (* rec_𝔹 *) apply compat_recB; assumption.
  - (* rec_× *) eapply compat_recProd; eassumption.
  - (* halt *) apply compat_halt; assumption.
  - (* fix *) apply compat_fix; assumption.
  - (* β U *) apply eq_beta_force. eapply (proj2 fundamental); eassumption.
  - (* β λ *) rewrite erase_vsubst1.
    eapply eq_beta_lam; [eapply (proj2 fundamental) | eapply (proj1 fundamental)]; eassumption.
  - (* β ∀X: both sides erase to M *) rewrite erase_tsubstV.
    apply compat_tappV, compat_tlamV. eapply (proj2 fundamental); eassumption.
  - (* β ∀X̲ *) rewrite erase_tsubstC.
    apply compat_tappC, compat_tlamC. eapply (proj2 fundamental); eassumption.
  - (* β true *) apply eq_beta_true. eapply (proj2 fundamental); eassumption.
  - (* β false *) apply eq_beta_false. eapply (proj2 fundamental); eassumption.
  - (* β × *) rewrite erase_vsubst2.
    eapply eq_beta_prod; [eapply (proj2 fundamental) | eapply (proj1 fundamental) | eapply (proj1 fundamental)];
      eassumption.
  - (* μ *) rewrite erase_vsubst1. cbn [erv erc].
    apply eq_fix. eapply (proj2 fundamental); eassumption.
  - (* η → *) rewrite (proj2 erase_ren).
    apply eq_eta_arr. eapply (proj2 fundamental); eassumption.
  - (* η ∀X: both sides erase to M *) rewrite (proj2 erase_ren), rinstId'_uc.
    eapply (proj2 fundamental); eassumption.
  - (* η ∀X̲ *) rewrite (proj2 erase_ren), rinstId'_uc.
    eapply (proj2 fundamental); eassumption.
  - (* ℧ · V *) apply eq_err_app.
  - (* ℧[A] *) apply compat_err.
  - (* ℧[B̲] *) apply compat_err.
Qed.
