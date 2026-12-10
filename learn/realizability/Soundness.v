Require Import core unscoped PER Scoping OpSem UCBPV Erasure ClosedReturns Typing EqTheory Fundamental.

(* Soundness of the equational theory: equal terms have related trackers.
   By induction on the equality derivation; one case per rule of
   EqTheory.v, in constructor order. *)



(*
  Equality Rules
    refl - follows from the fundamental lemma
    sym - we land in a PER, which is sym
    trans - we land in a PER, which is trans

  Congruence Rules
    each is the compatibility lemma for its term former (Fundamental.v)

  
*)

(* ---- Erase-and-close commutes with the substitutions in the rules -- *)

Lemma eraseCl_cm_inst1 V M σ :
  eraseCl_cm (inst1 V M) σ = eraseCl_cm M (scons (eraseCl_vl V σ) σ).
Proof.
  apply closed_comp_ext.
  change (eraseCl_cm' (inst1 V M) σ = eraseCl_cm' M (scons (eraseCl_vl V σ) σ)).
  unfold eraseCl_cm', inst1.
  rewrite (proj2 erase_subst M var_vty (scons V var_vl) (scons (erase_vl V) var_uvl))
    by (intros [|i]; reflexivity).
  apply compSubstSubst_ucm. intros [|i]; reflexivity.
Qed.

Lemma eraseCl_cm_inst2 V W M σ :
  eraseCl_cm (inst2 V W M) σ
  = eraseCl_cm M (scons (eraseCl_vl W σ) (scons (eraseCl_vl V σ) σ)).
Proof.
  apply closed_comp_ext.
  change (eraseCl_cm' (inst2 V W M) σ
          = eraseCl_cm' M (scons (eraseCl_vl W σ) (scons (eraseCl_vl V σ) σ))).
  unfold eraseCl_cm', inst2.
  rewrite (proj2 erase_subst M var_vty (scons W (scons V var_vl))
             (scons (erase_vl W) (scons (erase_vl V) var_uvl)))
    by (intros [|[|i]]; reflexivity).
  apply compSubstSubst_ucm. intros [|[|i]]; reflexivity.
Qed.

(* Type substitution is invisible after erasure. *)
Lemma eraseCl_cm_instT A M σ :
  eraseCl_cm (instT A M) σ = eraseCl_cm (TAppV (TLamV M) A) σ.
Proof.
  apply closed_comp_ext.
  change (eraseCl_cm' (instT A M) σ = eraseCl_cm' M σ).
  unfold eraseCl_cm', instT.
  rewrite (proj2 erase_subst M (scons A var_vty) var_vl var_uvl) by (intro; reflexivity).
  rewrite (idSubst_ucm var_uvl (fun _ => eq_refl)). reflexivity.
Qed.

(* General forms: a renaming or substitution of the term becomes a
   change of closing substitution, given pointwise. *)
Lemma eraseCl_cm_ren M ξt ξv (σ τ : ClosingSub) :
  (forall i, σ (ξv i) = τ i) ->
  eraseCl_cm (ren_cm ξt ξv M) σ = eraseCl_cm M τ.
Proof.
  intro H. apply closed_comp_ext.
  change (eraseCl_cm' (ren_cm ξt ξv M) σ = eraseCl_cm' M τ).
  unfold eraseCl_cm'. rewrite (proj2 erase_ren).
  apply compRenSubst_ucm. intro i. exact (f_equal (@proj1_sig _ _) (H i)).
Qed.

Lemma eraseCl_cm_subst M θ τv (σ σ' : ClosingSub) :
  (forall i, eraseCl_vl (τv i) σ = σ' i) ->
  eraseCl_cm (subst_cm θ τv M) σ = eraseCl_cm M σ'.
Proof.
  intro H. apply closed_comp_ext.
  change (eraseCl_cm' (subst_cm θ τv M) σ = eraseCl_cm' M σ').
  unfold eraseCl_cm'.
  rewrite (proj2 erase_subst M θ τv (fun i => erase_vl (τv i))) by (intro; reflexivity).
  apply compSubstSubst_ucm. intro i. exact (f_equal (@proj1_sig _ _) (H i)).
Qed.

Lemma eraseCl_cm_wkV M V σ : eraseCl_cm (wkV M) (scons V σ) = eraseCl_cm M σ.
Proof. apply eraseCl_cm_ren. intro; reflexivity. Qed.

Lemma eraseCl_cm_wkT M σ : eraseCl_cm (wkT M) σ = eraseCl_cm M σ.
Proof. apply eraseCl_cm_ren. intro; reflexivity. Qed.

Lemma erase_cm_wkT M : erase_cm (wkT M) = erase_cm M.
Proof. unfold wkT. rewrite (proj2 erase_ren). apply rinstId'_ucm. Qed.

Lemma eraseCl_cm_pair_sub M a b σ :
  eraseCl_cm (subst_cm var_vty pair_sub M) (scons b (scons a σ))
  = eraseCl_cm M (scons (closed_pair a b) σ).
Proof. apply eraseCl_cm_subst. intros [|i]; apply closed_val_ext; reflexivity. Qed.

Lemma eraseCl_cm_inl_sub M a σ :
  eraseCl_cm (subst_cm var_vty (inj_sub VInl) M) (scons a σ)
  = eraseCl_cm M (scons (closed_inl a) σ).
Proof. apply eraseCl_cm_subst. intros [|i]; apply closed_val_ext; reflexivity. Qed.

Lemma eraseCl_cm_inr_sub M b σ :
  eraseCl_cm (subst_cm var_vty (inj_sub VInr) M) (scons b σ)
  = eraseCl_cm M (scons (closed_inr b) σ).
Proof. apply eraseCl_cm_subst. intros [|i]; apply closed_val_ext; reflexivity. Qed.

Theorem soundness :
  (forall Γ V W A, Γ ⊢v V ≡ W : A -> den_vj Γ A (eraseCl_vl V) (eraseCl_vl W)) /\
  (forall Γ M N B, Γ ⊢c M ≡ N : B -> den_cj Γ B (eraseCl_cm M) (eraseCl_cm N)).
Proof.
  apply eq_mut.
  (* ---- Values ---- *)
  (* E_ReflV *)
  - intros. eapply fundamental. exact v.
  - (* E_SymV *)
    intros Γ V W A _ IH. exact (rsym (den_vj Γ A) IH).
  - (* E_TransV *)
    intros Γ U V W A _ IH1 _ IH2. exact (rtrans (den_vj Γ A) IH1 IH2).
  - (* E_CongPair *)
    intros. apply compat_pair ; assumption.
  - (* E_CongThunk *)
    intros. apply compat_thunk; assumption.
  - (* E_CongInl *)
    intros. apply compat_inl; assumption.
  - (* E_CongInr *)
    intros. apply compat_inr; assumption.
  - (* E_EtaU *)
    intros Γ V B HV rho gam gam' grel.
    apply (antired B rho _ (eraseCl_cm (Force V) gam) _ (closed_force (eraseCl_vl V gam'))).
    + apply steps_one, StepForce.
    + constructor.
    + rewrite eraseCl_cm_force. exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_EtaUnit *)
    intros Γ V HV rho gam gam' grel.
    destruct (proj1 fundamental _ _ _ HV rho gam gam' grel) as [H _].
    split; [exact H | reflexivity].
  (* ---- Computations ---- *)
  - (* E_ReflC *)
    intros Γ M B H. exact (proj2 fundamental Γ M B H).
  - (* E_SymC *)
    intros Γ M N B _ IH. exact (rsym (den_cj Γ B) IH).
  - (* E_TransC *)
    intros Γ L M N B _ IH1 _ IH2. exact (rtrans (den_cj Γ B) IH1 IH2).
  - (* E_CongForce *)
    intros. apply compat_force; assumption.
  - (* E_CongLam *)
    intros. apply compat_lam; assumption.
  - (* E_CongApp *)
    intros. eapply compat_app; eassumption.
  - (* E_CongTLamV *)
    intros. apply compat_tlamv; assumption.
  - (* E_CongTAppV *)
    intros. apply compat_tappv; assumption.
  - (* E_CongRet *)
    intros. apply compat_ret; assumption.
  - (* E_CongBind *)
    intros. eapply compat_bind; eassumption.
  - (* E_CongRecProd *)
    intros. eapply compat_recprod; eassumption.
  - (* E_CongCase *)
    intros. eapply compat_case; eassumption.
  - (* E_BetaU *)
    intros Γ M B c rho gam gam' grel.
    apply (antired B rho _ (eraseCl_cm M gam) _ (eraseCl_cm M gam')).
    + apply steps_one, StepForce.
    + constructor.
    + exact (proj2 fundamental Γ M B c rho gam gam' grel).
  - (* E_BetaLam *)
    intros Γ A M V B HM HV rho gam gam' grel.
    rewrite eraseCl_cm_inst1.
    apply (antired B rho _ (eraseCl_cm M (scons (eraseCl_vl V gam) gam))
                         _ (eraseCl_cm M (scons (eraseCl_vl V gam') gam'))).
    + apply steps_one. exact (den_lam_step A M gam (eraseCl_vl V gam)).
    + constructor.
    + apply (proj2 fundamental _ _ _ HM). apply ctx_cons; [exact grel |].
      exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_BetaTV *)
    intros Γ M B A HM rho gam gam' grel.
    rewrite eraseCl_cm_instT.
    exact (proj2 fundamental _ _ _ (T_TAppV _ _ _ A (T_TLamV _ _ _ HM)) rho gam gam' grel).
  - (* E_BetaF *)
    intros Γ V N A B HV HN rho gam gam' grel.
    rewrite eraseCl_cm_inst1.
    apply (antired B rho _ (eraseCl_cm N (scons (eraseCl_vl V gam) gam))
                         _ (eraseCl_cm N (scons (eraseCl_vl V gam') gam'))).
    + apply (den_bind_steps (Ret V) N gam (eraseCl_vl V gam)). constructor.
    + constructor.
    + apply (proj2 fundamental _ _ _ HN). apply ctx_cons; [exact grel |].
      exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_BetaProd *)
    intros Γ V W M A A' B HV HW HM rho gam gam' grel.
    rewrite eraseCl_cm_inst2.
    apply (antired B rho
             _ (eraseCl_cm M (scons (eraseCl_vl W gam) (scons (eraseCl_vl V gam) gam)))
             _ (eraseCl_cm M (scons (eraseCl_vl W gam') (scons (eraseCl_vl V gam') gam')))).
    + apply steps_one, den_recprod_step, eraseCl_vl_pair.
    + constructor.
    + apply (proj2 fundamental _ _ _ HM).
      apply ctx_cons; [apply ctx_cons; [exact grel |] |].
      * exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
      * exact (proj1 fundamental _ _ _ HW rho gam gam' grel).
  - (* E_BetaInl *)
    intros Γ V M N A A' B HV HM HN rho gam gam' grel.
    rewrite eraseCl_cm_inst1.
    apply (antired B rho _ (eraseCl_cm M (scons (eraseCl_vl V gam) gam))
                         _ (eraseCl_cm M (scons (eraseCl_vl V gam') gam'))).
    + apply steps_one, den_case_inl_step, eraseCl_vl_inl.
    + constructor.
    + apply (proj2 fundamental _ _ _ HM). apply ctx_cons; [exact grel |].
      exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_BetaInr *)
    intros Γ V M N A A' B HV HM HN rho gam gam' grel.
    rewrite eraseCl_cm_inst1.
    apply (antired B rho _ (eraseCl_cm N (scons (eraseCl_vl V gam) gam))
                         _ (eraseCl_cm N (scons (eraseCl_vl V gam') gam'))).
    + apply steps_one, den_case_inr_step, eraseCl_vl_inr.
    + constructor.
    + apply (proj2 fundamental _ _ _ HN). apply ctx_cons; [exact grel |].
      exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_EtaArr *)
    intros Γ M A B HM rho gam gam' grel X Y HXY.
    apply (antired B rho _ (closed_app (eraseCl_cm M gam) X)
                         _ (eraseCl_cm (App (wkV M) (var_vl 0)) (scons Y gam'))).
    + constructor.
    + apply steps_one. exact (den_lam_step A (App (wkV M) (var_vl 0)) gam' Y).
    + rewrite eraseCl_cm_app, eraseCl_vl_var, eraseCl_cm_wkV.
      exact (proj2 fundamental _ _ _ HM rho gam gam' grel X Y HXY).
  - (* E_EtaTV *)
    intros Γ M B HM rho gam gam' grel.
    assert (E : eraseCl_cm (TLamV (TAppV (wkT M) (var_vty 0))) gam' = eraseCl_cm M gam')
      by (rewrite <- (eraseCl_cm_wkT M gam'); apply closed_comp_ext; reflexivity).
    rewrite E. exact (proj2 fundamental _ _ _ HM rho gam gam' grel).
  - (* E_EtaF *)
    intros Γ M A HM rho gam gam' grel.
    destruct (proj2 fundamental _ _ _ HM rho gam gam' grel) as (V & W & HMV & HMW & HVW).
    exists V, W. split; [exact HMV |]. split; [| exact HVW].
    apply (steps_returns _ _ _ (den_bind_steps M (Ret (var_vl 0)) gam' W HMW)).
    constructor.
  - (* E_EtaProd *)
    intros Γ V M A A' B HV HM rho gam gam' grel.
    destruct (proj1 fundamental _ _ _ HV rho gam gam' grel)
      as (a & b & a' & b' & Hp & _ & _ & _).
    rewrite eraseCl_cm_inst1.
    apply (antired B rho _ (eraseCl_cm (subst_cm var_vty pair_sub M) (scons b (scons a gam)))
                         _ (eraseCl_cm M (scons (eraseCl_vl V gam') gam'))).
    + apply steps_one, den_recprod_step, Hp.
    + constructor.
    + rewrite eraseCl_cm_pair_sub, <- Hp.
      apply (proj2 fundamental _ _ _ HM). apply ctx_cons; [exact grel |].
      exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_EtaSum *)
    intros Γ V M A A' B HV HM rho gam gam' grel.
    pose proof (proj1 fundamental _ _ _ HV rho gam gam' grel) as HVV.
    rewrite eraseCl_cm_inst1.
    destruct HVV as [(a & a' & Hp & _ & _) | (b & b' & Hp & _ & _)].
    + apply (antired B rho _ (eraseCl_cm (subst_cm var_vty (inj_sub VInl) M) (scons a gam))
                           _ (eraseCl_cm M (scons (eraseCl_vl V gam') gam'))).
      * apply steps_one, den_case_inl_step, Hp.
      * constructor.
      * rewrite eraseCl_cm_inl_sub, <- Hp.
        apply (proj2 fundamental _ _ _ HM). apply ctx_cons; [exact grel |].
        exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
    + apply (antired B rho _ (eraseCl_cm (subst_cm var_vty (inj_sub VInr) M) (scons b gam))
                           _ (eraseCl_cm M (scons (eraseCl_vl V gam') gam'))).
      * apply steps_one, den_case_inr_step, Hp.
      * constructor.
      * rewrite eraseCl_cm_inr_sub, <- Hp.
        apply (proj2 fundamental _ _ _ HM). apply ctx_cons; [exact grel |].
        exact (proj1 fundamental _ _ _ HV rho gam gam' grel).
  - (* E_BindAssoc *)
    intros Γ M N K A A' B HM HN HK rho gam gam' grel.
    destruct (proj2 fundamental _ _ _ HM rho gam gam' grel) as (V & W & HMV & HMW & HVW).
    destruct (proj2 fundamental _ _ _ HN rho (scons V gam) (scons W gam')
                (ctx_cons rho Γ gam gam' A V W grel HVW))
      as (V2 & W2 & HNV & HNW & HV2W2).
    set (K' := ren_cm id (upRen_vl_vl shift) K).
    assert (HMN : closed_returns (eraseCl_cm (Bind M N) gam) V2)
      by exact (steps_returns _ _ _ (den_bind_steps M N gam V HMV) HNV).
    apply (antired B rho _ (eraseCl_cm K (scons V2 gam))
                         _ (eraseCl_cm K' (scons W2 (scons W gam')))).
    + exact (den_bind_steps (Bind M N) K gam V2 HMN).
    + apply (steps_trans _ (eraseCl_cm' (Bind N K') (scons W gam'))).
      * exact (den_bind_steps M (Bind N K') gam' W HMW).
      * exact (den_bind_steps N K' (scons W gam') W2 HNW).
    + unfold K'.
      rewrite (eraseCl_cm_ren K id (upRen_vl_vl shift) (scons W2 (scons W gam')) (scons W2 gam'))
        by (intros [|i]; reflexivity).
      apply (proj2 fundamental _ _ _ HK). apply ctx_cons; assumption.
  - (* E_BindLam *)
    intros Γ M N A A' B HM HN rho gam gam' grel X Y HXY.
    destruct (proj2 fundamental _ _ _ HM rho gam gam' grel) as (V & W & HMV & HMW & HVW).
    set (Body := Bind (wkV M) (ren_cm id swap01 N)).
    assert (HMW' : closed_returns (eraseCl_cm (wkV M) (scons Y gam')) W)
      by (rewrite eraseCl_cm_wkV; exact HMW).
    apply (antired B rho _ (eraseCl_cm N (scons X (scons V gam)))
                         _ (eraseCl_cm (ren_cm id swap01 N) (scons W (scons Y gam')))).
    + apply (steps_trans _ (UApp (eraseCl_cm' (Lam A' N) (scons V gam)) (proj1_sig X))).
      * apply steps_app. exact (den_bind_steps M (Lam A' N) gam V HMV).
      * apply steps_one. exact (den_lam_step A' N (scons V gam) X).
    + apply (steps_trans _ (eraseCl_cm' Body (scons Y gam'))).
      * apply steps_one. exact (den_lam_step A' Body gam' Y).
      * exact (den_bind_steps (wkV M) (ren_cm id swap01 N) (scons Y gam') W HMW').
    + rewrite (eraseCl_cm_ren N id swap01 (scons W (scons Y gam')) (scons Y (scons W gam')))
        by (intros [|[|i]]; reflexivity).
      apply (proj2 fundamental _ _ _ HN).
      apply ctx_cons; [apply ctx_cons; [exact grel | exact HVW] | exact HXY].
  - (* E_BindTLamV *)
    intros Γ M N A B HM HN rho gam gam' grel.
    assert (E : eraseCl_cm (TLamV (Bind (wkT M) N)) gam' = eraseCl_cm (Bind M (TLamV N)) gam').
    { apply closed_comp_ext.
      change (subst_ucm (fun i => proj1_sig (gam' i)) (UBind (erase_cm (wkT M)) (erase_cm N))
              = subst_ucm (fun i => proj1_sig (gam' i)) (UBind (erase_cm M) (erase_cm N))).
      rewrite erase_cm_wkT. reflexivity. }
    rewrite E.
    exact (proj2 fundamental _ _ _ (T_Bind _ _ _ _ _ HM (T_TLamV _ _ _ HN)) rho gam gam' grel).
Qed.
