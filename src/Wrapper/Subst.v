(* Renaming and substitution for the simulation relation. Substituting related values for
   live variables and dead values for dead ones preserves ▷. The index grows only by the
   budget of the value substituted for the variable the right side forces at its head. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Wrapper Require Export Relation.
Import ListNotations.

(* ---------- Syntactic equations ---------- *)

Lemma pairsub_ren ξv ξc ξ R0 :
  ren_cm ξv ξc (upRen_vl_vl (upRen_vl_vl ξ)) (subst_cm var_vty var_cty pairsub R0) =
  subst_cm var_vty var_cty pairsub (ren_cm ξv ξc (upRen_vl_vl ξ) R0).
Proof. unfold pairsub. asimpl. apply ext_cm; intros; reflexivity. Qed.

Lemma pairsub_subst τv τc σ R0 :
  subst_cm (up_vl_vty (up_vl_vty τv)) (up_vl_cty (up_vl_cty τc)) (up_vl_vl (up_vl_vl σ))
    (subst_cm var_vty var_cty pairsub R0) =
  subst_cm var_vty var_cty pairsub (subst_cm (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl σ) R0).
Proof.
  rewrite !substSubst_cm. apply ext_cm.
  - intros x. cbn. unfold up_vl_vty, funcomp. asimpl. reflexivity.
  - intros x. cbn. unfold up_vl_cty, funcomp. asimpl. reflexivity.
  - intros [|x]; cbn; [reflexivity |]. unfold up_vl_vl, funcomp. cbn. asimpl.
    unfold funcomp at 1 2. rewrite rinstInst'_vl. apply ext_vl; reflexivity.
Qed.

Ltac teq := unfold vsubst1, vsubst2, tsubstV, tsubstC; asimpl; reflexivity.

Lemma rhead_ren ξv ξc ξ R : rhead (ren_cm ξv ξc ξ R) = option_map ξ (rhead R).
Proof. induction R; cbn; auto. destruct v; reflexivity. Qed.

Lemma rhead_subst τv τc σ R :
  rhead (subst_cm τv τc σ R) =
  match rhead R with
  | Some x => match σ x with var_vl y => Some y | _ => None end
  | None => None
  end.
Proof. induction R; cbn; auto. destruct v; reflexivity. Qed.

(* ---------- Smart constructors with equational side conditions ---------- *)

Section Smart.
Variables (πl : list nat) (nL : nat).

Lemma R_TAppV' ΣI Γ n M M' A A' ι κ κ0 :
  crel πl nL ΣI Γ n M M' (MAll κ) -> κ0 = minstV κ ι -> crel πl nL ΣI Γ n (TAppV M A) (TAppV M' A') κ0.
Proof. intros H ->. eapply R_TAppV; eassumption. Qed.

Lemma R_TAppC' ΣI Γ n M M' B B' κ κ' κ0 :
  crel πl nL ΣI Γ n M M' (MAllC κ) -> κ0 = minstC κ κ' -> crel πl nL ΣI Γ n (TAppC M B) (TAppC M' B') κ0.
Proof. intros H ->. eapply R_TAppC; eassumption. Qed.

Lemma R_DNew' ΣI Γ n A M R R' κ :
  crel πl nL ΣI (Dead :: Γ) n M R' κ -> R' = ren_cm id id shift R -> crel πl nL ΣI Γ (S n) (New A M) R κ.
Proof. intros H ->. now apply R_DNew. Qed.

Lemma R_DLam' ΣI Γ n A M L R κ :
  crel πl nL ΣI Γ n M R κ -> L = ren_cm id id shift M -> crel πl nL ΣI Γ n (Lam A L) R (MPend κ).
Proof. intros H ->. now apply R_DLam. Qed.

Lemma R_BLam' ΣI Γ n A M M' V R κ :
  crel πl nL ΣI Γ n M' R κ -> M' = vsubst1 M V -> crel πl nL ΣI Γ (S n) (App (Lam A M) V) R κ.
Proof. intros H ->. now apply R_BLam. Qed.

Lemma R_BTLamV' ΣI Γ n M M' A R κ :
  crel πl nL ΣI Γ n M' R κ -> M' = tsubstV M A -> crel πl nL ΣI Γ (S n) (TAppV (TLamV M) A) R κ.
Proof. intros H ->. now apply R_BTLamV. Qed.

Lemma R_BTLamC' ΣI Γ n M M' B R κ :
  crel πl nL ΣI Γ n M' R κ -> M' = tsubstC M B -> crel πl nL ΣI Γ (S n) (TAppC (TLamC M) B) R κ.
Proof. intros H ->. now apply R_BTLamC. Qed.

Lemma R_ELam' ΣI Γ n A M R R' ι κ :
  crel πl nL ΣI (Live ι :: Γ) n M R' κ -> R' = App (ren_cm id id shift R) (var_vl 0) ->
  crel πl nL ΣI Γ (S n) (Lam A M) R (MArr ι κ).
Proof. intros H ->. now apply R_ELam. Qed.

Lemma R_ETLamV' ΣI Γ n M R R' κ :
  crel πl nL (shiftIV ΣI) (shiftEV Γ) n M R' κ -> R' = TAppV (ren_cm shift id id R) (var_vty 0) ->
  crel πl nL ΣI Γ (S n) (TLamV M) R (MAll κ).
Proof. intros H ->. now apply R_ETLamV. Qed.

Lemma R_ETLamC' ΣI Γ n M R R' κ :
  crel πl nL (shiftIC ΣI) (shiftEC Γ) n M R' κ -> R' = TAppC (ren_cm id shift id R) (var_cty 0) ->
  crel πl nL ΣI Γ (S n) (TLamC M) R (MAllC κ).
Proof. intros H ->. now apply R_ETLamC. Qed.

Lemma R_EProd' ΣI Γ b n V V' M R0 R1 R ι1 ι2 κ :
  vrel πl nL ΣI Γ b V V' (MProd ι1 ι2) ->
  crel πl nL ΣI (Live ι2 :: Live ι1 :: Γ) n M R1 κ ->
  R1 = subst_cm var_vty var_cty pairsub R0 -> R = vsubst1 R0 V' ->
  crel πl nL ΣI Γ (S n) (RecProd V M) R κ.
Proof. intros HV H -> ->. eapply R_EProd; eassumption. Qed.

Lemma R_CMono' ΣI Γ n n' M R κ : n <= n' -> crel πl nL ΣI Γ n M R κ -> crel πl nL ΣI Γ n' M R κ.
Proof. intros; eapply R_CMono; eassumption. Qed.

Lemma R_VMono' ΣI Γ b b' V W ι : b <= b' -> vrel πl nL ΣI Γ b V W ι -> vrel πl nL ΣI Γ b' V W ι.
Proof. intros; eapply R_VMono; eassumption. Qed.

End Smart.

(* ---------- Renaming ---------- *)

Definition ren_env ξv ξc (ξ : nat -> nat) (Γ Δ : list entry) : Prop :=
  forall x e, nth_error Γ x = Some e -> nth_error Δ (ξ x) = Some (ren_entry ξv ξc e).

Lemma ren_env_cons ξv ξc ξ Γ Δ e :
  ren_env ξv ξc ξ Γ Δ -> ren_env ξv ξc (upRen_vl_vl ξ) (e :: Γ) (ren_entry ξv ξc e :: Δ).
Proof. intros H [|x] e' Hx; cbn in *; [congruence | apply H, Hx]. Qed.

Lemma ren_entry_comp ξv ξc ξv' ξc' e :
  ren_entry ξv ξc (ren_entry ξv' ξc' e) = ren_entry (funcomp ξv ξv') (funcomp ξc ξc') e.
Proof. destruct e; cbn; [rewrite renRen_md |]; reflexivity. Qed.

Lemma ren_entry_ext ξv ξc ξv' ξc' e :
  (forall n, ξv n = ξv' n) -> (forall n, ξc n = ξc' n) -> ren_entry ξv ξc e = ren_entry ξv' ξc' e.
Proof. intros. destruct e; cbn; [f_equal; apply extRen_md |]; auto. Qed.

Lemma ren_env_shiftV ξv ξc ξ Γ Δ :
  ren_env ξv ξc ξ Γ Δ -> ren_env (upRen_md_md ξv) ξc ξ (shiftEV Γ) (shiftEV Δ).
Proof.
  intros H x e Hx. unfold shiftEV in *. rewrite nth_error_map in *.
  destruct (nth_error Γ x) as [e0|] eqn:E; [| discriminate]. injection Hx as <-.
  rewrite (H _ _ E). cbn. f_equal. rewrite !ren_entry_comp. apply ren_entry_ext; reflexivity.
Qed.

Lemma ren_env_shiftC ξv ξc ξ Γ Δ :
  ren_env ξv ξc ξ Γ Δ -> ren_env ξv (upRen_mc_mc ξc) ξ (shiftEC Γ) (shiftEC Δ).
Proof.
  intros H x e Hx. unfold shiftEC in *. rewrite nth_error_map in *.
  destruct (nth_error Γ x) as [e0|] eqn:E; [| discriminate]. injection Hx as <-.
  rewrite (H _ _ E). cbn. f_equal. rewrite !ren_entry_comp. apply ren_entry_ext; reflexivity.
Qed.

Lemma map_ren_shiftIV ξv ξc ΣI :
  map (ren_md (upRen_md_md ξv) ξc) (shiftIV ΣI) = shiftIV (map (ren_md ξv ξc) ΣI).
Proof. unfold shiftIV. rewrite !map_map. apply map_ext. intros. rewrite !renRen_md. apply extRen_md; reflexivity. Qed.

Lemma map_ren_shiftIC ξv ξc ΣI :
  map (ren_md ξv (upRen_mc_mc ξc)) (shiftIC ΣI) = shiftIC (map (ren_md ξv ξc) ΣI).
Proof. unfold shiftIC. rewrite !map_map. apply map_ext. intros. rewrite !renRen_md. apply extRen_md; reflexivity. Qed.

Lemma rel_ren πl nL :
  (forall ΣI Γ b V W ι, vrel πl nL ΣI Γ b V W ι -> forall ξv ξc ξ Δ, ren_env ξv ξc ξ Γ Δ ->
     vrel πl nL (map (ren_md ξv ξc) ΣI) Δ b (ren_vl ξv ξc ξ V) (ren_vl ξv ξc ξ W) (ren_md ξv ξc ι)) /\
  (forall ΣI Γ n L R κ, crel πl nL ΣI Γ n L R κ -> forall ξv ξc ξ Δ, ren_env ξv ξc ξ Γ Δ ->
     crel πl nL (map (ren_md ξv ξc) ΣI) Δ n (ren_cm ξv ξc ξ L) (ren_cm ξv ξc ξ R) (ren_mc ξv ξc κ)).
Proof.
  apply rel_ind; intros; cbn.
  - constructor. exact (H _ _ e).
  - constructor.
  - constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; [eassumption |]. rewrite nth_error_map, e0. reflexivity.
  - econstructor. exact (H _ _ _ _ H0).
  - eapply R_VMono; eauto.
  - econstructor. exact (H _ _ _ _ H0).
  - econstructor. apply H. apply (ren_env_cons _ _ _ _ _ (Live ι)), H0.
  - econstructor; eauto.
  - econstructor. rewrite <- map_ren_shiftIV. apply H, ren_env_shiftV, H0.
  - rewrite ren_minstV. eapply R_TAppV. exact (H _ _ _ _ H0).
  - econstructor. rewrite <- map_ren_shiftIC. apply H, ren_env_shiftC, H0.
  - rewrite ren_minstC. eapply R_TAppC. exact (H _ _ _ _ H0).
  - econstructor; eauto.
  - econstructor; [eauto |]. apply H0, (ren_env_cons _ _ _ _ _ (Live _)), (ren_env_cons _ _ _ _ _ (Live _)), H1.
  - econstructor; eauto.
  - econstructor.
  - econstructor. apply H, (ren_env_cons _ _ _ _ _ (Live (MU κ))), H0.
  - econstructor. apply H, (ren_env_cons _ _ _ _ _ (Live (MCase ι))), H0.
  - eapply R_RecOSum with (ι := ren_md ξv ξc ι); [apply H | apply H0 | apply H1, (ren_env_cons _ _ _ _ _ (Live ι)) | apply H2]; eauto.
  - eapply R_DNew'. apply H, (ren_env_cons _ _ _ _ _ Dead), H0. teq.
  - eapply R_DLam'; [exact (H _ _ _ _ H0) | teq].
  - econstructor; [exact (H _ _ _ _ H0) |].
    destruct d0 as [x Hx | k Hk Hin]; cbn; constructor; auto. exact (H0 _ _ Hx).
  - eapply R_BLam'; [exact (H _ _ _ _ H0) | teq].
  - econstructor. exact (H _ _ _ _ H0).
  - eapply R_BTLamV'; [exact (H _ _ _ _ H0) | teq].
  - eapply R_BTLamC'; [exact (H _ _ _ _ H0) | teq].
  - eapply R_ELam'; [apply H, (ren_env_cons _ _ _ _ _ (Live ι)), H0 | teq].
  - eapply R_ETLamV'; [rewrite <- map_ren_shiftIV; apply H, ren_env_shiftV, H0 | teq].
  - eapply R_ETLamC'; [rewrite <- map_ren_shiftIC; apply H, ren_env_shiftC, H0 | teq].
  - eapply R_EProd' with (R0 := ren_cm ξv ξc (upRen_vl_vl ξ) R0); [eauto | apply H0, (ren_env_cons _ _ _ _ _ (Live _)), (ren_env_cons _ _ _ _ _ (Live _)), H1
                     | apply pairsub_ren | teq].
  - eapply R_CMono; eauto.
Qed.

Lemma rel_wk πl nL ΣI Γ e :
  (forall b V W ι, vrel πl nL ΣI Γ b V W ι -> vrel πl nL ΣI (e :: Γ) b (ren_vl id id shift V) (ren_vl id id shift W) ι) /\
  (forall n L R κ, crel πl nL ΣI Γ n L R κ -> crel πl nL ΣI (e :: Γ) n (ren_cm id id shift L) (ren_cm id id shift R) κ).
Proof.
  assert (Henv : ren_env id id shift Γ (e :: Γ)).
  { intros x e' Hx. cbn. rewrite Hx. destruct e'; cbn; [rewrite rinstId'_md |]; reflexivity. }
  assert (HS : map (ren_md id id) ΣI = ΣI).
  { rewrite (map_ext _ id); [apply map_id | apply rinstId'_md]. }
  split; intros.
  - pose proof (proj1 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ Henv) as H'. now rewrite HS, rinstId'_md in H'.
  - pose proof (proj2 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ Henv) as H'. now rewrite HS, rinstId'_mc in H'.
Qed.

(* ---------- Substitution ---------- *)

Definition vb (B : nat -> nat) (W : vl) : nat := match W with var_vl x => B x | _ => 0 end.
Definition hb (B : nat -> nat) (R : cm) : nat := match rhead R with Some x => B x | None => 0 end.

Definition subst_env πl nL (ΣI' : list md) μv μc (σ σ' : nat -> vl) (B : nat -> nat) (Γ Δ : list entry) : Prop :=
  (forall x ι, nth_error Γ x = Some (Live ι) -> vrel πl nL ΣI' Δ (B x) (σ x) (σ' x) (subst_md μv μc ι)) /\
  (forall x, nth_error Γ x = Some Dead -> dead πl nL Δ (σ x)).

Lemma subst_env_cons πl nL ΣI' μv μc σ σ' B Γ Δ e :
  subst_env πl nL ΣI' μv μc σ σ' B Γ Δ ->
  subst_env πl nL ΣI' μv μc (up_vl_vl σ) (up_vl_vl σ') (scons 0 B) (e :: Γ) (subst_entry μv μc e :: Δ).
Proof.
  intros [H1 H2]. split.
  - intros [|x] ι Hx; cbn in *.
    + injection Hx as ->. now constructor.
    + unfold funcomp. apply (proj1 (rel_wk _ _ _ _ _)), H1, Hx.
  - intros [|x] Hx; cbn in *.
    + injection Hx as ->. now constructor.
    + unfold funcomp. destruct (H2 _ Hx) as [y Hy | k Hk Hin]; cbn; constructor; auto.
Qed.

Lemma subst_ren_entry μv μc e :
  subst_entry (up_md_md μv) (up_md_mc μc) (ren_entry shift id e) = ren_entry shift id (subst_entry μv μc e).
Proof. destruct e; cbn; [f_equal; rewrite renSubst_md, substRen_md; apply ext_md; reflexivity | reflexivity]. Qed.

Lemma subst_ren_entryC μv μc e :
  subst_entry (up_mc_md μv) (up_mc_mc μc) (ren_entry id shift e) = ren_entry id shift (subst_entry μv μc e).
Proof. destruct e; cbn; [f_equal; rewrite renSubst_md, substRen_md; apply ext_md; reflexivity | reflexivity]. Qed.

Lemma subst_env_shiftV πl nL ΣI' μv μc σ σ' B Γ Δ :
  subst_env πl nL ΣI' μv μc σ σ' B Γ Δ ->
  subst_env πl nL (shiftIV ΣI') (up_md_md μv) (up_md_mc μc) (up_vty_vl σ) (up_vty_vl σ') B (shiftEV Γ) (shiftEV Δ).
Proof.
  intros [H1 H2]. split.
  - intros x ι Hx. unfold shiftEV in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x) as [[ι0|]|] eqn:E; inversion Hx; subst.
    pose proof (subst_ren_entry μv μc (Live ι0)) as Ee. cbn in Ee. injection Ee as ->.
    unfold up_vty_vl, funcomp.
    apply (proj1 (rel_ren πl nL) _ _ _ _ _ _ (H1 _ _ E) shift id id).
    intros y e Hy. change (id y) with y. unfold shiftEV. now rewrite nth_error_map, Hy.
  - intros x Hx. unfold shiftEV in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x) as [[ι0|]|] eqn:E; inversion Hx; subst.
    unfold up_vty_vl, funcomp. destruct (H2 _ E) as [y Hy | k Hk Hin]; cbn; constructor; auto.
    change (nth_error (shiftEV Δ) y = Some Dead). unfold shiftEV. now rewrite nth_error_map, Hy.
Qed.

Lemma subst_env_shiftC πl nL ΣI' μv μc σ σ' B Γ Δ :
  subst_env πl nL ΣI' μv μc σ σ' B Γ Δ ->
  subst_env πl nL (shiftIC ΣI') (up_mc_md μv) (up_mc_mc μc) (up_cty_vl σ) (up_cty_vl σ') B (shiftEC Γ) (shiftEC Δ).
Proof.
  intros [H1 H2]. split.
  - intros x ι Hx. unfold shiftEC in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x) as [[ι0|]|] eqn:E; inversion Hx; subst.
    pose proof (subst_ren_entryC μv μc (Live ι0)) as Ee. cbn in Ee. injection Ee as ->.
    unfold up_cty_vl, funcomp.
    apply (proj1 (rel_ren πl nL) _ _ _ _ _ _ (H1 _ _ E) id shift id).
    intros y e Hy. change (id y) with y. unfold shiftEC. now rewrite nth_error_map, Hy.
  - intros x Hx. unfold shiftEC in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x) as [[ι0|]|] eqn:E; inversion Hx; subst.
    unfold up_cty_vl, funcomp. destruct (H2 _ E) as [y Hy | k Hk Hin]; cbn; constructor; auto.
    change (nth_error (shiftEC Δ) y = Some Dead). unfold shiftEC. now rewrite nth_error_map, Hy.
Qed.

Lemma map_subst_shiftIV μv μc ΣI :
  map (subst_md (up_md_md μv) (up_md_mc μc)) (shiftIV ΣI) = shiftIV (map (subst_md μv μc) ΣI).
Proof. unfold shiftIV. rewrite !map_map. apply map_ext. intros. rewrite renSubst_md, substRen_md. apply ext_md; reflexivity. Qed.

Lemma map_subst_shiftIC μv μc ΣI :
  map (subst_md (up_mc_md μv) (up_mc_mc μc)) (shiftIC ΣI) = shiftIC (map (subst_md μv μc) ΣI).
Proof. unfold shiftIC. rewrite !map_map. apply map_ext. intros. rewrite renSubst_md, substRen_md. apply ext_md; reflexivity. Qed.

Lemma hb_shift B R : hb (scons 0 B) (ren_cm id id shift R) = hb B R.
Proof. unfold hb. rewrite rhead_ren. destruct (rhead R); reflexivity. Qed.

Lemma hb_tshiftV B R : hb B (ren_cm shift id id R) = hb B R.
Proof. unfold hb. rewrite rhead_ren. destruct (rhead R); reflexivity. Qed.

Lemma hb_tshiftC B R : hb B (ren_cm id shift id R) = hb B R.
Proof. unfold hb. rewrite rhead_ren. destruct (rhead R); reflexivity. Qed.

Lemma hb_pair B R0 V' :
  hb (scons 0 (scons 0 B)) (subst_cm var_vty var_cty pairsub R0) <= hb B (vsubst1 R0 V').
Proof.
  unfold hb, vsubst1. rewrite !rhead_subst. destruct (rhead R0) as [[|x]|]; cbn; try lia.
Qed.

Lemma hb_force B W : hb B (Force W) = vb B W.
Proof. destruct W; reflexivity. Qed.

Ltac sub_ih H := first
  [ apply H; assumption
  | apply H, subst_env_cons; assumption
  | apply H, subst_env_cons, subst_env_cons; assumption ].

Lemma rel_subst πl nL :
  (forall ΣI Γ b V W ι, vrel πl nL ΣI Γ b V W ι ->
     forall τv τc σ τv' τc' σ' μv μc β Δ, subst_env πl nL (map (subst_md μv μc) ΣI) μv μc σ σ' β Γ Δ ->
     vrel πl nL (map (subst_md μv μc) ΣI) Δ (b + vb β W)
       (subst_vl τv τc σ V) (subst_vl τv' τc' σ' W) (subst_md μv μc ι)) /\
  (forall ΣI Γ n L R κ, crel πl nL ΣI Γ n L R κ ->
     forall τv τc σ τv' τc' σ' μv μc β Δ, subst_env πl nL (map (subst_md μv μc) ΣI) μv μc σ σ' β Γ Δ ->
     crel πl nL (map (subst_md μv μc) ΣI) Δ (n + hb β R)
       (subst_cm τv τc σ L) (subst_cm τv' τc' σ' R) (subst_mc μv μc κ)).
Proof.
  apply rel_ind; intros;
    match goal with HS0 : subst_env _ _ _ _ _ _ _ _ _ _ |- _ => rename HS0 into HS end;
    cbn [subst_vl subst_cm subst_md subst_mc vb hb rhead] in *.
  - exact (proj1 HS _ _ e).
  - constructor.
  - constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; eauto.
  - econstructor; [eassumption |]. rewrite nth_error_map, e0. reflexivity.
  - specialize (H τv τc σ τv' τc' σ' μv μc β Δ HS). replace (hb β (Force V)) with (vb β V) in H by (destruct V; reflexivity).
    replace (S n + vb β V) with (S (n + vb β V)) by lia. constructor. exact H.
  - eapply R_VMono; [eauto | lia].
  - specialize (H τv τc σ τv' τc' σ' μv μc β Δ HS). rewrite hb_force. econstructor. exact H.
  - eapply R_CMono'; [| econstructor; apply (H _ _ _ _ _ _ _ _ (scons 0 β)); apply (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι)), HS]; lia.
  - eapply R_App; [| apply H0; eassumption]. apply H; eassumption.
  - eapply R_CMono'; [| econstructor; rewrite <- map_subst_shiftIV; apply H; rewrite map_subst_shiftIV;
                        apply subst_env_shiftV; eassumption]; lia.
  - rewrite subst_minstV. eapply R_TAppV. apply H; eassumption.
  - eapply R_CMono'; [| econstructor; rewrite <- map_subst_shiftIC; apply H; rewrite map_subst_shiftIC;
                        apply subst_env_shiftC; eassumption]; lia.
  - rewrite subst_minstC. eapply R_TAppC. apply H; eassumption.
  - eapply R_CMono'; [| econstructor; [apply H | apply H0 | apply H1]; eassumption]; lia.
  - eapply R_CMono'; [| econstructor; [apply H; eassumption | ]]; [lia |].
    apply (H0 _ _ _ _ _ _ _ _ (scons 0 (scons 0 β))).
    apply (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι1)), (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι2)) in HS.
    exact HS.
  - eapply R_CMono'; [| econstructor; apply H; eassumption]; lia.
  - eapply R_CMono'; [| econstructor]; lia.
  - eapply R_CMono'; [| econstructor; apply (H _ _ _ _ _ _ _ _ (scons 0 β));
                        apply (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live (MU κ))) in HS; exact HS]; lia.
  - eapply R_CMono'; [| econstructor; apply (H _ _ _ _ _ _ _ _ (scons 0 β));
                        apply (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live (MCase ι))) in HS; exact HS]; lia.
  - eapply R_CMono'; [| eapply R_RecOSum; [apply H; eassumption | apply H0; eassumption | | apply H2; eassumption]];
      [lia |].
    apply (H1 _ _ _ _ _ _ _ _ (scons 0 β)).
    apply (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι)) in HS. exact HS.
  - (* D-New *)
    specialize (H (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl σ) (up_vl_vty τv') (up_vl_cty τc') (up_vl_vl σ')
                  μv μc (scons 0 β) (Dead :: Δ) (subst_env_cons _ _ _ _ _ _ _ _ _ _ Dead HS)).
    rewrite hb_shift in H. replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_DNew'; [exact H | teq].
  - eapply R_DLam'; [apply (H τv τc σ τv' τc' σ'); eassumption | teq].
  - replace (S n + hb β R) with (S (n + hb β R)) by lia.
    econstructor; [apply H; eassumption |].
    destruct d0 as [x Hx | k Hk Hin]; cbn; [exact (proj2 HS _ Hx) | constructor; auto].
  - replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_BLam'; [apply (H τv τc σ τv' τc' σ'); eassumption | teq].
  - replace (S n + hb β R) with (S (n + hb β R)) by lia. econstructor. apply H; eassumption.
  - replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_BTLamV'; [apply (H τv τc σ τv' τc' σ'); eassumption | teq].
  - replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_BTLamC'; [apply (H τv τc σ τv' τc' σ'); eassumption | teq].
  - (* E-λ *)
    specialize (H (up_vl_vty τv) (up_vl_cty τc) (up_vl_vl σ) (up_vl_vty τv') (up_vl_cty τc') (up_vl_vl σ')
                  μv μc (scons 0 β) _ (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι) HS)).
    unfold hb in H at 1. cbn [rhead] in H. rewrite rhead_ren in H.
    replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_ELam'; [unfold hb; destruct (rhead R); exact H | teq].
  - (* E-Λ *)
    pose proof (subst_env_shiftV _ _ _ _ _ _ _ _ _ _ HS) as HS'. rewrite <- map_subst_shiftIV in HS'.
    specialize (H (up_vty_vty τv) (up_vty_cty τc) (up_vty_vl σ) (up_vty_vty τv') (up_vty_cty τc') (up_vty_vl σ')
                  (up_md_md μv) (up_md_mc μc) β _ HS').
    unfold hb in H at 1. cbn [rhead] in H. rewrite rhead_ren, map_subst_shiftIV in H.
    replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_ETLamV'; [unfold hb; destruct (rhead R); exact H | teq].
  - pose proof (subst_env_shiftC _ _ _ _ _ _ _ _ _ _ HS) as HS'. rewrite <- map_subst_shiftIC in HS'.
    specialize (H (up_cty_vty τv) (up_cty_cty τc) (up_cty_vl σ) (up_cty_vty τv') (up_cty_cty τc') (up_cty_vl σ')
                  (up_mc_md μv) (up_mc_mc μc) β _ HS').
    unfold hb in H at 1. cbn [rhead] in H. rewrite rhead_ren, map_subst_shiftIC in H.
    replace (S n + hb β R) with (S (n + hb β R)) by lia.
    eapply R_ETLamC'; [unfold hb; destruct (rhead R); exact H | teq].
  - (* E-× *)
    specialize (H0 (up_vl_vty (up_vl_vty τv)) (up_vl_cty (up_vl_cty τc)) (up_vl_vl (up_vl_vl σ))
                   (up_vl_vty (up_vl_vty τv')) (up_vl_cty (up_vl_cty τc')) (up_vl_vl (up_vl_vl σ'))
                   μv μc (scons 0 (scons 0 β)) _
                   (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι2) (subst_env_cons _ _ _ _ _ _ _ _ _ _ (Live ι1) HS))).
    cbn [subst_entry] in H0. pose proof (hb_pair β R0 V').
    eapply R_CMono'; [| eapply R_EProd' with (R0 := subst_cm (up_vl_vty τv') (up_vl_cty τc') (up_vl_vl σ') R0);
                        [apply (H τv τc σ τv' τc' σ'); eassumption | exact H0 | apply pairsub_subst | teq]].
    lia.
  - eapply R_CMono; [eauto | lia].
Qed.

(* ---------- Closed instances ---------- *)

Lemma subst_md_id ι : subst_md var_md var_mc ι = ι.
Proof. apply idSubst_md; reflexivity. Qed.

Lemma subst_mc_id κ : subst_mc var_md var_mc κ = κ.
Proof. apply idSubst_mc; reflexivity. Qed.

Lemma map_subst_md_id ΣI : map (subst_md var_md var_mc) ΣI = ΣI.
Proof. rewrite (map_ext _ id); [apply map_id | apply subst_md_id]. Qed.

Lemma map_minstV_shift ι ΣI : map (subst_md (scons ι var_md) var_mc) (shiftIV ΣI) = ΣI.
Proof.
  unfold shiftIV. rewrite map_map, (map_ext _ id); [apply map_id |].
  intros a. rewrite renSubst_md. apply idSubst_md; reflexivity.
Qed.

Lemma map_minstC_shift κ ΣI : map (subst_md var_md (scons κ var_mc)) (shiftIC ΣI) = ΣI.
Proof.
  unfold shiftIC. rewrite map_map, (map_ext _ id); [apply map_id |].
  intros a. rewrite renSubst_md. apply idSubst_md; reflexivity.
Qed.

Definition zb : nat -> nat := fun _ => 0.

Lemma hb_zb R : hb zb R = 0.
Proof. unfold hb. destruct (rhead R); reflexivity. Qed.

Section Closed.
Variables (πl : list nat) (nL : nat) (ΣI : list md).

Lemma crel_vsubst1 ι n M R κ b V V' :
  crel πl nL ΣI [Live ι] n M R κ -> vrel πl nL ΣI [] b V V' ι ->
  crel πl nL ΣI [] (n + hb (scons b zb) R) (vsubst1 M V) (vsubst1 R V') κ.
Proof.
  intros HM HV.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HM var_vty var_cty (scons V var_vl) var_vty var_cty (scons V' var_vl)
                var_md var_mc (scons b zb) []) as H.
  rewrite map_subst_md_id, subst_mc_id in H. apply H. split.
  - intros [|x] ι' Hx; cbn in *; [| destruct x; discriminate].
    injection Hx as <-. now rewrite subst_md_id.
  - intros [|x] Hx; cbn in *; [discriminate | destruct x; discriminate].
Qed.

Lemma crel_vsubst1_dead n M R κ V :
  crel πl nL ΣI [Dead] n M (ren_cm id id shift R) κ -> dead πl nL [] V ->
  crel πl nL ΣI [] n (vsubst1 M V) R κ.
Proof.
  intros HM HV.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HM var_vty var_cty (scons V var_vl) var_vty var_cty (scons VTru var_vl)
                var_md var_mc (scons 0 zb) []) as H.
  rewrite map_subst_md_id, subst_mc_id, hb_shift, hb_zb, Nat.add_0_r in H.
  replace (subst_cm var_vty var_cty (scons VTru var_vl) (ren_cm id id shift R)) with R in H by teq.
  apply H. split.
  - intros [|x] ι' Hx; cbn in *; [discriminate | destruct x; discriminate].
  - intros [|x] Hx; cbn in *; [exact HV | destruct x; discriminate].
Qed.

Lemma crel_vsubst2 ι1 ι2 n M R κ b1 b2 V1 V2 W1 W2 :
  crel πl nL ΣI [Live ι2; Live ι1] n M R κ -> vrel πl nL ΣI [] b1 V1 W1 ι1 -> vrel πl nL ΣI [] b2 V2 W2 ι2 ->
  crel πl nL ΣI [] (n + hb (scons b2 (scons b1 zb)) R) (vsubst2 M V1 V2) (vsubst2 R W1 W2) κ.
Proof.
  intros HM HV1 HV2.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HM var_vty var_cty (scons V2 (scons V1 var_vl))
                var_vty var_cty (scons W2 (scons W1 var_vl)) var_md var_mc (scons b2 (scons b1 zb)) []) as H.
  rewrite map_subst_md_id, subst_mc_id in H. apply H. split.
  - intros [|[|x]] ι' Hx; cbn in *; [| | destruct x; discriminate];
      injection Hx as <-; now rewrite subst_md_id.
  - intros [|[|x]] Hx; cbn in *; try discriminate. destruct x; discriminate.
Qed.

Lemma crel_tsubstV n M R κ A A' ι :
  crel πl nL (shiftIV ΣI) [] n M R κ ->
  crel πl nL ΣI [] n (tsubstV M A) (tsubstV R A') (minstV κ ι).
Proof.
  intros HM.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HM (scons A var_vty) var_cty var_vl (scons A' var_vty) var_cty var_vl
                (scons ι var_md) var_mc zb []) as H.
  rewrite map_minstV_shift, hb_zb, Nat.add_0_r in H. apply H. split.
  - intros [|x] ι' Hx; cbn in *; discriminate.
  - intros [|x] Hx; cbn in *; discriminate.
Qed.

Lemma crel_tsubstC n M R κ B B' κ' :
  crel πl nL (shiftIC ΣI) [] n M R κ ->
  crel πl nL ΣI [] n (tsubstC M B) (tsubstC R B') (minstC κ κ').
Proof.
  intros HM.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HM var_vty (scons B var_cty) var_vl var_vty (scons B' var_cty) var_vl
                var_md (scons κ' var_mc) zb []) as H.
  rewrite map_minstC_shift, hb_zb, Nat.add_0_r in H. apply H. split.
  - intros [|x] ι' Hx; cbn in *; discriminate.
  - intros [|x] Hx; cbn in *; discriminate.
Qed.

End Closed.
