(* The adapters and the simulation relation.
   Tr:     ⟦M⟧ ▷ M                         at mode (Target, Source)
   AdGen:  adapting both sides of L ▷ R preserves ▷, unless an interface pair is
           (Source, Target) (the right would take a case argument the left lacks)
   AdR:    adapting only the left side of L ▷ R preserves ▷ when the right is Source *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Export Subst.
Import ListNotations.

(* ---------- Adapters commute with term substitution ---------- *)

Ltac vfin := cbn; unfold funcomp; try reflexivity; rewrite ?rinstInst'_vl; apply ext_vl; reflexivity.
Ltac cmext := apply ext_cm; [reflexivity | reflexivity | intros [|x]; vfin].
Ltac nfin := asimpl; try reflexivity; first [cmext | unfold funcomp; f_equal; cmext].


Lemma subst_cm_upvty σ M : subst_cm (up_vty_vty var_vty) (up_vty_cty var_cty) σ M = subst_cm var_vty var_cty σ M.
Proof. apply ext_cm; [intros [|n] | intros n | intros n]; reflexivity. Qed.

Lemma subst_cm_upcty σ M : subst_cm (up_cty_vty var_vty) (up_cty_cty var_cty) σ M = subst_cm var_vty var_cty σ M.
Proof. apply ext_cm; [intros n | intros [|n] | intros n]; reflexivity. Qed.

Lemma elim_nat t f σ m :
  subst_cm var_vty var_cty (match t with Source => up_vty_vl σ | Target => up_vl_vl (up_vty_vl σ) end) (elim t f m) = elim t f (subst_cm var_vty var_cty σ m).
Proof. destruct t, f; unfold elim; cbn; asimpl; reflexivity. Qed.

Lemma vsubst1_nat σ k v : subst_cm var_vty var_cty σ (vsubst1 k v) = vsubst1 (subst_cm var_vty var_cty (up_vl_vl σ) k) (subst_vl var_vty var_cty σ v).
Proof. unfold vsubst1. asimpl. reflexivity. Qed.

Lemma prod_nat σ k :
  subst_cm var_vty var_cty (up_vl_vl (up_vl_vl (up_vl_vl (up_vl_vl σ))))
    (subst_cm var_vty var_cty (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) k) =
  subst_cm var_vty var_cty (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) (subst_cm var_vty var_cty (up_vl_vl σ) k).
Proof. nfin. Qed.

Lemma arr_nat σ m :
  subst_cm var_vty var_cty (up_vl_vl (up_vl_vl σ)) (App (ren_cm id id (fun i => S (S i)) m) (var_vl 0)) =
  App (ren_cm id id (fun i => S (S i)) (subst_cm var_vty var_cty σ m)) (var_vl 0).
Proof. nfin. Qed.

Lemma allC_nat σ m :
  subst_cm var_vty var_cty (up_cty_vl σ) (TAppC (ren_cm id shift id m) (var_cty 0)) = TAppC (ren_cm id shift id (subst_cm var_vty var_cty σ m)) (var_cty 0).
Proof. nfin. Qed.

Lemma adapt_nat :
  (forall A f t σ v k, subst_cm var_vty var_cty σ (adaptV f t A v k) = adaptV f t A (subst_vl var_vty var_cty σ v) (subst_cm var_vty var_cty (up_vl_vl σ) k)) /\
  (forall B f t σ m, subst_cm var_vty var_cty σ (adaptC f t B m) = adaptC f t B (subst_cm var_vty var_cty σ m)).
Proof.
  apply vty_cty_ind; intros; cbn [adaptV adaptC]; try apply vsubst1_nat; try reflexivity.
  - cbn [subst_cm]. rewrite !subst_cm_upvl, H. cbn. rewrite H0. cbn. f_equal. f_equal. f_equal. apply prod_nat.
  - rewrite vsubst1_nat. cbn [subst_vl]. rewrite H. reflexivity.
  - cbn [subst_cm]. rewrite subst_id_vty, subst_cm_upvl, H. cbn [subst_vl]. f_equal. f_equal.
    rewrite H0. f_equal. apply arr_nat.
  - destruct t; cbn [intro subst_cm].
    + rewrite subst_cm_upvty, H. f_equal. f_equal. exact (elim_nat Source f σ m).
    + rewrite subst_cm_upvl, subst_cm_upvty, H. cbn. f_equal. f_equal. f_equal. exact (elim_nat Target f σ m).
  - cbn [subst_cm]. rewrite subst_cm_upcty, H. f_equal. f_equal. apply allC_nat.
Qed.

Lemma adaptC_ren f t B ξ m : adaptC f t B (ren_cm id id ξ m) = ren_cm id id ξ (adaptC f t B m).
Proof.
  rewrite !(rinstInst'_cm id id ξ). rewrite (proj2 adapt_nat).
  f_equal; apply ext_cm; reflexivity.
Qed.

Lemma elim_T f m : elim Target f m = ren_cm id id shift (elim Source f m).
Proof. destruct f; unfold elim; asimpl; reflexivity. Qed.

(* ---------- Relational helpers ---------- *)

Definition ok (i j : iface) : Prop := ~ (i = Source /\ j = Target).

Definition prodsub : nat -> vl := scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n))))).

Section Helpers.
Variables (πl : list nat) (nL : nat).

Lemma ren_entry_id e : ren_entry id id e = e.
Proof. destruct e; cbn; [rewrite rinstId'_md |]; reflexivity. Qed.

Lemma map_ren_md_id ΣI : map (ren_md id id) ΣI = ΣI.
Proof. rewrite (map_ext _ id); [apply map_id | apply rinstId'_md]. Qed.

Lemma rel_tren ΣI Γ Δ ξ :
  (forall x e, nth_error Γ x = Some e -> nth_error Δ (ξ x) = Some e) ->
  (forall b V W ι, vrel πl nL ΣI Γ b V W ι -> vrel πl nL ΣI Δ b (ren_vl id id ξ V) (ren_vl id id ξ W) ι) /\
  (forall n M R κ, crel πl nL ΣI Γ n M R κ -> crel πl nL ΣI Δ n (ren_cm id id ξ M) (ren_cm id id ξ R) κ).
Proof.
  intros Hξ. assert (He : ren_env id id ξ Γ Δ) by (intros x e Hx; rewrite ren_entry_id; auto).
  split; intros.
  - pose proof (proj1 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ He) as H'. now rewrite map_ren_md_id, rinstId'_md in H'.
  - pose proof (proj2 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ He) as H'. now rewrite map_ren_md_id, rinstId'_mc in H'.
Qed.

Lemma crel_vsubst1_open ΣI Γ ι n K K' κ b V W :
  crel πl nL ΣI (Live ι :: Γ) n K K' κ -> vrel πl nL ΣI Γ b V W ι ->
  exists n', crel πl nL ΣI Γ n' (vsubst1 K V) (vsubst1 K' W) κ.
Proof.
  intros HK HV.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HK var_vty var_cty (scons V var_vl) var_vty var_cty (scons W var_vl)
                var_md var_mc (scons b zb) Γ) as H.
  rewrite map_subst_md_id, subst_mc_id in H. eexists. apply H. split.
  - intros [|x] ι' Hx; cbn in *.
    + injection Hx as <-. now rewrite subst_md_id.
    + rewrite subst_md_id. now constructor.
  - intros [|x] Hx; cbn in *; [discriminate | now constructor].
Qed.

Lemma crel_psub ΣI Γ e1 e2 c1 c2 n K K' κ :
  crel πl nL ΣI (Live (MProd c1 c2) :: Γ) n K K' κ ->
  exists n', crel πl nL ΣI (Live c2 :: Live c1 :: e2 :: e1 :: Γ) n'
               (subst_cm var_vty var_cty prodsub K) (subst_cm var_vty var_cty prodsub K') κ.
Proof.
  intros HK.
  pose proof (proj2 (rel_subst πl nL) _ _ _ _ _ _ HK var_vty var_cty prodsub var_vty var_cty prodsub
                var_md var_mc zb (Live c2 :: Live c1 :: e2 :: e1 :: Γ)) as H.
  rewrite map_subst_md_id, subst_mc_id in H. eexists. apply H. split.
  - intros [|x] ι' Hx; cbn in *.
    + injection Hx as <-. cbn. rewrite !subst_md_id. econstructor; constructor; reflexivity.
    + rewrite subst_md_id. now constructor.
  - intros [|x] Hx; cbn in *; [discriminate | now constructor].
Qed.

Lemma elim_rel ΣI Γ n ML MR fL fR C :
  ok fL fR -> crel πl nL ΣI Γ n ML MR (modeC fL fR (TAllV C)) ->
  exists n', crel πl nL (shiftIV ΣI) (shiftEV Γ) n' (elim Source fL ML) (elim Source fR MR) (modeC fL fR C).
Proof.
  intros Hok H.
  assert (Hr : forall e, ren_env shift id (fun i => S (id i)) Γ (e :: shiftEV Γ)).
  { intros e x e' Hx. change (nth_error (shiftEV Γ) x = Some (ren_entry shift id e')). unfold shiftEV. now rewrite nth_error_map, Hx. }
  assert (Hr0 : ren_env shift id id Γ (shiftEV Γ)).
  { intros x e' Hx. change (nth_error (shiftEV Γ) x = Some (ren_entry shift id e')). unfold shiftEV. now rewrite nth_error_map, Hx. }
  destruct fL, fR; cbn [modeC elim] in *.
  - exists n. eapply R_TAppV'; [exact (proj2 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ Hr0) |].
    symmetry. apply minstV_ren_up.
  - exfalso. apply Hok. auto.
  - exists (S (S n)). eapply R_DNew'.
    + eapply R_DApp; [| constructor; reflexivity].
      eapply R_TAppV' with (A' := var_vty 0); [exact (proj2 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ (Hr Dead)) |].
      symmetry. exact (minstV_ren_up (MPend (modeC Target Source C))).
    + teq.
  - exists 0. eapply R_New with (ι := var_md 0). eapply R_App; [| constructor; reflexivity].
    eapply R_TAppV'; [exact (proj2 (rel_ren πl nL) _ _ _ _ _ _ H _ _ _ _ (Hr (Live (MCase (var_md 0))))) |].
    symmetry. exact (minstV_ren_up (MArr (MCase (var_md 0)) (modeC Target Target C))).
Qed.

End Helpers.

(* ---------- AdGen ---------- *)

Section Adapt.
Variables (πl : list nat) (nL : nat).

Lemma wk2 ΣI Γ e1 e2 n M R κ :
  crel πl nL ΣI Γ n M R κ ->
  crel πl nL ΣI (e1 :: e2 :: Γ) n (ren_cm id id (fun i => S (S i)) M) (ren_cm id id (fun i => S (S i)) R) κ.
Proof. apply (proj2 (rel_tren πl nL ΣI Γ (e1 :: e2 :: Γ) (fun i => S (S i)) ltac:(intros x e Hx; exact Hx))). Qed.

Lemma ok_diag i : ok i i.
Proof. destruct i; intros [? ?]; discriminate. Qed.

Lemma ok_S i : ok i Source.
Proof. intros [? ?]; discriminate. Qed.

Lemma adgen :
  (forall A, plV A = true -> forall aL aR cL cR ΣI Γ b V W n K K' κ, ok aL aR -> ok cL cR ->
     vrel πl nL ΣI Γ b V W (modeV aL aR A) -> crel πl nL ΣI (Live (modeV cL cR A) :: Γ) n K K' κ ->
     exists n', crel πl nL ΣI Γ n' (adaptV aL cL A V K) (adaptV aR cR A W K') κ) /\
  (forall B, plC B = true -> forall fL fR tL tR ΣI Γ n ML MR, ok fL fR -> ok tL tR ->
     crel πl nL ΣI Γ n ML MR (modeC fL fR B) ->
     exists n', crel πl nL ΣI Γ n' (adaptC fL tL B ML) (adaptC fR tR B MR) (modeC tL tR B)).
Proof.
  apply vty_cty_ind; intros; cbn [plV plC] in *; try discriminate; cbn [adaptV adaptC modeV modeC] in *.
  - eapply crel_vsubst1_open; eassumption.
  - eapply crel_vsubst1_open; eassumption.
  - (* × *)
    apply Bool.andb_true_iff in H1 as [HA1 HA2].
    destruct (crel_psub πl nL ΣI Γ (Live (modeV aL aR v)) (Live (modeV aL aR v0)) _ _ _ _ _ _ H5) as [n2 Hp].
    destruct (H0 HA2 aL aR cL cR ΣI (Live (modeV cL cR v) :: Live (modeV aL aR v0) :: Live (modeV aL aR v) :: Γ)
                0 (var_vl 1) (var_vl 1) _ _ _ _ H2 H3 ltac:(constructor; reflexivity) Hp) as [n1 Hq].
    destruct (H HA1 aL aR cL cR ΣI (Live (modeV aL aR v0) :: Live (modeV aL aR v) :: Γ)
                0 (var_vl 1) (var_vl 1) _ _ _ _ H2 H3 ltac:(constructor; reflexivity) Hq) as [n0 Hr].
    eexists. eapply R_RecProd; [exact H4 | exact Hr].
  - (* U *)
    destruct (H H0 aL aR cL cR ΣI Γ b (Force V) (Force W) H1 H2 ltac:(constructor; exact H3)) as [n1 H6].
    eapply crel_vsubst1_open; [exact H4 | econstructor; exact H6].
  - eauto.
  - eauto.
  - (* → *)
    apply Bool.andb_true_iff in H1 as [HA HC].
    destruct (H0 HC fL fR tL tR ΣI (Live (modeV fL fR v) :: Live (modeV tL tR v) :: Γ) n
                (App (ren_cm id id (fun i => S (S i)) ML) (var_vl 0)) (App (ren_cm id id (fun i => S (S i)) MR) (var_vl 0))
                H2 H3 ltac:(eapply R_App; [apply wk2; exact H4 | constructor; reflexivity])) as [n1 HK].
    destruct (H HA tL tR fL fR ΣI (Live (modeV tL tR v) :: Γ) 0 (var_vl 0) (var_vl 0) _ _ _ _ H3 H2
                ltac:(constructor; reflexivity) HK) as [n2 HB].
    eexists. eapply R_Lam. exact HB.
  - (* ∀ *)
    destruct (elim_rel πl nL _ _ _ _ _ _ _ c H1 H3) as [n1 HE].
    destruct (H H0 fL fR tL tR _ _ _ _ _ H1 H2 HE) as [n2 HA].
    destruct tL, tR; cbn [intro].
    + eexists. eapply R_TLamV. exact HA.
    + exfalso. apply H2. auto.
    + rewrite elim_T, adaptC_ren. eexists. eapply R_TLamV. eapply R_DLam'; [exact HA | reflexivity].
    + rewrite !elim_T, !adaptC_ren. eexists. eapply R_TLamV. eapply R_Lam with (ι := MCase (var_md 0)).
      apply (proj2 (rel_wk _ _ _ _ _)). exact HA.
  - (* ∀̲ *)
    assert (Hr : ren_env id shift id Γ (shiftEC Γ)).
    { intros x e Hx. change (nth_error (shiftEC Γ) x = Some (ren_entry id shift e)). unfold shiftEC. now rewrite nth_error_map, Hx. }
    destruct (H H0 fL fR tL tR (shiftIC ΣI) (shiftEC Γ) n (TAppC (ren_cm id shift id ML) (var_cty 0))
                (TAppC (ren_cm id shift id MR) (var_cty 0)) H1 H2
                ltac:(eapply R_TAppC'; [exact (proj2 (rel_ren πl nL) _ _ _ _ _ _ H3 _ _ _ _ Hr) | symmetry; apply minstC_ren_up]))
      as [n1 HA].
    eexists. eapply R_TLamC. exact HA.
Qed.

Lemma pair_eq K' :
  subst_cm var_vty var_cty pairsub K' =
  vsubst1 (vsubst1 (subst_cm var_vty var_cty prodsub K') (var_vl 1)) (var_vl 1).
Proof. unfold pairsub, prodsub, vsubst1. nfin. Qed.

Lemma arr_eq R : App (ren_cm id id shift R) (var_vl 0) = vsubst1 (App (ren_cm id id (fun i => S (S i)) R) (var_vl 0)) (var_vl 0).
Proof. unfold vsubst1. cbn. f_equal. rewrite renSubst_cm, rinstInst'_cm. apply ext_cm; reflexivity. Qed.

Lemma adr :
  (forall A, plV A = true -> forall t f ΣI Γ b V V' n K K' κ,
     vrel πl nL ΣI Γ b V V' (modeV t Source A) -> crel πl nL ΣI (Live (modeV f Source A) :: Γ) n K K' κ ->
     forall R, R = vsubst1 K' V' -> exists n', crel πl nL ΣI Γ n' (adaptV t f A V K) R κ) /\
  (forall B, plC B = true -> forall f t ΣI Γ n ML R,
     crel πl nL ΣI Γ n ML R (modeC f Source B) ->
     exists n', crel πl nL ΣI Γ n' (adaptC f t B ML) R (modeC t Source B)).
Proof.
  apply vty_cty_ind; intros; cbn [plV plC] in *; try discriminate; cbn [adaptV adaptC modeV modeC] in *.
  - subst. eapply crel_vsubst1_open; eassumption.
  - subst. eapply crel_vsubst1_open; eassumption.
  - (* × *)
    apply Bool.andb_true_iff in H1 as [HA1 HA2]. subst R.
    destruct (crel_psub πl nL ΣI Γ (Live (modeV t Source v)) (Live (modeV t Source v0)) _ _ _ _ _ _ H3) as [n2 Hp].
    destruct (H0 HA2 t f ΣI (Live (modeV f Source v) :: Live (modeV t Source v0) :: Live (modeV t Source v) :: Γ)
                0 (var_vl 1) (var_vl 1) _ _ _ _ ltac:(constructor; reflexivity) Hp _ eq_refl) as [n1 Hq].
    destruct (H HA1 t f ΣI (Live (modeV t Source v0) :: Live (modeV t Source v) :: Γ)
                0 (var_vl 1) (var_vl 1) _ _ _ _ ltac:(constructor; reflexivity) Hq _ (pair_eq K')) as [n0 Hr].
    eexists. eapply R_EProd' with (R0 := K'); [exact H2 | exact Hr | reflexivity | reflexivity].
  - (* U *)
    subst R. destruct (H H0 t f ΣI Γ b (Force V) (Force V') ltac:(constructor; exact H1)) as [n1 HA].
    eapply crel_vsubst1_open; [exact H2 | eapply R_EtaU; exact HA].
  - eauto.
  - eauto.
  - (* → *)
    apply Bool.andb_true_iff in H1 as [HA HC].
    destruct (H0 HC f t ΣI (Live (modeV f Source v) :: Live (modeV t Source v) :: Γ) n
                (App (ren_cm id id (fun i => S (S i)) ML) (var_vl 0)) (App (ren_cm id id (fun i => S (S i)) R) (var_vl 0))
                ltac:(eapply R_App; [apply wk2; exact H2 | constructor; reflexivity])) as [n1 HK].
    destruct (H HA t f ΣI (Live (modeV t Source v) :: Γ) 0 (var_vl 0) (var_vl 0) _ _ _ _
                ltac:(constructor; reflexivity) HK _ (arr_eq R)) as [n2 HB].
    eexists. eapply R_ELam. exact HB.
  - (* ∀ *)
    destruct (elim_rel πl nL _ _ _ _ _ f Source c (ok_S f) H1) as [n1 HE].
    destruct (H H0 f t _ _ _ _ _ HE) as [n2 HA].
    destruct t; cbn [intro].
    + eexists. eapply R_ETLamV'; [exact HA | reflexivity].
    + rewrite elim_T, adaptC_ren. eexists. eapply R_ETLamV'; [eapply R_DLam'; [exact HA | reflexivity] | reflexivity].
  - (* ∀̲ *)
    assert (Hr : ren_env id shift id Γ (shiftEC Γ)).
    { intros x e Hx. change (nth_error (shiftEC Γ) x = Some (ren_entry id shift e)). unfold shiftEC. now rewrite nth_error_map, Hx. }
    destruct (H H0 f t (shiftIC ΣI) (shiftEC Γ) n (TAppC (ren_cm id shift id ML) (var_cty 0))
                (TAppC (ren_cm id shift id R) (var_cty 0))
                ltac:(eapply R_TAppC'; [exact (proj2 (rel_ren πl nL) _ _ _ _ _ _ H1 _ _ _ _ Hr) | symmetry; apply minstC_ren_up]))
      as [n1 HA].
    eexists. eapply R_ETLamC'; [exact HA | reflexivity].
Qed.

End Adapt.

(* ---------- Tr: ⟦M⟧ ▷ M ---------- *)

Definition envM (i j : iface) (Γ : list vty) : list entry := map (fun A => Live (modeV i j A)) Γ.

Lemma envM_shiftV i j Γ : envM i j (shiftV Γ) = shiftEV (envM i j Γ).
Proof.
  unfold envM, shiftV, shiftEV. rewrite !map_map. apply map_ext. intros A. cbn.
  rewrite (proj1 (mode_ren _ _)). reflexivity.
Qed.

Lemma envM_shiftC i j Γ : envM i j (shiftC Γ) = shiftEC (envM i j Γ).
Proof.
  unfold envM, shiftC, shiftEC. rewrite !map_map. apply map_ext. intros A. cbn.
  rewrite (proj1 (mode_ren _ _)). reflexivity.
Qed.

Lemma tr_rel :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A ->
     vrel [] 0 [] (envM Target Source Γ) 0 (trv V) V (modeV Target Source A)) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B ->
     exists n, crel [] 0 [] (envM Target Source Γ) n (trc M) M (modeC Target Source B)).
Proof.
  apply typed_ind; intros; try discriminate; cbn [trv trc modeV modeC] in *;
    repeat match goal with H : exists _, _ |- _ => destruct H end.
  - constructor. unfold envM. now rewrite nth_error_map, e.
  - constructor.
  - constructor.
  - econstructor; eauto.
  - econstructor; eauto.
  - eexists. econstructor. eauto.
  - eexists. econstructor. eauto.
  - eexists. econstructor; eauto.
  - eexists. econstructor. eapply R_DLam'; [rewrite <- envM_shiftV; eassumption | reflexivity].
  - exists (S (S x)). rewrite mode_vinst.
    eapply R_DNew' with (R' := TAppV (ren_cm id id shift M) A); [| cbn; rewrite rinstId'_vty; reflexivity].
    eapply R_DApp; [| constructor; reflexivity].
    eapply R_TAppV' with (ι := modeV Target Source A); [apply (proj2 (rel_wk _ _ _ _ Dead)); eassumption |].
    reflexivity.
  - eexists. econstructor. rewrite <- envM_shiftC. eassumption.
  - eexists. rewrite mode_cinst. eapply R_TAppC. eassumption.
  - eexists. econstructor; eauto.
  - eexists. econstructor; eauto.
  - eexists. econstructor. eauto.
  - eexists. econstructor.
  - eexists. econstructor. eauto.
Qed.
