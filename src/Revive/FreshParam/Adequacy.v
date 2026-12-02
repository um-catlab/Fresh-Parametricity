(* Theorem A, adequacy: an equation derivable in the PL logic is a contextual
   equivalence of L_PL.
     Γ ⨾ [] ⨾ [] ⊩ M =_B̲ N   ⟹   Γ ⊢PL M ≅ N : B̲
   Soundness puts M and N in the model's relation; the relation is a congruence, so any
   program context gives related programs of type Obs; related programs of type Obs have
   the same realizer outcome; and a realizer outcome is the PL outcome (erasure reflects). *)

From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic CtxEquiv.
From Revive.FreshParam Require Export Soundness.
Import ListNotations.

(* ---------- Erasure reflects outcomes ---------- *)

Lemma ustepsn_term O O' k : uterm O -> ustepsn k O O' -> k = 0 /\ O' = O.
Proof. intros HT H. inversion H; subst; [auto | exfalso; eapply uterm_no_step; eassumption]. Qed.

Definition reflects k : Prop := forall Σ P O, obs O -> PL ∣ Σ ∣ [] ⊢c P : TObs -> ustepsn k (erc P) O ->
  exists Σ' P', ⟨Σ ∣ P⟩ ↦* ⟨Σ' ∣ P'⟩ /\ terminal P' /\ erc P' = O.

Lemma obs_term O : obs O -> uterm O.
Proof. intros [-> | [-> | ->]]; constructor. Qed.

Lemma reflect_terminal k Σ P O : PL ∣ Σ ∣ [] ⊢c P : TObs -> terminal P -> ustepsn k (erc P) O ->
  exists Σ' P', ⟨Σ ∣ P⟩ ↦* ⟨Σ' ∣ P'⟩ /\ terminal P' /\ erc P' = O.
Proof.
  intros HP Ht Hk. exists Σ, P. split; [constructor | split; [exact Ht |]].
  destruct (terminal_obs _ _ _ HP Ht) as [[b ->] | ->]; cbn in Hk.
  - destruct (ustepsn_term _ _ _ (UT_Halt _) Hk) as [_ ->]; reflexivity.
  - destruct (ustepsn_term _ _ _ UT_Err Hk) as [_ ->]; reflexivity.
Qed.

Lemma reflect_real k Σ P Σ1 P1 O N :
  (forall k', k' < k -> reflects k') -> obs O -> ⟨Σ ∣ P⟩ ↦ ⟨Σ1 ∣ P1⟩ -> PL ∣ Σ1 ∣ [] ⊢c P1 : TObs ->
  erc P ⤳ N -> N ⤳* erc P1 -> ustepsn k (erc P) O ->
  exists Σ' P', ⟨Σ ∣ P⟩ ↦* ⟨Σ' ∣ P'⟩ /\ terminal P' /\ erc P' = O.
Proof.
  intros IH HO Hs HP1 H1 H2 Hk. pose proof (obs_term _ HO) as HOt.
  destruct k as [| k'].
  - inversion Hk; subst. exfalso. exact (uterm_no_step _ _ HOt H1).
  - inversion Hk as [| ? ? N1 ? Hs1 Hk']; subst. rewrite (ustep_det _ _ _ Hs1 H1) in Hk'.
    destruct (usteps_n _ _ H2) as [m Hm].
    destruct (ustepsn_prefix _ _ _ Hk' _ _ Hm) as [[Hle HA] | [Hle HA]].
    + destruct (IH (k' - m) ltac:(lia) Σ1 P1 O HO HP1 HA) as (Σ' & P' & Hr & Ht & He).
      exists Σ', P'. split; [econstructor; eassumption | auto].
    + destruct (ustepsn_term _ _ _ HOt HA) as [_ Ho].
      destruct (IH 0 ltac:(lia) Σ1 P1 O HO HP1 ltac:(rewrite Ho; constructor)) as (Σ' & P' & Hr & Ht & He).
      exists Σ', P'. split; [econstructor; eassumption | auto].
Qed.

Lemma erase_reflect k : reflects k.
Proof.
  induction k as [k IHk] using Wf_nat.lt_wf_ind. intros Σ P O HO HP Hk.
  remember (ntappC P) as n eqn:En. revert Σ P En HP Hk.
  induction n as [n IHn] using Wf_nat.lt_wf_ind. intros Σ P En HP Hk.
  destruct (progress _ _ _ _ HP) as [Ht | (Σ1 & P1 & Hs)]; [exact (reflect_terminal _ _ _ _ HP Ht Hk) |].
  pose proof (preservation _ _ _ _ _ Hs _ _ HP) as HP1.
  destruct (erase_sim _ _ _ _ Hs _ _ HP) as [[N [H1 H2]] | [He Hlt]].
  - exact (reflect_real k Σ P Σ1 P1 O N IHk HO Hs HP1 H1 H2 Hk).
  - rewrite He in Hk. destruct (IHn (ntappC P1) ltac:(lia) Σ1 P1 eq_refl HP1 Hk) as (Σ' & P' & Hr & Ht & He').
    exists Σ', P'. split; [econstructor; eassumption | auto].
Qed.

Lemma halts_bool P b : PL ∣ [] ∣ [] ⊢c P : TObs -> halts P b -> b = VTru \/ b = VFls.
Proof.
  intros HP [Σ Hs]. pose proof (steps_typed _ _ _ _ _ Hs _ HP) as H. inversion H; subst.
  eapply canon_bool; eassumption.
Qed.

Lemma erv_bool_inj b b' : (b = VTru \/ b = VFls) -> (b' = VTru \/ b' = VFls) -> erv b = erv b' -> b = b'.
Proof. intros [-> | ->] [-> | ->] E; cbn in E; congruence. Qed.

Lemma obs_bool b : (b = VTru \/ b = VFls) -> obs (UHalt (erv b)).
Proof. intros [-> | ->]; [left | right; left]; reflexivity. Qed.

Lemma reflect_halts P b : PL ∣ [] ∣ [] ⊢c P : TObs -> (b = VTru \/ b = VFls) -> erc P ⇓ UHalt (erv b) -> halts P b.
Proof.
  intros HP Hb [H _]. destruct (usteps_n _ _ H) as [k Hk].
  destruct (erase_reflect k [] P _ (obs_bool _ Hb) HP Hk) as (Σ' & P' & Hr & Ht & He).
  pose proof (steps_typed _ _ _ _ _ Hr _ HP) as HP'.
  destruct (terminal_obs _ _ _ HP' Ht) as [[b' ->] | ->]; [| discriminate].
  cbn in He. injection He as He.
  assert (Hb' : b' = VTru \/ b' = VFls) by (inversion HP'; subst; eapply canon_bool; eassumption).
  rewrite <- (erv_bool_inj _ _ Hb' Hb He). exists Σ'. exact Hr.
Qed.

Lemma reflect_errs P : PL ∣ [] ∣ [] ⊢c P : TObs -> erc P ⇓ UErr -> errs P.
Proof.
  intros HP [H _]. destruct (usteps_n _ _ H) as [k Hk].
  destruct (erase_reflect k [] P _ ltac:(right; right; reflexivity) HP Hk) as (Σ' & P' & Hr & Ht & He).
  pose proof (steps_typed _ _ _ _ _ Hr _ HP) as HP'.
  destruct (terminal_obs _ _ _ HP' Ht) as [[b' ->] | ->]; [discriminate |]. exists Σ'. exact Hr.
Qed.

(* programs whose erasures have the same observations have the same outcome *)
Lemma same_outcome_erase P Q : PL ∣ [] ∣ [] ⊢c P : TObs -> PL ∣ [] ∣ [] ⊢c Q : TObs ->
  obsEq (erc P) (erc Q) -> same_outcome P Q.
Proof.
  intros HP HQ H. split.
  - intros b. split; intros Hh.
    + pose proof (halts_bool _ _ HP Hh) as Hb. apply (reflect_halts _ _ HQ Hb), (H _ (obs_bool _ Hb)), erase_halts; assumption.
    + pose proof (halts_bool _ _ HQ Hh) as Hb. apply (reflect_halts _ _ HP Hb), (H _ (obs_bool _ Hb)), erase_halts; assumption.
  - split; intros He.
    + apply (reflect_errs _ HQ), (H UErr ltac:(right; right; reflexivity)), erase_errs; assumption.
    + apply (reflect_errs _ HP), (H UErr ltac:(right; right; reflexivity)), erase_errs; assumption.
Qed.

(* ---------- The model relation between two open terms ---------- *)

Definition cequiv Γ X Y B : Prop :=
  forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' -> tRC (semC B) ρ (subst_uc γ (erc X)) (subst_uc γ' (erc Y)).
Definition vequiv Γ V W A : Prop :=
  forall ρ γ γ', wf ρ -> Grel ρ Γ γ γ' -> tRV (semV A) ρ (subst_uv γ (erv V)) (subst_uv γ' (erv W)).

Lemma crefl Γ M B : PL ∣ [] ∣ Γ ⊢c M : B -> cequiv Γ M M B.
Proof. intros H ρ γ γ' Hρ HG. exact (proj2 fundamental _ _ _ _ H ρ γ γ' Hρ HG). Qed.
Lemma vrefl Γ V A : PL ∣ [] ∣ Γ ⊢v V : A -> vequiv Γ V V A.
Proof. intros H ρ γ γ' Hρ HG. exact (proj1 fundamental _ _ _ _ H ρ γ γ' Hρ HG). Qed.

Lemma cequiv_dom Γ X Y B ρ γ γ' : cequiv Γ X Y B -> wf ρ -> Grel ρ Γ γ γ' ->
  tPC (semC B) (eL ρ) (subst_uc γ (erc X)) (subst_uc γ (erc X)) /\
  tPC (semC B) (eR ρ) (subst_uc γ' (erc Y)) (subst_uc γ' (erc Y)).
Proof.
  intros H Hρ HG. split.
  - exact (cdom_l _ _ _ (diag_domC _ _ _ _ (H _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)))).
  - exact (cdom_r _ _ _ (diag_domC _ _ _ _ (H _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)))).
Qed.

Lemma vequiv_dom Γ V W A ρ γ γ' : vequiv Γ V W A -> wf ρ -> Grel ρ Γ γ γ' ->
  tPV (semV A) (eL ρ) (subst_uv γ (erv V)) (subst_uv γ (erv V)) /\
  tPV (semV A) (eR ρ) (subst_uv γ' (erv W)) (subst_uv γ' (erv W)).
Proof.
  intros H Hρ HG. split.
  - exact (vdom_l _ _ _ (diag_domV _ _ _ _ (H _ _ _ (wf_diag (eL ρ)) (Grel_diagL _ _ _ _ HG)))).
  - exact (vdom_r _ _ _ (diag_domV _ _ _ _ (H _ _ _ (wf_diag (eR ρ)) (Grel_diagR _ _ _ _ HG)))).
Qed.

(* ---------- Compatibility ---------- *)

Lemma c_force Γ V W B : vequiv Γ V W (TU B) -> cequiv Γ (Force V) (Force W) B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn. destruct (vequiv_dom _ _ _ _ _ _ _ H Hρ HG) as [DL DR].
  pose proof (H ρ γ γ' Hρ HG) as (c & d & E1 & E2 & Hcd).
  rewrite E1 in DL. rewrite E2 in DR.
  destruct DL as (c1 & c2 & F1 & F2 & Hc). injection F1 as <-. injection F2 as <-.
  destruct DR as (d1 & d2 & G1 & G2 & Hd). injection G1 as <-. injection G2 as <-.
  rewrite E1, E2. exact (rc_expand1 B ρ _ _ _ _ Hρ (US_Force c) (US_Force d) Hc Hd Hcd).
Qed.

Lemma c_lam Γ A X Y B : cequiv (A :: Γ) X Y B -> cequiv Γ (Lam A X) (Lam A Y) (TArr A B).
Proof.
  intros H ρ γ γ' Hρ HG. cbn. intros v w Hv Hw Hvw.
  pose proof (Grel_cons _ _ _ _ _ _ _ HG Hvw Hv Hw) as HG'.
  destruct (cequiv_dom _ _ _ _ _ _ _ H Hρ HG') as [DL DR].
  apply (rc_expand1 B ρ _ _ _ _ Hρ (US_Beta _ _) (US_Beta _ _)); rewrite !usubst1_up; [exact DL | exact DR |].
  exact (H _ _ _ Hρ HG').
Qed.

Lemma c_app Γ X Y V W A B : cequiv Γ X Y (TArr A B) -> vequiv Γ V W A -> cequiv Γ (App X V) (App Y W) B.
Proof.
  intros HX HV ρ γ γ' Hρ HG. destruct (vequiv_dom _ _ _ _ _ _ _ HV Hρ HG) as [DL DR].
  exact (HX ρ γ γ' Hρ HG _ _ DL DR (HV ρ γ γ' Hρ HG)).
Qed.

Lemma c_tlamV Γ X Y B : cequiv (shiftV Γ) X Y B -> cequiv Γ (TLamV X) (TLamV Y) (TAllV B).
Proof. intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR. apply H; [apply wf_rconsV; assumption | apply Grel_shiftV, HG]. Qed.

Lemma c_tappV Γ X Y B A : cequiv Γ X Y (TAllV B) -> cequiv Γ (TAppV X A) (TAppV Y A) (vinst B A).
Proof.
  intros H ρ γ γ' Hρ HG. cbn [erc]. apply (sem_vinst B A ρ). pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1.
  apply H1, (tRV_sat (semV A) ρ Hρ).
Qed.

Lemma c_tlamC Γ X Y B : cequiv (shiftC Γ) X Y B -> cequiv Γ (TLamC X) (TLamC Y) (TAllC B).
Proof. intros H ρ γ γ' Hρ HG. cbn. intros P Q R HR HC. apply H; [apply wf_rconsC; assumption | apply Grel_shiftC, HG]. Qed.

Lemma c_tappC Γ X Y B B' : cequiv Γ X Y (TAllC B) -> cequiv Γ (TAppC X B') (TAppC Y B') (cinst B B').
Proof.
  intros H ρ γ γ' Hρ HG. cbn [erc]. apply (sem_cinst B B' ρ). pose proof (H ρ γ γ' Hρ HG) as H1. cbn in H1.
  apply H1; [apply (tRC_sat (semC B') ρ Hρ) | apply (tRC_closed (semC B') ρ Hρ)].
Qed.

Lemma c_recB Γ V W M M' N N' B :
  vequiv Γ V W TBool -> cequiv Γ M M' B -> cequiv Γ N N' B -> cequiv Γ (RecB V M N) (RecB W M' N') B.
Proof.
  intros HV HM HN ρ γ γ' Hρ HG. cbn. pose proof (HV ρ γ γ' Hρ HG) as Hb. cbn in Hb.
  destruct Hb as [[E1 E2] | [E1 E2]]; rewrite E1, E2.
  - destruct (cequiv_dom _ _ _ _ _ _ _ HM Hρ HG) as [DL DR].
    exact (rc_expand1 B ρ _ _ _ _ Hρ (US_RecT _ _) (US_RecT _ _) DL DR (HM ρ γ γ' Hρ HG)).
  - destruct (cequiv_dom _ _ _ _ _ _ _ HN Hρ HG) as [DL DR].
    exact (rc_expand1 B ρ _ _ _ _ Hρ (US_RecF _ _) (US_RecF _ _) DL DR (HN ρ γ γ' Hρ HG)).
Qed.

Lemma c_recProd Γ V W M N A A' B :
  vequiv Γ V W (TProd A A') -> cequiv (A' :: A :: Γ) M N B -> cequiv Γ (RecProd V M) (RecProd W N) B.
Proof.
  intros HV HM ρ γ γ' Hρ HG. cbn. destruct (vequiv_dom _ _ _ _ _ _ _ HV Hρ HG) as [DL DR].
  pose proof (HV ρ γ γ' Hρ HG) as (v1 & v2 & w1 & w2 & E1 & E2 & H1 & H2).
  rewrite E1 in DL. rewrite E2 in DR.
  destruct DL as (a1 & a2 & b1 & b2 & F1 & F2 & Ha1 & Ha2). injection F1 as <- <-. injection F2 as <- <-.
  destruct DR as (c1 & c2 & d1 & d2 & G1 & G2 & Hc1 & Hc2). injection G1 as <- <-. injection G2 as <- <-.
  rewrite E1, E2.
  pose proof (Grel_cons _ _ _ _ _ _ _ (Grel_cons _ _ _ _ _ _ _ HG H1 Ha1 Hc1) H2 Ha2 Hc2) as HG'.
  destruct (cequiv_dom _ _ _ _ _ _ _ HM Hρ HG') as [DL DR].
  apply (rc_expand1 B ρ _ _ _ _ Hρ (US_RecProd _ _ _) (US_RecProd _ _ _)); rewrite !usubst2_up; [exact DL | exact DR |].
  exact (HM _ _ _ Hρ HG').
Qed.

Lemma c_halt Γ V W : vequiv Γ V W TBool -> cequiv Γ (Halt V) (Halt W) TObs.
Proof.
  intros HV ρ γ γ' Hρ HG. cbn. pose proof (HV ρ γ γ' Hρ HG) as Hb. cbn in Hb.
  destruct Hb as [[E1 E2] | [E1 E2]]; rewrite E1, E2; apply TT_incl; right; right; do 2 eexists;
    (split; [split; [constructor | constructor] |]); (split; [split; [constructor | constructor] |]);
    (split; [discriminate |]); (split; [discriminate |]);
    eexists; (split; [reflexivity | split; [reflexivity |]]);
    first [left; split; reflexivity | right; split; reflexivity].
Qed.

Lemma c_fix Γ B M N : cequiv (TU B :: Γ) M N B -> cequiv Γ (Fix B M) (Fix B N) B.
Proof.
  intros H ρ γ γ' Hρ HG. cbn.
  set (ML := subst_uc (up_uv_uv γ) (erc M)). set (NR := subst_uc (up_uv_uv γ') (erc N)).
  assert (Happ : forall n, tRC (semC B) ρ (UFixN n ML) (UFixN n NR) /\
                           tPC (semC B) (eL ρ) (UFixN n ML) (UFixN n ML) /\
                           tPC (semC B) (eR ρ) (UFixN n NR) (UFixN n NR)).
  { induction n as [| n (H1 & H2 & H3)].
    - split; [| split]; [apply (closedR_fix0 _ _ _ _ _ (tRC_closed _ ρ Hρ)) | |]; apply per_fix0.
    - assert (HG' : Grel ρ (TU B :: Γ) (scons (UThunk (UFixN n ML)) γ) (scons (UThunk (UFixN n NR)) γ')).
      { apply Grel_cons; [exact HG | | |]; cbn; do 2 eexists; (split; [reflexivity | split; [reflexivity |]]);
          first [exact H1 | exact H2 | exact H3]. }
      destruct (cequiv_dom _ _ _ _ _ _ _ H Hρ HG') as [DL DR].
      assert (DL' : tPC (semC B) (eL ρ) (usubst1 ML (UThunk (UFixN n ML))) (usubst1 ML (UThunk (UFixN n ML))))
        by (unfold ML; rewrite usubst1_up; exact DL).
      assert (DR' : tPC (semC B) (eR ρ) (usubst1 NR (UThunk (UFixN n NR))) (usubst1 NR (UThunk (UFixN n NR))))
        by (unfold NR; rewrite usubst1_up; exact DR).
      split; [| split].
      + apply (rc_expand B ρ _ _ _ _ Hρ (fixN_step n ML) (fixN_step n NR) DL' DR').
        unfold ML, NR. rewrite !usubst1_up. exact (H _ _ _ Hρ HG').
      + exact (per_expand _ _ _ _ _ (fixN_step n ML) (fixN_step n ML) DL').
      + exact (per_expand _ _ _ _ _ (fixN_step n NR) (fixN_step n NR) DR'). }
  apply (closedR_fix_approx _ _ _ _ _ (tRC_closed _ ρ Hρ)); [| | intros n; apply (Happ n)];
    apply per_fix_approx; intros n; apply (Happ n).
Qed.

Lemma v_pair Γ V V' W W' A A' : vequiv Γ V V' A -> vequiv Γ W W' A' -> vequiv Γ (VPair V W) (VPair V' W') (TProd A A').
Proof.
  intros H1 H2 ρ γ γ' Hρ HG. cbn. do 4 eexists.
  split; [reflexivity | split; [reflexivity | split; [apply H1 | apply H2]; assumption]].
Qed.

Lemma v_thunk Γ M N B : cequiv Γ M N B -> vequiv Γ (VThunk M) (VThunk N) (TU B).
Proof. intros H ρ γ γ' Hρ HG. cbn. do 2 eexists. split; [reflexivity | split; [reflexivity | apply H; assumption]]. Qed.

(* ---------- The relation is a congruence ---------- *)

Lemma ctx_cong Γ B M N : cequiv Γ M N B ->
  (forall C Γ' B', PL ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> cequiv Γ' (cplug C M) (cplug C N) B') /\
  (forall C Γ' A', PL ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' -> vequiv Γ' (vplug C M) (vplug C N) A').
Proof.
  intros H. apply (ctx_typed_ind PL Γ B); intros; cbn [cplug vplug]; try discriminate.
  - exact H.
  - apply c_force; assumption.
  - apply c_lam; assumption.
  - eapply c_app; [eassumption | apply vrefl; eassumption].
  - eapply c_app; [apply crefl; eassumption | eassumption].
  - apply c_tlamV; assumption.
  - apply c_tappV; assumption.
  - apply c_tlamC; assumption.
  - apply c_tappC; assumption.
  - apply c_recB; [assumption | apply crefl; assumption | apply crefl; assumption].
  - apply c_recB; [apply vrefl; assumption | assumption | apply crefl; assumption].
  - apply c_recB; [apply vrefl; assumption | apply crefl; assumption | assumption].
  - eapply c_recProd; [eassumption | apply crefl; eassumption].
  - eapply c_recProd; [apply vrefl; eassumption | eassumption].
  - apply c_halt; assumption.
  - apply c_fix; assumption.
  - apply v_pair; [assumption | apply vrefl; assumption].
  - apply v_pair; [apply vrefl; assumption | assumption].
  - apply v_thunk; assumption.
Qed.

(* ---------- Theorem A ---------- *)

Lemma perp_obs : perp (Lift obs_rel) [] [].
Proof.
  intros c d [[D1 D2] | [[E1 E2] | (T & T' & H1 & H2 & _ & _ & (b & -> & -> & _))]] O HO; cbn.
  - split; intros H; exfalso; [exact (ueval_not_div _ _ H D1) | exact (ueval_not_div _ _ H D2)].
  - split; intros H; [rewrite (ueval_det _ _ _ H E1); exact E2 | rewrite (ueval_det _ _ _ H E2); exact E1].
  - split; intros H; [rewrite (ueval_det _ _ _ H H1); exact H2 | rewrite (ueval_det _ _ _ H H2); exact H1].
Qed.

Definition δ0 : senv := fun _ => existT lsem KProp False.

Lemma Dwf_δ0 : Dwf δ0.
Proof. intros i. cbn. tauto. Qed.

Theorem adequacy Γ B M N :
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N -> Γ ⊢PL M ≅ N : B.
Proof.
  intros HM HN HD. split; [exact HM | split; [exact HN |]]. intros C HC.
  assert (Hs : cequiv Γ M N B).
  { intros ρ γ γ' Hρ HG.
    assert (HGP : GrelP (eL ρ) Γ γ γ) by (intros x A E; exact (proj1 (proj2 (HG x A E)))).
    pose proof (soundness _ _ _ _ HD (eL ρ) γ δ0 Dwf_δ0 HGP ltac:(intros [|i] τ E; discriminate)
                  ltac:(intros ψ [])) as H1.
    apply holds_PEqC in H1.
    pose proof (proj2 fundamental _ _ _ _ HN ρ γ γ' Hρ HG) as H2.
    destruct (tRC_sat (semC B) ρ Hρ) as [Hl _]. exact (Hl _ _ _ H1 H2). }
  pose proof (proj1 (ctx_cong _ _ _ _ Hs) C [] TObs HC) as HCs.
  set (η0 := PEnv (fun _ => boolPER) (fun _ => obsC)).
  pose proof (HCs (diag η0) var_uv var_uv (wf_diag η0) ltac:(intros [|x] A E; discriminate)) as H.
  rewrite !instId'_uc in H.
  apply same_outcome_erase.
  - exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ HC).
  - exact (proj1 (plug_typed _ _ _ _ HN) _ _ _ HC).
  - exact (H [] [] perp_obs).
Qed.
