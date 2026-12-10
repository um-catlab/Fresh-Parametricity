(* One left step is matched by zero right steps with a smaller index (a junk step), or
   by exactly one right step (a real step). Closed terms only. Case names: the left's
   name k and the right's name m correspond when π m = k; left names outside π are dead. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Export Subst.
From Revive.FreshParam.Language Require Export Determinism.
Import ListNotations.

(* ---------- Inversion ---------- *)

Section Inv.
Variables (πl : list nat) (nL : nat).

Lemma err_inv ΣI Γ n L R κ : crel πl nL ΣI Γ n L R κ -> L = Err -> R = Err.
Proof. induction 1; intros; try discriminate; auto. Qed.

Lemma bool_inv ΣI b V W ι : vrel πl nL ΣI [] b V W ι -> ι = MBool -> W = V.
Proof.
  remember [] as Γ. induction 1; intros; subst; try discriminate; auto.
  all: destruct x; discriminate.
Qed.

Lemma halt_inv ΣI n L R κ : crel πl nL ΣI [] n L R κ -> forall V, L = Halt V -> R = Halt V.
Proof.
  remember [] as Γ. induction 1; intros V0 HV; subst; try discriminate; auto.
  injection HV as ->. f_equal. eapply bool_inv; eauto.
Qed.

Lemma thunk_inv ΣI Γ b V W ι : vrel πl nL ΣI Γ b V W ι -> forall M κ, V = VThunk M -> ι = MU κ ->
  (exists n R, W = VThunk R /\ crel πl nL ΣI Γ n M R κ) \/ (exists n, n < b /\ crel πl nL ΣI Γ n M (Force W) κ).
Proof.
  induction 1; intros M9 κ9 HV Hι; try discriminate.
  - injection HV as ->. injection Hι as ->. left. eauto.
  - injection HV as ->. injection Hι as ->. right. exists n. split; [lia | assumption].
  - destruct (IHvrel _ _ HV Hι) as [? | [m [Hm ?]]]; [left; auto | right; exists m; split; [lia | auto]].
Qed.

Lemma pair_inv ΣI Γ b V W ι : vrel πl nL ΣI Γ b V W ι -> forall V1 V2 ι1 ι2, V = VPair V1 V2 -> ι = MProd ι1 ι2 ->
  exists W1 W2 b1 b2, W = VPair W1 W2 /\ vrel πl nL ΣI Γ b1 V1 W1 ι1 /\ vrel πl nL ΣI Γ b2 V2 W2 ι2.
Proof.
  induction 1; intros V8 V9 ι8 ι9 HV Hι; try discriminate; eauto.
  injection HV as -> ->. injection Hι as -> ->. eauto 10.
Qed.

Lemma case_inv ΣI Γ b V W ι : vrel πl nL ΣI Γ b V W ι -> forall k ι0, V = VCase k -> ι = MCase ι0 ->
  exists m, W = VCase m /\ nth_error πl m = Some k /\ nth_error ΣI m = Some ι0.
Proof.
  induction 1; intros k0 ι9 HV Hι; try discriminate; eauto.
  injection HV as ->. injection Hι as ->. eauto.
Qed.

Lemma inj_inv ΣI Γ b V W ι : vrel πl nL ΣI Γ b V W ι -> forall s V0, V = VInj s V0 -> ι = MOSum ->
  exists s' V0' b1 b2 ι0, W = VInj s' V0' /\ vrel πl nL ΣI Γ b1 s s' (MCase ι0) /\ vrel πl nL ΣI Γ b2 V0 V0' ι0.
Proof.
  induction 1; intros s9 V9 HV Hι; try discriminate; eauto.
  injection HV as -> ->. eauto 10.
Qed.

Lemma lam_inv ΣI Γ n L R κ0 : crel πl nL ΣI Γ n L R κ0 -> forall A M ι κ, L = Lam A M -> κ0 = MArr ι κ ->
  (exists A' R0 m, R = Lam A' R0 /\ crel πl nL ΣI (Live ι :: Γ) m M R0 κ) \/
  (exists m, m < n /\ crel πl nL ΣI (Live ι :: Γ) m M (App (ren_cm id id shift R) (var_vl 0)) κ).
Proof.
  induction 1; intros A9 M9 ι9 κ9 HL Hκ; try discriminate.
  - injection HL as -> ->. injection Hκ as -> ->. left. eauto.
  - injection HL as -> ->. injection Hκ as -> ->. right. exists n. split; [lia | assumption].
  - destruct (IHcrel _ _ _ _ HL Hκ) as [? | [m [Hm ?]]]; [left; auto | right; exists m; split; [lia | auto]].
Qed.

Lemma lam_pend_inv ΣI Γ n L R κ0 : crel πl nL ΣI Γ n L R κ0 -> forall A M κ, L = Lam A M -> κ0 = MPend κ ->
  exists M1 m, m <= n /\ M = ren_cm id id shift M1 /\ crel πl nL ΣI Γ m M1 R κ.
Proof.
  induction 1; intros A9 M9 κ9 HL Hκ; try discriminate.
  - injection HL as <- <-. injection Hκ as <-. exists M, n. auto.
  - destruct (IHcrel _ _ _ HL Hκ) as [M1 [m [Hm ?]]]. exists M1, m. split; [lia | auto].
Qed.

Lemma tlamV_inv ΣI Γ n L R κ0 : crel πl nL ΣI Γ n L R κ0 -> forall M κ, L = TLamV M -> κ0 = MAll κ ->
  (exists R0 m, R = TLamV R0 /\ crel πl nL (shiftIV ΣI) (shiftEV Γ) m M R0 κ) \/
  (exists m, m < n /\ crel πl nL (shiftIV ΣI) (shiftEV Γ) m M (TAppV (ren_cm shift id id R) (var_vty 0)) κ).
Proof.
  induction 1; intros M9 κ9 HL Hκ; try discriminate.
  - injection HL as ->. injection Hκ as ->. left. eauto.
  - injection HL as ->. injection Hκ as ->. right. exists n. split; [lia | assumption].
  - destruct (IHcrel _ _ HL Hκ) as [? | [m [Hm ?]]]; [left; auto | right; exists m; split; [lia | auto]].
Qed.

Lemma tlamC_inv ΣI Γ n L R κ0 : crel πl nL ΣI Γ n L R κ0 -> forall M κ, L = TLamC M -> κ0 = MAllC κ ->
  (exists R0 m, R = TLamC R0 /\ crel πl nL (shiftIC ΣI) (shiftEC Γ) m M R0 κ) \/
  (exists m, m < n /\ crel πl nL (shiftIC ΣI) (shiftEC Γ) m M (TAppC (ren_cm id shift id R) (var_cty 0)) κ).
Proof.
  induction 1; intros M9 κ9 HL Hκ; try discriminate.
  - injection HL as ->. injection Hκ as ->. left. eauto.
  - injection HL as ->. injection Hκ as ->. right. exists n. split; [lia | assumption].
  - destruct (IHcrel _ _ HL Hκ) as [? | [m [Hm ?]]]; [left; auto | right; exists m; split; [lia | auto]].
Qed.

End Inv.

(* ---------- The invariant on the name maps ---------- *)

Definition inv (πl : list nat) (ΣI : list md) (nL nR : nat) : Prop :=
  length πl = nR /\ length ΣI = nR /\ NoDup πl /\ Forall (fun k => k < nL) πl.

Lemma ext_grow πl nL nL' ΣI : nL <= nL' -> ext πl nL ΣI πl nL' ΣI.
Proof. intros H. split; [exact H |]. exists [], []. rewrite !app_nil_r. split; [| split]; auto. intros k []. Qed.

Lemma inv_grow πl ΣI nL nL' nR : inv πl ΣI nL nR -> nL <= nL' -> inv πl ΣI nL' nR.
Proof.
  intros (H1 & H2 & H3 & H4) H. repeat split; auto.
  eapply Forall_impl; [| exact H4]. cbn. intros; lia.
Qed.

Lemma step_len Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> length Σ <= length Σ'.
Proof. intros H. destruct (step_store _ _ _ _ H) as [Σ0 ->]. rewrite length_app. lia. Qed.

Definition sim_res πl ΣI (ΣL ΣR : list vty) n L' (ΣL' : list vty) R κ : Prop :=
  (exists m, m < n /\ crel πl (length ΣL') ΣI [] m L' R κ) \/
  (exists ΣR' R' πl' ΣI' m, ⟨ΣR ∣ R⟩ ↦ ⟨ΣR' ∣ R'⟩ /\ ext πl (length ΣL) ΣI πl' (length ΣL') ΣI' /\
     inv πl' ΣI' (length ΣL') (length ΣR') /\ crel πl' (length ΣL') ΣI' [] m L' R' κ).

Lemma stutter πl ΣI ΣL ΣR n m L' ΣL' R κ :
  m < n -> crel πl (length ΣL') ΣI [] m L' R κ -> sim_res πl ΣI ΣL ΣR n L' ΣL' R κ.
Proof. intros. left. eauto. Qed.

Lemma real πl ΣI ΣL ΣR n L' ΣL' R R' κ m :
  ⟨ΣR ∣ R⟩ ↦ ⟨ΣR ∣ R'⟩ -> length ΣL' = length ΣL -> inv πl ΣI (length ΣL) (length ΣR) ->
  crel πl (length ΣL') ΣI [] m L' R' κ -> sim_res πl ΣI ΣL ΣR n L' ΣL' R κ.
Proof.
  intros Hs HL Hi H. right. exists ΣR, R', πl, ΣI, m. rewrite HL in *. split; [exact Hs |].
  split; [apply ext_grow; lia | split; assumption].
Qed.

Lemma vext πl nL ΣI πl' nL' ΣI' b V W ι :
  ext πl nL ΣI πl' nL' ΣI' -> vrel πl nL ΣI [] b V W ι -> vrel πl' nL' ΣI' [] b V W ι.
Proof. intros He H. exact (proj1 (rel_ext _ _ _ _) _ _ _ _ _ _ H _ He). Qed.

Lemma cext πl nL ΣI πl' nL' ΣI' Γ n M R κ :
  ext πl nL ΣI πl' nL' ΣI' -> crel πl nL ΣI Γ n M R κ -> crel πl' nL' ΣI' Γ n M R κ.
Proof. intros He H. exact (proj2 (rel_ext _ _ _ _) _ _ _ _ _ _ H _ He). Qed.

Lemma hb_pairsub_zb b1 b2 R0 : hb (scons b2 (scons b1 zb)) (subst_cm var_vty var_cty pairsub R0) = 0.
Proof. unfold hb. rewrite rhead_subst. destruct (rhead R0) as [[|x]|]; reflexivity. Qed.

Lemma hb_app_shift b R : hb (scons b zb) (App (ren_cm id id shift R) (var_vl 0)) = 0.
Proof. unfold hb. cbn. rewrite rhead_ren. destruct (rhead R); reflexivity. Qed.

Lemma NoDup_snoc {A} (l : list A) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  induction l as [|a l IH]; intros Hn Hx; cbn; [constructor; [intros [] | constructor] |].
  inversion Hn; subst. constructor.
  - rewrite in_app_iff. intros [Ha | [Ha | []]]; [contradiction | apply Hx; left; auto].
  - apply IH; auto. intros Hin. apply Hx. right. exact Hin.
Qed.

Lemma nth_error_snoc {A} (l : list A) x n : n = length l -> nth_error (l ++ [x]) n = Some x.
Proof. intros ->. rewrite nth_error_app2, Nat.sub_diag; reflexivity. Qed.

Ltac no_step := match goal with H : step _ ?M _ _ |- _ =>
  lazymatch M with Lam _ _ => inversion H | TLamV _ => inversion H | TLamC _ => inversion H
  | Halt _ => inversion H | Err => inversion H end end.

Lemma step_sim πl ΣI n L R κ ΣL L' ΣL' ΣR :
  crel πl (length ΣL) ΣI [] n L R κ -> ⟨ΣL ∣ L⟩ ↦ ⟨ΣL' ∣ L'⟩ -> inv πl ΣI (length ΣL) (length ΣR) ->
  sim_res πl ΣI ΣL ΣR n L' ΣL' R κ.
Proof.
  intros H. remember (length ΣL) as nL. remember [] as Γ. revert ΣL L' ΣL' ΣR HeqnL.
  induction H; intros ΣL L0 ΣL' ΣR HnL Hs Hi; subst; try (inversion Hs; fail).
  all: try specialize (IHcrel eq_refl).
  - (* Force *)
    inversion Hs; subst.
    destruct (thunk_inv _ _ _ _ _ _ _ _ H _ _ eq_refl eq_refl) as [[m [R0 [-> HM]]] | [m [Hm HM]]].
    + eapply real; [constructor | reflexivity | exact Hi | exact HM].
    + eapply stutter; eassumption.
  - (* App *)
    inversion Hs; subst.
    + (* β *)
      destruct (lam_inv _ _ _ _ _ _ _ _ H _ _ _ _ eq_refl eq_refl) as [[A' [R0 [m [-> HM]]]] | [m [Hm HM]]].
      * eapply real; [constructor | reflexivity | exact Hi |]. eapply crel_vsubst1; eassumption.
      * eapply stutter; [exact Hm |].
        pose proof (crel_vsubst1 _ _ _ _ _ _ _ _ _ _ _ HM H0) as HR.
        rewrite hb_app_shift, Nat.add_0_r in HR.
        replace (vsubst1 (App (ren_cm id id shift M') (var_vl 0)) V') with (App M' V') in HR by teq.
        exact HR.
    + (* context *)
      destruct (IHcrel _ _ _ ΣR eq_refl H6 Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR [He [Hi' HM]]]]]]]]].
      * left. exists m. split; [exact Hm |]. eapply R_App; [exact HM |].
        eapply vext; [apply ext_grow, (step_len _ _ _ _ H6) | exact H0].
      * right. exists ΣR', (App R' V'), πl', ΣI', m. split; [now constructor |]. split; [exact He |]. split; [exact Hi' |].
        eapply R_App; [exact HM | eapply vext; eassumption].
    + (* ℧ *)
      rewrite (err_inv _ _ _ _ _ _ _ _ H eq_refl).
      eapply real; [constructor | reflexivity | exact Hi | constructor].
  - (* TAppV *)
    inversion Hs; subst.
    + destruct (tlamV_inv _ _ _ _ _ _ _ _ H _ _ eq_refl eq_refl) as [[R0 [m [-> HM]]] | [m [Hm HM]]].
      * eapply real; [constructor | reflexivity | exact Hi |]. eapply crel_tsubstV; exact HM.
      * eapply stutter; [exact Hm |].
        pose proof (crel_tsubstV _ _ _ _ _ _ _ A A' ι HM) as HR.
        replace (tsubstV (TAppV (ren_cm shift id id M') (var_vty 0)) A') with (TAppV M' A') in HR by teq.
        exact HR.
    + match goal with Hst : ⟨ΣL ∣ M⟩ ↦ ⟨_ ∣ _⟩ |- _ => rename Hst into HsM end.
      destruct (IHcrel _ _ _ ΣR eq_refl HsM Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR [He [Hi' HM]]]]]]]]].
      * left. exists m. split; [exact Hm |]. eapply R_TAppV; exact HM.
      * right. exists ΣR', (TAppV R' A'), πl', ΣI', m. split; [now constructor |]. split; [exact He |]. split; [exact Hi' |].
        eapply R_TAppV; exact HM.
    + rewrite (err_inv _ _ _ _ _ _ _ _ H eq_refl).
      eapply real; [constructor | reflexivity | exact Hi | constructor].
  - (* TAppC *)
    inversion Hs; subst.
    + destruct (tlamC_inv _ _ _ _ _ _ _ _ H _ _ eq_refl eq_refl) as [[R0 [m [-> HM]]] | [m [Hm HM]]].
      * eapply real; [constructor | reflexivity | exact Hi |]. eapply crel_tsubstC; exact HM.
      * eapply stutter; [exact Hm |].
        pose proof (crel_tsubstC _ _ _ _ _ _ _ B B' κ' HM) as HR.
        replace (tsubstC (TAppC (ren_cm id shift id M') (var_cty 0)) B') with (TAppC M' B') in HR by teq.
        exact HR.
    + match goal with Hst : ⟨ΣL ∣ M⟩ ↦ ⟨_ ∣ _⟩ |- _ => rename Hst into HsM end.
      destruct (IHcrel _ _ _ ΣR eq_refl HsM Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR [He [Hi' HM]]]]]]]]].
      * left. exists m. split; [exact Hm |]. eapply R_TAppC; exact HM.
      * right. exists ΣR', (TAppC R' B'), πl', ΣI', m. split; [now constructor |]. split; [exact He |]. split; [exact Hi' |].
        eapply R_TAppC; exact HM.
    + rewrite (err_inv _ _ _ _ _ _ _ _ H eq_refl).
      eapply real; [constructor | reflexivity | exact Hi | constructor].
  - (* RecB *)
    inversion Hs; subst.
    + match goal with Hv : vrel _ _ _ _ _ VTru _ MBool |- _ => rewrite (bool_inv _ _ _ _ _ _ _ Hv eq_refl) end.
      eapply real; [constructor | reflexivity | exact Hi | eassumption].
    + match goal with Hv : vrel _ _ _ _ _ VFls _ MBool |- _ => rewrite (bool_inv _ _ _ _ _ _ _ Hv eq_refl) end.
      eapply real; [constructor | reflexivity | exact Hi | eassumption].
  - (* RecProd *)
    inversion Hs; subst.
    match goal with Hv : vrel _ _ _ _ _ (VPair _ _) _ _ |- _ =>
      destruct (pair_inv _ _ _ _ _ _ _ _ Hv _ _ _ _ eq_refl eq_refl) as [W1 [W2 [b1 [b2 [-> [Hv1 Hv2]]]]]] end.
    eapply real; [constructor | reflexivity | exact Hi |]. eapply crel_vsubst2; eassumption.
  - (* Fix *)
    inversion Hs; subst.
    eapply real; [constructor | reflexivity | exact Hi |]. eapply crel_vsubst1; [exact H |].
    eapply R_Thunk. eapply R_Fix. exact H.
  - (* New *)
    inversion Hs; subst. destruct Hi as (Hp & HI & Hnd & Hlt).
    assert (Hfresh : ~ In (length ΣL) πl).
    { intros Hin. rewrite Forall_forall in Hlt. specialize (Hlt _ Hin). lia. }
    assert (He : ext πl (length ΣL) ΣI (πl ++ [length ΣL]) (length (ΣL ++ [A])) (ΣI ++ [ι])).
    { rewrite length_app. split; [cbn; lia |]. exists [length ΣL], [ι]. split; [| split]; auto.
      intros k [<- | []]. lia. }
    right. exists (ΣR ++ [A']), (vsubst1 M' (VCase (length ΣR))), (πl ++ [length ΣL]), (ΣI ++ [ι]), (n + 0).
    split; [constructor |]. split; [exact He |]. split.
    + unfold inv. rewrite !length_app. cbn. repeat split.
      * lia.
      * lia.
      * apply NoDup_snoc; assumption.
      * apply Forall_app. split; [eapply Forall_impl; [| exact Hlt]; cbn; intros; lia | constructor; [lia | constructor]].
    + pose proof (crel_vsubst1 _ _ _ _ _ _ _ _ 0 (VCase (length ΣL)) (VCase (length ΣR)) (cext _ _ _ _ _ _ _ _ _ _ _ He H))
        as HR.
      replace (hb (scons 0 zb) M') with 0 in HR by (unfold hb; destruct (rhead M') as [[|]|]; reflexivity).
      apply HR. eapply R_Name; apply nth_error_snoc; lia.
  - (* RecOSum *)
    inversion Hs; subst;
      destruct (case_inv _ _ _ _ _ _ _ _ H _ _ eq_refl eq_refl) as [m1 [-> [Hm1 HI1]]];
      destruct (inj_inv _ _ _ _ _ _ _ _ H0 _ _ eq_refl eq_refl) as [s2 [V0' [c1 [c2 [ι2 [-> [Hs2 HV0]]]]]]];
      destruct (case_inv _ _ _ _ _ _ _ _ Hs2 _ _ eq_refl eq_refl) as [m2 [-> [Hm2 HI2]]].
    + assert (m1 = m2) as <-.
      { destruct Hi as (_ & _ & Hnd & _). eapply NoDup_nth_error; [exact Hnd | apply nth_error_Some; congruence | congruence]. }
      rewrite HI1 in HI2. injection HI2 as <-.
      eapply real; [constructor | reflexivity | exact Hi |]. eapply crel_vsubst1; eassumption.
    + eapply real; [constructor | reflexivity | exact Hi | exact H2].
      intros <-. congruence.
  - (* D-New *)
    inversion Hs; subst. eapply stutter; [apply Nat.lt_succ_diag_r |].
    eapply crel_vsubst1_dead.
    + refine (cext _ _ _ _ _ _ _ _ _ _ _ _ H). apply ext_grow. rewrite length_app. lia.
    + constructor; [rewrite length_app; cbn; lia |].
      intros Hin. destruct Hi as (_ & _ & _ & Hlt). rewrite Forall_forall in Hlt. specialize (Hlt _ Hin). lia.
  - (* D-App *)
    inversion Hs; subst.
    + destruct (lam_pend_inv _ _ _ _ _ _ _ _ H _ _ _ eq_refl eq_refl) as [M1 [m [Hm [-> HM]]]].
      eapply stutter; [| replace (vsubst1 (ren_cm id id shift M1) d) with M1 by teq; exact HM]. lia.
    + match goal with Hst : ⟨ΣL ∣ M⟩ ↦ ⟨_ ∣ _⟩ |- _ => rename Hst into HsM end.
      destruct (IHcrel _ _ _ ΣR eq_refl HsM Hi) as [[m [Hm HM]] | [ΣR' [R' [πl' [ΣI' [m [HsR [He [Hi' HM]]]]]]]]].
      * left. exists (S m). split; [lia |]. eapply R_DApp; [exact HM |].
        eapply (dead_ext _ _ _ _ ΣI ΣI); [apply ext_grow, (step_len _ _ _ _ HsM) | eassumption].
      * right. exists ΣR', R', πl', ΣI', (S m). split; [exact HsR |]. split; [exact He |]. split; [exact Hi' |].
        eapply R_DApp; [exact HM | eapply dead_ext; eassumption].
    + rewrite (err_inv _ _ _ _ _ _ _ _ H eq_refl). eapply stutter; [| constructor]. lia.
  - (* B-λ *)
    inversion Hs; subst; [| no_step]. eapply stutter; [| exact H]. lia.
  - (* B-U *)
    inversion Hs; subst. eapply stutter; [| exact H]. lia.
  - (* B-Λ *)
    inversion Hs; subst; [| no_step]. eapply stutter; [| exact H]. lia.
  - (* B-Λ̲ *)
    inversion Hs; subst; [| no_step]. eapply stutter; [| exact H]. lia.
  - (* E-× *)
    inversion Hs; subst.
    destruct (pair_inv _ _ _ _ _ _ _ _ H _ _ _ _ eq_refl eq_refl) as [W1 [W2 [b1 [b2 [-> [Hv1 Hv2]]]]]].
    pose proof (crel_vsubst2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0 Hv1 Hv2) as HR.
    rewrite hb_pairsub_zb, Nat.add_0_r in HR.
    replace (vsubst2 (subst_cm var_vty var_cty pairsub R0) W1 W2) with (vsubst1 R0 (VPair W1 W2)) in HR
      by (unfold pairsub; teq).
    eapply stutter; [| exact HR]. lia.
  - (* monotonicity *)
    destruct (IHcrel _ _ _ ΣR eq_refl Hs Hi) as [[m [Hm HM]] | Hr]; [| right; exact Hr].
    left. exists m. split; [lia | exact HM].
Qed.
