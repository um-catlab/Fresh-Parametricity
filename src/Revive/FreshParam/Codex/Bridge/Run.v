(* Operational correspondence for the state-passing erasure of arbitrary
   target code. The frame stack need not be known to a polymorphic body. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OpSem Fundamental PLRules Adequacy CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Export Encode.
Import ListNotations.

Definition uplus P Q := exists T, P ⤳ T /\ T ⤳* Q.
Lemma plus_steps P Q : uplus P Q -> P ⤳* Q.
Proof. intros (T & H & Hs). econstructor; eassumption. Qed.
Definition unsigned M := run (encC M).
Definition conf S M ρ k := unsigned M ρ k (number (@length vty S)).
Fixpoint height M := match M with
  | App m _ | TAppV m _ | TAppC m _ => S (height m)
  | _ => 0
  end.
Definition sim S M T N := forall ρ k,
  uplus (conf S M ρ k) (conf T N ρ k) \/
  conf S M ρ k = conf T N ρ k /\ height N < height M.

Lemma drop1 a x : subst_uv (scons a var_uv) (up x) = x.
Proof. unfold up. rewrite renSubst_uv. apply instId'_uv. Qed.
Lemma drop2 a b x : subst_uv (scons b (scons a var_uv)) (up2 x) = x.
Proof. unfold up2,up. rewrite !renSubst_uv. apply instId'_uv. Qed.
Lemma drop_map1 a ρ : maps (scons a var_uv) (raise ρ) ρ.
Proof. intros i. apply drop1. Qed.
Lemma drop_map2 a b ρ : maps (scons b (scons a var_uv)) (raise2 ρ) ρ.
Proof. intros i. apply drop2. Qed.

Lemma call_machine f ρ k s : natR f -> call (proc (machine f) ρ) k s ⤳* f ρ k s.
Proof.
  intros H. eapply USt_step; [apply US_App, US_Beta|].
  eapply USt_step; [apply US_Beta|]. cbn [machine proc usubst1 subst_uc].
  rewrite usubst1_up. rewrite (H _ _ ρ (drop_map2 _ _ _)). constructor.
Qed.

Lemma enter M ρ k s : call (proc (encC M) ρ) k s ⤳* run (encC M) ρ k s.
Proof.
  pose proof (proj2 (proj2 natural M)) as H. destruct M; cbn [encC];
    first [apply USt_refl | apply call_machine; exact H].
Qed.

Lemma src_vsub1 ρ M v k s :
  unsigned (vsubst1 M v) ρ k s = unsigned M (scons (encV v ρ) ρ) k s.
Proof.
  symmetry. unfold unsigned,vsubst1. apply (proj2 (proj2 source_sub _ _ _ _)).
  intros [|i]; reflexivity.
Qed.
Lemma src_vsub2 ρ M v w k s :
  unsigned (vsubst2 M v w) ρ k s = unsigned M (scons (encV w ρ) (scons (encV v ρ) ρ)) k s.
Proof.
  symmetry. unfold unsigned,vsubst2. apply (proj2 (proj2 source_sub _ _ _ _)).
  intros [|[|i]]; reflexivity.
Qed.
Lemma src_tsubV ρ M A k s : unsigned (tsubstV M A) ρ k s = unsigned M ρ k s.
Proof.
  symmetry. unfold unsigned,tsubstV. apply (proj2 (proj2 source_sub _ _ _ _)). intros i. reflexivity.
Qed.
Lemma src_tsubC ρ M B k s : unsigned (tsubstC M B) ρ k s = unsigned M ρ k s.
Proof.
  symmetry. unfold unsigned,tsubstC. apply (proj2 (proj2 source_sub _ _ _ _)). intros i. reflexivity.
Qed.

Ltac map_drop :=
  first [apply drop_map1 | apply drop_map2 | apply maps_cons; [map_drop|reflexivity]].
Lemma pop_arg M ρ v k s :
  usubst2 (run (encC M) (scons (var_uv 1) (raise2 ρ)) (var_uv 0) (up2 s)) v k =
  unsigned M (scons v ρ) k s.
Proof.
  unfold usubst2,unsigned. rewrite (proj2 (proj2 natural M) _ _ (scons v ρ)); [rewrite drop2; reflexivity|map_drop].
Qed.
Lemma pop_type M ρ k s :
  usubst2 (run (encC M) (raise2 ρ) (var_uv 0) (up2 s)) dummy k = unsigned M ρ k s.
Proof.
  unfold usubst2,unsigned. rewrite (proj2 (proj2 natural M) _ _ ρ); [rewrite drop2; reflexivity|map_drop].
Qed.
Lemma pop_pair M ρ v w k s :
  usubst2 (run (encC M) (scons (var_uv 0) (scons (var_uv 1) (raise2 ρ))) (up2 k) (up2 s)) v w =
  unsigned M (scons w (scons v ρ)) k s.
Proof.
  unfold usubst2,unsigned. rewrite (proj2 (proj2 natural M) _ _ (scons w (scons v ρ))); [rewrite !drop2; reflexivity|map_drop].
Qed.
Lemma pop_fix M ρ self :
  usubst1 (proc (encC M) (scons (var_uv 0) (raise ρ))) self = proc (encC M) (scons self ρ).
Proof. unfold usubst1. apply (proj1 (proj2 natural M)); map_drop. Qed.

Lemma pop_tag n m V M N ρ k s :
 usubst2 (branch (up2 (number n)) (var_uv 1)
          (run (encC M) (scons (var_uv 0) (raise2 ρ)) (up2 k) (up2 s))
          (run (encC N) (raise2 ρ) (up2 k) (up2 s))) (number m) V ⤳*
 if Nat.eqb n m then unsigned M (scons V ρ) k s else unsigned N ρ k s.
Proof.
  unfold usubst2. rewrite branch_subst, drop2. cbn [subst_uv].
  rewrite (proj2 (proj2 natural M) _ _ (scons V ρ)); [|map_drop].
  rewrite (proj2 (proj2 natural N) _ _ ρ); [|map_drop]. rewrite !drop2. apply branch_numbers.
Qed.

Theorem single_step S M T N : ⟨S ∣ M⟩ ↦ ⟨T ∣ N⟩ -> sim S M T N.
Proof.
  induction 1; intros ρ k; unfold conf.
  - left. eexists. split; [apply US_App,US_App,US_Force|apply enter].
  - left. rewrite src_vsub1. eexists. split; [apply US_RecProd|rewrite pop_arg; constructor].
  - left. rewrite src_tsubV. eexists. split; [apply US_RecProd|rewrite pop_type; constructor].
  - left. rewrite src_tsubC. eexists. split; [apply US_RecProd|rewrite pop_type; constructor].
  - left. eexists. split; [apply US_RecT|constructor].
  - left. eexists. split; [apply US_RecF|constructor].
  - left. rewrite src_vsub2. eexists. split; [apply US_RecProd|rewrite pop_pair; constructor].
  - left. rewrite src_vsub1. eexists. split; [apply US_App,US_App,US_Fix|].
    unfold call. rewrite pop_fix. apply enter.
  - left. rewrite length_app, Nat.add_1_r, src_vsub1. eexists. split; [apply US_Force|constructor].
  - left. rewrite src_vsub1. eexists. split; [apply US_RecProd|].
    pose proof (pop_tag n n (encV V ρ) M N ρ k (number (length Σ))) as H.
    rewrite Nat.eqb_refl in H. exact H.
  - left. eexists. split; [apply US_RecProd|].
    pose proof (pop_tag n m (encV V ρ) M N ρ k (number (length Σ))) as Hm.
    apply Nat.eqb_neq in H. rewrite H in Hm. exact Hm.
  - destruct (IHstep ρ (frame (encV V ρ) k)) as [Hp|[He Hlt]]; [left; exact Hp|right; split; [exact He|cbn; lia]].
  - destruct (IHstep ρ (frame dummy k)) as [Hp|[He Hlt]]; [left; exact Hp|right; split; [exact He|cbn; lia]].
  - destruct (IHstep ρ (frame dummy k)) as [Hp|[He Hlt]]; [left; exact Hp|right; split; [exact He|cbn; lia]].
  - right. split; [reflexivity|cbn; lia].
  - right. split; [reflexivity|cbn; lia].
  - right. split; [reflexivity|cbn; lia].
Qed.

Theorem forward S M T N : ⟨S ∣ M⟩ ↦* ⟨T ∣ N⟩ -> forall ρ k, conf S M ρ k ⤳* conf T N ρ k.
Proof.
  induction 1; intros ρ k; [constructor|].
  destruct (single_step _ _ _ _ H ρ k) as [Hp|[-> _]]; [eapply usteps_trans; [apply plus_steps,Hp|]|]; apply IHsteps.
Qed.

(* A real source step either decreases the number of remaining realizer
   steps or propagates Err out of one application, decreasing the height. *)
Lemma shorter k O P P' : uterm O -> ustepsn k P O -> uplus P P' ->
  exists j, j < k /\ ustepsn j P' O.
Proof.
  intros HO Hk (Q & Hq & Hq'). destruct k as [|k].
  - inversion Hk; subst. exfalso. apply (uterm_no_step _ _ HO Hq).
  - inversion Hk as [|? ? Q' ? Hs Hk']; subst. rewrite (ustep_det _ _ _ Hs Hq) in Hk'.
    destruct (usteps_n _ _ Hq') as [n Hn].
    destruct (ustepsn_prefix _ _ _ Hk' _ _ Hn) as [[_ Ha]|[_ Ha]].
    + exists (k-n). split; [lia|exact Ha].
    + destruct (ustepsn_term _ _ _ HO Ha) as [_ ->].
      exists 0. split; [lia|constructor].
Qed.

Definition reflected S M O := exists T N,
  ⟨S ∣ M⟩ ↦* ⟨T ∣ N⟩ /\ terminal N /\ conf T N var_uv dummy = O.
Lemma reflect k : forall S M O, uterm O -> FPL ∣ S ∣ [] ⊢c M : TObs ->
  ustepsn k (conf S M var_uv dummy) O -> reflected S M O.
Proof.
  induction k as [k IHk] using Wf_nat.lt_wf_ind. intros S M.
  remember (height M) as n eqn:En. revert S M En.
  induction n as [n IHn] using Wf_nat.lt_wf_ind. intros S M En O HO HM Hk.
  destruct (progress _ _ _ _ HM) as [Ht|(T & N & Hs)].
  - exists S,M. split; [constructor|split; [assumption|]].
    destruct (terminal_obs _ _ _ HM Ht) as [[b ->]| ->]; symmetry.
    + exact (proj2 (ustepsn_term _ _ _ (UT_Halt _) Hk)).
    + exact (proj2 (ustepsn_term _ _ _ UT_Err Hk)).
  - pose proof (preservation _ _ _ _ _ Hs _ _ HM) as HN.
    assert (Hr : reflected T N O).
    { destruct (single_step _ _ _ _ Hs var_uv dummy) as [Hp|[He Hlt]].
      - destruct (shorter _ _ _ _ HO Hk Hp) as (j & Hlt & Hj).
        eapply IHk; eassumption.
      - rewrite He in Hk. eapply (IHn (height N)); [lia|reflexivity|exact HO|exact HN|exact Hk]. }
    destruct Hr as (T' & N' & Hs' & Ht & He). exists T',N'.
    split; [econstructor; eassumption|split; assumption].
Qed.

Definition outcome_code (P : cm) (O : uc) : Prop :=
  match O with
  | UHalt UTru => halts P VTru
  | UHalt UFls => halts P VFls
  | UErr => errs P
  | _ => False
  end.
Theorem adequacy P O : FPL ∣ [] ∣ [] ⊢c P : TObs -> obs O ->
  (outcome_code P O <-> start P ⇓ O).
Proof.
  intros HP HO. split.
  - destruct HO as [->|[->| ->]]; intros [T Hs]; split; try constructor;
      exact (forward _ _ _ _ Hs var_uv dummy).
  - intros [Hs HT]. destruct (usteps_n _ _ Hs) as (k & Hk).
    destruct (reflect k [] P O HT HP Hk) as (T & N & Hr & Ht & He).
    pose proof (steps_typed _ _ _ _ _ Hr _ HP) as HN.
    destruct (terminal_obs _ _ _ HN Ht) as [[b ->]| ->].
    + assert (Hb : b = VTru \/ b = VFls) by (inversion HN; subst; eapply canon_bool; eassumption).
      destruct Hb as [->| ->]; subst O; exists T; exact Hr.
    + subst O. exists T. exact Hr.
Qed.

Corollary compare P Q : FPL ∣ [] ∣ [] ⊢c P : TObs -> FPL ∣ [] ∣ [] ⊢c Q : TObs ->
  (same_outcome P Q <-> obsEq (start P) (start Q)).
Proof.
  intros HP HQ. split.
  - intros [Hh He] O HO. rewrite <-(adequacy _ _ HP HO), <-(adequacy _ _ HQ HO).
    destruct HO as [->|[->| ->]]; [apply Hh|apply Hh|apply He].
  - intros H. split.
    + intros b. assert (Hb : halts P b \/ halts Q b -> b = VTru \/ b = VFls).
      { intros [[T Hs]|[T Hs]]; [pose proof (steps_typed _ _ _ _ _ Hs _ HP) as HT|pose proof (steps_typed _ _ _ _ _ Hs _ HQ) as HT];
          inversion HT; subst; eapply canon_bool; eassumption. }
      assert (Hb' : forall v, v = VTru \/ v = VFls -> halts P v <-> halts Q v).
      { intros [i| | | | | |i]; intros Hv; try (destruct Hv; discriminate).
        - exact (iff_trans (adequacy _ _ HP (or_introl eq_refl))
                   (iff_trans (H _ (or_introl eq_refl)) (iff_sym (adequacy _ _ HQ (or_introl eq_refl))))).
        - exact (iff_trans (adequacy _ _ HP (or_intror (or_introl eq_refl)))
                   (iff_trans (H _ (or_intror (or_introl eq_refl)))
                     (iff_sym (adequacy _ _ HQ (or_intror (or_introl eq_refl)))))). }
      split; intros Hh; apply Hb'; [apply Hb; auto|assumption|apply Hb; auto|assumption].
    + exact (iff_trans (adequacy _ _ HP (or_intror (or_intror eq_refl)))
               (iff_trans (H _ (or_intror (or_intror eq_refl)))
                 (iff_sym (adequacy _ _ HQ (or_intror (or_intror eq_refl)))))).
Qed.
Print Assumptions adequacy.
Print Assumptions compare.
