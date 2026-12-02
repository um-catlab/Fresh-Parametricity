(* Content of the coercion theorem: a mixed pair consists of an ordinary
   implementation and an implementation which consumes explicit cases.
   At the public endpoint both terms have the usual target type tr B. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export MixedBoundary.
From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst TTBoundary.
Section conversion.
Context `{fplG Σ}.

Definition convertV src dest A δ ζ ξ v w : iProp Σ :=
 ∃ a b, bv dest A δ (a,b) ∗
   ⌜∀ K, pure_steps (comp ζ (adaptV (left_case src) (left_case dest) A v K)) (comp (push ζ a) K)⌝ ∗
   ⌜∀ K, pure_steps (comp ξ (adaptV (right_case src) (right_case dest) A w K)) (comp (push ξ b) K)⌝.
Definition value_law A := forall src dest δ ζ ξ v w, bv src A δ (value ζ v,value ξ w) ⊢ convertV src dest A δ ζ ξ v w.
Definition comp_law B := forall src dest δ ζ ξ M N, bc src B δ (comp ζ M) (comp ξ N) ⊢
 bc dest B δ
  (comp ζ (adaptC (left_case src) (left_case dest) B M))
  (comp ξ (adaptC (right_case src) (right_case dest) B N)).

Lemma atomic_value A :
 (forall s t v k, adaptV s t A v k = vsubst1 k v) ->
 (forall src dest δ p, bv src A δ p = bv dest A δ p) -> value_law A.
Proof.
 intros Ha HE src dest δ ζ ξ v w. iIntros "#H". iExists (value ζ v),(value ξ w).
 iSplit;[rewrite -(HE src dest);done|]. iSplit;iPureIntro;intro K;rewrite Ha comp_sub1;constructor.
Qed.
Lemma atomic_comp B :
 (forall s t m, adaptC s t B m = m) ->
 (forall src dest δ m n, bc src B δ m n = bc dest B δ m n) -> comp_law B.
Proof. intros Ha HE src dest δ ζ ξ m n. rewrite !Ha -(HE src dest). done. Qed.
Lemma thunk_law B : comp_law B -> value_law (TU B).
Proof.
 intros Hconv src dest δ ζ ξ v w. iIntros "#Hv". iPoseProof (bv_force with "Hv") as "#HF".
 iPoseProof (Hconv src dest δ ζ ξ (Force v) (Force w) with "HF") as "#HC".
 iExists (value ζ (VThunk (adaptC (left_case src) (left_case dest) B (Force v)))),
         (value ξ (VThunk (adaptC (right_case src) (right_case dest) B (Force w)))).
 iSplit; [iApply (bv_thunk with "HC")|].
 iSplit;iPureIntro;intro K;cbn [adaptV];rewrite comp_sub1;constructor.
Qed.
Lemma pair_law A B : value_law A -> value_law B -> value_law (TProd A B).
Proof.
 intros HA HB src dest δ ζ ξ V X. rewrite bv_pair.
 iDestruct 1 as (v w v' w' Eq) "[#H1 #H2]". injection Eq as HV HX.
 set (ζ2 := push (push ζ v) w). set (ξ2 := push (push ξ v') w').
 iDestruct (HA src dest δ ζ2 ξ2 (var_vl 1) (var_vl 1) with "H1") as (a a') "(#Ha & %Hal & %Har)".
 iDestruct (HB src dest δ (push ζ2 a) (push ξ2 a') (var_vl 1) (var_vl 1) with "H2") as (b b') "(#Hb & %Hbl & %Hbr)".
 iExists (VPair a b),(VPair a' b'). iSplit.
 { rewrite bv_pair. iExists _,_,_,_. iFrame "Ha Hb". done. }
 iSplit; iPureIntro; intro K; cbn [adaptV].
 - unfold comp at 1. cbn [subst_cm]. fold (value ζ V). rewrite HV.
   econstructor; [intros; apply S_RecProd|]. rewrite sub_vl2.
   eapply pure_comp; [apply Hal|]. eapply pure_comp; [apply Hbl|].
   change (pure_steps (comp (push (push (push (push ζ v) w) a) b) (subst_cm var_vty var_cty pair_sub K)) (comp (push ζ (VPair a b)) K)).
   rewrite comp_pair. constructor.
 - unfold comp at 1. cbn [subst_cm]. fold (value ξ X). rewrite HX.
   econstructor; [intros; apply S_RecProd|]. rewrite sub_vl2.
   eapply pure_comp; [apply Har|]. eapply pure_comp; [apply Hbr|].
   change (pure_steps (comp (push (push (push (push ξ v') w') a') b') (subst_cm var_vty var_cty pair_sub K)) (comp (push ξ (VPair a' b')) K)).
   rewrite comp_pair. constructor.
Qed.
Lemma arrow_law A B : value_law A -> comp_law B -> comp_law (TArr A B).
Proof.
 intros HA HB src dest δ ζ ξ M N. iIntros "#H". iApply bc_lam. iIntros "!>" (v w) "#Hv".
 rewrite !sub_vl1.
 iDestruct (HA dest src δ (push ζ v) (push ξ w) (var_vl 0) (var_vl 0) with "Hv")
   as (a b) "(#Hab & %Hal & %Har)".

 iApply (bc_expand _ _ _ _ _ _ _ (Hal _) (Har _)).
 iApply (HB src dest δ (push (push ζ v) a) (push (push ξ w) b)). rewrite !comp_arg. iApply (bc_app with "H Hab").
Qed.
Lemma universal_law B : comp_law B -> comp_law (TAllV B).
Proof.
 intros HB src dest δ ζ ξ M N. iIntros "#H". cbn [adaptC]. iApply bc_absV. iIntros "!>" (A A' n m R).
 iApply (HB src dest _ (enter (left_case dest) ζ A n) (enter (right_case dest) ξ A' m)).
 rewrite !eliminated. iApply (bc_instV with "H").
Qed.
Lemma comppoly_law B : comp_law B -> comp_law (TAllC B).
Proof.
 intros HB src dest δ ζ ξ M N. iIntros "#H". iApply bc_absC. iIntros "!>" (A A' R).
 rewrite !sub_tyC. iApply (HB src dest _ (typeC ζ A) (typeC ξ A')).
 rewrite !comp_instC. iApply (bc_instC with "H").
Qed.

Theorem adapter_conversion :
 (forall A, plV A = true -> value_law A) /\ (forall B, plC B = true -> comp_law B).
Proof.
 apply vty_cty_ind.
 - intros;apply atomic_value; [reflexivity|intros [] [];reflexivity].
 - intros;apply atomic_value; [reflexivity|intros [] [];reflexivity].
 - intros x IHx y IHy Hpl. apply Bool.andb_true_iff in Hpl as [Hx Hy]. apply pair_law;auto.
 - intros. apply thunk_law;auto.
 - intros;discriminate.
 - intros;discriminate.
 - intros;apply atomic_comp; [reflexivity|intros [] [];reflexivity].
 - intros;apply atomic_comp; [reflexivity|intros [] [];reflexivity].
 - intros x IHx y IHy Hpl. apply Bool.andb_true_iff in Hpl as [Hx Hy]. apply arrow_law;auto.
 - intros;apply universal_law;auto.
 - intros;apply comppoly_law;auto.
Qed.
End conversion.
Print Assumptions adapter_conversion.
