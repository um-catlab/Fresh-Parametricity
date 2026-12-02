(* Type-directed wrapping converts in both directions between public
   target tests and extensional parametric tests. Both sides may substitute
   different types and values. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export Boundary.

From Revive.FreshParam.Codex.Bridge Require Import WrapperSubst.
Section wrapper.
Context `{fplG Σ}.

Definition wrapped_value d A δ ζ ξ V X : iProp Σ :=
  ∃ v w, rv (negb d) A δ (v,w) ∗
    ⌜∀ K, pure_steps (comp ζ (Wv A V K)) (comp (push ζ v) K)⌝ ∗
    ⌜∀ K, pure_steps (comp ξ (Wv A X K)) (comp (push ξ w) K)⌝.

Definition value_conversion A := ∀ d δ ζ ξ V X,
  rv d A δ (value ζ V,value ξ X) ⊢ wrapped_value d A δ ζ ξ V X.
Definition comp_conversion B := ∀ d δ ζ ξ M N,
  rc d B δ (comp ζ M) (comp ξ N) ⊢
  rc (negb d) B δ (comp ζ (Wc B M)) (comp ξ (Wc B N)).

Lemma convert_atomic_value A :
  (∀ V K, Wv A V K = vsubst1 K V) →
  (∀ δ p, Jv A δ p = iV (trV A) δ p) → value_conversion A.
Proof.
  intros HW HV d δ ζ ξ V X. iIntros "#H".
  iExists (value ζ V), (value ξ X). iSplit.
  { destruct d; cbn [rv negb]; [rewrite HV|iEval (rewrite /rv HV) in "H"]; done. }
  iSplit; iPureIntro; intros; rewrite HW comp_sub1; constructor.
Qed.

Lemma convert_atomic_comp B :
  (∀ M, Wc B M = M) → trC B = B →
  (∀ δ s t T, Jtest B δ s t T = ⌜s = [] ∧ t = [] ∧ T = iC B δ⌝%I) →
  comp_conversion B.
Proof.
  intros HW Htr Ht d δ ζ ξ M N. rewrite !HW.
  destruct d; cbn [rc negb]; rewrite Htr.
  - iIntros "#H !>" (s t T). rewrite Ht. iDestruct 1 as %(-> & -> & ->). done.
  - iIntros "#H !>". iApply ("H" $! [] [] (iC B δ) with "[]"). rewrite Ht. done.
Qed.

Lemma convert_thunk B : comp_conversion B → value_conversion (TU B).
Proof.
  intros HC d δ ζ ξ V X. iIntros "#H".
  iPoseProof (rv_force with "H") as "#HF".
  iPoseProof (HC d δ ζ ξ (Force V) (Force X) with "HF") as "#HW".
  iExists (value ζ (VThunk (Wc B (Force V)))), (value ξ (VThunk (Wc B (Force X)))).
  iSplit; [iApply (rv_thunk with "HW")|]. iSplit; iPureIntro; intro; cbn [Wv]; rewrite comp_sub1; constructor.
Qed.

Lemma rv_prod d A B δ p :
  rv d (TProd A B) δ p ⊣⊢ ∃ a b a' b',
    ⌜p = (VPair a b,VPair a' b')⌝ ∗ rv d A δ (a,a') ∗ rv d B δ (b,b').
Proof. destruct d; reflexivity. Qed.

Lemma convert_pair A B : value_conversion A → value_conversion B → value_conversion (TProd A B).
Proof.
  intros HA HB d δ ζ ξ V X. rewrite rv_prod.
  iDestruct 1 as (v w v' w' Eq) "[#H1 #H2]". injection Eq as HV HX.
  set (ζ2 := push (push ζ v) w). set (ξ2 := push (push ξ v') w').
  iDestruct (HA d δ ζ2 ξ2 (var_vl 1) (var_vl 1) with "H1") as (a a') "(#Ha & %Hal & %Har)".
  iDestruct (HB d δ (push ζ2 a) (push ξ2 a') (var_vl 1) (var_vl 1) with "H2") as (b b') "(#Hb & %Hbl & %Hbr)".
  iExists (VPair a b),(VPair a' b'). iSplit.
  { rewrite rv_prod. iExists _,_,_,_. iFrame "Ha Hb". done. }
  iSplit; iPureIntro; intro K; cbn [Wv].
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
Lemma convert_arrow A B : value_conversion A → comp_conversion B → comp_conversion (TArr A B).
Proof.
  intros HA HB d δ ζ ξ M N. iIntros "#H". iApply rc_lam. iIntros "!>" (v w) "#Hv".
  rewrite !sub_vl1.
  iDestruct (HA (negb d) δ (push ζ v) (push ξ w) (var_vl 0) (var_vl 0) with "Hv")
    as (a b) "(#Hab & %Hal & %Har)".
  iEval (rewrite Bool.negb_involutive) in "Hab".
  iApply (rc_expand _ _ _ _ _ _ _ (Hal _) (Har _)).
  iApply (HB d δ (push (push ζ v) a) (push (push ξ w) b)).
  rewrite !comp_arg. iApply (rc_app with "H Hab").
Qed.

Lemma convert_allV B : comp_conversion B → comp_conversion (TAllV B).
Proof.
  intros HB d δ ζ ξ M N. iIntros "#H". iApply rc_tlamV. iIntros "!>" (A A' n m R).
  rewrite !subst_under_lamV.
  iApply (HB d _ (push (typeV ζ A) (VName n)) (push (typeV ξ A') (VName m))).
  fold (app_under M) (app_under N). rewrite !comp_instV.
  iApply (rc_fresh with "H").
Qed.

Lemma convert_allC B : comp_conversion B → comp_conversion (TAllC B).
Proof.
  intros HB d δ ζ ξ M N. iIntros "#H". iApply rc_tlamC. iIntros "!>" (A A' R).
  rewrite !sub_tyC.
  iApply (HB d _ (typeC ζ A) (typeC ξ A')).
  rewrite !comp_instC. iApply (rc_tappC with "H").
Qed.

Theorem wrapper_conversion :
  (∀ A, value_conversion A) ∧ (∀ B, comp_conversion B).
Proof.
  apply vty_cty_ind.
  - intros. apply convert_atomic_value; reflexivity.
  - apply convert_atomic_value; reflexivity.
  - intros A HA B HB. exact (convert_pair A B HA HB).
  - exact convert_thunk.
  - intros. apply convert_atomic_value; reflexivity.
  - apply convert_atomic_value; reflexivity.
  - intros. apply convert_atomic_comp; reflexivity.
  - apply convert_atomic_comp; reflexivity.
  - intros A HA B HB. exact (convert_arrow A B HA HB).
  - exact convert_allV.
  - exact convert_allC.
Qed.

End wrapper.
Print Assumptions wrapper_conversion.

