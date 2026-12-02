(* In the ordinary presentation, the false-to-false adapter is the usual
   typed eta expansion. It may be inserted on either side of the native
   binary relation, even when the relation at a type variable is asymmetric. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Import MixedBoundary TTBoundary WrapperSubst.

Section one_side.
Context `{fplG Σ}.
Definition oneV (l : bool) A δ (v w : vl) :=
 if l then tV true A δ (v,w) else tV true A δ (w,v).
Definition oneC (l : bool) B δ (m n : cm) :=
 if l then tC true B δ m n else tC true B δ n m.
Global Instance oneV_persistent l A δ v w : Persistent (oneV l A δ v w).
Proof. destruct l;apply _. Qed.
Global Instance oneC_persistent l B δ m n : Persistent (oneC l B δ m n).
Proof. destruct l;apply _. Qed.
Lemma one_expand l B δ m m' n : pure_steps m m' -> oneC l B δ m' n ⊢ oneC l B δ m n.
Proof. intros Hs;destruct l; iIntros "#H";iApply TT_expand;first [exact Hs|constructor|done]. Qed.
Lemma one_prod l A B δ v w : oneV l (TProd A B) δ v w ⊣⊢
 ∃ v1 v2 w1 w2, ⌜v=VPair v1 v2 ∧ w=VPair w1 w2⌝ ∗ oneV l A δ v1 w1 ∗ oneV l B δ v2 w2.
Proof.
 destruct l;cbn; iSplit.
 - iDestruct 1 as (a b c d Eq) "[#Ha #Hb]". injection Eq as -> ->. iExists _,_,_,_;iFrame "Ha Hb";done.
 - iDestruct 1 as (a b c d [-> ->]) "[#Ha #Hb]". iExists _,_,_,_;iFrame "Ha Hb";done.
 - iDestruct 1 as (a b c d Eq) "[#Ha #Hb]". injection Eq as -> ->. iExists _,_,_,_;iFrame "Ha Hb";done.
 - iDestruct 1 as (a b c d [-> ->]) "[#Ha #Hb]". iExists _,_,_,_;iFrame "Ha Hb";done.
Qed.
Lemma one_thunk l B δ v w : oneV l (TU B) δ v w ⊣⊢
 ∃ m n, ⌜v=VThunk m ∧ w=VThunk n⌝ ∗ oneC l B δ m n.
Proof.
 destruct l;cbn; iSplit.
 - iDestruct 1 as (a b Eq) "#H". injection Eq as -> ->. iExists _,_; iSplit;done.
 - iDestruct 1 as (a b [-> ->]) "#H". iExists _,_;iSplit;done.
 - iDestruct 1 as (a b Eq) "#H". injection Eq as -> ->. iExists _,_;iSplit;done.
 - iDestruct 1 as (a b [-> ->]) "#H". iExists _,_;iSplit;done.
Qed.
Lemma one_arr l A B δ m n : oneC l (TArr A B) δ m n ⊣⊢
 □ ∀ v w, oneV l A δ v w -∗ oneC l B δ (App m v) (App n w).
Proof.
 destruct l;rewrite /oneC tC_arr;[reflexivity|].
 iSplit;iIntros "#H !>" (v w) "#Hv";iApply ("H" with "Hv").
Qed.
Lemma one_allV l B δ m n : oneC l (TAllV B) δ m n ⊣⊢
 □ ∀ A A' (R : VR), oneC l B (kconsV R δ) (TAppV m A) (TAppV n A').
Proof.
 destruct l;rewrite /oneC tC_allV_raw;[reflexivity|].
 iSplit;iIntros "#H !>" (A A' R);iApply "H".
Qed.
Lemma one_allC l B δ m n : oneC l (TAllC B) δ m n ⊣⊢
 □ ∀ A A' (R : KR), oneC l B (kconsC R δ) (TAppC m A) (TAppC n A').
Proof.
 destruct l;rewrite /oneC tC_allC;[reflexivity|].
 iSplit;iIntros "#H !>" (A A' R);iApply "H".
Qed.

Definition eta_value A := forall l δ ζ v w, oneV l A δ (value ζ v) w ⊢
 ∃ u, oneV l A δ u w ∗ ⌜forall K, pure_steps (comp ζ (adaptV false false A v K)) (comp (push ζ u) K)⌝.
Definition eta_comp B := forall l δ ζ m n, oneC l B δ (comp ζ m) n ⊢ oneC l B δ (comp ζ (adaptC false false B m)) n.
Lemma atomicV A : (forall v k, adaptV false false A v k = vsubst1 k v) -> eta_value A.
Proof. intros Ha l δ ζ v w. iIntros "#H". iExists (value ζ v). iFrame "H". iPureIntro;intro k;rewrite Ha comp_sub1;constructor. Qed.
Lemma atomicC B : (forall m, adaptC false false B m = m) -> eta_comp B.
Proof. intros Hb l δ ζ m n;rewrite Hb;done. Qed.
Lemma eta_product A B : eta_value A -> eta_value B -> eta_value (TProd A B).
Proof.
 intros HA HB l δ ζ v w. rewrite one_prod. iDestruct 1 as (a b a' b' [Ev Ew]) "[#Ha #Hb]".
 set (ζ2 := push (push ζ a) b).
 iDestruct (HA l δ ζ2 (var_vl 1) a' with "Ha") as (x) "[#Hx %Hax]".
 iDestruct (HB l δ (push ζ2 x) (var_vl 1) b' with "Hb") as (y) "[#Hy %Hby]".
 iExists (VPair x y). iSplit.
 { rewrite one_prod. iExists x,y,a',b'. iFrame "Hx Hy". done. }
 iPureIntro;intro K. cbn [adaptV]. unfold comp at 1. cbn [subst_cm]. fold (value ζ v). rewrite Ev.
 econstructor;[intros;apply S_RecProd|]. rewrite sub_vl2. eapply pure_comp;[apply Hax|].
 eapply pure_comp;[apply Hby|].
 change (pure_steps (comp (push (push (push (push ζ a) b) x) y) (subst_cm var_vty var_cty pair_sub K)) (comp (push ζ (VPair x y)) K)).
 rewrite comp_pair;constructor.
Qed.
Lemma eta_thunk B : eta_comp B -> eta_value (TU B).
Proof.
 intros HB l δ ζ v w. rewrite one_thunk. iDestruct 1 as (m n [Ev Ew]) "#H".
 iExists (value ζ (VThunk (adaptC false false B (Force v)))). iSplit.
 { rewrite one_thunk. iExists _,n. iSplit;[done|]. iApply HB.
   iApply (one_expand _ _ _ _ m); [change (pure_steps (Force (value ζ v)) m);rewrite Ev;apply TTBoundary.pure_force|done]. }
 iPureIntro;intro k;cbn [adaptV];rewrite comp_sub1;constructor.
Qed.
Lemma eta_arrow A B : eta_value A -> eta_comp B -> eta_comp (TArr A B).
Proof.
 intros HA HB l δ ζ m n. rewrite !one_arr. iIntros "#H !>" (v w) "#Hv".
 iApply (one_expand _ _ _ _ (comp (push ζ v)
    (adaptV false false A (var_vl 0) (adaptC false false B (App (ren_cm id id (fun i => S (S i)) m) (var_vl 0)))))).
 { econstructor;[intros;apply S_Beta|]. rewrite sub_vl1;constructor. }
 iDestruct (HA l δ (push ζ v) (var_vl 0) w with "Hv") as (u) "[#Hu %Hstep]".
 iApply (one_expand _ _ _ _ _ _ (Hstep _)).
 iApply (HB l δ (push (push ζ v) u)). rewrite comp_arg. iApply ("H" with "Hu").
Qed.
Lemma eta_univ B : eta_comp B -> eta_comp (TAllV B).
Proof.
 intros HB l δ ζ m n. rewrite !one_allV. iIntros "#H !>" (A A' R).
 iApply (one_expand _ _ _ _ _ _ (introduced false ζ (adaptC false false B (elimV false false m)) A 0)).
 iApply (HB l _ (enter false ζ A 0)). rewrite eliminated. iApply "H".
Qed.
Lemma eta_compuniv B : eta_comp B -> eta_comp (TAllC B).
Proof.
 intros HB l δ ζ m n. rewrite !one_allC. iIntros "#H !>" (A A' R).
 iApply (one_expand _ _ _ _ (comp (typeC ζ A) (adaptC false false B (TAppC (ren_cm id unscoped.shift id m) (var_cty 0))))).
 { econstructor;[intros;apply S_BetaC|]. rewrite sub_tyC;constructor. }
 iApply HB. rewrite comp_instC. iApply "H".
Qed.
Theorem ordinary_eta : (forall A, plV A=true -> eta_value A) /\ (forall B, plC B=true -> eta_comp B).
Proof.
 apply vty_cty_ind.
 - intros;apply atomicV;reflexivity.
 - intros;apply atomicV;reflexivity.
 - intros A IHA B IHB Hpl. apply Bool.andb_true_iff in Hpl as [HA HB]. apply eta_product;auto.
 - intros;apply eta_thunk;auto.
 - intros;discriminate.
 - intros;discriminate.
 - intros;apply atomicC;reflexivity.
 - intros;apply atomicC;reflexivity.
 - intros A IHA B IHB Hpl. apply Bool.andb_true_iff in Hpl as [HA HB]. apply eta_arrow;auto.
 - intros;apply eta_univ;auto.
 - intros;apply eta_compuniv;auto.
Qed.
End one_side.
Print Assumptions ordinary_eta.
