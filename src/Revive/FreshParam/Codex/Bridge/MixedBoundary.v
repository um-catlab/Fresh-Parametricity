(* The public endpoint has two related case arguments. The mixed endpoint
   has exactly one explicit-case side. Each direction uses the same adapter
   code for an explicit or an erased endpoint. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export Mixed Adapters.
From Revive.FreshParam.Codex.Bridge Require Import TTBoundary WrapperSubst.
Inductive face := literal | public | left_literal | right_literal | protected.
Definition mode f := match f with
 | literal | public => aligned true | left_literal => plain_left | right_literal => plain_right
 | protected => aligned false end.
Definition published f := match f with public => true | _ => false end.
Definition left_case f := match f with literal | left_literal => false | _ => true end.
Definition right_case f := match f with literal | right_literal => false | _ => true end.
Definition enter (tag : bool) ζ A n :=
 if tag then push (typeV ζ A) (VName n) else typeV ζ A.
Definition request (tag : bool) m A n := if tag then App (TAppV m A) (VName n) else TAppV m A.
Definition callV (tag : bool) m A := if tag then fresh_app m A else TAppV m A.
Lemma introduced tag ζ m A n :
  pure_steps (request tag (comp ζ (introV tag m)) A n) (comp (enter tag ζ A n) m).
Proof.
 destruct tag; cbn [request introV enter]; [|apply step_plain_abs].
 econstructor; [intros; apply S_App,S_BetaV|]. rewrite tsubstV_lam.
 econstructor; [intros;apply S_Beta|]. rewrite subst_under_lamV. constructor.
Qed.
Lemma eliminated intro tag ζ m A n :
 comp (enter intro ζ A n) (elimV intro tag m) = callV tag (comp ζ m) A.
Proof.
 destruct intro,tag; [apply comp_instV| | |];
 unfold enter,elimV,callV,comp,push,typeV,fresh_app;cbn [tv tc val subst_cm subst_vty subst_vl].
 - f_equal. rewrite renSubst_cm. apply ext_cm;reflexivity.
 - f_equal. f_equal. f_equal; last first.
   { cbn. unfold_ups; asimpl;reflexivity. }
   rewrite renSubst_cm substRen_cm. apply ext_cm;intro i;unfold_ups;cbn;reflexivity.
 - f_equal. rewrite renSubst_cm. apply ext_cm;reflexivity.
Qed.

Section boundary.
Context `{fplG Σ}.
Definition bv f A δ := presentV (mode f) (viewV (published f) A) δ.
Definition bc f B δ := presentC (mode f) (viewC (published f) B) δ.
Global Instance bv_persist f A δ p : Persistent (bv f A δ p).
Proof. apply _. Qed.
Global Instance bc_persist f B δ M N : Persistent (bc f B δ M N).
Proof. apply _. Qed.
Lemma bc_expand f B δ M N M' N' : pure_steps M M' -> pure_steps N N' ->
 bc f B δ M' N' ⊢ bc f B δ M N.
Proof. apply TT_expand. Qed.
Lemma bv_force f B δ v w : bv f (TU B) δ (v,w) -∗ bc f B δ (Force v) (Force w).
Proof.
 rewrite /bv viewV_thunk. iDestruct 1 as (M N Eq) "#H". injection Eq as -> ->.
 iApply (TT_expand _ _ _ M N); first [apply pure_force|done].
Qed.
Lemma bv_thunk f B δ M N : bc f B δ M N -∗ bv f (TU B) δ (VThunk M,VThunk N).
Proof. rewrite /bv viewV_thunk. iIntros "#H". iExists _,_; iSplit;done. Qed.
Lemma bv_pair f A B δ p : bv f (TProd A B) δ p ⊣⊢
 ∃ a b a' b', ⌜p = (VPair a b,VPair a' b')⌝ ∗ bv f A δ (a,a') ∗ bv f B δ (b,b').
Proof. rewrite /bv viewV_pair. reflexivity. Qed.
Lemma bc_app f A B δ M N v w : bc f (TArr A B) δ M N -∗
 bv f A δ (v,w) -∗ bc f B δ (App M v) (App N w).
Proof. rewrite /bc viewC_arr present_arr. iIntros "#H #Hv". iApply ("H" with "Hv"). Qed.
Lemma bc_lam f A B δ A1 A2 M N :
 □ (∀ v w, bv f A δ (v,w) -∗ bc f B δ (vsubst1 M v) (vsubst1 N w)) -∗
 bc f (TArr A B) δ (Lam A1 M) (Lam A2 N).
Proof.
 rewrite /bc viewC_arr present_arr. iIntros "#H !>" (v w) "#Hv".
 iApply (TT_expand _ _ _ (vsubst1 M v) (vsubst1 N w)); first [apply pure_beta|iApply ("H" with "Hv")].
Qed.
Lemma bc_absC f B δ M N :
 □ (∀ A A' (R : KR), bc f B (kconsC R δ) (tsubstC M A) (tsubstC N A')) -∗ 
 bc f (TAllC B) δ (TLamC M) (TLamC N).
Proof.
 rewrite /bc viewC_allC present_allC. iIntros "#H !>" (A A' R).
 iApply (TT_expand _ _ _ (tsubstC M A) (tsubstC N A'));first [apply pure_tbeta|iApply "H"].
Qed.
Lemma bc_instC f B δ M N A A' (R : KR) : bc f (TAllC B) δ M N -∗
 bc f B (kconsC R δ) (TAppC M A) (TAppC N A').
Proof. rewrite /bc viewC_allC present_allC. iIntros "#H". iApply "H". Qed.
Lemma bc_absV f B δ ζ ξ M N :
 □ (∀ A A' n m (R : VR), bc f B (kconsV R δ)
    (comp (enter (left_case f) ζ A n) M) (comp (enter (right_case f) ξ A' m) N)) -∗
 bc f (TAllV B) δ (comp ζ (introV (left_case f) M)) (comp ξ (introV (right_case f) N)).
Proof.
 iIntros "#H". destruct f.
 - rewrite /bc /mode /viewC /= present_tC_allV_raw. iIntros "!>" (A A' R).
   iApply (TT_expand _ _ _ _ _ (introduced false ζ M A 0) (introduced false ξ N A' 0)).
   iApply ("H" $! _ _ 0 0 R).
 - rewrite /bc /mode /viewC /= present_tC_allV_raw. iIntros "!>" (A A' R). rewrite present_arr.
   iIntros "!>" (v w). iDestruct 1 as (n m E) "#Hnm". injection E as -> ->.
   iApply (TT_expand _ _ _ _ _ (introduced true ζ M A n) (introduced true ξ N A' m)).
   iApply "H".
 - rewrite /bc /mode /viewC /= tC_plain_left. iIntros "!>" (A A' m R).
   iApply (TT_expand _ _ _ _ _ (introduced false ζ M A 0) (introduced true ξ N A' m)). iApply ("H" $! _ _ 0 m R).
 - rewrite /bc /mode /viewC /= tC_plain_right. iIntros "!>" (A A' n R).
   iApply (TT_expand _ _ _ _ _ (introduced true ζ M A n) (introduced false ξ N A' 0)). iApply ("H" $! _ _ n 0 R).
 - rewrite /bc /mode /viewC /= present_tC_allV_fresh. iIntros "!>" (A A' n m R).
   iApply (TT_expand _ _ _ _ _ (introduced true ζ M A n) (introduced true ξ N A' m)). iApply "H".
Qed.
Lemma bc_instV f B δ M N A A' (R : VR) :
 bc f (TAllV B) δ M N -∗ bc f B (kconsV R δ)
   (callV (left_case f) M A) (callV (right_case f) N A').
Proof.
 destruct f.
 - rewrite /bc /mode /viewC /= present_tC_allV_raw. iIntros "#H". iApply "H".
 - apply (TTBoundary.rc_fresh true B δ M N A A' R).
 - rewrite /bc /mode /viewC /= tC_plain_left. iIntros "#H". iApply TT_new_right.
   iIntros "!>" (m). rewrite fresh_step. iApply "H".
 - rewrite /bc /mode /viewC /= tC_plain_right. iIntros "#H". iApply TT_new_left.
   iIntros "!>" (n). rewrite fresh_step. iApply "H".
 - apply (TTBoundary.rc_fresh false B δ M N A A' R).
Qed.
End boundary.
