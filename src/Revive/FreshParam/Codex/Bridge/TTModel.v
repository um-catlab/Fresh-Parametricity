(* Polymorphism over computations with extensional observations. A
   computation type variable ranges over pairs of argument stacks. Every
   complete stack is tested at the *same* observation type. This admits
   instantiation by an arbitrary computation type, including an arrow. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export Observation.

(* A source-side presentation may erase the case argument independently on
   either side. The homogeneous modes are retained as the original API. *)
Inductive presentation := aligned (native : bool) | plain_left | plain_right.
Coercion aligned : bool >-> presentation.
Section tests.
Context `{fplG Σ}.
Definition KR := spine * spine → iProp Σ.
Record kenv := KEnv { kV : nat → @VR Σ; kC : nat → KR }.
Definition kconsV (R : VR) δ := KEnv (scons R (kV δ)) (kC δ).
Definition kconsC (R : KR) δ := KEnv (kV δ) (scons R (kC δ)).
Definition TT (K : KR) M N : iProp Σ :=
  □ ∀ s t, K (s,t) -∗ OE (run s M) (run t N).

(* A native universal expects one type argument. The corresponding protected
   source universal also expects a public case argument which the wrapper drops. *)
Definition prefixV (native : bool) A A' (s t r r' : spine) : iProp Σ :=
  if native then ⌜s = TAppVCtx A :: r ∧ t = TAppVCtx A' :: r'⌝%I else
    ⌜∃ n m, s = TAppVCtx A :: AppCtx (VName n) :: r ∧
             t = TAppVCtx A' :: AppCtx (VName m) :: r'⌝%I.
Global Instance prefixV_persist n A A' s t r r' : Persistent (prefixV n A A' s t r r').
Proof. destruct n; apply _. Qed.

Definition test_prefix (d : presentation) A A' (s t r r' : spine) : iProp Σ :=
 match d with
 | aligned native => prefixV native A A' s t r r'
 | plain_left => ⌜∃ m, s = TAppVCtx A :: r ∧ t = TAppVCtx A' :: AppCtx (VName m) :: r'⌝%I
 | plain_right => ⌜∃ n, s = TAppVCtx A :: AppCtx (VName n) :: r ∧ t = TAppVCtx A' :: r'⌝%I
 end.
Global Instance test_prefix_persist d A A' s t r r' : Persistent (test_prefix d A A' s t r r').
Proof. destruct d; apply _. Qed.

Fixpoint presentV (native : presentation) (A : vty) (δ : kenv) (p : vl * vl) {struct A} : iProp Σ :=
  match A with
  | var_vty x => □ kV δ x p
  | TBool => iV TBool δ0 p
  | TProd A B => ∃ a b a' b', ⌜p = (VPair a b,VPair a' b')⌝ ∗
                              presentV native A δ (a,a') ∗ presentV native B δ (b,b')
  | TU B => ∃ M N, ⌜p = (VThunk M,VThunk N)⌝ ∗ TT (presentK native B δ) M N
  | TCase A => ∃ n m, ⌜p = (VName n,VName m)⌝ ∗ named n m (presentV native A δ)
  | TOSum => iV TOSum δ0 p
  end%I
with presentK (native : presentation) (B : cty) (δ : kenv) (p : spine * spine) {struct B} : iProp Σ :=
  match B with
  | var_cty x => □ kC δ x p
  | TObs => ⌜p = ([],[])⌝
  | TArr A B => ∃ v w s t, ⌜p = (AppCtx v :: s,AppCtx w :: t)⌝ ∗
                            presentV native A δ (v,w) ∗ presentK native B δ (s,t)
  | TAllV B => ∃ A A' (R : VR) r r', test_prefix native A A' p.1 p.2 r r' ∗
                                          presentK native B (kconsV R δ) (r,r')
  | TAllC B => ∃ A A' (R : KR) r r', ⌜p = (TAppCCtx A :: r,TAppCCtx A' :: r')⌝ ∗
                                          presentK native B (kconsC R δ) (r,r')
  end%I.

Definition presentC native B δ := TT (presentK native B δ).
Lemma present_persistent d :
  (∀ A δ p, Persistent (presentV d A δ p)) ∧ (∀ B δ p, Persistent (presentK d B δ p)).
Proof. apply vty_cty_ind; intros; cbn; apply _. Qed.
Global Instance presentV_persist d A δ p : Persistent (presentV d A δ p) := proj1 (present_persistent d) A δ p.
Global Instance presentK_persist d B δ p : Persistent (presentK d B δ p) := proj2 (present_persistent d) B δ p.
Global Instance presentC_persist d B δ M N : Persistent (presentC d B δ M N).
Proof. apply _. Qed.

Lemma TT_proper (K L : KR) M N : (∀ p, K p ⊣⊢ L p) → TT K M N ⊣⊢ TT L M N.
Proof.
  intros HK. unfold TT. apply bi.intuitionistically_proper. do 2 (apply bi.forall_proper; intros ?).
  apply bi.wand_proper; [apply HK|reflexivity].
Qed.
Lemma TT_expand (K : KR) M N M' N' :
  pure_steps M M' → pure_steps N N' → TT K M' N' ⊢ TT K M N.
Proof.
  intros Hl Hr. iIntros "#H !>" (s t) "Ht".
  iApply (OE_expand _ _ (run s M') (run t N')); [apply run_pure, Hl|apply run_pure, Hr|iApply ("H" with "Ht")].
Qed.
Lemma TT_new (K : KR) (R : VR) A A' M N :
  □ (∀ n m, named n m R -∗ TT K (vsubst1 M (VName n)) (vsubst1 N (VName m))) -∗
  TT K (New A M) (New A' N).
Proof.
  iIntros "#H !>" (s t) "Ht". iApply (OE_new_spine _ _ R with "[Ht]").
  iIntros (n m) "#Hnm". iApply ("H" with "Hnm Ht").
Qed.

Lemma TT_new_left (K : KR) A M N :
  □ (∀ n, TT K (vsubst1 M (VName n)) N) -∗ TT K (New A M) N.
Proof.
  iIntros "#H !>" (s t) "Ht". iApply OE_new_left. iIntros (n). iApply ("H" with "Ht").
Qed.
Lemma TT_new_right (K : KR) M A N :
  □ (∀ m, TT K M (vsubst1 N (VName m))) -∗ TT K M (New A N).
Proof.
  iIntros "#H !>" (s t) "Ht". iApply OE_new_right. iIntros (m). iApply ("H" with "Ht").
Qed.

Lemma present_arr d A B δ M N :
  presentC d (TArr A B) δ M N ⊣⊢
   □ ∀ v w, presentV d A δ (v,w) -∗ presentC d B δ (App M v) (App N w).
Proof.
  iSplit.
  - iIntros "#H !>" (v w) "#Hv". iIntros "!>" (s t) "#Ht".
    iApply ("H" $! (AppCtx v :: s) (AppCtx w :: t) with "[]").
    iExists _,_,_,_. iFrame "Hv Ht". done.
  - iIntros "#H !>" (s t). iDestruct 1 as (v w r r' Eq) "[#Hv #Ht]".
    injection Eq as -> ->. iApply ("H" with "Hv Ht").
Qed.
Lemma present_allC d B δ M N :
  presentC d (TAllC B) δ M N ⊣⊢ □ ∀ A A' (R : KR),
    presentC d B (kconsC R δ) (TAppC M A) (TAppC N A').
Proof.
  iSplit.
  - iIntros "#H !>" (A A' R). iIntros "!>" (s t) "#Ht".
    iApply ("H" $! (TAppCCtx A :: s) (TAppCCtx A' :: t) with "[]").
    iExists _,_,R,_,_. iFrame "Ht". done.
  - iIntros "#H !>" (s t). iDestruct 1 as (A A' R r r' Eq) "#Ht".
    injection Eq as -> ->. iApply ("H" with "Ht").
Qed.

Lemma present_tC_allV_raw B δ M N :
  presentC true (TAllV B) δ M N ⊣⊢ □ ∀ A A' (R : VR),
    presentC true B (kconsV R δ) (TAppV M A) (TAppV N A').
Proof.
  iSplit.
  - iIntros "#H !>" (A A' R). iIntros "!>" (s t) "#Ht".
    iApply ("H" $! (TAppVCtx A :: s) (TAppVCtx A' :: t) with "[]").
    iExists _,_,R,_,_. iFrame "Ht". done.
  - iIntros "#H !>" (s t). iDestruct 1 as (A A' R r r') "[%Eq #Ht]".
    cbn in Eq. destruct Eq as [-> ->]. iApply ("H" with "Ht").
Qed.
Lemma present_tC_allV_fresh B δ M N :
  presentC false (TAllV B) δ M N ⊣⊢ □ ∀ A A' n m (R : VR),
    presentC false B (kconsV R δ) (App (TAppV M A) (VName n)) (App (TAppV N A') (VName m)).
Proof.
  iSplit.
  - iIntros "#H !>" (A A' n m R). iIntros "!>" (s t) "#Ht".
    iApply ("H" $! (TAppVCtx A :: AppCtx (VName n) :: s) (TAppVCtx A' :: AppCtx (VName m) :: t) with "[]").
    iExists _,_,R,_,_. iFrame "Ht". iPureIntro. by exists n,m.
  - iIntros "#H !>" (s t). iDestruct 1 as (A A' R r r') "[Hprefix #Ht]".
    iDestruct "Hprefix" as %(n & m & Eq & Eq'). cbn in Eq, Eq'. subst. iApply ("H" with "Ht").
Qed.
Lemma tC_plain_left B δ M N :
  presentC plain_left (TAllV B) δ M N ⊣⊢ □ ∀ A A' m (R : VR),
    presentC plain_left B (kconsV R δ) (TAppV M A) (App (TAppV N A') (VName m)).
Proof.
  iSplit.
  - iIntros "#H !>" (A A' m R). iIntros "!>" (s t) "#Ht".
    iApply ("H" $! (TAppVCtx A :: s) (TAppVCtx A' :: AppCtx (VName m) :: t) with "[]").
    iExists _,_,R,_,_. iFrame "Ht". iPureIntro. by exists m.
  - iIntros "#H !>" (s t). iDestruct 1 as (A A' R r r') "[Hpre #Ht]".
    iDestruct "Hpre" as %(m & Eq & Eq'). cbn in Eq, Eq'. subst. iApply ("H" with "Ht").
Qed.
Lemma tC_plain_right B δ M N :
  presentC plain_right (TAllV B) δ M N ⊣⊢ □ ∀ A A' n (R : VR),
    presentC plain_right B (kconsV R δ) (App (TAppV M A) (VName n)) (TAppV N A').
Proof.
  iSplit.
  - iIntros "#H !>" (A A' n R). iIntros "!>" (s t) "#Ht".
    iApply ("H" $! (TAppVCtx A :: AppCtx (VName n) :: s) (TAppVCtx A' :: t) with "[]").
    iExists _,_,R,_,_. iFrame "Ht". iPureIntro. by exists n.
  - iIntros "#H !>" (s t). iDestruct 1 as (A A' R r r') "[Hpre #Ht]".
    iDestruct "Hpre" as %(n & Eq & Eq'). cbn in Eq, Eq'. subst. iApply ("H" with "Ht").
Qed.
(* Homogeneous interface used by the original target and wrapper proofs. *)
Definition tV (native : bool) := presentV (aligned native).
Definition tK (native : bool) := presentK (aligned native).
Definition tC (native : bool) B δ := TT (tK native B δ).
Definition tVK_persistent (d : bool) := present_persistent (aligned d).
Global Instance tV_persist (d : bool) A δ p : Persistent (tV d A δ p) := presentV_persist (aligned d) A δ p.
Global Instance tK_persist (d : bool) B δ p : Persistent (tK d B δ p) := presentK_persist (aligned d) B δ p.
Global Instance tC_persist (d : bool) B δ m n : Persistent (tC d B δ m n) := presentC_persist (aligned d) B δ m n.
Lemma tC_arr (d : bool) A B δ M N :
  tC d (TArr A B) δ M N ⊣⊢
   □ ∀ v w, tV d A δ (v,w) -∗ tC d B δ (App M v) (App N w).
Proof. apply present_arr. Qed.
Lemma tC_allC (d : bool) B δ M N :
  tC d (TAllC B) δ M N ⊣⊢ □ ∀ A A' (R : KR),
    tC d B (kconsC R δ) (TAppC M A) (TAppC N A').
Proof. apply present_allC. Qed.
Lemma tC_allV_raw B δ M N :
  tC true (TAllV B) δ M N ⊣⊢ □ ∀ A A' (R : VR),
    tC true B (kconsV R δ) (TAppV M A) (TAppV N A').
Proof. apply present_tC_allV_raw. Qed.
Lemma tC_allV_fresh B δ M N :
  tC false (TAllV B) δ M N ⊣⊢ □ ∀ A A' n m (R : VR),
    tC false B (kconsV R δ) (App (TAppV M A) (VName n)) (App (TAppV N A') (VName m)).
Proof. apply present_tC_allV_fresh. Qed.
End tests.
