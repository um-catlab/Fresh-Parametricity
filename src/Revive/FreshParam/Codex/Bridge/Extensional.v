(* Fresh-parametric tests. At a universal value type, a test chooses a
   semantic relation independently of the registered relation Q on the two
   public name arguments. A wrapped program ignores those arguments; its
   private instantiation uses a pair registered at the chosen relation. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export Stacks.

Section extensional.
Context `{fplG Σ}.

Fixpoint Jv (A : vty) (δ : ienv) (p : vl * vl) {struct A} : iProp Σ :=
  match A with
  | TProd A1 A2 => ∃ v w v' w', ⌜p = (VPair v w,VPair v' w')⌝ ∗ Jv A1 δ (v,v') ∗ Jv A2 δ (w,w')
  | TU B => ∃ M N, ⌜p = (VThunk M, VThunk N)⌝ ∗
       □ ∀ s s' T, Jtest B δ s s' T -∗ E T (run s M) (run s' N)
  | _ => iV (trV A) δ p
  end%I
with Jtest (B : cty) (δ : ienv) (s s' : spine) (T : TR) {struct B} : iProp Σ :=
  match B with
  | TArr A C => ∃ v v' r r', ⌜s = AppCtx v :: r ∧ s' = AppCtx v' :: r'⌝ ∗
                Jv A δ (v,v') ∗ Jtest C δ r r' T
  | TAllV C => ∃ A A' n m (R Q : VR) r r',
       ⌜s = TAppVCtx A :: AppCtx (VName n) :: r ∧ s' = TAppVCtx A' :: AppCtx (VName m) :: r'⌝ ∗
       named n m Q ∗ Jtest C (iconsV R δ) r r' T
  | TAllC C => ∃ A A' (R : TR) r r', ⌜s = TAppCCtx A :: r ∧ s' = TAppCCtx A' :: r'⌝ ∗
       Jtest C (iconsC R δ) r r' T
  | _ => ⌜s = [] ∧ s' = [] ∧ T = iC B δ⌝
  end%I.

Definition Jc B δ M N : iProp Σ :=
  □ ∀ s s' T, Jtest B δ s s' T -∗ E T (run s M) (run s' N).

Lemma J_persistent : (∀ A δ p, Persistent (Jv A δ p)) ∧
                     (∀ B δ s s' T, Persistent (Jtest B δ s s' T)).
Proof. apply vty_cty_ind; intros; cbn; apply _. Qed.
Global Instance Jv_persist A δ p : Persistent (Jv A δ p) := proj1 J_persistent A δ p.
Global Instance Jtest_persist B δ s s' T : Persistent (Jtest B δ s s' T) := proj2 J_persistent B δ s s' T.
Global Instance Jc_persist B δ M N : Persistent (Jc B δ M N).
Proof. apply _. Qed.

Lemma J_expand B δ M N M' N' :
  pure_steps M M' → pure_steps N N' → Jc B δ M' N' ⊢ Jc B δ M N.
Proof.
  iIntros (Hl Hr). iIntros "#H !>" (s s' T) "Ht".
  iApply (E_expand _ _ _ (run s M') (run s' N')); [apply run_pure, Hl|apply run_pure, Hr|].
  iApply ("H" with "Ht").
Qed.

Lemma J_new B δ (R : VR) A A' M N :
  □ (∀ n m, named n m R -∗ Jc B δ (vsubst1 M (VName n)) (vsubst1 N (VName m))) -∗
  Jc B δ (New A M) (New A' N).
Proof.
  iIntros "#H !>" (s s' T) "#Ht". iApply (E_new_spine _ _ _ R).
  iIntros (n m) "#Hn". iApply ("H" with "Hn Ht").
Qed.

Lemma J_arr B A δ M N :
  Jc (TArr A B) δ M N ⊣⊢
  □ ∀ v v', Jv A δ (v,v') -∗ Jc B δ (App M v) (App N v').
Proof.
  iSplit.
  - iIntros "#H !>" (v v') "#Hv". iIntros "!>" (s s' T) "#Ht".
    iApply ("H" $! (AppCtx v :: s) (AppCtx v' :: s') T with "[]").
    cbn [Jtest]. iExists _,_,_,_. iFrame "Hv Ht". done.
  - iIntros "#H !>" (s s' T). cbn [Jtest].
    iDestruct 1 as (v v' r r' [-> ->]) "[#Hv #Ht]".
    iApply ("H" with "Hv Ht").
Qed.

Lemma J_allV B δ M N :
  Jc (TAllV B) δ M N ⊣⊢
  □ ∀ A A' n m (R Q : VR), named n m Q -∗
    Jc B (iconsV R δ) (App (TAppV M A) (VName n)) (App (TAppV N A') (VName m)).
Proof.
  iSplit.
  - iIntros "#H !>" (A A' n m R Q) "#Hnm". iIntros "!>" (s s' T) "#Ht".
    iApply ("H" $! (TAppVCtx A :: AppCtx (VName n) :: s) (TAppVCtx A' :: AppCtx (VName m) :: s') T with "[]").
    cbn [Jtest]. iExists _,_,_,_,R,Q,_,_. iFrame "Hnm Ht". done.
  - iIntros "#H !>" (s s' T). cbn [Jtest].
    iDestruct 1 as (A A' n m R Q r r' [-> ->]) "[#Hnm #Ht]".
    iApply ("H" with "Hnm Ht").
Qed.

Lemma J_allC B δ M N :
  Jc (TAllC B) δ M N ⊣⊢
  □ ∀ A A' (R : TR), Jc B (iconsC R δ) (TAppC M A) (TAppC N A').
Proof.
  iSplit.
  - iIntros "#H !>" (A A' R). iIntros "!>" (s s' T) "#Ht".
    iApply ("H" $! (TAppCCtx A :: s) (TAppCCtx A' :: s') T with "[]").
    cbn [Jtest]. iExists _,_,R,_,_. iFrame "Ht". done.
  - iIntros "#H !>" (s s' T). cbn [Jtest].
    iDestruct 1 as (A A' R r r' [-> ->]) "#Ht".
    iApply ("H" with "Ht").
Qed.
End extensional.
