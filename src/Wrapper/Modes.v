(* Modes for the simulation (syntax generated from Mode.sig), and the modes of types.
   modeV i j A relates the interface i of A (left) to the interface j (right):
     at ∀X. B̲:  (Target, Target) ↦ ∀X. Case X → _   (the case argument is live on both sides)
                (Target, Source) ↦ ∀X. Pend _         (the left takes a case the right lacks)
                otherwise         ↦ ∀X. _
   imdV/imdC = modeV/modeC Source Source is the identity mode of any L_OSum type. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import CtxEquiv.
From Revive.FreshParam.Wrapper Require Import Translate.
From Revive.FreshParam.Wrapper Require Import Adapters.
From Revive.FreshParam.Wrapper Require Export Mode_syntax.
(* Mode_syntax and FP_syntax both define asimpl; exporting FP_syntax last makes asimpl
   mean FP's in every file that imports this one. *)
From Revive.FreshParam.Language Require Export FP_syntax.
Import ListNotations.

Fixpoint modeV (i j : iface) (A : vty) : md :=
  match A with
  | var_vty n => var_md n
  | TBool => MBool
  | TProd A1 A2 => MProd (modeV i j A1) (modeV i j A2)
  | TU B => MU (modeC i j B)
  | TCase A => MCase (modeV i j A)
  | TOSum => MOSum
  end
with modeC (i j : iface) (B : cty) : mc :=
  match B with
  | var_cty n => var_mc n
  | TObs => MObs
  | TArr A B => MArr (modeV i j A) (modeC i j B)
  | TAllV B =>
      match i, j with
      | Target, Target => MAll (MArr (MCase (var_md 0)) (modeC i j B))
      | Target, Source => MAll (MPend (modeC i j B))
      | _, _ => MAll (modeC i j B)
      end
  | TAllC B => MAllC (modeC i j B)
  end.

Definition imdV : vty -> md := modeV Source Source.
Definition imdC : cty -> mc := modeC Source Source.

Lemma mode_ren i j :
  (forall A ξv ξc, modeV i j (ren_vty ξv ξc A) = ren_md ξv ξc (modeV i j A)) /\
  (forall B ξv ξc, modeC i j (ren_cty ξv ξc B) = ren_mc ξv ξc (modeC i j B)).
Proof.
  apply vty_cty_ind; intros; cbn; rewrite ?H, ?H0; try reflexivity;
    destruct i, j; cbn; reflexivity.
Qed.

Lemma mode_upV i j τv τc :
  (forall n, funcomp (modeV i j) (up_vty_vty τv) n = up_md_md (funcomp (modeV i j) τv) n) /\
  (forall n, funcomp (modeC i j) (up_vty_cty τc) n = up_md_mc (funcomp (modeC i j) τc) n).
Proof.
  split; [intros [|n] | intros n]; cbn; unfold funcomp; try reflexivity;
    first [apply (proj1 (mode_ren _ _)) | apply (proj2 (mode_ren _ _))].
Qed.

Lemma mode_upC i j τv τc :
  (forall n, funcomp (modeV i j) (up_cty_vty τv) n = up_mc_md (funcomp (modeV i j) τv) n) /\
  (forall n, funcomp (modeC i j) (up_cty_cty τc) n = up_mc_mc (funcomp (modeC i j) τc) n).
Proof.
  split; [intros n | intros [|n]]; cbn; unfold funcomp; try reflexivity;
    first [apply (proj1 (mode_ren _ _)) | apply (proj2 (mode_ren _ _))].
Qed.

Lemma mode_subst i j :
  (forall A τv τc, modeV i j (subst_vty τv τc A) =
     subst_md (funcomp (modeV i j) τv) (funcomp (modeC i j) τc) (modeV i j A)) /\
  (forall B τv τc, modeC i j (subst_cty τv τc B) =
     subst_mc (funcomp (modeV i j) τv) (funcomp (modeC i j) τc) (modeC i j B)).
Proof.
  apply vty_cty_ind; intros; cbn; rewrite ?H, ?H0; try reflexivity.
  - destruct (mode_upV i j τv τc) as [E1 E2].
    destruct i, j; cbn; repeat (first [apply ext_mc; solve [auto] | f_equal]).
  - destruct (mode_upC i j τv τc) as [E1 E2]. f_equal. apply ext_mc; auto.
Qed.

Definition minstV (κ : mc) (ι : md) : mc := subst_mc (scons ι var_md) var_mc κ.
Definition minstC (κ κ' : mc) : mc := subst_mc var_md (scons κ' var_mc) κ.

Lemma mode_vinst i j B A : modeC i j (vinst B A) = minstV (modeC i j B) (modeV i j A).
Proof.
  unfold vinst, minstV. rewrite (proj2 (mode_subst i j)). apply ext_mc; intros [|n]; reflexivity.
Qed.

Lemma mode_cinst i j B B' : modeC i j (cinst B B') = minstC (modeC i j B) (modeC i j B').
Proof.
  unfold cinst, minstC. rewrite (proj2 (mode_subst i j)). apply ext_mc; intros [|n]; reflexivity.
Qed.

Lemma mode_TT :
  (forall A, modeV Target Target A = imdV (trV A)) /\
  (forall B, modeC Target Target B = imdC (trC B)).
Proof. apply vty_cty_ind; intros; cbn; rewrite ?H, ?H0; reflexivity. Qed.

Lemma mode_same_view i :
  (forall A, modeV i i A = imdV (viewV i A)) /\ (forall B, modeC i i B = imdC (viewC i B)).
Proof. destruct i; [split; reflexivity | exact mode_TT]. Qed.

(* instantiation commutes with renaming and substitution of modes *)
Lemma ren_minstV ξv ξc κ ι :
  ren_mc ξv ξc (minstV κ ι) = minstV (ren_mc (upRen_md_md ξv) ξc κ) (ren_md ξv ξc ι).
Proof.
  unfold minstV. rewrite renSubst_mc, substRen_mc. apply ext_mc; [intros [|n] | intros n]; reflexivity.
Qed.

Lemma ren_minstC ξv ξc κ κ' :
  ren_mc ξv ξc (minstC κ κ') = minstC (ren_mc ξv (upRen_mc_mc ξc) κ) (ren_mc ξv ξc κ').
Proof.
  unfold minstC. rewrite renSubst_mc, substRen_mc. apply ext_mc; [intros n | intros [|n]]; reflexivity.
Qed.


Lemma subst_minstV μv μc κ ι :
  subst_mc μv μc (minstV κ ι) = minstV (subst_mc (up_md_md μv) (up_md_mc μc) κ) (subst_md μv μc ι).
Proof.
  unfold minstV. rewrite !substSubst_mc. apply ext_mc.
  - intros [|n]; [reflexivity |]. cbn. unfold funcomp, up_md_md. cbn.
    rewrite renSubst_md. symmetry. apply idSubst_md; reflexivity.
  - intros n. cbn. unfold up_md_mc, funcomp. rewrite renSubst_mc. symmetry. apply idSubst_mc; reflexivity.
Qed.

Lemma subst_minstC μv μc κ κ' :
  subst_mc μv μc (minstC κ κ') = minstC (subst_mc (up_mc_md μv) (up_mc_mc μc) κ) (subst_mc μv μc κ').
Proof.
  unfold minstC. rewrite !substSubst_mc. apply ext_mc.
  - intros n. cbn. unfold up_mc_md, funcomp. rewrite renSubst_md. symmetry. apply idSubst_md; reflexivity.
  - intros [|n]; [reflexivity |]. cbn. unfold funcomp, up_mc_mc. cbn.
    rewrite renSubst_mc. symmetry. apply idSubst_mc; reflexivity.
Qed.

Lemma minstV_ren_up κ : minstV (ren_mc (upRen_md_md shift) id κ) (var_md 0) = κ.
Proof. unfold minstV. rewrite renSubst_mc. apply idSubst_mc; [intros [|n] | intros n]; reflexivity. Qed.

Lemma minstC_ren_up κ : minstC (ren_mc id (upRen_mc_mc shift) κ) (var_mc 0) = κ.
Proof. unfold minstC. rewrite renSubst_mc. apply idSubst_mc; [intros n | intros [|n]]; reflexivity. Qed.
