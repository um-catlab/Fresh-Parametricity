(* The types of the name library, and the translation ⦇−⦈ of L_OSum types into L types.
   L_OSum is interpreted in L with one free variable, alloc : Alloc. A case name becomes a
   dictionary that sends payloads to tags and receives them back, and an open sum becomes a
   tagged value waiting to be run.
     Tag     := U (F 1)                           a tag: a check that produces nothing
     Opt A   := F (A + 1)                         may return an A
     Dict A  := U (A → F Tag) × U (Tag → Opt A)   (send, recv) for one case name
     Alloc   := U (∀X. F (Dict X))                a fresh case name, for any payload type X
   L has no unit or sums yet, so F 1 and F (A + 1) are their Church encodings:
     F 1 = ∀X̲. U X̲ → X̲          F (A + 1) = ∀X̲. U (A → X̲) → U X̲ → X̲
   The translation replaces Case and OSum, and maps every other type former to itself:
     ⦇Case A⦈ = Dict ⦇A⦈        ⦇OSum⦈ = U (F Tag)
   Its results are L types, it is the identity on L types, and it commutes with renaming
   and substitution of type variables. Terms and contexts are translated by relations on
   typing derivations, in ToLTerm.v and ToLCtx.v. *)

From Stdlib Require Import List Bool.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export Derived.
Import ListNotations.

(* ---------- The library types ---------- *)

(* F 1 *)
Definition FUnit : cty := TAllC (TArr (TU (var_cty 0)) (var_cty 0)).

Definition Tag : vty := TU FUnit.

(* F (A + 1) *)
Definition Opt (A : vty) : cty :=
  TAllC (TArr (TU (TArr (ren_vty id shift A) (var_cty 0))) (TArr (TU (var_cty 0)) (var_cty 0))).

Definition Dict (A : vty) : vty := TProd (TU (TArr A (FTy Tag))) (TU (TArr Tag (Opt A))).

Definition Alloc : vty := TU (TAllV (FTy (Dict (var_vty 0)))).

Lemma Tag_ok : Tag ∈ᵛ L.
Proof. reflexivity. Qed.

Lemma Dict_ok A : A ∈ᵛ L -> Dict A ∈ᵛ L.
Proof. cbn. intros H. rewrite (proj1 pl_ren), H. reflexivity. Qed.

Lemma Alloc_ok : Alloc ∈ᵛ L.
Proof. reflexivity. Qed.

Lemma FTy_subst A σv σc : subst_cty σv σc (FTy A) = FTy (subst_vty σv σc A).
Proof. unfold FTy. asimpl. reflexivity. Qed.

Lemma Opt_subst A σv σc : subst_cty σv σc (Opt A) = Opt (subst_vty σv σc A).
Proof. unfold Opt. asimpl. reflexivity. Qed.

Lemma Dict_subst A σv σc : subst_vty σv σc (Dict A) = Dict (subst_vty σv σc A).
Proof. unfold Dict. cbn [subst_vty subst_cty]. rewrite FTy_subst, Opt_subst. reflexivity. Qed.

Lemma Dict_ren A ξv ξc : ren_vty ξv ξc (Dict A) = Dict (ren_vty ξv ξc A).
Proof.
  unfold Dict, Opt, FTy. asimpl. reflexivity.
Qed.

(* Opt A instantiated at B̲: the two continuations, some and none *)
Lemma Opt_inst A B : cinst (TArr (TU (TArr (ren_vty id shift A) (var_cty 0))) (TArr (TU (var_cty 0)) (var_cty 0))) B
                    = TArr (TU (TArr A B)) (TArr (TU B) B).
Proof.
  cbn. f_equal. f_equal. f_equal. rewrite renSubst_vty. apply idSubst_vty; reflexivity.
Qed.

(* the type of (force alloc) [A] *)
Lemma Alloc_inst A : vinst (FTy (Dict (var_vty 0))) A = FTy (Dict A).
Proof. unfold vinst. rewrite FTy_subst, Dict_subst. reflexivity. Qed.

(* ---------- The type translation ---------- *)

Fixpoint toLV (A : vty) : vty :=
  match A with
  | var_vty n => var_vty n
  | TBool => TBool
  | TProd A A' => TProd (toLV A) (toLV A')
  | TU B => TU (toLC B)
  | TCase A => Dict (toLV A)
  | TOSum => TU (FTy Tag)
  end
with toLC (B : cty) : cty :=
  match B with
  | var_cty n => var_cty n
  | TObs => TObs
  | TArr A B => TArr (toLV A) (toLC B)
  | TAllV B => TAllV (toLC B)
  | TAllC B => TAllC (toLC B)
  end.

Notation "⦇ A ⦈ᵛ" := (toLV A) (at level 0, A at level 200, format "⦇ A ⦈ᵛ").
Notation "⦇ B ⦈ᶜ" := (toLC B) (at level 0, B at level 200, format "⦇ B ⦈ᶜ").

(* the results are L types *)
Lemma toL_ok : (forall A, ⦇A⦈ᵛ ∈ᵛ L) /\ (forall B, ⦇B⦈ᶜ ∈ᶜ L).
Proof.
  apply vty_cty_ind; intros; cbn [toLV toLC];
    try (apply Dict_ok; assumption); try reflexivity;
    cbn in *; repeat match goal with H : _ = true |- _ => rewrite H end; reflexivity.
Qed.

(* the identity on L types *)
Lemma toL_id : (forall A, A ∈ᵛ L -> ⦇A⦈ᵛ = A) /\ (forall B, B ∈ᶜ L -> ⦇B⦈ᶜ = B).
Proof.
  apply vty_cty_ind; intros; cbn in *; try discriminate; try reflexivity;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    f_equal; auto.
Qed.

Lemma map_toL_id Γ : Forall (fun A => A ∈ᵛ L) Γ -> map toLV Γ = Γ.
Proof.
  induction 1; cbn; [reflexivity|]. rewrite (proj1 toL_id); [|assumption]. f_equal. assumption.
Qed.

Lemma toL_ren :
  (forall A ξv ξc, ⦇ren_vty ξv ξc A⦈ᵛ = ren_vty ξv ξc ⦇A⦈ᵛ) /\
  (forall B ξv ξc, ⦇ren_cty ξv ξc B⦈ᶜ = ren_cty ξv ξc ⦇B⦈ᶜ).
Proof.
  apply vty_cty_ind; intros; cbn [toLV toLC ren_vty ren_cty].
  all: try (rewrite Dict_ren; f_equal; auto; fail).
  all: try (unfold Tag, FTy, FUnit; reflexivity).
  all: f_equal; auto.
Qed.

Lemma toL_subst :
  (forall A τv τc, ⦇subst_vty τv τc A⦈ᵛ = subst_vty (funcomp toLV τv) (funcomp toLC τc) ⦇A⦈ᵛ) /\
  (forall B τv τc, ⦇subst_cty τv τc B⦈ᶜ = subst_cty (funcomp toLV τv) (funcomp toLC τc) ⦇B⦈ᶜ).
Proof.
  apply vty_cty_ind; intros; cbn [toLV toLC subst_vty subst_cty].
  all: try (rewrite Dict_subst; f_equal; auto; fail).
  all: try (unfold Tag, FTy, FUnit; reflexivity).
  all: f_equal; auto.
  - rewrite H. apply ext_cty.
    + intros [|n]; unfold up_vty_vty, funcomp; cbn; [reflexivity | apply (proj1 toL_ren)].
    + intros n. unfold up_vty_cty, funcomp. apply (proj2 toL_ren).
  - rewrite H. apply ext_cty.
    + intros n. unfold up_cty_vty, funcomp. apply (proj1 toL_ren).
    + intros [|n]; unfold up_cty_cty, funcomp; cbn; [reflexivity | apply (proj2 toL_ren)].
Qed.

Lemma toL_vinst B A : ⦇vinst B A⦈ᶜ = vinst ⦇B⦈ᶜ ⦇A⦈ᵛ.
Proof. unfold vinst. rewrite (proj2 toL_subst). apply ext_cty; [intros [|n] | intros n]; reflexivity. Qed.

Lemma toL_cinst B B' : ⦇cinst B B'⦈ᶜ = cinst ⦇B⦈ᶜ ⦇B'⦈ᶜ.
Proof. unfold cinst. rewrite (proj2 toL_subst). apply ext_cty; [intros n | intros [|n]]; reflexivity. Qed.

Lemma map_toL_shiftV Γ : map toLV (shiftV Γ) = shiftV (map toLV Γ).
Proof. unfold shiftV. rewrite !map_map. apply map_ext. intros. apply (proj1 toL_ren). Qed.

Lemma map_toL_shiftC Γ : map toLV (shiftC Γ) = shiftC (map toLV Γ).
Proof. unfold shiftC. rewrite !map_map. apply map_ext. intros. apply (proj1 toL_ren). Qed.
