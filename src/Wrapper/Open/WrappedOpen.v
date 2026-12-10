(* The wrapped translation is fully abstract for open computations:
     Γ ⊢L M, N : B̲   ⟹   (⟦Γ⟧ ⊢ W_{Γ⊢B̲}⟦M⟧ ≅ W_{Γ⊢B̲}⟦N⟧ : ⟦B̲⟧  ⟺  Γ ⊢ M ≅ N : B̲)   in L_OSum,
   where Γ and B̲ may mention free type variables.
   The proof is that of WrappedLiteral.v with the adapters of OpenAdapters.v, which also
   adapt the free variables:
   (A)  W_{Γ⊢B̲}⟦M⟧ ≅ upG M         (Tr, AdGen, adequacy)
   (B)  downG (upG P) ≅ P          (reflexivity, AdR twice, adequacy)
   and upG, downG are congruences. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Import Adequacy AdapterRel WrappedLiteral.
From Revive.FreshParam.Wrapper.Open Require Import Weaken OpenAdapters.
Import ListNotations.

Lemma envM_SS Γ : envM Source Source Γ = envI Γ.
Proof. reflexivity. Qed.

Lemma envM_TT Γ : envM Target Target Γ = envI (map trV Γ).
Proof. unfold envM, envI. rewrite map_map. apply map_ext. intros A. now rewrite (proj1 mode_TT). Qed.

Lemma upG_typed Γ B P : Forall (fun A => plV A = true) Γ -> plC B = true ->
  L_OSum ∣ [] ∣ Γ ⊢c P : B -> L_OSum ∣ [] ∣ map trV Γ ⊢c upG Γ B P : trC B.
Proof.
  intros HG HB HP. apply (adaptG_typed Source Target); [exact HG | exact HB |].
  rewrite map_viewS. exact HP.
Qed.

Lemma downG_typed Γ B P : Forall (fun A => plV A = true) Γ -> plC B = true ->
  L_OSum ∣ [] ∣ map trV Γ ⊢c P : trC B -> L_OSum ∣ [] ∣ Γ ⊢c downG Γ B P : B.
Proof.
  intros HG HB HP. pose proof (adaptG_typed Target Source Γ B P HG HB HP) as H.
  rewrite map_viewS in H. exact H.
Qed.

(* (A) *)
Lemma wrapped_upG Γ M B : Forall (fun A => plV A = true) Γ -> Γ ⊢L_c M : B ->
  ctx_equiv L_OSum (map trV Γ) (WG Γ B (trc M)) (upG Γ B M) (trC B).
Proof.
  intros HG HM. pose proof (proj2 typed_pl _ _ _ _ HM HG) as Hb.
  destruct (proj2 tr_rel _ _ _ _ HM) as [n Hn].
  destruct (proj2 (adgen [] 0) B Hb Target Source Target Target [] _ n (trc M) M
              ltac:(intros [? ?]; discriminate) ltac:(intros [? ?]; discriminate) Hn) as [n1 H1].
  destruct (advars_rel2 Target Target Target Source _ (ok_diag Target) (ok_S Target) Γ [] _ _ _ HG H1) as [n2 H2].
  cbn [app length] in H2. rewrite envM_TT, (proj2 mode_TT) in H2.
  eapply adequacy; [| | rewrite WG_adaptG; exact H2].
  - apply trW_typed, HM.
  - apply upG_typed; [exact HG | exact Hb | exact (proj2 typed_L_OSum _ _ _ _ HM)].
Qed.

(* (B) *)
Lemma downG_upG Γ B P : Forall (fun A => plV A = true) Γ -> plC B = true ->
  L_OSum ∣ [] ∣ Γ ⊢c P : B -> ctx_equiv L_OSum Γ (downG Γ B (upG Γ B P)) P B.
Proof.
  intros HG Hb HP. destruct (proj2 (rel_refl L_OSum) _ _ _ _ HP eq_refl) as [n Hn].
  destruct (proj2 (adr [] 0) B Hb Source Target [] _ n P P Hn) as [n1 H1].
  destruct (advars_rel1 Target Source _ Γ [] _ _ _ HG H1) as [n2 H2].
  destruct (proj2 (adr [] 0) B Hb Target Source [] _ n2 _ P H2) as [n3 H3].
  destruct (advars_rel1 Source Target _ Γ [] _ _ _ HG H3) as [n4 H4].
  cbn [app length] in H4. rewrite envM_SS in H4.
  eapply adequacy; [| exact HP | exact H4].
  apply downG_typed; [exact HG | exact Hb | apply upG_typed; assumption].
Qed.

Lemma upG_cong Γ B P Q : Forall (fun A => plV A = true) Γ -> plC B = true ->
  ctx_equiv L_OSum Γ P Q B -> ctx_equiv L_OSum (map trV Γ) (upG Γ B P) (upG Γ B Q) (trC B).
Proof.
  intros HG Hb H. apply (adaptG_cong Source Target); [assumption.. |]. rewrite map_viewS. exact H.
Qed.

Lemma downG_cong Γ B P Q : Forall (fun A => plV A = true) Γ -> plC B = true ->
  ctx_equiv L_OSum (map trV Γ) P Q (trC B) -> ctx_equiv L_OSum Γ (downG Γ B P) (downG Γ B Q) B.
Proof.
  intros HG Hb H. pose proof (adaptG_cong Target Source Γ B P Q HG Hb H) as H'.
  rewrite map_viewS in H'. exact H'.
Qed.

(* ---------- The theorem ---------- *)

Theorem wrapped_iff_literal_open Γ M N B :
  Forall (fun A => plV A = true) Γ ->
  Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
  (ctx_equiv L_OSum (map trV Γ) (WG Γ B (trc M)) (WG Γ B (trc N)) (trC B) <-> ctx_equiv L_OSum Γ M N B).
Proof.
  intros HG HM HN. pose proof (proj2 typed_pl _ _ _ _ HM HG) as Hb.
  pose proof (proj2 typed_L_OSum _ _ _ _ HM) as HM'. pose proof (proj2 typed_L_OSum _ _ _ _ HN) as HN'.
  split; intros H.
  - eapply ctx_equiv_trans; [apply ctx_equiv_sym, downG_upG; assumption |].
    eapply ctx_equiv_trans; [apply downG_cong; [assumption.. |]; apply ctx_equiv_sym, wrapped_upG; assumption |].
    eapply ctx_equiv_trans; [apply downG_cong; [assumption.. |]; exact H |].
    eapply ctx_equiv_trans; [apply downG_cong; [assumption.. |]; apply wrapped_upG; assumption |].
    apply downG_upG; assumption.
  - eapply ctx_equiv_trans; [apply wrapped_upG; assumption |].
    eapply ctx_equiv_trans; [apply upG_cong; [assumption.. | exact H] |].
    apply ctx_equiv_sym, wrapped_upG; assumption.
Qed.
