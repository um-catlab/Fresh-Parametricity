(* The wrapped translation is fully abstract for closed computations:
     [] ⊢L M, N : B̲   ⟹   (W⟦M⟧ ≅ W⟦N⟧ : ⟦B̲⟧  ⟺  M ≅ N : B̲)   in L_OSum.
   (A)  W⟦M⟧ ≅ up M         (Tr, AdGen, adequacy)
   (B)  down (up P) ≅ P     (reflexivity, AdR twice, adequacy)
   The adapters are congruences through boundary_context. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Import Adequacy AdapterRel.
Import ListNotations.

(* ---------- L programs are L_OSum programs, at L types ---------- *)

Lemma typed_L_OSum :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> L_OSum ∣ Σ ∣ Γ ⊢v V : A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> L_OSum ∣ Σ ∣ Γ ⊢c M : B).
Proof. apply typed_ind; intros; try discriminate; econstructor; eauto; exact I. Qed.

Lemma typed_pl :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> Forall (fun A => plV A = true) Γ -> plV A = true) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> Forall (fun A => plV A = true) Γ -> plC B = true).
Proof.
  apply typed_ind; intros; try discriminate; cbn in *; auto.
  - rewrite Forall_forall in H. apply H. eapply nth_error_In. exact e.
  - apply Bool.andb_true_iff. auto.
  - apply Bool.andb_true_iff. split; [exact o | apply H; constructor; auto].
  - apply H in H1. apply Bool.andb_true_iff in H1 as [_ ?]. exact H1.
  - apply H. unfold shiftV. apply Forall_map. eapply Forall_impl; [| exact H0].
    intros A HA. exact (okV_ren L A shift id HA).
  - exact (okC_subst L B _ _ (okS_instV L A o) (H H0)).
  - apply H. unfold shiftC. apply Forall_map. eapply Forall_impl; [| exact H0].
    intros A HA. exact (okV_ren L A id shift HA).
  - exact (okC_subst L B _ _ (okS_instC L B' o) (H H0)).
  - pose proof (H H1) as HP. apply Bool.andb_true_iff in HP as [? ?]. apply H0. auto.
Qed.

Lemma closed_pl M B : [] ⊢L_c M : B -> plC B = true.
Proof. intros H. exact (proj2 typed_pl _ _ _ _ H (Forall_nil _)). Qed.

(* ---------- (A), (B), and the boundary ---------- *)

Lemma up_typed P B : plC B = true -> [] ∣ [] ⊢L_OSum_c P : B -> [] ∣ [] ⊢L_OSum_c up B P : trC B.
Proof. intros Hb HP. exact (proj2 adapters_typed B Source Target _ _ _ Hb HP). Qed.

Lemma down_typed P B : plC B = true -> [] ∣ [] ⊢L_OSum_c P : trC B -> [] ∣ [] ⊢L_OSum_c down B P : B.
Proof. intros Hb HP. exact (proj2 adapters_typed B Target Source _ _ _ Hb HP). Qed.

Lemma wrapped_up M B : [] ⊢L_c M : B -> ctx_equiv L_OSum [] (Wc B (trc M)) (up B M) (trC B).
Proof.
  intros HM. pose proof (closed_pl _ _ HM) as Hb.
  destruct (proj2 tr_rel _ _ _ _ HM) as [n Hn].
  destruct (proj2 (adgen [] 0) B Hb Target Source Target Target [] [] n (trc M) M
              ltac:(intros [? ?]; discriminate) ltac:(intros [? ?]; discriminate) Hn) as [n' H].
  rewrite (proj2 adapt_wrapper), (proj2 mode_TT) in H.
  eapply adequacy; [| | exact H].
  - apply (proj2 W_typed). exact (proj2 tr_typed _ _ _ _ HM).
  - apply up_typed; [exact Hb | exact (proj2 typed_L_OSum _ _ _ _ HM)].
Qed.

Lemma down_up P B : plC B = true -> [] ∣ [] ⊢L_OSum_c P : B -> ctx_equiv L_OSum [] (down B (up B P)) P B.
Proof.
  intros Hb HP. destruct (proj2 (rel_refl L_OSum) _ _ _ _ HP eq_refl) as [n Hn].
  destruct (proj2 (adr [] 0) B Hb Source Target [] [] n P P Hn) as [n1 H1].
  destruct (proj2 (adr [] 0) B Hb Target Source [] [] n1 (up B P) P H1) as [n2 H2].
  eapply adequacy; [| exact HP | exact H2].
  apply down_typed; [exact Hb | apply up_typed; assumption].
Qed.

Lemma boundary_adapt from to B P : plC B = true -> [] ∣ [] ⊢L_OSum_c P : viewC from B ->
  ctx_equiv L_OSum [] (cplug (boundary_context from to B) P) (adaptC from to B P) (viewC to B).
Proof.
  intros Hb HP. destruct (proj2 (rel_refl L_OSum) _ _ _ _ HP eq_refl) as [n Hn].
  rewrite <- (proj2 (mode_same_view from)) in Hn.
  destruct (proj2 (adgen [] 0) B Hb from from to to [] [] (S n) (Force (VThunk P)) P
              (ok_diag from) (ok_diag to) (R_BForce _ _ _ _ _ _ _ _ Hn)) as [n' H].
  rewrite (proj2 (mode_same_view to)) in H.
  eapply adequacy; [| | eapply R_BLam'; [exact H |]].
  - exact (proj1 (plug_typed _ _ _ _ HP) _ _ _ (boundary_typed from to [] B Hb)).
  - exact (proj2 adapters_typed B from to _ _ _ Hb HP).
  - unfold vsubst1. rewrite (proj2 adapt_nat). reflexivity.
Qed.

Lemma adapt_cong from to B X Y : plC B = true ->
  ctx_equiv L_OSum [] X Y (viewC from B) -> ctx_equiv L_OSum [] (adaptC from to B X) (adaptC from to B Y) (viewC to B).
Proof.
  intros Hb H. pose proof H as (HX & HY & _).
  eapply ctx_equiv_trans; [apply ctx_equiv_sym, boundary_adapt; assumption |].
  eapply ctx_equiv_trans; [eapply ctx_equiv_cong; [exact H | apply boundary_typed, Hb] |].
  apply boundary_adapt; assumption.
Qed.

(* ---------- The theorem ---------- *)

Theorem wrapped_iff_literal M N B :
  [] ⊢L_c M : B -> [] ⊢L_c N : B ->
  (ctx_equiv L_OSum [] (Wc B (trc M)) (Wc B (trc N)) (trC B) <-> ctx_equiv L_OSum [] M N B).
Proof.
  intros HM HN. pose proof (closed_pl _ _ HM) as Hb.
  pose proof (proj2 typed_L_OSum _ _ _ _ HM) as HM'. pose proof (proj2 typed_L_OSum _ _ _ _ HN) as HN'.
  split; intros H.
  - eapply ctx_equiv_trans; [apply ctx_equiv_sym, down_up; assumption |].
    eapply ctx_equiv_trans; [apply (adapt_cong Target Source B (up B M) (Wc B (trc M)) Hb), ctx_equiv_sym, wrapped_up, HM |].
    eapply ctx_equiv_trans; [apply (adapt_cong Target Source B (Wc B (trc M)) (Wc B (trc N)) Hb), H |].
    eapply ctx_equiv_trans; [apply (adapt_cong Target Source B (Wc B (trc N)) (up B N) Hb), wrapped_up, HN |].
    apply down_up; assumption.
  - eapply ctx_equiv_trans; [apply wrapped_up, HM |].
    eapply ctx_equiv_trans; [apply (adapt_cong Source Target B M N Hb), H |].
    apply ctx_equiv_sym, wrapped_up, HN.
Qed.
