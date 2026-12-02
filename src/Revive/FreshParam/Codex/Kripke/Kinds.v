(* The logical argument of PL universal elimination is well formed. At its
   declared kind it gives a meaning respecting kind-level equality. At every
   other kind its interpretation agrees with the default. This accounts for
   conversion in untyped formula contexts during logical substitution. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Kripke Require Export Reindex.
Import ListNotations.

Section kinds.
Context {F : frame} (I : basis F) (J : reindexing I).
Local Notation car := (@carrier F).
Local Notation equivalent := (@same F).
Definition identity_sub := Sub var_vty var_cty var_vl var_ltm.
Lemma regular_eval e η γ δ t : regular δ -> equivalent t (denote I η γ δ e t) (denote I η γ δ e t).
Proof.
  intro H. pose proof (substitution_semantics I e identity_sub (Env I η γ δ) (Env I η γ δ)) as C.
  assert (comparison I identity_sub (Env I η γ δ) (Env I η γ δ)) as E.
  { apply (variable_comparison I J). split; [split; [apply ident|intro; apply var_program,J]|].
    intro i. exists i. split; [reflexivity|apply aligned_refl,H]. }
  specialize (C E t). unfold act,identity_sub in C; cbn [stv stc sx sl eval] in C. now rewrite instId'_ltm in C.
Qed.
Lemma regular_add t (x : car t) δ : equivalent t x x -> regular δ -> regular (add_logical t x δ).
Proof. intros Hx Hδ [|i]; [exact Hx|exact (Hδ i)]. Qed.
Lemma transport_other t s (x : car t) : t <> s -> transport t s x = default s.
Proof. intros H. unfold transport; destruct (lsk_eq_dec t s); congruence. Qed.
Definition sorted Δ (δ : @logical_env F) := forall i τ, nth_error Δ i = Some τ -> kinds δ i = sk τ.
Lemma sorted_add τ (x : car (sk τ)) Δ δ : sorted Δ δ -> sorted (τ :: Δ) (add_logical _ x δ).
Proof. intros H [|i] υ E; [injection E as <-; reflexivity|eapply H,E]. Qed.
Lemma sorted_shift a b Δ δ : sorted Δ δ -> sorted (map (ren_lty a b) Δ) δ.
Proof. intros H i τ E. rewrite nth_error_map in E. destruct (nth_error Δ i) as [υ|] eqn:Hi; try discriminate.
  injection E as <-. rewrite sk_ren. apply H,Hi. Qed.

Lemma wrong_kind Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ -> forall η γ δ t,
  sorted Δ δ -> regular δ -> sk τ <> t ->
  equivalent t (denote I η γ δ e t) (default t).
Proof.
  induction 1; intros η γ δ t Hs Hd Hne; cbn [denote];
    try solve [destruct t; first [exfalso; apply Hne; reflexivity|apply same_default]].
  - rewrite transport_other; [apply same_default|]. change (kinds δ i <> t). now rewrite (Hs _ _ H).
  - destruct t; try apply same_default. intros x. apply IHltyped; auto. cbn in Hne. congruence.
  - exact (IHltyped η γ δ (KArrV t) Hs Hd ltac:(cbn; congruence) (meaning I η γ V)).
  - destruct t as [|t|a b]; try apply same_default. destruct (lsk_eq_dec a (sk τ)) as [->|N]; [|apply same_default].
    intros x y Hxy. apply IHltyped; [apply sorted_add,Hs|apply regular_add;[eapply same_trans; [exact Hxy|apply same_sym,Hxy]|exact Hd]|].
    cbn in Hne. congruence.
  - rewrite (skof_typed _ _ _ _ H0 _ Hs).
    exact (IHltyped1 η γ δ (KArrL (sk τ) t) Hs Hd ltac:(cbn; congruence) _ _
        (regular_eval e' η γ δ (sk τ) Hd)).
Qed.
Lemma typed_transport Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ -> forall η γ δ t,
  sorted Δ δ -> regular δ -> equivalent t (denote I η γ δ e t) (transport (sk τ) t (denote I η γ δ e (sk τ))).
Proof.
  intros H η γ δ t Hs Hd. destruct (lsk_eq_dec (sk τ) t) as [<-|Hn].
  - rewrite transport_id. apply regular_eval,Hd.
  - rewrite transport_other by exact Hn. eapply wrong_kind; eassumption.
Qed.
End kinds.
Print Assumptions typed_transport.
