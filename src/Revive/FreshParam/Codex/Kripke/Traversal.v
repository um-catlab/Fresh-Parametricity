(* A single substitution lemma for all four binding sorts. An environment
   comparison records the interpretations of variables and their agreement
   after each possible binder extension. These conditions are on program
   types, program values, logical variables and admissibility. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Kripke Require Export Predicates.

Record substitution := Sub {
  stv : nat -> vty; stc : nat -> cty; sx : nat -> vl; sl : nat -> ltm
}.
Definition under_x s := Sub (up_vl_vty (stv s)) (up_vl_cty (stc s)) (up_vl_vl (sx s)) (up_vl_ltm (sl s)).
Definition under_l s := Sub (up_ltm_vty (stv s)) (up_ltm_cty (stc s)) (up_ltm_vl (sx s)) (up_ltm_ltm (sl s)).
Definition under_V s := Sub (up_vty_vty (stv s)) (up_vty_cty (stc s)) (up_vty_vl (sx s)) (up_vty_ltm (sl s)).
Definition under_C s := Sub (up_cty_vty (stv s)) (up_cty_cty (stc s)) (up_cty_vl (sx s)) (up_cty_ltm (sl s)).
Definition act s := subst_ltm (stv s) (stc s) (sx s) (sl s).

Section movement.
Context {F : frame} (I : basis F).
Local Notation car := (@carrier F).
Local Notation equivalent := (@same F).
Record environment := Env { types : valuation I; vals : nat -> vl; logs : @logical_env F }.
Definition at_value z v := Env (types z) (scons v (vals z)) (logs z).
Definition at_logical z t x := Env (types z) (vals z) (add_logical t x (logs z)).
Definition at_V z P := Env (add_value I P (types z)) (vals z) (logs z).
Definition at_C z P := Env (add_comp I P (types z)) (vals z) (logs z).
Definition eval z := denote I (types z) (vals z) (logs z).

Lemma same_default t : equivalent t (default t) (default t).
Proof. induction t; cbn; intros; auto; reflexivity. Qed.
Lemma same_sym t : forall x y, equivalent t x y -> equivalent t y x.
Proof.
  induction t; cbn; intros x y H.
  - intros w; symmetry; apply H.
  - intros v; apply IHt,H.
  - intros a b Hab; apply IHt2,H,IHt1,Hab.
Qed.
Lemma same_trans t : forall x y z, equivalent t x y -> equivalent t y z -> equivalent t x z.
Proof.
  induction t; cbn; intros x y z H K.
  - intros w; transitivity (y w); auto.
  - intros v; eapply IHt; [apply H|apply K].
  - intros a b Hab. eapply IHt2; [apply H,Hab|apply K].
    eapply IHt1; [apply same_sym,Hab|exact Hab].
Qed.
Lemma same_transport t s (x y : car t) : equivalent t x y ->
  equivalent s (transport t s x) (transport t s y).
Proof. unfold transport. destruct (lsk_eq_dec t s) as [->|H]; [auto|intro; apply same_default]. Qed.

Definition agrees_types s l r := forall A x y w,
  vequal I (types l) (subst_vty (stv s) (stc s) A) x y w <-> vequal I (types r) A x y w.
Definition agrees_adm s l r := forall B B' (P Q : vl -> vl -> truth F),
  (forall x y w, P x y w <-> Q x y w) -> forall w,
  admissible I (types l) (subst_cty (stv s) (stc s) B) (subst_cty (stv s) (stc s) B') P w <->
  admissible I (types r) B B' Q w.
CoInductive comparison (s : substitution) (l r : environment) : Prop := Compare {
  comparison_kind : forall i, skof (kinds (logs l)) (sl s i) = kinds (logs r) i;
  comparison_log : forall i t, equivalent t (eval l (sl s i) t) (eval r (var_ltm i) t);
  comparison_value : forall V, meaning I (types l) (vals l) (subst_vl (stv s) (stc s) (sx s) V) = meaning I (types r) (vals r) V;
  comparison_type : agrees_types s l r;
  comparison_adm : agrees_adm s l r;
  comparison_x : forall x, comparison (under_x s) (at_value l x) (at_value r x);
  comparison_l : forall t x y, equivalent t x y -> comparison (under_l s) (at_logical l t x) (at_logical r t y);
  comparison_V : forall P, comparison (under_V s) (at_V l P) (at_V r P);
  comparison_C : forall P, comparison (under_C s) (at_C l P) (at_C r P)
}.
Lemma moved_logical s l r : agrees_types s l r -> forall τ w t x y,
  respects I (subst_lty (stv s) (stc s) τ) (types l) w t x y <-> respects I τ (types r) w t x y.
Proof.
  intro E. induction τ; intros w t x y; destruct t; cbn; try tauto.
  - split; intros H u Hu a b Hab; apply IHτ; apply H; try exact Hu; apply E,Hab.
  - split; intros H u Hu a b Hab; apply IHτ2; apply H; try exact Hu; apply IHτ1,Hab.
Qed.
Lemma moved_kind e s l r : comparison s l r ->
  skof (kinds (logs l)) (act s e) = skof (kinds (logs r)) e.
Proof. intros H. unfold act. rewrite skof_subst. apply skof_ext. exact (comparison_kind _ _ _ H). Qed.

Theorem substitution_semantics e : forall s l r, comparison s l r ->
  forall t, equivalent t (eval l (act s e) t) (eval r e t).
Proof.
  induction e as [i|A e IHe|e IHe V|τ e IHe|e1 IHe1 e2 IHe2|A V W|e1 IHe1 e2 IHe2|A e IHe|τ e IHe|e IHe|e IHe|B C e IHe]; intros s l r H t; cbn [act subst_ltm eval denote].
  - apply (comparison_log _ _ _ H).
  - destruct t; try apply same_default. intros x. exact (IHe _ _ _ (comparison_x _ _ _ H x) t).
  - rewrite (comparison_value _ _ _ H). apply (IHe _ _ _ H (KArrV t)).
  - destruct t as [|t|t u]; try apply same_default. rewrite sk_subst.
    destruct (lsk_eq_dec t (sk τ)); [|apply same_default].
    intros a b Hab. exact (IHe _ _ _ (comparison_l _ _ _ H t a b Hab) u).
  - rewrite (moved_kind e2 _ _ _ H). apply (IHe1 _ _ _ H (KArrL _ t)),(IHe2 _ _ _ H).
  - destruct t; try apply same_default. cbn. rewrite !(comparison_value _ _ _ H). apply (comparison_type _ _ _ H).
  - destruct t; try apply same_default. cbn. intros w. split; intros Himp u Hu Hp;
      apply (IHe2 _ _ _ H KProp u), Himp; try exact Hu; apply (IHe1 _ _ _ H KProp u),Hp.
  - destruct t; try apply same_default. cbn. intros w. split; intros Hφ u Hu x Hx;
      apply (IHe _ _ _ (comparison_x _ _ _ H x) KProp u),Hφ; try exact Hu; apply (comparison_type _ _ _ H),Hx.
  - destruct t; try apply same_default. cbn. intros w. split; intros Hφ u Hu [k x] [Ek [Hk Hx]]; cbn in *;
      apply (IHe _ _ _ (comparison_l _ _ _ H k x x Hk) KProp u), (Hφ u Hu (existT _ k x));
      unfold good_logical; cbn; rewrite ?sk_subst in *; split; try exact Ek; split; try exact Hk.
    all: apply (moved_logical _ _ _ (comparison_type _ _ _ H)),Hx.
  - destruct t; try apply same_default. cbn. intros w. split; intros Hφ u Hu P _;
      apply (IHe _ _ _ (comparison_V _ _ _ H P) KProp u), Hφ; auto.
  - destruct t; try apply same_default. cbn. intros w. split; intros Hφ u Hu P _;
      apply (IHe _ _ _ (comparison_C _ _ _ H P) KProp u), Hφ; auto.
  - destruct t; try apply same_default. cbn. intros w.
    apply (comparison_adm _ _ _ H). intros x y u. exact (IHe _ _ _ H (KArrV (KArrV KProp)) x y u).
Qed.
End movement.
Print Assumptions substitution_semantics.
