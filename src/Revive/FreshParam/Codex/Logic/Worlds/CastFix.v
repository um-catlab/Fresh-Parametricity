(* Finite unfoldings preserve the exact count of dynamic case inspections.
   A stuttering step of a zero approximant is silent. In particular finite
   approximations remain adequate even at a fixed cast index. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Logic.Worlds Require Export CastDepth.
Import ListNotations.

Lemma approximation_cost b m p : comp_ap b m p -> cast_cost m = cast_cost p.
Proof. induction 1; cbn; auto. destruct n; reflexivity. Qed.

Lemma cast_backward x y : comp_ap 0 x y -> forall s h y', step s y h y' -> cast_cost y <> 0 ->
 exists x', step s x h x' /\ comp_ap 0 x' y'.
Proof.
  induction 1; intros L K tgt E Hcast; cbn in Hcast; try contradiction;
    try (destruct n; cbn in Hcast; contradiction).
  all: inversion E; subst; cbn in Hcast; try contradiction; peel_reverse.
  all: try solve [eexists; split; [constructor; eauto|apply ap_beta; assumption]].
  all: try solve [eexists; split; [constructor; eauto|assumption]].
  all: match goal with IH : forall _ _ _, step _ ?u _ _ -> _,
                EX : step ?s ?u ?h ?u' |- _ =>
       destruct (IH s h u' EX Hcast) as (p & J & Hrel);
       eexists; split; [constructor; exact J|constructor; assumption] end.
Qed.
Lemma approximate_fwd L m c J q : path L m c J q -> exists b, forall m',
  comp_ap b m m' -> exists q', path L m' c J q' /\ comp_ap 0 q q'.
Proof.
  induction 1; [exists 0; intros; eexists; split; [constructor|eassumption]|].
  destruct IHpath as (b & IH). exists (S b). intros m' A.
  destruct (match_step_fwd _ _ _ _ H b m' A) as (p & J' & Hp).
  destruct (IH p Hp) as (q & Hq & F). exists q. split; [|exact F].
  rewrite (approximation_cost _ _ _ A). econstructor; eassumption.
Qed.
Lemma approximate_bwd L m' c J q' : path L m' c J q' -> forall m,
  comp_ap 0 m m' -> exists q, path L m c J q /\ comp_ap 0 q q'.
Proof.
  induction 1; intros x A; [exists x; split; [constructor|exact A]|].
  destruct (Nat.eq_dec (cast_cost M) 0) as [Hz|Hz].
  - destruct (match_step_bwd _ _ A _ _ _ H) as (p & [E|[-> ->]] & B).
    + destruct (IHpath p B) as (q & Hq & Hr). exists q. split; [|exact Hr].
      rewrite <- (approximation_cost _ _ _ A). econstructor; eassumption.
    + rewrite Hz; cbn; apply IHpath,B.
  - destruct (cast_backward _ _ A _ _ _ H Hz) as (p & E & B).
    destruct (IHpath _ B) as (q & Hq & Hr). exists q. split; [|exact Hr].
    rewrite <- (approximation_cost _ _ _ A). econstructor; eassumption.
Qed.

Definition selected o := match o with yes => boolean true | no => boolean false | Replay.error => Approximants.error end.
Lemma obs_final o : observation o = final (selected o).
Proof. destruct o; reflexivity. Qed.
Theorem fix_at_cost L B M (f : cm -> cm) c o : compatible f ->
 at_cost L (f (Fix B M)) c o <-> exists n, at_cost L (f (approximate n B M)) c o.
Proof.
  intros Hf; split.
  - intros [K H]. destruct (approximate_fwd _ _ _ _ _ H) as [b Hrun].
    destruct (Hrun _ (Hf _ _ _ (A_approx b B b M M (Nat.le_refl _) (proj2 (ap_refl _) _)))) as (q & EQ & Q).
    rewrite obs_final in Q. rewrite (final_fwd _ _ Q) in EQ. exists b,K. rewrite obs_final. exact EQ.
  - intros (b & K & H). destruct (approximate_bwd _ _ _ _ _ H _ (Hf _ _ _ (A_approx 0 B b M M (Nat.le_0_l _) (proj2 (ap_refl _) _)))) as (q & EQ & Q).
    rewrite obs_final in Q. rewrite (final_bwd _ _ Q) in EQ. exists K. rewrite obs_final. exact EQ.
Qed.
Lemma strict_compatible s : Forall strict s -> compatible (execute s).
Proof.
 induction 1 as [|k s Hk Hs IH]; [intros b m n H;exact H|].
 intros b m n H; cbn. apply IH. destruct k; cbn in Hk; try contradiction; constructor; auto; apply (proj1 (ap_refl _)).
Qed.
Print Assumptions fix_at_cost.
