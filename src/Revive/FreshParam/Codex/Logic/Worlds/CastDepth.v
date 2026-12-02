(* Guard access to a saved payload relation exactly at the elimination of a
   dynamic injection. Source reductions, fresh allocation and ordinary target
   administrative reductions are silent. Bounded observability uses the same
   cost on both sides, so transitivity is available at each depth. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam.Codex.Logic.Worlds Require Export Testing Staging.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
Import ListNotations.

Fixpoint cast_cost (M : cm) :=
  match M with
  | App m _ | TAppV m _ | TAppC m _ => cast_cost m
  | RecOSum _ _ _ _ => 1
  | _ => 0
  end.
Inductive path : list vty -> cm -> nat -> list vty -> cm -> Prop :=
| path_done L M : path L M 0 L M
| path_more L M J N c K O : step L M J N -> path J N c K O -> path L M (cast_cost M + c) K O.

Lemma forget_cost L M c K N : path L M c K N -> steps L M K N.
Proof. induction 1; eauto using steps. Qed.
Lemma measure L M K N : steps L M K N -> exists c, path L M c K N.
Proof. induction 1; [exists 0; constructor|]. destruct IHsteps as [c HR]. eexists; econstructor; eassumption. Qed.

Definition at_cost L M c o := exists K, path L M c K (observation o).
Definition compare depth L M K N :=
  forall c, c < depth -> forall o, at_cost L M c o <-> at_cost K N c o.

Lemma zero L M K N : compare 0 L M K N.
Proof. intros c H; lia. Qed.
Lemma weaken_depth i j L M K N : i <= j -> compare j L M K N -> compare i L M K N.
Proof. intros H Hc c Hlt o. apply Hc; lia. Qed.
Lemma compare_refl i L M : compare i L M L M.
Proof. intros c _ o; reflexivity. Qed.
Lemma compare_sym i L M K N : compare i L M K N -> compare i K N L M.
Proof. intros H c Hc o; symmetry; apply H,Hc. Qed.
Lemma compare_trans i L M K N J O : compare i L M K N -> compare i K N J O -> compare i L M J O.
Proof. intros H H' c Hc o. rewrite (H _ Hc o), (H' _ Hc o); reflexivity. Qed.
Theorem depth_adequate L M K N : (forall i, compare i L M K N) -> agree_observations L M K N.
Proof.
  intros H o. split; intros (J & E); destruct (measure _ _ _ _ E) as [c Hc].
  - destruct (proj1 (H (S c) c ltac:(lia) o) (ex_intro _ J Hc)) as [T Hp]. exists T; eapply forget_cost; eassumption.
  - destruct (proj2 (H (S c) c ltac:(lia) o) (ex_intro _ J Hc)) as [T Hp]. exists T; eapply forget_cost; eassumption.
Qed.
Lemma cost_after_step L M J N : step L M J N -> forall c o, at_cost L M c o <->
  exists d, c = cast_cost M + d /\ at_cost J N d o.
Proof.
  intros HS c o; split.
  - intros [K Hp]; inversion Hp; subst.
    + destruct o; inversion HS.
    + match goal with Hs : step _ _ _ _, Ht : step _ _ _ _ |- _ =>
        destruct (step_det _ _ _ _ Hs _ _ Ht) as [-> ->] end.
      eexists; split; [reflexivity|eexists; eassumption].
  - intros (d & -> & K & H). exists K; econstructor; eassumption.
Qed.
Lemma after_silent L M J N : step L M J N -> cast_cost M = 0 -> forall c o,
  at_cost L M c o <-> at_cost J N c o.
Proof. intros H Z c o. rewrite (cost_after_step _ _ _ _ H), Z; cbn. split; [intros (d & -> & HR); exact HR|eauto]. Qed.
Lemma guard i L M J M' K N K' N' :
  step L M J M' -> step K N K' N' -> cast_cost M = 1 -> cast_cost N = 1 ->
  compare i J M' K' N' -> compare (S i) L M K N.
Proof.
  intros HS HT Cs Ct H [|c] Hc o; rewrite (cost_after_step _ _ _ _ HS), (cost_after_step _ _ _ _ HT), Cs, Ct; cbn.
  - split; intros (d & E & _); discriminate.
  - split; intros (d & E & HR); injection E as <-; exists c; split; [reflexivity| |reflexivity|];
      apply (H c ltac:(lia) o); assumption.
Qed.
Lemma strict_cost s : Forall strict s -> forall M, cast_cost (execute s M) = cast_cost M.
Proof. induction 1; cbn; intros; [reflexivity|rewrite IHForall]. destruct x; contradiction || reflexivity. Qed.
Lemma under_strict L M c K N s : Forall strict s -> path L M c K N ->
  path L (execute s M) c K (execute s N).
Proof. intros H; induction 1; [constructor|]. rewrite <- (strict_cost s H M). econstructor; [eapply strict_step; eassumption|assumption]. Qed.
Lemma silent_prefix L M K N : path L M 0 K N -> forall c o, at_cost L M c o <-> at_cost K N c o.
Proof.
  intro H; remember 0 as d; induction H; intros; [reflexivity|].
  assert (Hz : cast_cost M = 0) by lia. assert (Hc : c = 0) by lia.
  rewrite (after_silent _ _ _ _ H Hz). now apply IHpath.
Qed.
Lemma atoms_cost f M : cast_cost (atomsC f M) = cast_cost M.
Proof. induction M; cbn; auto. Qed.
Lemma replay_cost f L M c L' M' : path L M c L' M' -> injective f -> forall K,
  future f L K -> exists K', path K (atomsC f M) c K' (atomsC f M') /\ future f L' K'.
Proof.
  induction 1; intros Hi K0 Hf; [exists K0; split; [constructor|assumption]|].
  destruct (replay_step _ _ _ _ _ H Hi K0 Hf) as (U & Hs & Hf').
  destruct (IHpath Hi U Hf') as (T & Hr & Hp).
  exists T. split; [rewrite <- (atoms_cost f M); econstructor; eassumption|assumption].
Qed.
Lemma reflect_cost f K N c K' N' : path K N c K' N' -> injective f -> forall L M,
  future f L K -> N = atomsC f M -> exists L' M',
    path L M c L' M' /\ N' = atomsC f M' /\ future f L' K'.
Proof.
  induction 1; intros Hinj T Q Hf ->; [exists T, Q; auto using path_done|].
  destruct (reflect_step _ _ _ _ _ _ Hinj Hf H) as (T' & Q' & Hs & Eq & Hf').
  destruct (IHpath Hinj T' Q' Hf' (eq_sym Eq)) as (T'' & Q'' & Hp & E & HH).
  exists T'',Q''. split; [rewrite atoms_cost; econstructor; eassumption|auto].
Qed.
Theorem compare_replay depth f L K M : injective f -> future f L K ->
  compare depth L M K (atomsC f M).
Proof.
  intros Hi HF c _ o. split; intros [T HP].
  - destruct (replay_cost _ _ _ _ _ _ HP Hi K HF) as (J & H & _).
    exists J. now rewrite atoms_observation in H.
  - destruct (reflect_cost _ _ _ _ _ _ HP Hi L M HF eq_refl) as (J & O & H & E & _).
    exists J. now rewrite (observation_reflects _ _ _ E) in H.
Qed.

Print Assumptions guard.
Print Assumptions depth_adequate.
