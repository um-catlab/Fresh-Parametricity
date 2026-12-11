(* Occurrences of names, one by one. After Slop's Codex/Logic/State/Occurrences.v.

   labelsC M lists the case names of M, one entry per occurrence, left to right.
   enumerate M renames the i-th occurrence to i: its case names are then the positions
   0, 1, …, so each occurrence is its own position. owner M i is the name at position i.
   Erasing with owner M gives M back, and erasing with any other map f gives a term of the
   same shape whose i-th occurrence is f i: paintC M f. So a copy-labelled term over M is
   paintC M f, for a map f from positions to copies. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO.Replay Require Import Follow Copies State Ticks.
Import ListNotations.

Fixpoint labelsV (V : vl) : list nat :=
  match V with
  | var_vl _ | VTru | VFls => []
  | VPair V W | VInj V W => labelsV V ++ labelsV W
  | VThunk M => labelsC M
  | VCase n => [n]
  end
with labelsC (M : cm) : list nat :=
  match M with
  | Force V | Halt V => labelsV V
  | Lam _ M | TLamV M | TAppV M _ | TLamC M | TAppC M _ | Fix _ M | New _ M => labelsC M
  | App M V => labelsC M ++ labelsV V
  | RecB V M N => labelsV V ++ labelsC M ++ labelsC N
  | RecProd V M => labelsV V ++ labelsC M
  | Err => []
  | RecOSum s V M N => labelsV s ++ labelsV V ++ labelsC M ++ labelsC N
  end.

Fixpoint numberV (i : nat) (V : vl) : vl :=
  match V with
  | var_vl x => var_vl x
  | VTru => VTru
  | VFls => VFls
  | VPair V W => VPair (numberV i V) (numberV (i + length (labelsV V)) W)
  | VInj V W => VInj (numberV i V) (numberV (i + length (labelsV V)) W)
  | VThunk M => VThunk (numberC i M)
  | VCase _ => VCase i
  end
with numberC (i : nat) (M : cm) : cm :=
  match M with
  | Force V => Force (numberV i V)
  | Lam A M => Lam A (numberC i M)
  | App M V => App (numberC i M) (numberV (i + length (labelsC M)) V)
  | TLamV M => TLamV (numberC i M)
  | TAppV M A => TAppV (numberC i M) A
  | TLamC M => TLamC (numberC i M)
  | TAppC M B => TAppC (numberC i M) B
  | RecB V M N =>
      let j := i + length (labelsV V) in
      RecB (numberV i V) (numberC j M) (numberC (j + length (labelsC M)) N)
  | RecProd V M => RecProd (numberV i V) (numberC (i + length (labelsV V)) M)
  | Halt V => Halt (numberV i V)
  | Err => Err
  | Fix B M => Fix B (numberC i M)
  | New A M => New A (numberC i M)
  | RecOSum s V M N =>
      let j := i + length (labelsV s) in
      let k := j + length (labelsV V) in
      RecOSum (numberV i s) (numberV j V) (numberC k M) (numberC (k + length (labelsC M)) N)
  end.

Definition enumerate (M : cm) : cm := numberC 0 M.
Definition owner (M : cm) (i : nat) : nat := nth i (labelsC M) 0.
Definition width (M : cm) : nat := length (labelsC M).
Definition paintC (M : cm) (f : nat -> nat) : cm := mapC f (enumerate M).

(* ---------- Labels ---------- *)

Lemma labels_map f :
  (forall V, labelsV (mapV f V) = map f (labelsV V)) /\
  (forall M, labelsC (mapC f M) = map f (labelsC M)).
Proof.
  apply vl_cm_ind_e; intros; cbn [labelsV labelsC mapV mapC map]; rewrite ?map_app; congruence.
Qed.

Lemma number_map f :
  (forall V i, numberV i (mapV f V) = numberV i V) /\
  (forall M i, numberC i (mapC f M) = numberC i M).
Proof.
  apply vl_cm_ind_e; intros; cbn [numberV numberC mapV mapC];
    rewrite ?(proj1 (labels_map f)), ?(proj2 (labels_map f)), ?length_map; f_equal; auto.
Qed.

Lemma labels_number :
  (forall V i, labelsV (numberV i V) = seq i (length (labelsV V))) /\
  (forall M i, labelsC (numberC i M) = seq i (length (labelsC M))).
Proof.
  apply vl_cm_ind_e; intros; cbn [labelsV labelsC numberV numberC length];
    rewrite ?length_app, ?seq_app, ?Nat.add_assoc;
    repeat match goal with H : forall i, _ = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

Lemma labels_enumerate M : labelsC (enumerate M) = seq 0 (width M).
Proof. apply (proj2 labels_number). Qed.

(* ---------- Erasing with the owner gives the term back ---------- *)

Definition agrees (f : nat -> nat) (i : nat) (xs : list nat) : Prop :=
  forall j p, nth_error xs j = Some p -> f (i + j) = p.

Lemma agrees_left f i x y : agrees f i (x ++ y) -> agrees f i x.
Proof. intros H j p E. apply H. rewrite nth_error_app1; [exact E | apply nth_error_Some; congruence]. Qed.

Lemma agrees_right f i x y : agrees f i (x ++ y) -> agrees f (i + length x) y.
Proof.
  intros H j p E. rewrite <- Nat.add_assoc. apply H. rewrite nth_error_app2 by lia.
  replace (length x + j - length x) with j by lia. exact E.
Qed.

Lemma recover f :
  (forall V i, agrees f i (labelsV V) -> mapV f (numberV i V) = V) /\
  (forall M i, agrees f i (labelsC M) -> mapC f (numberC i M) = M).
Proof.
  apply vl_cm_ind_e; intros; cbn [labelsV labelsC numberV numberC mapV mapC] in *; f_equal;
    eauto 7 using agrees_left, agrees_right.
  match goal with H : agrees f ?i [_] |- _ => specialize (H 0 _ eq_refl); rewrite Nat.add_0_r in H; exact H end.
Qed.

Lemma paintC_owner M : paintC M (owner M) = M.
Proof. apply (proj2 (recover _)). intros j p E. apply nth_error_nth. exact E. Qed.

(* ---------- Composing erasures ---------- *)

Lemma map_compose f g :
  (forall V, mapV g (mapV f V) = mapV (fun i => g (f i)) V) /\
  (forall M, mapC g (mapC f M) = mapC (fun i => g (f i)) M).
Proof. apply vl_cm_ind_e; intros; cbn [mapV mapC]; f_equal; auto. Qed.

Definition same_on (f g : nat -> nat) (xs : list nat) : Prop := forall i, In i xs -> f i = g i.

Lemma same_on_left f g x y : same_on f g (x ++ y) -> same_on f g x.
Proof. intros H i I. apply H, in_or_app. auto. Qed.

Lemma same_on_right f g x y : same_on f g (x ++ y) -> same_on f g y.
Proof. intros H i I. apply H, in_or_app. auto. Qed.

Lemma map_on f g :
  (forall V, same_on f g (labelsV V) -> mapV f V = mapV g V) /\
  (forall M, same_on f g (labelsC M) -> mapC f M = mapC g M).
Proof.
  apply vl_cm_ind_e; intros; cbn [labelsV labelsC mapV mapC] in *; f_equal;
    eauto 7 using same_on_left, same_on_right.
  apply H. left. reflexivity.
Qed.

Lemma paintC_map M f g : mapC g (paintC M f) = paintC M (fun i => g (f i)).
Proof. apply (proj2 (map_compose _ _)). Qed.

Lemma recolor f M g : paintC (mapC f M) g = paintC M g.
Proof. unfold paintC, enumerate. rewrite (proj2 (number_map _)). reflexivity. Qed.

(* a term of the same shape as M is a painting of M *)
Lemma recover_shape f X M : mapC f X = M -> paintC M (owner X) = X.
Proof. intros <-. rewrite recolor. apply paintC_owner. Qed.

Lemma owner_map f M j : j < width M -> owner (mapC f M) j = f (owner M j).
Proof.
  intros H. unfold owner. rewrite (proj2 (labels_map f)).
  rewrite (nth_indep _ 0 (f 0)) by (rewrite length_map; exact H). apply map_nth.
Qed.

Lemma width_map f M : width (mapC f M) = width M.
Proof. unfold width. rewrite (proj2 (labels_map f)), length_map. reflexivity. Qed.

Lemma owner_enumerate M j : j < width M -> owner (enumerate M) j = j.
Proof. intros H. unfold owner. rewrite labels_enumerate, seq_nth by exact H. reflexivity. Qed.

Lemma width_enumerate M : width (enumerate M) = width M.
Proof. unfold width at 1. rewrite labels_enumerate, length_seq. reflexivity. Qed.

Lemma paintC_ext M f g : (forall j, j < width M -> f j = g j) -> paintC M f = paintC M g.
Proof.
  intros H. apply (proj2 (map_on _ _)). unfold enumerate. rewrite (proj2 labels_number).
  intros j I. apply in_seq in I. apply H. unfold width. lia.
Qed.

(* ---------- Labels bound the copies ---------- *)

Lemma below_labels n :
  (forall V, belowV n V <-> Forall (fun k => k < n) (labelsV V)) /\
  (forall M, belowC n M <-> Forall (fun k => k < n) (labelsC M)).
Proof.
  apply vl_cm_ind_e; intros; cbn [belowV belowC labelsV labelsC] in *; rewrite ?Forall_app;
    repeat match goal with H : _ <-> _ |- _ => rewrite H; clear H end;
    try (split; intros; auto; fail); try tauto.
  split; intros H; [constructor; auto | inversion H; assumption].
Qed.

Lemma owner_below n M j : belowC n M -> j < width M -> owner M j < n.
Proof.
  intros HB Hj. apply (proj2 (below_labels n)) in HB. rewrite Forall_forall in HB.
  apply HB, nth_In, Hj.
Qed.

Lemma enumerate_below M : belowC (width M) (enumerate M).
Proof.
  apply (proj2 (below_labels _)). rewrite labels_enumerate, Forall_forall.
  intros x Hx. apply in_seq in Hx. lia.
Qed.

(* a map that sends the labels of M below n *)
Lemma map_into n f M : (forall i, In i (labelsC M) -> f i < n) -> belowC n (mapC f M).
Proof.
  intros H. apply (proj2 (below_labels n)). rewrite (proj2 (labels_map f)), Forall_forall.
  intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). auto.
Qed.

(* ---------- Native stacks ---------- *)

Fixpoint labelsH (H : list nframe) : list nat :=
  match H with [] => [] | FApp V :: H => labelsV V ++ labelsH H | _ :: H => labelsH H end.

Lemma labels_nplug H M : labelsC (nplug H M) = labelsC M ++ labelsH H.
Proof.
  revert M. induction H as [|[V|A|B] H IH]; intros M; cbn [nplug labelsH];
    [rewrite app_nil_r; reflexivity | ..]; rewrite IH; cbn [labelsC]; rewrite ?app_assoc; reflexivity.
Qed.

Lemma mapH_on f g H : same_on f g (labelsH H) -> mapH f H = mapH g H.
Proof.
  induction H as [|[V|A|B] H IH]; cbn [labelsH mapH map]; intros E; [reflexivity | ..];
    unfold mapH in IH.
  - f_equal; [f_equal; apply (proj1 (map_on f g)); eapply same_on_left; exact E |].
    apply IH. eapply same_on_right. exact E.
  - f_equal. apply IH, E.
  - f_equal. apply IH, E.
Qed.

Lemma mapH_compose f g H : mapH g (mapH f H) = mapH (fun i => g (f i)) H.
Proof.
  induction H as [|[V|A|B] H IH]; cbn [mapH map]; [reflexivity | ..]; unfold mapH in IH; rewrite IH;
    rewrite ?(proj1 (map_compose f g)); reflexivity.
Qed.

(* a term over an erased stack is the erasure of a term over a stack *)
Lemma map_nplug_inv f X H R : mapC f X = nplug H R ->
  exists Hx Rx, X = nplug Hx Rx /\ mapH f Hx = H /\ mapC f Rx = R.
Proof.
  revert X R. induction H as [|[V|A|B] H IH]; intros X R E; cbn [nplug] in E.
  - exists [], X. auto.
  - destruct (IH X (App R V) E) as (Hx & Rx & -> & EH & ER).
    destruct Rx; cbn in ER; try discriminate. inversion ER; subst.
    exists (FApp v :: Hx), Rx. split; [reflexivity | split; reflexivity].
  - destruct (IH X (TAppV R A) E) as (Hx & Rx & -> & EH & ER).
    destruct Rx; cbn in ER; try discriminate. inversion ER; subst.
    exists (FAppV A :: Hx), Rx. split; [reflexivity | split; reflexivity].
  - destruct (IH X (TAppC R B) E) as (Hx & Rx & -> & EH & ER).
    destruct Rx; cbn in ER; try discriminate. inversion ER; subst.
    exists (FAppC B :: Hx), Rx. split; [reflexivity | split; reflexivity].
Qed.
