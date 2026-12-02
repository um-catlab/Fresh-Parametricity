(* A name can carry an arbitrary, world-dependent binary predicate. At
   depth n+1 its latest saved predicate lives on worlds of depth n. This is
   a well-founded construction in Rocq, with no recursive domain equation
   assumed. Dynamic elimination consumes precisely one inspection. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Export CastDepth.
Import ListNotations.

(* A history may contain allocations from just one run. New public cells
   carry a predicate and are matched by insertion, not by numeric equality. *)
Inductive history (D : Type) :=
| begin_world
| private_l (w : history D) (A : vty)
| private_r (w : history D) (B : vty)
| public (w : history D) (A B : vty) (d : D).
Arguments begin_world {D}.
Arguments private_l {D}.
Arguments private_r {D}.
Arguments public {D}.
Fixpoint left_heap {D} (w : history D) :=
 match w with begin_world => [] | private_l v A | public v A _ _ => left_heap v ++ [A]
 | private_r v _ => left_heap v end.
Fixpoint right_heap {D} (w : history D) :=
 match w with begin_world => [] | private_r v B | public v _ B _ => right_heap v ++ [B]
 | private_l v _ => right_heap v end.
Fixpoint map_history {D E} (f : D -> E) (w : history D) : history E :=
 match w with begin_world => begin_world | private_l v A => private_l (map_history f v) A
 | private_r v B => private_r (map_history f v) B
 | public v A B d => public (map_history f v) A B (f d) end.

Inductive later_world {D} (u : history D) : history D -> Prop :=
| future_now : later_world u u
| future_left w A : later_world u w -> later_world u (private_l w A)
| future_right w B : later_world u w -> later_world u (private_r w B)
| future_public w A B d : later_world u w -> later_world u (public w A B d).

Lemma future_trans {D} (x y z : history D) : later_world x y -> later_world y z -> later_world x z.
Proof. intros H E; induction E; eauto using later_world. Qed.
Lemma future_grows {D} (x y : history D) : later_world x y ->
  length (left_heap x) <= length (left_heap y) /\ length (right_heap x) <= length (right_heap y).
Proof. induction 1; cbn; rewrite ?length_app; cbn; lia. Qed.

Fixpoint cells {D} (w : history D) : list (nat * nat * D) :=
  match w with
  | begin_world => []
  | private_l v _ | private_r v _ => cells v
  | public v _ _ d => (length (left_heap v),length (right_heap v),d)::cells v
  end.
Definition linked {D} (w : history D) i j d := In (i,j,d) (cells w).
Lemma live {D} (w : history D) i j d : linked w i j d ->
  i < length (left_heap w) /\ j < length (right_heap w).
Proof.
  unfold linked; induction w; cbn; rewrite ?length_app; cbn; intros; try contradiction.
  - specialize (IHw H); lia.
  - specialize (IHw H); lia.
  - destruct H as [E|H]; [injection E as <- <- <-| specialize (IHw H)]; lia.
Qed.
Lemma unique_l {D} (w : history D) i j k R S : linked w i j R -> linked w i k S -> j = k /\ R = S.
Proof.
  induction w; cbn; intros H1 H2; [contradiction|apply IHw; assumption|apply IHw; assumption|].
  destruct H1 as [H1|H1],H2 as [H2|H2]; [split; congruence| | |apply IHw; assumption].
  - injection H1 as <- <- <-. pose proof (live _ _ _ _ H2); lia.
  - injection H2 as <- <- <-. pose proof (live _ _ _ _ H1); lia.
Qed.
Lemma unique_r {D} (w : history D) i j k R S : linked w i k R -> linked w j k S -> i = j.
Proof.
  induction w; cbn; intros H1 H2; [contradiction|apply IHw; assumption|apply IHw; assumption|].
  destruct H1 as [H1|H1],H2 as [H2|H2]; [congruence| | |apply IHw; assumption].
  - injection H1 as <- <- <-. pose proof (live _ _ _ _ H2); lia.
  - injection H2 as <- <- <-. pose proof (live _ _ _ _ H1); lia.
Qed.
Lemma future_link {D} (u v : history D) i j d : later_world u v -> linked u i j d -> linked v i j d.
Proof. induction 1; intros Hk; try solve [assumption | apply IHlater_world,Hk]. right; apply IHlater_world,Hk. Qed.
Lemma map_heaps {D E} (f : D->E) w : left_heap (map_history f w) = left_heap w /\ right_heap (map_history f w) = right_heap w.
Proof. induction w; cbn; intuition congruence. Qed.
Lemma map_link {D E} (f : D->E) w i j d : linked w i j d -> linked (map_history f w) i j (f d).
Proof.
  induction w; cbn; intros H; try (apply IHw; assumption); [contradiction|].
  destruct H as [H|H]; [left; injection H as <- <- <-; rewrite (proj1 (map_heaps _ _)),(proj2 (map_heaps _ _)); reflexivity|right; apply IHw,H].
Qed.
Lemma map_future {D E} (f : D->E) u v : later_world u v -> later_world (map_history f u) (map_history f v).
Proof. induction 1; cbn; constructor; assumption. Qed.

Fixpoint ticket n : Type :=
  match n with
  | 0 => unit
  | S k => (ticket k * (history (ticket k) -> vl -> vl -> Prop))%type
  end.
Definition hworld n := history (ticket n).
Definition restrict {k} (w : hworld (S k)) : hworld k := map_history fst w.
Definition varying (X : Type) := forall n, hworld n -> X -> X -> Prop.
Definition up {X} (R : varying X) := forall n (u v : hworld n) x y, later_world u v -> R n u x y -> R n v x y.
Definition down {X} (R : varying X) := forall n (w : hworld (S n)) x y, R (S n) w x y -> R n (restrict w) x y.

Fixpoint saved (R : varying vl) n : ticket n :=
  match n with 0=>tt | S k => (saved R k, R k) end.
Fixpoint describes (R : varying vl) n : ticket n -> Prop :=
  match n return ticket n -> Prop with
  | 0=> fun _ => True
  | S k => fun d => describes R k (fst d) /\ forall w x y, snd d w x y <-> R k w x y
  end.
Lemma saved_describes R n : describes R n (saved R n).
Proof. induction n; cbn; firstorder. Qed.
Definition keys (R : varying vl) : varying vl := fun n w x y =>
  exists i j d, x = VName i /\ y = VName j /\ linked w i j d /\ describes R n d.
Definition sums : varying vl := fun n w x y =>
  exists (R : varying vl) i j p q, x = VInj (VName i) p /\ y = VInj (VName j) q /\
  keys R n w (VName i) (VName j) /\ up R /\ down R /\
  match n as a return hworld a -> Prop with
  | 0 => fun _ => True
  | S a => fun v => R a (restrict v) p q
  end w.

Lemma key_new R n (w : hworld n) A B :
  keys R n (public w A B (saved R n)) (VName (length (left_heap w))) (VName (length (right_heap w))).
Proof. do 3 eexists. repeat split; try reflexivity; [left;reflexivity|apply saved_describes]. Qed.
Lemma keys_up R : up (keys R).
Proof. intros n u v x y E (i & j & d & -> & -> & Hl & H).
  exists i,j,d; repeat split; eauto using future_link. Qed.
Lemma keys_down R : down (keys R).
Proof. intros n u x y (i & j & d & -> & -> & Hl & H).
  exists i,j,(fst d); repeat split; [eapply map_link,Hl|apply H]. Qed.
Lemma sums_up : up sums.
Proof.
  intros n u v x y E (R & i & j & p & q & -> & -> & Hk & Hu & Hd & Hr).
  exists R,i,j,p,q; repeat split; auto. eapply keys_up; eassumption.
  destruct n; cbn in *; [exact I|]. eapply Hu; [apply map_future,E|exact Hr].
Qed.
Lemma sums_down : down sums.
Proof.
  intros n u x y (R & i & j & p & q & -> & -> & Hk & Hu & Hd & Hr).
  exists R,i,j,p,q; repeat split; auto. eapply keys_down; eassumption.
  destruct n; cbn in *; [exact I|apply Hd,Hr].
Qed.
Theorem injects R n (w : hworld n) k l x y :
  up R -> down R -> keys R n w k l -> R n w x y -> sums n w (VInj k x) (VInj l y).
Proof.
  intros Hu Hd Hk Hr. destruct Hk as (i & j & d & -> & -> & Hl & H).
  exists R,i,j,x,y. repeat split; auto; [exists i,j,d; auto|].
  destruct n; [exact I|apply Hd,Hr].
Qed.

(* Successful projection returns a payload at a strictly smaller index.
   Both runs take the success branch, or both take the failure branch. *)
Theorem case_split R n (w : hworld (S n)) k l x y :
  keys R (S n) w k l -> sums (S n) w x y ->
  exists i j u v p q,
    k = VName i /\ l = VName j /\ x = VInj (VName u) p /\ y = VInj (VName v) q /\
    ((i = u /\ j = v /\ R n (restrict w) p q) \/ (i <> u /\ j <> v)).
Proof.
  intros (i & j & d & -> & -> & Hk & HD) (Q & u & v & p & q & -> & -> & Hq & Hu & Hd & HR).
  destruct Hq as (u' & v' & e & Eq & Eq' & HL & HE). injection Eq as <-. injection Eq' as <-.
  exists i,j,u,v,p,q. repeat split; try reflexivity.
  destruct (Nat.eq_dec i u) as [->|Hne].
  - left. destruct (unique_l _ _ _ _ _ _ Hk HL) as [<- <-]. repeat split; try reflexivity.
    apply (proj2 HD), (proj2 HE), HR.
  - right; split; [exact Hne|]. intros ->; apply Hne. eapply unique_r; eassumption.
Qed.

Print Assumptions case_split.
Print Assumptions key_new.
