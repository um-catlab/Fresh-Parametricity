(* A diagonal inhabitant of the source value universal is insensitive to
   the exposed tag, at every admissible test. The fresh and arbitrary-tag
   readings therefore agree on the unary domains, including at higher types. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate OblTests.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceClosure.
From Revive.FreshParam.Codex.Logic.Worlds Require Import ProgramLaws.
Import ListNotations.

Lemma silent_garbage i L K m : length L <= length K -> supported_c L m -> compare i L m K m.
Proof.
  intros Hlen Hs. set (f := continue_names (length L) (length K) id).
  assert (Hfix : fixes L f).
  { intros v Hv. unfold f,continue_names. apply Nat.ltb_lt in Hv; rewrite Hv; reflexivity. }
  rewrite <- (Hs f Hfix) at 2. apply compare_replay; [|apply continue_future]. apply continue_injective.
  - intros j Hj; change (j < length K); lia.
  - auto.
Qed.
Lemma cast_atoms_at_name f m A n : atomsC f (at_name m A n) = at_name (atomsC f m) A (f n).
Proof. reflexivity. Qed.
Lemma supported_name L m A i : supported_c L m -> i < length L -> supported_c L (at_name m A i).
Proof. intros H Hi f E. rewrite cast_atoms_at_name,H,E; auto. Qed.
Lemma same_size i L K m : length L = length K -> compare i L m K m.
Proof.
  intro E. replace m with (atomsC id m) at 2.
  - apply compare_replay; [intros a b H; exact H|intros n; cbn; rewrite E; reflexivity].
  - assert (A : (forall x, atomsV id x = x) /\ (forall t, atomsC id t = t)).
    { apply atom_ind; cbn; intros; f_equal; auto. } apply A.
Qed.
Lemma support_fresh L m A : supported_c L m -> supported_c L (perform (fresh_instance A) m).
Proof. intros H f F. rewrite atoms_perform,H; [reflexivity|exact F|exact I]. Qed.

Section selection.
Context (S : site).
Definition allocatable := forall (w : world S), exists u, next w u /\ rank S u = rank S w /\ length (store S u) = length (store S w) + 1.
Local Abbreviation svcomp := (SourceTypes.comp S).
Local Abbreviation EqC := (comp_eq S).
Lemma fresh_steps_observe w u m A s : legal S w s ->
  length (store S u) = length (store S w) + 1 ->
  compare (rank S w) (store S w) (execute s (perform (fresh_instance A) m)) (store S u)
   (execute s (at_name m A (length (store S w)))).
Proof.
  intros [Hs _] Hu. eapply compare_trans with (K:=store S w ++ [A]).
  - intros c _ o. apply after_silent; [apply strict_step; [exact Hs|apply choose_case]|].
    rewrite strict_cost by exact Hs. reflexivity.
  - apply same_size. rewrite length_app,Hu. reflexivity.
Qed.
Lemma change_name (HA : allocatable) B a w m : EqC (TAllV B) a w m m ->
 forall u, next w u -> forall P i s, i < length (store S u) -> legal S u s ->
 SourceSite.perp (EqC B (SourceTypes.add_v S P a)) u s s ->
 compare (rank S u) (store S u) (execute s (at_name m (vrepr P) i))
   (store S u) (execute s (perform (fresh_instance (vrepr P)) m)).
Proof.
  intros Hm u E P i s Hi Hs HT. destruct (HA u) as (v & F & Erz & Esz).
  assert (Hu : sc S u m) by (eapply sc_next; [exact E|eapply comp_support,Hm]).
  assert (Hp : sc S u (execute s (at_name m (vrepr P) i))).
  { apply support_execute; [apply Hs|apply supported_name; assumption]. }
  eapply compare_trans; [apply (silent_garbage _ (store S u) (store S v) _); [lia|exact Hp]|].
  eapply compare_trans; [|apply compare_sym,fresh_steps_observe; [exact Hs|exact Esz]].
  rewrite <- Erz. apply (HT v F).
  apply (proj2 (SourceTypes.interpretation_ext S) _ _ _ _ (SourceTypes.bind_diag_v S a P v)).
  apply (proj2 (proj2 Hm) v (follow _ _ _ E F) P P (SourceSite.veq P) (reflv S P)); lia.
Qed.
Lemma fresh_to_raw (HA : allocatable) B e w m n :
  SourceTypes.lawful S e ->
  EqC (TAllV B) (SourceTypes.left S e) w m m ->
  EqC (TAllV B) (SourceTypes.right S e) w n n ->
  (forall v, next w v -> forall P Q R, SourceTypes.value_span S P Q R ->
     svcomp B (SourceTypes.bind_v S P Q R e) v
       (perform (fresh_instance (vrepr P)) m) (perform (fresh_instance (vrepr Q)) n)) ->
  svcomp (TAllV B) e w m n.
Proof.
  intros HE HM HN HF. split; [apply HM|split;[apply HN|]].
  intros u E P Q R HS i j Hi Hj. apply (proj2 (all_closure S B) _ (lawful_v S _ _ _ _ HE HS)).
  - eapply specialize_v; eassumption.
  - eapply specialize_v; eassumption.
  - intros v F s t Hs Ht [HL [HR HC]].
    pose proof (follow _ _ _ E F) as Ev. pose proof (store_grows S _ _ F) as Hg.
    eapply compare_trans; [eapply change_name; [exact HA|exact HM|exact Ev|lia|exact Hs|exact HL]|].
    eapply compare_trans; [apply (HC v (stay v) _ _ (HF v Ev P Q R HS))|].
    apply compare_sym. eapply change_name; [exact HA|exact HN|exact Ev|lia|exact Ht|exact HR].
Qed.
Lemma fresh_double (HA : allocatable) (P : property S cm) w m n A B :
  (forall z, next w z -> forall i, i < length (store S z) -> P z (at_name m A i) (at_name n B i)) ->
  SourceSite.double P w (perform (fresh_instance A) m) (perform (fresh_instance B) n).
Proof.
  intros H v Ev s t Hs Ht Hst. destruct (HA v) as (z & Ez & Er & Es).
  eapply compare_trans; [apply (fresh_steps_observe v z _ _ s Hs Es)|].
  eapply compare_trans; [|apply compare_sym, (fresh_steps_observe v z _ _ t Ht Es)].
  rewrite <- Er. apply (Hst z Ez), (H z (follow _ _ _ Ev Ez)); lia.
Qed.
Lemma fresh_diagonal (HA : allocatable) B a w m n P : EqC (TAllV B) a w m n ->
  EqC B (SourceTypes.add_v S P a) w
    (perform (fresh_instance (vrepr P)) m) (perform (fresh_instance (vrepr P)) n).
Proof.
  intro H. apply (proj1 (all_closure S B)).
  - apply support_fresh. apply H.
  - apply support_fresh. apply H.
  - apply fresh_double; [exact HA|intros]. eapply specialize_v; eassumption.
Qed.
Theorem raw_to_fresh (HA : allocatable) B e w m n P Q R :
  SourceTypes.lawful S e -> SourceTypes.value_span S P Q R ->
  EqC (TAllV B) (SourceTypes.left S e) w m m ->
  EqC (TAllV B) (SourceTypes.right S e) w n n ->
  svcomp (TAllV B) e w m n ->
  svcomp B (SourceTypes.bind_v S P Q R e) w
    (perform (fresh_instance (vrepr P)) m) (perform (fresh_instance (vrepr Q)) n).
Proof.
  intros HE HS HM HN HC. apply (proj2 (all_closure S B) _ (lawful_v S _ _ _ _ HE HS)).
  - apply fresh_diagonal; assumption.
  - apply fresh_diagonal; assumption.
  - apply SourceSite.from_double, fresh_double; [exact HA|intros z E i Hi].
    exact (proj2 (proj2 HC) z E P Q R HS i i Hi Hi).
Qed.
End selection.
Print Assumptions fresh_to_raw.
Print Assumptions raw_to_fresh.
