(* Completeness: every native run of a program has a certified script on which its
   compilation reaches the same outcome. After Slop's Codex/Logic/Pull/Routing.v.

   Fix the native run, as positions 0, 1, …, len. At each position, number the occurrences
   of names (Occurrences.v). A realizer state at position n is the native term there with a
   copy at each occurrence: rs n g, for a map g from occurrences to copies.

   Each native step says where each occurrence of the next position came from: an
   occurrence of the position before, or the allocation just made. That gives every
   occurrence its ancestors (ancestor). The construction (advance) goes from position a to
   position b, and keeps the copy of ONE chosen occurrence of b: it has the copy its
   ancestor had at a. Induction on b. The step to b + 1 is
     a step that touches no name   the realizer follows it (quiet_comp)
     an allocation                 create
     a match of different names    miss
     a match of one name           the occurrence we keep is on one side of it, the
                                   payload or the receiver: freeze that side. Save it in a
                                   new copy of the name (push or pull), which goes back to
                                   just after the name's allocation. Replay from there to
                                   the match, by induction, keeping the other side's
                                   occurrence: it descends from the allocation, so it now
                                   has the new copy. There the saved side meets it
                                   (deliver or take).
   The realizer table is built as the script is: book lists, for each copy, its public
   entry (Script.v) and the native terms its dictionary was made from. *)

From Stdlib Require Import List PeanoNat Lia.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Determinism.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO Require Import Library.
From Revive.FreshParam.TODO.Replay Require Import Labels Code Script Methods Match Follow Copies State Ticks Reflect Invariant Occurrences.
Import ListNotations.

(* ---------- Native helpers ---------- *)

Lemma step_heap Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> length Σ <= length Σ'.
Proof. induction 1; rewrite ?length_app; cbn; lia. Qed.

Fixpoint is_match (M : cm) : bool :=
  match M with
  | RecOSum _ _ _ _ => true
  | App M _ | TAppV M _ | TAppC M _ => is_match M
  | _ => false
  end.

Lemma is_match_spec M : is_match M = true <-> at_match M.
Proof.
  induction M; cbn [is_match]; split; intros H; try discriminate; try (inversion H; fail);
    try (constructor; fail); try reflexivity.
  all: try (constructor; apply IHM, H).
  all: inversion H; subst; apply IHM; assumption.
Qed.

Lemma at_match_name' M : at_match M -> at_name M.
Proof. induction 1; constructor; assumption. Qed.

Lemma steps_walk Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ ->
  exists (cfg : nat -> list vty * cm) len, cfg 0 = (Σ, M) /\ cfg len = (Σ', M') /\
    forall n, n < len -> ⟨(fst (cfg n)) ∣ (snd (cfg n))⟩ ↦ ⟨(fst (cfg (S n))) ∣ (snd (cfg (S n)))⟩.
Proof.
  induction 1 as [Σ M | Σ M Σ1 M1 Σ2 M2 Hs _ (cfg & len & E0 & El & IH)].
  - exists (fun _ => (Σ, M)), 0. split; [reflexivity | split; [reflexivity | intros; lia]].
  - exists (fun n => match n with 0 => (Σ, M) | S n => cfg n end), (S len).
    split; [reflexivity | split; [exact El |]].
    intros [|n] Hn; [rewrite E0; exact Hs | apply IH; lia].
Qed.

Lemma nodup_disjoint (x y : list nat) i : NoDup (x ++ y) -> In i x -> ~ In i y.
Proof.
  induction x as [|a x IH]; cbn; intros Hn Hx Hy; [exact Hx |].
  inversion Hn as [| ? ? Hna Hn']; subst. destruct Hx as [-> | Hx].
  - apply Hna, in_or_app. right. exact Hy.
  - exact (IH Hn' Hx Hy).
Qed.

(* ---------- Erasures of stacks ---------- *)

Lemma map_intoV n f V : (forall i, In i (labelsV V) -> f i < n) -> belowV n (mapV f V).
Proof.
  intros H. apply (proj1 (below_labels n)). rewrite (proj1 (labels_map f)), Forall_forall.
  intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). auto.
Qed.

Lemma mapH_into n f H : (forall i, In i (labelsH H) -> f i < n) -> belowH n (mapH f H).
Proof.
  induction H as [|[V|A|B] H IH]; cbn [labelsH mapH map belowH]; intros E; auto.
  split; [apply map_intoV; intros i Hi; apply E, in_or_app; auto |].
  apply IH. intros i Hi. apply E, in_or_app. auto.
Qed.

Lemma sc_mapH f m H : scH m (mapH f H) <-> scH m H.
Proof.
  induction H as [|[V|A|B] H IH]; cbn [mapH map scH]; [tauto | | exact IH | exact IH].
  rewrite (proj1 (sc_map f)). unfold mapH in IH. rewrite IH. tauto.
Qed.

Lemma mapH_nplug f H M : mapC f (nplug H M) = nplug (mapH f H) (mapC f M).
Proof. apply map_nplug. Qed.

Lemma below_labelsH n H : belowH n H <-> Forall (fun k => k < n) (labelsH H).
Proof.
  induction H as [|[V|A|B] H IH]; cbn [belowH labelsH]; [split; auto | | exact IH | exact IH].
  rewrite Forall_app, (proj1 (below_labels n)), IH. tauto.
Qed.

Lemma steps_snoc Σ M Σ1 M1 Σ2 M2 : ⟨Σ ∣ M⟩ ↦* ⟨Σ1 ∣ M1⟩ -> ⟨Σ1 ∣ M1⟩ ↦ ⟨Σ2 ∣ M2⟩ -> ⟨Σ ∣ M⟩ ↦* ⟨Σ2 ∣ M2⟩.
Proof.
  induction 1 as [Σ M | Σ M Σ' M' Σ'' M'' Hs _ IH]; intros H2.
  - econstructor; [exact H2 | constructor].
  - econstructor; [exact Hs | exact (IH H2)].
Qed.

Lemma at_name_nplug H R : at_name R -> at_name (nplug H R).
Proof. revert R. induction H as [|[V|A|B] H IH]; intros R HR; cbn [nplug]; [exact HR | ..]; apply IH; constructor; exact HR. Qed.

Lemma mapC_new_inv f X A M : mapC f X = New A M -> exists Mx, X = New A Mx /\ mapC f Mx = M.
Proof. destruct X; cbn; intros E; try discriminate. inversion E; subst. eauto. Qed.

Lemma mapC_match_inv f X a b W M B : mapC f X = RecOSum (VCase a) (VInj (VCase b) W) M B ->
  exists r t Vx Mx Bx, X = RecOSum (VCase r) (VInj (VCase t) Vx) Mx Bx /\
    f r = a /\ f t = b /\ mapV f Vx = W /\ mapC f Mx = M /\ mapC f Bx = B.
Proof.
  destruct X; cbn; intros E; try discriminate. inversion E as [[Es Ev EM EB]].
  destruct v; cbn in Es; try discriminate. inversion Es; subst.
  destruct v0; cbn in Ev; try discriminate. inversion Ev as [[Ev1 Ev2]].
  destruct v0_1; cbn in Ev1; try discriminate. inversion Ev1; subst.
  do 5 eexists. split; [reflexivity | auto].
Qed.

(* ---------- The native run, position by position ---------- *)

Section Walk.
Variable P : cm.
Hypothesis HP : program P.
Variable cfg : nat -> list vty * cm.
Variable len : nat.
Hypothesis walk_start : cfg 0 = ([], P).
Hypothesis walk_step : forall n, n < len ->
  ⟨(fst (cfg n)) ∣ (snd (cfg n))⟩ ↦ ⟨(fst (cfg (S n))) ∣ (snd (cfg (S n)))⟩.

Definition heap n := fst (cfg n).
Definition term n := snd (cfg n).

Lemma step_at n : n < len -> ⟨(heap n) ∣ (term n)⟩ ↦ ⟨(heap (S n)) ∣ (term (S n))⟩.
Proof. apply walk_step. Qed.

Lemma reach_term n : n <= len -> ⟨[] ∣ P⟩ ↦* ⟨(heap n) ∣ (term n)⟩.
Proof.
  induction n as [|n IH]; intros Hn.
  - unfold heap, term. rewrite walk_start. constructor.
  - apply (steps_snoc _ _ _ _ _ _ (IH ltac:(lia))), step_at. lia.
Qed.

Lemma typed_at n : n <= len -> L_OSum ∣ heap n ∣ [] ⊢c term n : TObs.
Proof. intros Hn. exact (steps_typed _ _ _ _ _ (reach_term n Hn) _ HP). Qed.

Lemma heap_mono a b : a <= b -> b <= len -> length (heap a) <= length (heap b).
Proof.
  induction 1 as [| b Hab IH]; intros Hb; [lia |].
  pose proof (step_heap _ _ _ _ (step_at b ltac:(lia))). specialize (IH ltac:(lia)). lia.
Qed.

Fixpoint clock (n : nat) : nat :=
  match n with 0 => 0 | S n => if is_match (term n) then S (clock n) else clock n end.

Definition pt (n : nat) : point := Point (clock n) (length (heap n)).

(* ---------- Occurrences at each position ---------- *)

Definition wd n := width (term n).
Definition lab n := owner (term n).
Definition chart n := enumerate (term n).
Definition ext n (i : nat) : nat := if Nat.eqb i (wd n) then length (heap n) else lab n i.

Lemma chart_erase n : mapC (lab n) (chart n) = term n.
Proof. apply paintC_owner. Qed.

Lemma chart_below n : belowC (wd n) (chart n).
Proof. apply enumerate_below. Qed.

Lemma chart_width n : width (chart n) = wd n.
Proof. apply width_enumerate. Qed.

Lemma lab_below n j : n <= len -> j < wd n -> lab n j < length (heap n).
Proof. intros Hn Hj. apply owner_below; [exact (proj2 (typed_below L_OSum) _ _ _ _ (typed_at n Hn)) | exact Hj]. Qed.

Lemma chart_part n Hx R : chart n = nplug Hx R ->
  (forall i, In i (labelsC R) -> i < wd n) /\ (forall i, In i (labelsH Hx) -> i < wd n).
Proof.
  intros E. pose proof (labels_enumerate (term n)) as L. fold (chart n) in L. rewrite E, labels_nplug in L.
  split; intros i Hi; assert (Hs : In i (seq 0 (width (term n)))) by (rewrite <- L; apply in_or_app; auto);
    apply in_seq in Hs; unfold wd; lia.
Qed.

Lemma ext_on n M : (forall i, In i (labelsC M) -> i < wd n) -> mapC (ext n) M = mapC (lab n) M.
Proof.
  intros H. apply (proj2 (map_on _ _)). intros i Hi. unfold ext.
  destruct (Nat.eqb_spec i (wd n)) as [-> | _]; [specialize (H _ Hi); lia | reflexivity].
Qed.

Lemma ext_onV n V : (forall i, In i (labelsV V) -> i < wd n) -> mapV (ext n) V = mapV (lab n) V.
Proof.
  intros H. apply (proj1 (map_on _ _)). intros i Hi. unfold ext.
  destruct (Nat.eqb_spec i (wd n)) as [-> | _]; [specialize (H _ Hi); lia | reflexivity].
Qed.

Lemma ext_onH n H : (forall i, In i (labelsH H) -> i < wd n) -> mapH (ext n) H = mapH (lab n) H.
Proof.
  intros E. apply mapH_on. intros i Hi. unfold ext.
  destruct (Nat.eqb_spec i (wd n)) as [-> | _]; [specialize (E _ Hi); lia | reflexivity].
Qed.

(* the step at n, on occurrences: X is the next position, with each occurrence named by
   the occurrence of n it came from, or by wd n when the allocation made it *)
Inductive chart_next (n : nat) : cm -> Prop :=
| CN_quiet X : ~ at_name (term n) -> ⟨(heap n) ∣ (chart n)⟩ ↦ ⟨(heap n) ∣ X⟩ -> chart_next n X
| CN_new Hx A Mx : chart n = nplug Hx (New A Mx) ->
    chart_next n (nplug Hx (vsubst1 Mx (VCase (wd n))))
| CN_hit Hx r t Vx Mx Bx : chart n = matchAt Hx r t Vx Mx Bx -> lab n r = lab n t ->
    chart_next n (nplug Hx (vsubst1 Mx Vx))
| CN_miss Hx r t Vx Mx Bx : chart n = matchAt Hx r t Vx Mx Bx -> lab n r <> lab n t ->
    chart_next n (nplug Hx Bx).

Lemma term_nplug n Hx R : chart n = nplug Hx R -> term n = nplug (mapH (lab n) Hx) (mapC (lab n) R).
Proof. intros E. rewrite <- chart_erase, E. apply mapH_nplug. Qed.

Lemma chart_quiet_name n : ~ at_name (term n) -> ~ at_name (chart n).
Proof. intros HN HA. apply HN. rewrite <- chart_erase. apply map_at_name, HA. Qed.

Lemma chart_exists n : n < len -> exists X, chart_next n X /\ mapC (ext n) X = term (S n).
Proof.
  intros Hn. pose proof (step_at n Hn) as Hs.
  destruct (classic_at_name (term n)) as [HA | HN].
  - destruct (at_name_plug _ HA) as (H & R & ER & [(A & M0 & ->) | (s & V & M0 & B0 & ->)]).
    + pose proof (chart_erase n) as Ec. rewrite ER in Ec.
      destruct (map_nplug_inv _ _ _ _ Ec) as (Hx & Rx & EΠ & EH & ERx).
      destruct (mapC_new_inv _ _ _ _ ERx) as (Mx & -> & EM).
      exists (nplug Hx (vsubst1 Mx (VCase (wd n)))). split; [exact (CN_new n Hx A Mx EΠ) |].
      destruct (chart_part n _ _ EΠ) as [PR PH]. cbn [labelsC] in PR.
      pose proof (step_nplug H _ _ _ _ (S_New (heap n) A M0)) as Hs'. rewrite <- ER in Hs'.
      destruct (Determinism.step_det _ _ _ _ Hs _ _ Hs') as [_ ->].
      rewrite mapH_nplug, map_vsubst1, ext_onH, ext_on by assumption. cbn [mapV]. unfold ext at 1.
      rewrite Nat.eqb_refl, EH, EM. reflexivity.
    + pose proof (typed_at n ltac:(lia)) as HT. rewrite ER in HT.
      destruct (typed_nplug _ _ _ _ _ HT) as [B HR]. inversion HR; subst.
      match goal with Hs1 : _ ∣ _ ∣ [] ⊢v s : TCase _, Hv : _ ∣ _ ∣ [] ⊢v V : TOSum |- _ =>
        destruct (canon_case _ _ _ _ Hs1) as [a ->]; destruct (canon_osum _ _ _ Hv) as (b & W & ->) end.
      pose proof (chart_erase n) as Ec. rewrite ER in Ec.
      destruct (map_nplug_inv _ _ _ _ Ec) as (Hx & Rx & EΠ & EH & ERx).
      destruct (mapC_match_inv _ _ _ _ _ _ _ ERx) as (r & t & Vx & Mx & Bx & -> & Er & Et & EV & EM & EB).
      destruct (chart_part n _ _ EΠ) as [PR PH]. cbn [labelsC labelsV] in PR.
      assert (PV : forall i, In i (labelsV Vx) -> i < wd n) by (intros i Hi; apply PR; rewrite !in_app_iff; tauto).
      assert (PM : forall i, In i (labelsC Mx) -> i < wd n) by (intros i Hi; apply PR; rewrite !in_app_iff; tauto).
      assert (PB : forall i, In i (labelsC Bx) -> i < wd n) by (intros i Hi; apply PR; rewrite !in_app_iff; tauto).
      destruct (Nat.eq_dec a b) as [<- | Hne].
      * exists (nplug Hx (vsubst1 Mx Vx)). split; [apply CN_hit with (r := r) (t := t) (Bx := Bx); [exact EΠ | congruence] |].
        pose proof (step_nplug H _ _ _ _ (S_Match (heap n) a W M0 B0)) as Hs'. rewrite <- ER in Hs'.
        destruct (Determinism.step_det _ _ _ _ Hs _ _ Hs') as [_ ->].
        rewrite mapH_nplug, map_vsubst1, ext_onH, ext_on, ext_onV by assumption. congruence.
      * exists (nplug Hx Bx). split; [apply CN_miss with (r := r) (t := t) (Vx := Vx) (Mx := Mx); [exact EΠ | congruence] |].
        pose proof (step_nplug H _ _ _ _ (S_NoMatch (heap n) a b W M0 B0 Hne)) as Hs'. rewrite <- ER in Hs'.
        destruct (Determinism.step_det _ _ _ _ Hs _ _ Hs') as [_ ->].
        rewrite mapH_nplug, ext_onH, ext_on by assumption. congruence.
  - pose proof (chart_quiet_name n HN) as HN'.
    pose proof Hs as Hs0. rewrite <- chart_erase in Hs0.
    destruct (map_reflect _ _ _ _ _ Hs0 HN') as (X & HX & EX).
    destruct (quiet_store _ _ _ _ Hs HN) as [Eh _].
    exists X. split; [apply CN_quiet; [exact HN | rewrite Eh in HX; exact HX] |].
    rewrite EX. apply ext_on. intros i Hi.
    pose proof (below_step _ _ _ _ _ HX HN' (chart_below n)) as HB.
    apply (proj2 (below_labels _)) in HB. rewrite Forall_forall in HB. auto.
Qed.

Lemma chart_unique n X X' : chart_next n X -> chart_next n X' -> X = X'.
Proof.
  assert (NA : forall Hx R, chart n = nplug Hx R -> at_name R -> ~ ~ at_name (term n)).
  { intros Hx R E HR HN. apply HN. rewrite <- chart_erase, E. apply map_at_name, at_name_nplug, HR. }
  destruct 1 as [X HN Hs | Hx A Mx E | Hx r t Vx Mx Bx E El | Hx r t Vx Mx Bx E El];
    destruct 1 as [X' HN' Hs' | Hx' A' Mx' E' | Hx' r' t' Vx' Mx' Bx' E' El' | Hx' r' t' Vx' Mx' Bx' E' El'];
    try (exfalso; eapply NA; [eassumption | constructor | assumption]);
    try (unfold matchAt in *; exfalso; eapply NA; [eassumption | constructor | assumption]).
  - exact (proj2 (Determinism.step_det _ _ _ _ Hs _ _ Hs')).
  - rewrite E in E'. apply nplug_inj in E' as [<- ER]; [| exact I | exact I]. inversion ER; subst. reflexivity.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [_ ER]; [| exact I | exact I]. discriminate.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [_ ER]; [| exact I | exact I]. discriminate.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [_ ER]; [| exact I | exact I]. discriminate.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [<- ER]; [| exact I | exact I].
    inversion ER; subst. reflexivity.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [<- ER]; [| exact I | exact I].
    inversion ER; subst. contradiction.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [_ ER]; [| exact I | exact I]. discriminate.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [<- ER]; [| exact I | exact I].
    inversion ER; subst. contradiction.
  - unfold matchAt in *. rewrite E in E'. apply nplug_inj in E' as [<- ER]; [| exact I | exact I].
    inversion ER; subst. reflexivity.
Qed.

Lemma chart_term n X : n < len -> chart_next n X -> mapC (ext n) X = term (S n).
Proof.
  intros Hn HX. destruct (chart_exists n Hn) as (X' & HX' & E).
  rewrite (chart_unique n X X' HX HX'). exact E.
Qed.

Lemma chart_into n X : chart_next n X -> belowC (S (wd n)) X.
Proof.
  pose proof (chart_below n) as HB.
  destruct 1 as [X HN Hs | Hx A Mx E | Hx r t Vx Mx Bx E El | Hx r t Vx Mx Bx E El].
  - apply (proj2 (below_mono (wd n) (S (wd n)) ltac:(lia))). exact (below_step _ _ _ _ _ Hs (chart_quiet_name n HN) HB).
  - rewrite E in HB. apply below_nplug in HB as [HH HM]. cbn [belowC] in HM.
    apply below_nplug. split; [apply (below_mono_H (wd n)); [lia | exact HH] |].
    apply below_vsubst1; [apply (proj2 (below_mono (wd n) (S (wd n)) ltac:(lia))); exact HM | cbn; lia].
  - rewrite E in HB. unfold matchAt in HB. apply below_nplug in HB as [HH HM]. cbn [belowC belowV] in HM.
    apply (proj2 (below_mono (wd n) (S (wd n)) ltac:(lia))). apply below_nplug.
    split; [exact HH | apply below_vsubst1; tauto].
  - rewrite E in HB. unfold matchAt in HB. apply below_nplug in HB as [HH HM]. cbn [belowC belowV] in HM.
    apply (proj2 (below_mono (wd n) (S (wd n)) ltac:(lia))). apply below_nplug. tauto.
Qed.

Lemma chart_width_next n X : n < len -> chart_next n X -> wd (S n) = width X.
Proof. intros Hn HX. unfold wd. rewrite <- (chart_term n X Hn HX). apply width_map. Qed.

Lemma chart_owner n X j : n < len -> chart_next n X -> j < width X -> lab (S n) j = ext n (owner X j).
Proof. intros Hn HX Hj. unfold lab. rewrite <- (chart_term n X Hn HX). apply owner_map, Hj. Qed.

Lemma chart_owner_le n X j : chart_next n X -> j < width X -> owner X j <= wd n.
Proof. intros HX Hj. pose proof (owner_below _ _ _ (chart_into n X HX) Hj). lia. Qed.

(* the heap and the clock after each kind of step *)
Lemma kind_quiet n : n < len -> ~ at_name (term n) -> heap (S n) = heap n /\ clock (S n) = clock n.
Proof.
  intros Hn HN. split; [exact (proj1 (quiet_store _ _ _ _ (step_at n Hn) HN)) |].
  cbn [clock]. destruct (is_match (term n)) eqn:E; [| reflexivity].
  exfalso. apply HN, at_match_name', is_match_spec, E.
Qed.

Lemma kind_new n Hx A Mx : n < len -> chart n = nplug Hx (New A Mx) ->
  heap (S n) = heap n ++ [A] /\ clock (S n) = clock n.
Proof.
  intros Hn E. pose proof (term_nplug n _ _ E) as Et. cbn [mapC] in Et. split.
  - pose proof (step_nplug (mapH (lab n) Hx) _ _ _ _ (S_New (heap n) A (mapC (lab n) Mx))) as Hs'.
    rewrite <- Et in Hs'. exact (proj1 (Determinism.step_det _ _ _ _ (step_at n Hn) _ _ Hs')).
  - cbn [clock]. destruct (is_match (term n)) eqn:Em; [| reflexivity].
    exfalso. apply is_match_spec in Em. rewrite Et in Em. exact (at_match_new _ _ _ Em).
Qed.

Lemma kind_match n Hx r t Vx Mx Bx : n < len -> chart n = matchAt Hx r t Vx Mx Bx ->
  heap (S n) = heap n /\ clock (S n) = S (clock n).
Proof.
  intros Hn E. pose proof (term_nplug n _ _ E) as Et. cbn [mapC mapV] in Et. split.
  - destruct (Nat.eq_dec (lab n r) (lab n t)) as [Eq | Ne].
    + pose proof (step_nplug (mapH (lab n) Hx) _ _ _ _
        (S_Match (heap n) (lab n r) (mapV (lab n) Vx) (mapC (lab n) Mx) (mapC (lab n) Bx))) as Hs'.
      rewrite <- Eq in Et. rewrite <- Et in Hs'. exact (proj1 (Determinism.step_det _ _ _ _ (step_at n Hn) _ _ Hs')).
    + pose proof (step_nplug (mapH (lab n) Hx) _ _ _ _
        (S_NoMatch (heap n) (lab n r) (lab n t) (mapV (lab n) Vx) (mapC (lab n) Mx) (mapC (lab n) Bx) Ne)) as Hs'.
      rewrite <- Et in Hs'. exact (proj1 (Determinism.step_det _ _ _ _ (step_at n Hn) _ _ Hs')).
  - cbn [clock]. destruct (is_match (term n)) eqn:Em; [reflexivity |].
    exfalso. assert (at_match (term n)) as HM by (rewrite Et; apply at_match_nplug; constructor).
    apply is_match_spec in HM. congruence.
Qed.

(* ---------- Ancestors ---------- *)

(* occurrence j of position n + 1 came from occurrence k of position n *)
Definition wired n j k : Prop := exists X, chart_next n X /\ j < width X /\ owner X j = k /\ k < wd n.

Lemma wired_fun n j k k' : wired n j k -> wired n j k' -> k = k'.
Proof.
  intros (X & HX & _ & <- & _) (X' & HX' & _ & <- & _). rewrite (chart_unique n X X' HX HX'). reflexivity.
Qed.

Inductive ancestor (a x : nat) : nat -> nat -> Prop :=
| an_own : x < wd a -> ancestor a x a x
| an_step n j k : ancestor a x n k -> wired n j k -> ancestor a x (S n) j.

Lemma ancestor_forward a x b j : ancestor a x b j -> a <= b.
Proof. induction 1; lia. Qed.

Lemma ancestor_last a x n j : a <= n -> ancestor a x (S n) j -> exists k, ancestor a x n k /\ wired n j k.
Proof. intros L H. inversion H; subst; [lia | eauto]. Qed.

Lemma ancestor_self a x j : ancestor a x a j -> x = j.
Proof.
  intros H. inversion H; subst; [reflexivity |].
  match goal with A : ancestor _ _ _ _ |- _ => pose proof (ancestor_forward _ _ _ _ A); lia end.
Qed.

Lemma ancestor_start a x n j : ancestor a x n j -> x < wd a.
Proof. induction 1; assumption. Qed.

(* an occurrence of a name that existed at a has an ancestor at a *)
Lemma old_has_ancestor a b j : a <= b -> b <= len -> j < wd b -> lab b j < length (heap a) ->
  exists x, ancestor a x b j.
Proof.
  intros Hab. revert j. induction Hab as [| b Hab IH]; intros j Hb Hj Hl; [exists j; constructor; exact Hj |].
  destruct (chart_exists b ltac:(lia)) as (X & HX & EX).
  rewrite (chart_width_next b X ltac:(lia) HX) in Hj.
  pose proof (chart_owner_le b X j HX Hj) as Hle.
  rewrite (chart_owner b X j ltac:(lia) HX Hj) in Hl. unfold ext in Hl.
  destruct (Nat.eqb_spec (owner X j) (wd b)) as [Ew | Nw].
  - pose proof (heap_mono a b Hab ltac:(lia)). lia.
  - destruct (IH (owner X j) ltac:(lia) ltac:(lia) Hl) as [x Hx].
    exists x. apply an_step with (owner X j); [exact Hx |]. exists X. repeat split; auto; lia.
Qed.

(* just after an allocation, its own occurrences come from nowhere *)
Lemma born_key u X x : u < len -> chart_next u X -> x < width X ->
  lab (S u) x = length (heap u) -> owner X x = wd u.
Proof.
  intros Hu HX Hx Hl. pose proof (chart_owner_le u X x HX Hx).
  rewrite (chart_owner u X x Hu HX Hx) in Hl. unfold ext in Hl.
  destruct (Nat.eqb_spec (owner X x) (wd u)) as [E | Ne]; [exact E |].
  pose proof (lab_below u (owner X x) ltac:(lia) ltac:(lia)). lia.
Qed.


Lemma chart_sc n : n <= len -> scC 0 (chart n).
Proof.
  intros Hn. pose proof (proj2 (typed_sc L_OSum) _ _ _ _ (typed_at n Hn)) as H. cbn [length] in H.
  rewrite <- chart_erase, (proj2 (sc_map _)) in H. exact H.
Qed.

Lemma ancestor_label a x b j : b <= len -> ancestor a x b j -> lab b j = lab a x.
Proof.
  intros Hb H. induction H as [| n j k Ha IH (X & HX & Hj & <- & Hk)]; [reflexivity |].
  rewrite (chart_owner n X j ltac:(lia) HX Hj). unfold ext.
  destruct (Nat.eqb_spec (owner X j) (wd n)) as [E | _]; [lia | apply IH; lia].
Qed.

Lemma wired_owner n X j x : chart_next n X -> wired n j x -> owner X j = x.
Proof. intros HX (X' & HX' & _ & <- & _). rewrite (chart_unique n X X' HX HX'). reflexivity. Qed.

(* ---------- Realizer states ---------- *)

(* a copy's dictionary was made from native terms: the allocation's stack and rest of the
   program, and what it keeps *)
Inductive kept : Type := KNothing | KPayload (W : vl) | KReceiver (Hr : list nframe) (Mr : cm).
Record note : Type := Note { nH : list nframe; nM : cm; nkept : kept }.

Definition compile (D : nat -> copyInfo) (e : note) : copyInfo :=
  match nkept e with
  | KNothing => Copy' emptyWait emptyPay (compH (copyLib D) (nH e)) (compC (copyLib D) (nM e))
  | KPayload W => Copy' emptyWait (single (compV (copyLib D) W)) (compH (copyLib D) (nH e)) (compC (copyLib D) (nM e))
  | KReceiver Hr Mr =>
      Copy' (waiterOf (escape (compH (copyLib D) Hr)) (UThunk (ULam (compC (copyLib D) Mr)))) emptyPay
            (compH (copyLib D) (nH e)) (compC (copyLib D) (nM e))
  end.

Lemma compile_here D e : chere (compile D e) = compH (copyLib D) (nH e) /\ cbody (compile D e) = compC (copyLib D) (nM e).
Proof. destruct e as [? ? []]; split; reflexivity. Qed.

(* the table of copies so far: each with its public entry and its note *)
Definition good (D : nat -> copyInfo) (bk : list (copy * note)) : Prop :=
  (forall k, entry_closed (D k)) /\ forall k c e, nth_error bk k = Some (c, e) -> D k = compile D e.

Lemma good_prefix D bk more : good D (bk ++ more) -> good D bk.
Proof.
  intros [Hc Hb]. split; [exact Hc |]. intros k c e E. apply (Hb k c e).
  rewrite nth_error_app1; [exact E | apply nth_error_Some; congruence].
Qed.

Lemma good_closed D bk : good D bk -> lib_closed (copyLib D).
Proof. intros [Hc _]. apply copyLib_closed, Hc. Qed.

(* the realizer state at position n, with copy g j at occurrence j *)
Definition rs n (g : nat -> nat) : cm := paintC (term n) g.

Lemma rs_chart n g : rs n g = mapC g (chart n).
Proof. reflexivity. Qed.

Lemma rs_next n X h : n < len -> chart_next n X -> mapC h X = rs (S n) (fun j => h (owner X j)).
Proof.
  intros Hn HX. unfold rs. rewrite <- paintC_map. f_equal. symmetry.
  apply (recover_shape (ext n)). exact (chart_term n X Hn HX).
Qed.

(* the script cs takes the realizer from M to M' *)
Definition reach D cs M M' : Prop :=
  forall rest T, obs T -> observes rest (compC (copyLib D) M') T ->
    observes (encode cs ++ rest) (compC (copyLib D) M) T.

Lemma encode_app cs cs' : encode (cs ++ cs') = encode cs ++ encode cs'.
Proof. unfold encode. rewrite map_app, concat_app. reflexivity. Qed.

Lemma encode_one c : encode [c] = bits c.
Proof. unfold encode. cbn. apply app_nil_r. Qed.

Lemma reach_nil D M : reach D [] M M.
Proof. intros rest T _ H. exact H. Qed.

Lemma reach_app D cs cs' M M' M'' : reach D cs M M' -> reach D cs' M' M'' -> reach D (cs ++ cs') M M''.
Proof. intros H1 H2 rest T HT HO. rewrite encode_app, <- app_assoc. apply H1, H2; assumption. Qed.

Lemma reach_one D c M M' :
  (forall rest T, obs T -> observes rest (compC (copyLib D) M') T -> observes (bits c ++ rest) (compC (copyLib D) M) T) ->
  reach D [c] M M'.
Proof. intros H rest T HT HO. rewrite encode_one. apply H; assumption. Qed.

(* every occurrence at n has a copy of its name in the table *)
Definition valid (bk : list (copy * note)) n g : Prop :=
  forall j, j < wd n -> exists c e, nth_error bk (g j) = Some (c, e) /\ supply (born c) = lab n j.

Lemma valid_grow bk more n g : valid bk n g -> valid (bk ++ more) n g.
Proof.
  intros V j Hj. destruct (V j Hj) as (c & e & E & Hs). exists c, e. split; [| exact Hs].
  rewrite nth_error_app1; [exact E | apply nth_error_Some; congruence].
Qed.

Lemma valid_lt bk n g j : valid bk n g -> j < wd n -> g j < length bk.
Proof. intros V Hj. destruct (V j Hj) as (c & e & E & _). apply nth_error_Some. congruence. Qed.

Definition note_ok k (e : note) : Prop :=
  belowH k (nH e) /\ belowC k (nM e) /\ scH 0 (nH e) /\ scC 1 (nM e) /\
  match nkept e with
  | KNothing => True
  | KPayload W => belowV k W /\ scV 0 W
  | KReceiver Hr Mr => belowH k Hr /\ belowC k Mr /\ scH 0 Hr /\ scC 1 Mr
  end.

(* copy k was made at the allocation at position u, where occurrence j had copy h j *)
Definition registered (bk : list (copy * note)) k (c : copy) (e : note) : Prop :=
  exists u Hx A Mx h, u < len /\ chart u = nplug Hx (New A Mx) /\ born c = pt u /\
    nH e = mapH h Hx /\ nM e = mapC h Mx /\
    (forall j, j < wd u -> h j < k /\ exists c' e', nth_error bk (h j) = Some (c', e') /\ supply (born c') = lab u j) /\
    note_ok k e.

Definition archive (bk : list (copy * note)) : Prop :=
  forall k c e, nth_error bk k = Some (c, e) -> registered bk k c e.

Lemma registered_grow bk more k c e : k < length bk -> registered bk k c e -> registered (bk ++ more) k c e.
Proof.
  intros Hk (u & Hx & A & Mx & h & Hu & E & Eb & EH & EM & Hh & Ok).
  exists u, Hx, A, Mx, h. do 5 (split; [assumption |]). split; [| exact Ok].
  intros j Hj. destruct (Hh j Hj) as (Hlt & c' & e' & E' & Hs). split; [exact Hlt |].
  exists c', e'. split; [| exact Hs]. rewrite nth_error_app1 by lia. exact E'.
Qed.

Lemma archive_snoc bk c e : archive bk -> registered (bk ++ [(c, e)]) (length bk) c e -> archive (bk ++ [(c, e)]).
Proof.
  intros A R k c' e' E. destruct (Nat.lt_ge_cases k (length bk)) as [Hk | Hk].
  - rewrite nth_error_app1 in E by exact Hk. apply registered_grow; [exact Hk | exact (A _ _ _ E)].
  - rewrite nth_error_app2 in E by exact Hk.
    destruct (k - length bk) as [|m] eqn:Em; [| destruct m; discriminate].
    cbn in E. inversion E; subst. replace k with (length bk) by lia. exact R.
Qed.

Inductive walk_to : state -> list cmd -> state -> Prop :=
| wt_nil st : walk_to st [] st
| wt_cons a c b cs z : rule a c b -> walk_to b cs z -> walk_to a (c :: cs) z.

Lemma walk_to_app a cs b cs' z : walk_to a cs b -> walk_to b cs' z -> walk_to a (cs ++ cs') z.
Proof. induction 1; intros W; cbn; [exact W | econstructor; eauto]. Qed.

Lemma walk_to_follows a cs z : walk_to a cs z -> follows a cs.
Proof. induction 1; econstructor; eauto. Qed.

Definition at_pos (bk : list (copy * note)) n : state := State (pt n) (map (@fst copy note) bk).

Lemma name_bk (bk : list (copy * note)) k c e : nth_error bk k = Some (c, e) -> name (map fst bk) k = Some (supply (born c)).
Proof. intros E. unfold name. rewrite nth_error_map, E. reflexivity. Qed.

Lemma nth_fst (bk : list (copy * note)) k c e : nth_error bk k = Some (c, e) -> nth_error (map fst bk) k = Some c.
Proof. intros E. rewrite nth_error_map, E. reflexivity. Qed.

(* a stretch of the construction: from position a with copies f, to position b with
   copies g, with a script that obeys the protocol and that takes the realizer there *)
Definition endpoint bk a f bk' b g cs : Prop :=
  walk_to (at_pos bk a) cs (at_pos bk' b) /\ (exists more, bk' = bk ++ more) /\
  archive bk' /\ valid bk' b g /\ forall D, good D bk' -> reach D cs (rs a f) (rs b g).

Lemma endpoint_refl bk a f : archive bk -> valid bk a f -> endpoint bk a f bk a f [].
Proof.
  intros A V. split; [constructor |]. split; [exists []; rewrite app_nil_r; reflexivity |].
  split; [exact A | split; [exact V |]]. intros D _. apply reach_nil.
Qed.

Lemma endpoint_app bk a f bk1 b g cs1 bk2 c h cs2 :
  endpoint bk a f bk1 b g cs1 -> endpoint bk1 b g bk2 c h cs2 -> endpoint bk a f bk2 c h (cs1 ++ cs2).
Proof.
  intros (W1 & [m1 ->] & _ & _ & R1) (W2 & [m2 ->] & A2 & V2 & R2).
  split; [eapply walk_to_app; eassumption |]. split; [exists (m1 ++ m2); rewrite app_assoc; reflexivity |].
  split; [exact A2 | split; [exact V2 |]]. intros D HD.
  apply reach_app with (rs b g); [apply R1; exact (good_prefix _ _ _ HD) | apply R2, HD].
Qed.

Definition advance b : Prop :=
  b <= len -> forall a, a <= b -> forall bk f j, archive bk -> valid bk a f ->
    exists bk' g cs, endpoint bk a f bk' b g cs /\ forall x, ancestor a x b j -> g j = f x.

Definition single_step n : Prop :=
  forall bk f j, archive bk -> valid bk n f ->
    exists bk' g cs, endpoint bk n f bk' (S n) g cs /\ forall x, wired n j x -> g j = f x.

(* ---------- The quiet step ---------- *)

Lemma valid_route bk n X f : n < len -> chart_next n X -> belowC (wd n) X -> valid bk n f ->
  valid bk (S n) (fun j => f (owner X j)).
Proof.
  intros Hn HX HB V j Hj. rewrite (chart_width_next n X Hn HX) in Hj.
  pose proof (owner_below _ _ _ HB Hj) as Ho.
  rewrite (chart_owner n X j Hn HX Hj). unfold ext. destruct (Nat.eqb_spec (owner X j) (wd n)); [lia |].
  apply V, Ho.
Qed.

Lemma step_quiet n X : n < len -> ~ at_name (term n) -> ⟨(heap n) ∣ (chart n)⟩ ↦ ⟨(heap n) ∣ X⟩ -> single_step n.
Proof.
  intros Hn HN Hs bk f j A V. assert (HX : chart_next n X) by (apply CN_quiet; assumption).
  pose proof (chart_quiet_name n HN) as HN'.
  pose proof (below_step _ _ _ _ _ Hs HN' (chart_below n)) as HB.
  exists bk, (fun j => f (owner X j)), []. split.
  - destruct (kind_quiet n Hn HN) as [Eh Ec].
    split; [unfold at_pos, pt; rewrite Eh, Ec; constructor |].
    split; [exists []; rewrite app_nil_r; reflexivity | split; [exact A | split; [exact (valid_route bk n X f Hn HX HB V) |]]].
    intros D HD rest T HT HO. cbn [encode map concat app].
    rewrite <- (rs_next n X f Hn HX) in HO. rewrite rs_chart.
    apply (usteps_observes rest _ _ (quiet_comp _ (heap n) _ _ (good_closed _ _ HD)
             (Q_step _ _ _ _ (fun H => HN' (at_name_map f _ H)) (map_step f _ _ _ _ Hs HN') (Q_refl _ _)))).
    exact HO.
  - intros x Hw. rewrite (wired_owner n X j x HX Hw). reflexivity.
Qed.

Lemma below_inV n V i : belowV n V -> In i (labelsV V) -> i < n.
Proof. intros H Hi. apply (proj1 (below_labels n)) in H. rewrite Forall_forall in H. auto. Qed.

Lemma below_inC n M i : belowC n M -> In i (labelsC M) -> i < n.
Proof. intros H Hi. apply (proj2 (below_labels n)) in H. rewrite Forall_forall in H. auto. Qed.

Lemma below_inH n H i : belowH n H -> In i (labelsH H) -> i < n.
Proof. intros HB Hi. apply below_labelsH in HB. rewrite Forall_forall in HB. auto. Qed.

Lemma nth_last {X} (l : list X) x : nth_error (l ++ [x]) (length l) = Some x.
Proof. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

Lemma nth_grow {X} (l more : list X) k x : nth_error l k = Some x -> nth_error (l ++ more) k = Some x.
Proof. intros E. rewrite nth_error_app1; [exact E | apply nth_error_Some; congruence]. Qed.

(* the state after a new copy p of an allocation at u, made with copies h *)
Lemma rs_alloc u Hx A Mx h p : u < len -> chart u = nplug Hx (New A Mx) ->
  rs (S u) (fun j => upd h (wd u) p (owner (nplug Hx (vsubst1 Mx (VCase (wd u)))) j)) =
  nplug (mapH h Hx) (vsubst1 (mapC h Mx) (VCase p)).
Proof.
  intros Hu E. rewrite <- (rs_next u _ (upd h (wd u) p) Hu (CN_new u Hx A Mx E)).
  destruct (chart_part u _ _ E) as [PR PH]. cbn [labelsC] in PR.
  rewrite mapH_nplug, map_vsubst1. cbn [mapV]. rewrite upd_eq.
  rewrite (mapH_on (upd h (wd u) p) h) by (intros i Hi; apply upd_ne; specialize (PH i Hi); lia).
  rewrite ((proj2 (map_on (upd h (wd u) p) h)) Mx) by (intros i Hi; apply upd_ne; specialize (PR i Hi); lia).
  reflexivity.
Qed.

(* the valuation just after an allocation at u is valid when the new copy is *)
Lemma valid_alloc bk u Hx A Mx h p c e : u < len -> chart u = nplug Hx (New A Mx) ->
  (forall j, j < wd u -> exists c' e', nth_error bk (h j) = Some (c', e') /\ supply (born c') = lab u j) ->
  nth_error bk p = Some (c, e) -> supply (born c) = length (heap u) ->
  valid bk (S u) (fun j => upd h (wd u) p (owner (nplug Hx (vsubst1 Mx (VCase (wd u)))) j)).
Proof.
  intros Hu E Hh Ep Sp i Hi. pose proof (CN_new u Hx A Mx E) as HX.
  rewrite (chart_width_next u _ Hu HX) in Hi.
  pose proof (chart_owner u _ i Hu HX Hi) as Ei. pose proof (chart_owner_le u _ i HX Hi) as Le.
  unfold ext in Ei. destruct (Nat.eqb_spec (owner (nplug Hx (vsubst1 Mx (VCase (wd u)))) i) (wd u)) as [Ew | Nw].
  - rewrite Ew, upd_eq. exists c, e. split; [exact Ep | congruence].
  - rewrite upd_ne by exact Nw. rewrite Ei. apply Hh. lia.
Qed.

Lemma step_new n Hx A Mx : n < len -> chart n = nplug Hx (New A Mx) -> single_step n.
Proof.
  intros Hn E bk f j Ar V.
  pose proof (CN_new n Hx A Mx E) as HX.
  destruct (chart_part n _ _ E) as [PR PH]. cbn [labelsC] in PR.
  destruct (kind_new n Hx A Mx Hn E) as [Eh Ec].
  pose proof (chart_sc n ltac:(lia)) as Hsc. rewrite E in Hsc. apply sc_nplug in Hsc as [ScH ScM]. cbn [scC] in ScM.
  pose (e := Note (mapH f Hx) (mapC f Mx) KNothing).
  pose (cp := Copy (pt n) nothing).
  exists (bk ++ [(cp, e)]), (fun j => upd f (wd n) (length bk) (owner (nplug Hx (vsubst1 Mx (VCase (wd n)))) j)),
    [create (length bk)].
  split.
  - split.
    + econstructor; [| constructor]. unfold at_pos.
      replace (State (pt (S n)) (map fst (bk ++ [(cp, e)]))) with (register (map fst bk) (pt n) nothing).
      { rewrite <- (length_map (@fst copy note) bk). apply r_create. }
      unfold register, pt, cp. cbn [tick supply]. rewrite map_app, Eh, Ec, length_app. cbn. rewrite Nat.add_1_r. reflexivity.
    + split; [exists [(cp, e)]; reflexivity |]. split.
      * apply archive_snoc; [exact Ar |].
        exists n, Hx, A, Mx, f. do 5 (split; [first [exact Hn | exact E | reflexivity] |]). split.
        -- intros i Hi. split; [exact (valid_lt bk n f i V Hi) |].
           destruct (V i Hi) as (c' & e' & E' & Hs). exists c', e'. split; [apply nth_grow, E' | exact Hs].
        -- unfold note_ok, e. cbn [nH nM nkept].
           split; [apply mapH_into; intros i Hi; apply (valid_lt bk n f i V), PH, Hi |].
           split; [apply map_into; intros i Hi; apply (valid_lt bk n f i V), PR, Hi |].
           split; [apply sc_mapH, ScH |]. split; [rewrite (proj2 (sc_map f)); exact ScM | exact I].
      * split.
        -- apply (valid_alloc _ n Hx A Mx f (length bk) cp e Hn E); [| apply nth_last | reflexivity].
           intros i Hi. destruct (V i Hi) as (c' & e' & E' & Hs). exists c', e'. split; [apply nth_grow, E' | exact Hs].
        -- intros D HD. apply reach_one. intros rest T HT HO.
           pose proof (good_closed _ _ HD) as HDc.
           assert (Hc : D (length bk) = Copy' emptyWait emptyPay (compH (copyLib D) (mapH f Hx)) (compC (copyLib D) (mapC f Mx)))
             by (destruct HD as [_ HD']; rewrite (HD' (length bk) cp e (nth_last _ _)); reflexivity).
           rewrite rs_chart, E, mapH_nplug. cbn [mapC].
           apply (state_create_copy D HDc _ _ _ (length bk) rest T HT Hc).
           rewrite (rs_alloc n Hx A Mx f (length bk) Hn E) in HO. exact HO.
  - intros x Hw. rewrite (wired_owner n _ j x HX Hw). apply upd_ne.
    destruct Hw as (X' & _ & _ & _ & Hx'). lia.
Qed.

Lemma match_parts n Hx r t Vx Mx Bx : n <= len -> chart n = matchAt Hx r t Vx Mx Bx ->
  belowH (wd n) Hx /\ r < wd n /\ t < wd n /\ belowV (wd n) Vx /\ belowC (wd n) Mx /\ belowC (wd n) Bx /\
  scH 0 Hx /\ scV 0 Vx /\ scC 1 Mx.
Proof.
  intros Hn E. pose proof (chart_below n) as HB. rewrite E in HB. apply below_matchAt in HB.
  pose proof (chart_sc n Hn) as Hsc. rewrite E in Hsc. unfold matchAt in Hsc. apply sc_nplug in Hsc as [ScH ScR].
  cbn [scC scV] in ScR. tauto.
Qed.

Lemma step_miss n Hx r t Vx Mx Bx : n < len -> chart n = matchAt Hx r t Vx Mx Bx -> lab n r <> lab n t ->
  single_step n.
Proof.
  intros Hn E El bk f j Ar V.
  pose proof (CN_miss n Hx r t Vx Mx Bx E El) as HX.
  destruct (match_parts n Hx r t Vx Mx Bx ltac:(lia) E) as (HbH & Hr & Ht & HbV & HbM & HbB & _).
  destruct (kind_match n Hx r t Vx Mx Bx Hn E) as [Eh Ec].
  exists bk, (fun j => f (owner (nplug Hx Bx) j)), [miss (f t) (f r)]. split.
  - split.
    + econstructor; [| constructor]. unfold at_pos.
      replace (pt (S n)) with (next (pt n)) by (unfold next, pt; cbn [tick supply]; rewrite Eh, Ec; reflexivity).
      destruct (V t Ht) as (ct & et & Et & St). destruct (V r Hr) as (cr & er & Er & Sr).
      apply (r_miss _ _ _ _ _ _ (name_bk _ _ _ _ Et) (name_bk _ _ _ _ Er)). congruence.
    + split; [exists []; rewrite app_nil_r; reflexivity | split; [exact Ar | split]].
      * apply (valid_route bk n _ f Hn HX); [apply below_nplug; tauto | exact V].
      * intros D HD. apply reach_one. intros rest T HT HO.
        rewrite <- (rs_next n _ f Hn HX), mapH_nplug in HO.
        rewrite rs_chart, E. unfold matchAt. rewrite mapH_nplug. cbn [mapC mapV].
        apply (proj2 (state_miss D _ _ _ _ _ _ _ _ rest T)). auto.
  - intros x Hw. rewrite (wired_owner n _ j x HX Hw). reflexivity.
Qed.

(* ---------- A match of one name ---------- *)

Lemma nodup_app_r (x y : list nat) : NoDup (x ++ y) -> NoDup y.
Proof. induction x as [|a x IH]; cbn; intros H; [exact H | inversion H; auto]. Qed.

(* the payload's occurrences are not the receiver's *)
Lemma match_disjoint n Hx r t Vx Mx Bx : chart n = matchAt Hx r t Vx Mx Bx ->
  forall i, In i (labelsV Vx) -> ~ In i (labelsC Mx) /\ ~ In i (labelsH Hx).
Proof.
  intros E i Hi. assert (ND : NoDup (labelsC (chart n))) by (unfold chart; rewrite labels_enumerate; apply seq_NoDup).
  rewrite E in ND. unfold matchAt in ND. rewrite labels_nplug in ND. cbn [labelsC labelsV] in ND.
  rewrite <- !app_assoc in ND. cbn [app] in ND.
  inversion ND as [| ? ? _ ND1]; subst. inversion ND1 as [| ? ? _ ND2]; subst.
  pose proof (nodup_disjoint _ _ i ND2 Hi) as Hn.
  split; intros H; apply Hn; rewrite !in_app_iff; tauto.
Qed.

Definition offered (hold : bool) n : holds := if hold then payload (pt n) else receiver (pt n).

Definition saved_side (hold : bool) f Hx Vx Mx : kept :=
  if hold then KPayload (mapV f Vx) else KReceiver (mapH f Hx) (mapC f Mx).

(* freeze one side of the match at n: save it in a new copy, and replay from the name's
   allocation back to n, where the other side now has that copy *)
Lemma prepare n Hx r t Vx Mx Bx bk f (hold : bool) :
  n < len -> advance n -> chart n = matchAt Hx r t Vx Mx Bx -> lab n r = lab n t ->
  archive bk -> valid bk n f ->
  exists bk' g cs b0 H0 M0, endpoint bk n f bk' n g cs /\
    nth_error bk' (g (if hold then r else t)) = Some (Copy b0 (offered hold n), Note H0 M0 (saved_side hold f Hx Vx Mx)).
Proof.
  intros Hn IH E El Ar V.
  destruct (match_parts n Hx r t Vx Mx Bx ltac:(lia) E) as (HbH & Hr & Ht & HbV & HbM & HbB & ScH & ScV & ScM).
  remember (if hold then t else r) as first eqn:Efirst.
  remember (if hold then r else t) as other eqn:Eother.
  assert (Hfirst : first < wd n) by (subst; destruct hold; assumption).
  assert (Hother : other < wd n) by (subst; destruct hold; assumption).
  assert (Elab : lab n other = lab n first) by (subst; destruct hold; congruence).
  destruct (V first Hfirst) as (c0 & e0 & E0 & S0).
  destruct (Ar _ _ _ E0) as (u & Hu & A & Mu & h & Hun & Eu & Eb & EH & EM & Hh & Ok0).
  assert (Hq : f first < length bk) by (apply nth_error_Some; congruence).
  assert (Hlu : lab n first = length (heap u)) by (rewrite <- S0, Eb; reflexivity).
  assert (Hun' : u < n).
  { destruct (Nat.lt_ge_cases u n) as [| Hge]; [assumption |].
    pose proof (heap_mono n u Hge ltac:(lia)). pose proof (lab_below n first ltac:(lia) Hfirst). lia. }
  pose proof (CN_new u Hu A Mu Eu) as HXu.
  destruct (kind_new u Hu A Mu Hun Eu) as [Ehu Ecu].
  pose (c1 := Copy (born c0) (offered hold n)).
  pose (e1 := Note (nH e0) (nM e0) (saved_side hold f Hx Vx Mx)).
  pose (bk0 := bk ++ [(c1, e1)]).
  pose (h' := fun j => upd h (wd u) (length bk) (owner (nplug Hu (vsubst1 Mu (VCase (wd u)))) j)).
  assert (V0 : valid bk0 (S u) h').
  { apply (valid_alloc _ u Hu A Mu h (length bk) c1 e1 Hun Eu); [| apply nth_last | cbn; rewrite Eb; reflexivity].
    intros i Hi. destruct (Hh i Hi) as (_ & c' & e' & E' & Hs). exists c', e'. split; [apply nth_grow, E' | exact Hs]. }
  assert (Ar0 : archive bk0).
  { apply archive_snoc; [exact Ar |].
    exists u, Hu, A, Mu, h. split; [exact Hun | split; [exact Eu | split; [exact Eb | split; [exact EH | split; [exact EM |]]]]].
    split.
    - intros i Hi. destruct (Hh i Hi) as (Hlt & c' & e' & E' & Hs). split; [lia |].
      exists c', e'. split; [apply nth_grow, E' | exact Hs].
    - destruct Ok0 as (O1 & O2 & O3 & O4 & _). unfold note_ok, e1. cbn [nH nM nkept].
      split; [apply (below_mono_H (f first)); [lia | exact O1] |].
      split; [apply (proj2 (below_mono (f first) (length bk) ltac:(lia))); exact O2 |].
      split; [exact O3 | split; [exact O4 |]].
      assert (Hv : forall i, i < wd n -> f i < length bk) by (intros i Hi; exact (valid_lt bk n f i V Hi)).
      destruct hold; cbn [saved_side].
      + split; [apply map_intoV; intros i Hi; apply Hv, (below_inV _ _ _ HbV Hi) |].
        rewrite (proj1 (sc_map f)). exact ScV.
      + split; [apply mapH_into; intros i Hi; apply Hv, (below_inH _ _ _ HbH Hi) |].
        split; [apply map_into; intros i Hi; apply Hv, (below_inC _ _ _ HbM Hi) |].
        split; [apply sc_mapH, ScH | rewrite (proj2 (sc_map f)); exact ScM]. }
  destruct (IH ltac:(lia) (S u) Hun' bk0 h' other Ar0 V0) as (bk' & g & cs1 & End1 & Mark).
  destruct (old_has_ancestor (S u) n other Hun' ltac:(lia) Hother) as [x Anc].
  { rewrite Elab, Hlu, Ehu, length_app. cbn. lia. }
  assert (Hg : g other = length bk).
  { rewrite (Mark x Anc). unfold h'.
    pose proof (ancestor_start _ _ _ _ Anc) as Hxw.
    rewrite (chart_width_next u _ Hun HXu) in Hxw.
    rewrite (born_key u _ x Hun HXu Hxw); [apply upd_eq |].
    rewrite <- (ancestor_label (S u) x n other ltac:(lia) Anc), Elab. exact Hlu. }
  destruct c0 as [b0 hd0]. cbn [born] in Eb.
  exists bk', g, ((if hold then push (f t) (length bk) else pull (f t) (f r) (length bk)) :: cs1), b0, (nH e0), (nM e0).
  split.
  - change (_ :: cs1) with ([if hold then push (f t) (length bk) else pull (f t) (f r) (length bk)] ++ cs1).
    eapply endpoint_app; [| exact End1]. split.
    + econstructor; [| constructor]. unfold at_pos.
      replace (State (pt (S u)) (map fst bk0)) with (register (map fst bk) b0 (offered hold n)).
      2: { unfold register, bk0, c1, pt. cbn [born tick supply]. rewrite map_app, Ehu, Ecu, Eb, length_app.
           cbn. rewrite Nat.add_1_r. reflexivity. }
      rewrite <- (length_map (@fst copy note) bk).
      destruct hold; subst first; unfold offered.
      * exact (r_push _ _ _ _ _ (nth_fst _ _ _ _ E0)).
      * exact (r_pull _ _ _ _ _ _ (nth_fst _ _ _ _ E0)).
    + split; [exists [(c1, e1)]; reflexivity | split; [exact Ar0 | split; [exact V0 |]]].
      intros D HD. pose proof (good_closed _ _ HD) as HDc. destruct HD as [_ HD'].
      pose proof (HD' _ _ _ (nth_grow _ [(c1, e1)] _ _ E0)) as D0.
      pose proof (HD' _ _ _ (nth_last bk (c1, e1))) as D1.
      destruct (compile_here D e0) as [Ch Cb]. rewrite <- D0 in Ch, Cb.
      assert (Hmade : made_at D (f first) (mapH h Hu) (mapC h Mu)) by (split; [rewrite Ch, EH | rewrite Cb, EM]; reflexivity).
      apply reach_one. intros rest T HT HO.
      unfold h' in HO. rewrite (rs_alloc u Hu A Mu h (length bk) Hun Eu) in HO.
      rewrite rs_chart, E. unfold matchAt. rewrite mapH_nplug. cbn [mapC mapV].
      destruct hold; subst first.
      * assert (Hc1 : D (length bk) = Copy' emptyWait (single (compV (copyLib D) (mapV f Vx))) (chere (D (f t))) (cbody (D (f t))))
          by (rewrite D1; unfold e1, compile; cbn [nkept saved_side nH nM]; rewrite Ch, Cb; reflexivity).
        apply (proj2 (state_push_native D HDc _ _ _ _ _ _ _ (length bk) rest T _ _ HT Hmade Hc1)).
        split; [reflexivity | exact HO].
      * assert (Hc1 : D (length bk) = Copy' (waiterOf (escape (compH (copyLib D) (mapH f Hx))) (UThunk (ULam (compC (copyLib D) (mapC f Mx)))))
                                             emptyPay (chere (D (f r))) (cbody (D (f r))))
          by (rewrite D1; unfold e1, compile; cbn [nkept saved_side nH nM]; rewrite Ch, Cb; reflexivity).
        apply (proj2 (state_pull_native D HDc _ _ _ _ _ _ _ _ (length bk) rest T _ _ HT Hmade Hc1)).
        split; [reflexivity | split; [reflexivity | exact HO]].
  - destruct End1 as (_ & [more ->] & _). rewrite Hg.
    apply nth_grow. exact (nth_last bk (c1, e1)).
Qed.

(* the saved side meets the replayed one at n *)
Lemma rendezvous n Hx r t Vx Mx Bx bk f g b0 H0 M0 (hold : bool) :
  n < len -> chart n = matchAt Hx r t Vx Mx Bx -> lab n r = lab n t ->
  archive bk -> valid bk n f -> valid bk n g ->
  nth_error bk (g (if hold then r else t)) = Some (Copy b0 (offered hold n), Note H0 M0 (saved_side hold f Hx Vx Mx)) ->
  endpoint bk n g bk (S n)
    (fun j => let i := owner (nplug Hx (vsubst1 Mx Vx)) j in
              if in_dec Nat.eq_dec i (labelsV Vx) then (if hold then f i else g i) else (if hold then g i else f i))
    [if hold then deliver (g t) (g r) else take (g t)].
Proof.
  intros Hn E El Ar Vf Vg Ent.
  pose proof (CN_hit n Hx r t Vx Mx Bx E El) as HX.
  destruct (match_parts n Hx r t Vx Mx Bx ltac:(lia) E) as (HbH & Hr & Ht & HbV & HbM & HbB & _).
  destruct (kind_match n Hx r t Vx Mx Bx Hn E) as [Eh Ec].
  pose (mix := fun i => if in_dec Nat.eq_dec i (labelsV Vx) then (if hold then f i else g i) else (if hold then g i else f i)).
  split.
  - econstructor; [| constructor]. unfold at_pos.
    replace (pt (S n)) with (next (pt n)) by (unfold next, pt; cbn [tick supply]; rewrite Eh, Ec; reflexivity).
    destruct hold; unfold offered in Ent.
    + exact (r_deliver _ _ _ _ _ _ (nth_fst _ _ _ _ Ent) eq_refl).
    + exact (r_take _ _ _ _ _ (nth_fst _ _ _ _ Ent) eq_refl).
  - split; [exists []; rewrite app_nil_r; reflexivity | split; [exact Ar | split]].
    + intros i Hi. rewrite (chart_width_next n _ Hn HX) in Hi.
      assert (HbX : belowC (wd n) (nplug Hx (vsubst1 Mx Vx))) by (apply below_nplug; split; [exact HbH | apply below_vsubst1; assumption]).
      pose proof (owner_below _ _ _ HbX Hi) as Ho.
      rewrite (chart_owner n _ i Hn HX Hi). unfold ext. destruct (Nat.eqb_spec (owner (nplug Hx (vsubst1 Mx Vx)) i) (wd n)); [lia |].
      cbn zeta. destruct (in_dec _ _ _), hold; [apply Vf | apply Vg | apply Vg | apply Vf]; exact Ho.
    + intros D HD. pose proof (good_closed _ _ HD) as HDc. destruct HD as [_ HD'].
      pose proof (HD' _ _ _ Ent) as DE.
      apply reach_one. intros rest T HT HO.
      change (fun j => _) with (fun j => mix (owner (nplug Hx (vsubst1 Mx Vx)) j)) in HO.
      rewrite <- (rs_next n _ mix Hn HX), mapH_nplug, map_vsubst1 in HO.
      assert (Mv : mapV mix Vx = mapV (if hold then f else g) Vx).
      { apply (proj1 (map_on _ _)). intros i Hi. unfold mix. destruct (in_dec _ _ _); [destruct hold; reflexivity | contradiction]. }
      assert (Mm : mapC mix Mx = mapC (if hold then g else f) Mx).
      { apply (proj2 (map_on _ _)). intros i Hi. unfold mix. destruct (in_dec _ _ _) as [Iv | _];
          [exfalso; exact (proj1 (match_disjoint n Hx r t Vx Mx Bx E i Iv) Hi) | destruct hold; reflexivity]. }
      assert (Mh : mapH mix Hx = mapH (if hold then g else f) Hx).
      { apply mapH_on. intros i Hi. unfold mix. destruct (in_dec _ _ _) as [Iv | _];
          [exfalso; exact (proj2 (match_disjoint n Hx r t Vx Mx Bx E i Iv) Hi) | destruct hold; reflexivity]. }
      rewrite Mv, Mm, Mh in HO.
      rewrite rs_chart, E. unfold matchAt. rewrite mapH_nplug. cbn [mapC mapV].
      destruct hold; unfold saved_side in DE.
      * apply (proj2 (state_deliver D HDc _ _ _ _ (mapV f Vx) _ _ _ _ rest T ltac:(rewrite DE; reflexivity))).
        split; [reflexivity | split; [reflexivity | exact HO]].
      * apply (proj2 (state_take_native D HDc _ _ _ _ _ _ (mapH f Hx) (mapC f Mx) _ rest T HT ltac:(rewrite DE; reflexivity))).
        split; [reflexivity | exact HO].
Qed.

Lemma step_hit n Hx r t Vx Mx Bx : n < len -> advance n -> chart n = matchAt Hx r t Vx Mx Bx ->
  lab n r = lab n t -> single_step n.
Proof.
  intros Hn IH E El bk f j Ar V.
  pose proof (CN_hit n Hx r t Vx Mx Bx E El) as HX.
  pose (hold := if in_dec Nat.eq_dec (owner (nplug Hx (vsubst1 Mx Vx)) j) (labelsV Vx) then true else false).
  destruct (prepare n Hx r t Vx Mx Bx bk f hold Hn IH E El Ar V) as (bk' & g & cs & b0 & H0 & M0 & End & Ent).
  pose proof End as (_ & [more Em] & Ar' & Vg & _).
  pose proof (rendezvous n Hx r t Vx Mx Bx bk' f g b0 H0 M0 hold Hn E El Ar' ltac:(rewrite Em; apply valid_grow, V) Vg Ent) as End2.
  eexists _, _, _. split; [exact (endpoint_app _ _ _ _ _ _ _ _ _ _ _ End End2) |].
  intros x Hw. rewrite <- (wired_owner n _ j x HX Hw). cbn zeta. unfold hold.
  destruct (in_dec Nat.eq_dec (owner (nplug Hx (vsubst1 Mx Vx)) j) (labelsV Vx)); reflexivity.
Qed.

(* ---------- The construction ---------- *)

Lemma step_case n : n < len -> advance n -> single_step n.
Proof.
  intros Hn IH. destruct (chart_exists n Hn) as (X & HX & _).
  destruct HX as [X HN Hs | Hx A Mx E | Hx r t Vx Mx Bx E El | Hx r t Vx Mx Bx E El].
  - exact (step_quiet n X Hn HN Hs).
  - exact (step_new n Hx A Mx Hn E).
  - exact (step_hit n Hx r t Vx Mx Bx Hn IH E El).
  - exact (step_miss n Hx r t Vx Mx Bx Hn E El).
Qed.

Theorem cover b : advance b.
Proof.
  induction b as [|n IH]; intros Hb a Ha bk f j Ar V.
  - assert (a = 0) as -> by lia. exists bk, f, []. split; [apply endpoint_refl; assumption |].
    intros x Hx. rewrite (ancestor_self _ _ _ Hx). reflexivity.
  - destruct (Nat.eq_dec a (S n)) as [-> | Ne].
    + exists bk, f, []. split; [apply endpoint_refl; assumption |].
      intros x Hx. rewrite (ancestor_self _ _ _ Hx). reflexivity.
    + destruct (chart_exists n ltac:(lia)) as (X & HX & _).
      destruct (IH ltac:(lia) a ltac:(lia) bk f (owner X j) Ar V) as (bk1 & g1 & cs1 & End1 & Pre).
      pose proof End1 as (_ & _ & A1 & V1 & _).
      destruct (step_case n ltac:(lia) IH bk1 g1 j A1 V1) as (bk2 & g2 & cs2 & End2 & Last).
      exists bk2, g2, (cs1 ++ cs2). split; [exact (endpoint_app _ _ _ _ _ _ _ _ _ _ _ End1 End2) |].
      intros x Hx. destruct (ancestor_last a x n j ltac:(lia) Hx) as (y & Ay & Wy).
      rewrite (Last y Wy). rewrite <- (wired_owner n X j y HX Wy) in Ay |- *. apply Pre, Ay.
Qed.

End Walk.

(* ---------- The table, built from the notes ---------- *)

Lemma note_closed D k e : lib_closed (copyLib D) -> note_ok k e -> entry_closed (compile D e).
Proof.
  intros Hl (_ & _ & O3 & O4 & Ok).
  assert (Hb : forall M, scC 1 M -> closed_v (UThunk (ULam (compC (copyLib D) M)))).
  { intros M HM σ. cbn [subst_uv subst_uc]. rewrite (body_closed _ M Hl HM). reflexivity. }
  destruct e as [H M []]; cbn [nkept compile nH nM] in *;
    (split; [| split; [| split; [apply compH_closed; assumption | apply body_closed; assumption]]]).
  - exact emptyWait_closed.
  - exact emptyPay_closed.
  - exact emptyWait_closed.
  - apply single_closed, comp_sc_closed; [exact Hl | apply Ok].
  - destruct Ok as (_ & _ & S1 & S2). apply waiterOf_closed; [apply escape_closed, compH_closed; assumption | apply Hb, S2].
  - exact emptyPay_closed.
Qed.

Lemma compile_below D D' k e : (forall j, j < k -> D j = D' j) -> note_ok k e -> compile D e = compile D' e.
Proof.
  intros E (O1 & O2 & _ & _ & Ok). destruct e as [H M []]; cbn [compile nkept nH nM] in *;
    rewrite (compH_below D D' k H E O1), (moved_comp D D' k M E O2); try reflexivity.
  - rewrite (proj1 (comp_below D D' k E) W (proj1 Ok)). reflexivity.
  - destruct Ok as (B1 & B2 & _). rewrite (compH_below D D' k Hr E B1), (moved_comp D D' k Mr E B2). reflexivity.
Qed.

Fixpoint build (notes : list note) (n : nat) : nat -> copyInfo :=
  match n with
  | 0 => fun _ => emptyEntry
  | S n => upd (build notes n) n (match nth_error notes n with Some e => compile (build notes n) e | None => emptyEntry end)
  end.

Lemma build_stable notes m k : k < m -> build notes m k = build notes (S k) k.
Proof.
  induction m as [|m IH]; intros Hk; [lia |].
  destruct (Nat.eq_dec k m) as [-> | Ne]; [reflexivity |].
  assert (Es : build notes (S m) k = build notes m k) by (cbn [build]; apply upd_ne; exact Ne).
  rewrite Es. apply IH. lia.
Qed.

Lemma build_closed notes (ok : forall k e, nth_error notes k = Some e -> note_ok k e) m k :
  entry_closed (build notes m k).
Proof.
  revert k. induction m as [|m IH]; intros k; [exact emptyEntry_closed |].
  cbn [build]. unfold upd. destruct (Nat.eqb k m); [| apply IH].
  destruct (nth_error notes m) as [e |] eqn:E; [| exact emptyEntry_closed].
  apply (note_closed _ m); [apply copyLib_closed, IH | exact (ok m e E)].
Qed.

Lemma good_exists bk : (forall k c e, nth_error bk k = Some (c, e) -> note_ok k e) -> exists D, good D bk.
Proof.
  intros Ok. set (notes := map snd bk).
  assert (Ok' : forall k e, nth_error notes k = Some e -> note_ok k e).
  { intros k e E. unfold notes in E. rewrite nth_error_map in E.
    destruct (nth_error bk k) as [[c e'] |] eqn:E'; cbn in E; inversion E; subst. exact (Ok _ _ _ E'). }
  exists (build notes (length bk)). split; [intros k; apply build_closed, Ok' |].
  intros k c e E. assert (Hk : k < length bk) by (apply nth_error_Some; congruence).
  rewrite build_stable by exact Hk. cbn [build]. rewrite upd_eq.
  assert (En : nth_error notes k = Some e) by (unfold notes; rewrite nth_error_map, E; reflexivity).
  rewrite En. apply (compile_below _ _ k); [| exact (Ok _ _ _ E)].
  intros j Hj. rewrite (build_stable notes k j Hj), (build_stable notes (length bk) j) by lia. reflexivity.
Qed.

Lemma archive_ok cfg len bk : archive cfg len bk -> forall k c e, nth_error bk k = Some (c, e) -> note_ok k e.
Proof. intros A k c e E. destruct (A k c e E) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok). exact Ok. Qed.

(* ---------- Completeness ---------- *)

Lemma labels_program P : program P -> labelsC P = [].
Proof.
  intros HP. pose proof (proj2 (typed_below L_OSum) _ _ _ _ HP) as HB. cbn [length] in HB.
  apply (proj2 (below_labels 0)) in HB. destruct (labelsC P) as [|i l]; [reflexivity |].
  inversion HB. lia.
Qed.

Theorem complete_proved P o : program P -> native P o ->
  exists s, certified s /\ observes s (compC (libOf allocV) P) (terminal_of o).
Proof.
  intros HP Hn.
  assert (Hr : exists Σ R, ⟨[] ∣ P⟩ ↦* ⟨Σ ∣ R⟩ /\ R = match o with OTrue => Halt VTru | OFalse => Halt VFls | OErr => Err end)
    by (destruct o; cbn in Hn; destruct Hn as [Σ Hs]; eauto).
  destruct Hr as (Σ & R & Hs & ER).
  destruct (steps_walk _ _ _ _ Hs) as (cfg & len & E0 & El & Hstep).
  assert (W0 : wd cfg 0 = 0) by (unfold wd, term, width; rewrite E0; cbn; rewrite (labels_program P HP); reflexivity).
  assert (A0 : archive cfg len []) by (intros k c e E; destruct k; discriminate).
  assert (V0 : valid cfg [] 0 (fun _ => 0)) by (intros j Hj; lia).
  destruct (cover P HP cfg len E0 Hstep len (le_n _) 0 ltac:(lia) [] (fun _ => 0) 0 A0 V0)
    as (bk & g & cs & (Wk & _ & Ar & _ & Rk) & _).
  destruct (good_exists bk (archive_ok _ _ _ Ar)) as [D HD].
  exists (encode cs). split.
  - exists cs. split; [| reflexivity]. apply walk_to_follows with (at_pos cfg bk len).
    unfold at_pos, pt, heap in Wk. rewrite E0 in Wk. cbn in Wk. exact Wk.
  - assert (Hend : observes [] (compC (copyLib D) (rs cfg len g)) (terminal_of o)).
    { unfold rs, term. rewrite El. cbn [snd]. rewrite ER.
      exists 0. destruct o; cbn; constructor; constructor. }
    pose proof (Rk D HD [] _ (obs_terminal_of o) Hend) as HO. rewrite app_nil_r in HO.
    assert (Hstart : rs cfg 0 (fun _ => 0) = P).
    { unfold rs, term. rewrite E0. cbn [snd]. rewrite <- (paintC_owner P) at 2. apply paintC_ext.
      unfold width. rewrite (labels_program P HP). cbn. lia. }
    rewrite Hstart in HO. rewrite <- (comp_program (copyLib D) (libOf allocV) P eq_refl HP). exact HO.
Qed.
