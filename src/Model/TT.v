(* ⊤⊤-closure of relations on realizer computations.
   A test is a pair of stacks; S^⊥ keeps the pairs that cannot tell S-related computations
   apart, and S^⊤⊤ relates the computations that no kept test can tell apart:
     perp S k k'  :=  ∀ (m, m') ∈ S.            plug k m ∼ plug k' m'
     TT S m m'    :=  ∀ (k, k') with perp S k k'.  plug k m ∼ plug k' m'
   where ∼ is agreement on every script and observation (Realizers/Execution.v).
   TT is monotone and idempotent, commutes with converse, and preserves PERs.
   For a relation S between two PERs P and Q, the relative closure TTr P Q S keeps only
   tests that are also stable on P (left) and Q (right), so it respects P and Q; S is
   closed relative to P and Q when it contains that closure on their domains.
   Closed relations are closed under anti-reduction along pure steps, relate ℧ to ℧ and fix₀ to fix₀,
   and contain fix whenever they contain all its approximants (fixpoint induction). *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Realizers Require Export Unwind.

Definition crel : Type := uc -> uc -> Prop.

(* ---------- Tests and closure ---------- *)

Definition perp (S : crel) (k k' : list uv) : Prop :=
  forall M M', S M M' -> obsEq (plug k M) (plug k' M').

Definition TT (S : crel) : crel := fun M M' =>
  forall k k', perp S k k' -> obsEq (plug k M) (plug k' M').

Definition TTclosed (S : crel) : Prop := forall M M', TT S M M' -> S M M'.

Lemma TT_incl S M M' : S M M' -> TT S M M'.
Proof. intros H k k' Hk. apply Hk, H. Qed.

Lemma perp_anti (S S' : crel) : (forall M M', S M M' -> S' M M') -> forall k k', perp S' k k' -> perp S k k'.
Proof. intros H k k' Hk M M' HM. apply Hk, H, HM. Qed.

Lemma TT_mono (S S' : crel) : (forall M M', S M M' -> S' M M') -> forall M M', TT S M M' -> TT S' M M'.
Proof. intros H M M' HT k k' Hk. apply HT. eapply perp_anti; eassumption. Qed.

(* the tests of TT S are those of S *)
Lemma perp_TT S k k' : perp S k k' -> perp (TT S) k k'.
Proof. intros Hk M M' HT. apply HT, Hk. Qed.

Lemma TT_idem S M M' : TT (TT S) M M' -> TT S M M'.
Proof. intros H k k' Hk. apply H, perp_TT, Hk. Qed.

Lemma TT_TTclosed S : TTclosed (TT S).
Proof. intros M M'. apply TT_idem. Qed.

Lemma TT_iff_gen (S S' : crel) : (forall M M', S M M' <-> S' M M') -> forall M M', TT S M M' <-> TT S' M M'.
Proof. intros E M M'. split; apply TT_mono; intros; apply E; assumption. Qed.

(* ---------- Converse and PERs ---------- *)

Definition cconv (S : crel) : crel := fun M M' => S M' M.

Lemma perp_conv S k k' : perp S k k' -> perp (cconv S) k' k.
Proof. intros Hk M M' HM. apply obsEq_sym, Hk, HM. Qed.

Lemma TT_conv S M M' : TT (cconv S) M M' <-> TT S M' M.
Proof.
  split; intros H k k' Hk.
  - apply obsEq_sym, H. intros N N' HN. apply obsEq_sym, Hk, HN.
  - apply obsEq_sym, H. apply perp_conv, Hk.
Qed.

(* a test of a PER is stable on each side *)
Lemma perp_diag_l (S : crel) :
  (forall M M', S M M' -> S M' M) -> (forall M M' M'', S M M' -> S M' M'' -> S M M'') ->
  forall k k', perp S k k' -> perp S k k.
Proof.
  intros Hsym Htr k k' Hk M M' HM.
  assert (HM' : S M' M') by (exact (Htr _ _ _ (Hsym _ _ HM) HM)).
  exact (obsEq_trans _ _ _ (Hk _ _ HM) (obsEq_sym _ _ (Hk _ _ HM'))).
Qed.

Lemma TT_sym (S : crel) : (forall M M', S M M' -> S M' M) -> forall M M', TT S M M' -> TT S M' M.
Proof.
  intros Hsym M M' H. apply TT_conv. revert H. apply TT_mono. intros N N' HN. apply Hsym, HN.
Qed.

Lemma TT_trans (S : crel) :
  (forall M M', S M M' -> S M' M) -> (forall M M' M'', S M M' -> S M' M'' -> S M M'') ->
  forall M M' M'', TT S M M' -> TT S M' M'' -> TT S M M''.
Proof.
  intros Hsym Htr M M' M'' H1 H2 k k' Hk.
  assert (Hk' : perp S k' k').
  { intros N N' HN. pose proof (Htr _ _ _ (Hsym _ _ HN) HN) as Hd.
    exact (obsEq_trans _ _ _ (obsEq_sym _ _ (Hk _ _ (Hsym _ _ HN))) (Hk _ _ Hd)). }
  exact (obsEq_trans _ _ _ (H1 _ _ Hk) (H2 _ _ Hk')).
Qed.

(* ---------- ⊤⊤ relative to two PERs ---------- *)

(* tests stable on P on the left and on Q on the right *)
Definition dperp (P Q S : crel) (k k' : list uv) : Prop :=
  perp P k k /\ perp Q k' k' /\ perp S k k'.

Definition TTr (P Q S : crel) : crel := fun M M' =>
  forall k k', dperp P Q S k k' -> obsEq (plug k M) (plug k' M').

(* S : P ↔ Q is closed: it relates every pair, from the domains of P and Q, that its
   stable tests cannot separate *)
Definition closedR (P Q S : crel) : Prop :=
  forall M M', P M M -> Q M' M' -> TTr P Q S M M' -> S M M'.

Lemma TTr_incl P Q S M M' : S M M' -> TTr P Q S M M'.
Proof. intros H k k' [_ [_ Hk]]. apply Hk, H. Qed.

Lemma TT_TTr P Q S M M' : TT S M M' -> TTr P Q S M M'.
Proof. intros H k k' [_ [_ Hk]]. apply H, Hk. Qed.

Lemma TTr_idem P Q S M M' : TTr P Q (TTr P Q S) M M' -> TTr P Q S M M'.
Proof.
  intros H k k' [HP [HQ Hk]]. apply H. split; [exact HP | split; [exact HQ |]].
  intros N N' HN. apply HN. exact (conj HP (conj HQ Hk)).
Qed.

Lemma TTr_mono P Q (S S' : crel) :
  (forall M M', S M M' -> S' M M') -> forall M M', TTr P Q S M M' -> TTr P Q S' M M'.
Proof. intros H M M' HT k k' [HP [HQ Hk]]. apply HT. exact (conj HP (conj HQ (perp_anti _ _ H _ _ Hk))). Qed.

Lemma TTr_sides (P Q P' Q' S : crel) :
  (forall M M', P M M' -> P' M M') -> (forall M M', Q M M' -> Q' M M') ->
  forall M M', TTr P Q S M M' -> TTr P' Q' S M M'.
Proof.
  intros HP HQ M M' HT k k' [H1 [H2 H3]]. apply HT.
  exact (conj (perp_anti _ _ HP _ _ H1) (conj (perp_anti _ _ HQ _ _ H2) H3)).
Qed.

Lemma TTr_conv P Q S M M' : TTr Q P (cconv S) M M' <-> TTr P Q S M' M.
Proof.
  split; intros H k k' [HP [HQ Hk]]; apply obsEq_sym, H.
  - refine (conj HQ (conj HP _)). intros N N' HN. apply obsEq_sym, Hk, HN.
  - exact (conj HQ (conj HP (perp_conv _ _ _ Hk))).
Qed.

(* the relative closure respects P on the left and Q on the right (saturation) *)
Lemma TTr_left (P Q S : crel) M1 M M' : P M1 M -> TTr P Q S M M' -> TTr P Q S M1 M'.
Proof.
  intros H1 H k k' Hk. destruct Hk as [HP [HQ HS]].
  exact (obsEq_trans _ _ _ (HP _ _ H1) (H k k' (conj HP (conj HQ HS)))).
Qed.

Lemma TTr_right (P Q S : crel) M M' M1 : TTr P Q S M M' -> Q M' M1 -> TTr P Q S M M1.
Proof.
  intros H H1 k k' Hk. destruct Hk as [HP [HQ HS]].
  exact (obsEq_trans _ _ _ (H k k' (conj HP (conj HQ HS))) (HQ _ _ H1)).
Qed.

(* for a PER, the closure relative to its own closure is its plain closure *)
Lemma TTr_id (X : crel) :
  (forall M M', X M M' -> X M' M) -> (forall M M' M'', X M M' -> X M' M'' -> X M M'') ->
  forall M M', TTr (TT X) (TT X) X M M' <-> TT X M M'.
Proof.
  intros Hsym Htr M M'. split; [| apply TT_TTr].
  intros H k k' Hk. apply H. split; [| split; [| exact Hk]].
  - apply perp_TT. exact (perp_diag_l X Hsym Htr k k' Hk).
  - apply perp_TT. apply (perp_diag_l X Hsym Htr k' k).
    intros N N' HN. apply obsEq_sym, Hk, Hsym, HN.
Qed.

(* ---------- Closed relations: anti-reduction, ℧, fixpoints ---------- *)

(* ℧ under any two stacks: both observe ℧ and nothing else, on every script *)
Lemma err_obsEq k k' : obsEq (plug k UErr) (plug k' UErr).
Proof.
  intros s T _. split; intros H.
  - rewrite (observes_det _ _ _ _ H (err_observes k s)). apply err_observes.
  - rewrite (observes_det _ _ _ _ H (err_observes k' s)). apply err_observes.
Qed.

Lemma TTr_antired P Q S M N M' N' : M ⤳* N -> M' ⤳* N' -> TTr P Q S N N' -> TTr P Q S M M'.
Proof.
  intros H H' HN k k' Hk s T HT.
  rewrite (usteps_obsEq k _ _ H s T HT), (usteps_obsEq k' _ _ H' s T HT).
  apply HN, HT. exact Hk.
Qed.

Lemma TT_antired S M N M' N' : TTclosed S -> M ⤳* N -> M' ⤳* N' -> S N N' -> S M M'.
Proof.
  intros HS H H' HN. apply HS. intros k k' Hk s T HT.
  rewrite (usteps_obsEq k _ _ H s T HT), (usteps_obsEq k' _ _ H' s T HT).
  apply Hk, HT. exact HN.
Qed.

Lemma closedR_antired P Q S M N M' N' :
  closedR P Q S -> P M M -> Q M' M' -> M ⤳* N -> M' ⤳* N' -> S N N' -> S M M'.
Proof.
  intros HC HM HM' H H' HN. apply HC; [assumption | assumption |].
  eapply TTr_antired; [eassumption | eassumption | apply TTr_incl, HN].
Qed.

Lemma closedR_err P Q S : closedR P Q S -> P UErr UErr -> Q UErr UErr -> S UErr UErr.
Proof.
  intros HC H1 H2. apply HC; [assumption | assumption |].
  intros k k' _. apply err_obsEq.
Qed.

Lemma closedR_fix0 P Q S M M' :
  closedR P Q S -> P (UFixN 0 M) (UFixN 0 M) -> Q (UFixN 0 M') (UFixN 0 M') -> S (UFixN 0 M) (UFixN 0 M').
Proof.
  intros HC H1 H2. apply HC; [assumption | assumption |].
  intros k k' _ s T _. split; intros E; exfalso; eapply fix0_no_observes; exact E.
Qed.

Lemma TT_err S : TTclosed S -> S UErr UErr.
Proof. intros HS. apply HS. intros k k' _. apply err_obsEq. Qed.

Lemma TT_fix0 S M M' : TTclosed S -> S (UFixN 0 M) (UFixN 0 M').
Proof.
  intros HS. apply HS. intros k k' _ s T _. split; intros E; exfalso; eapply fix0_no_observes; exact E.
Qed.

(* fixpoints are the limit of their approximants *)
Lemma closedR_fix_approx P Q S M M' :
  closedR P Q S -> P (UFix M) (UFix M) -> Q (UFix M') (UFix M') ->
  (forall n, S (UFixN n M) (UFixN n M')) -> S (UFix M) (UFix M').
Proof.
  intros HC H1 H2 Happ. apply HC; [assumption | assumption |].
  intros k k' (_ & _ & Hk) s T HT. split; intros H.
  - destruct (unwind_fix _ _ _ _ HT H) as [n Hn].
    apply (unwind_fixN _ n _ _ _ HT). apply (Hk _ _ (Happ n) s T HT), Hn.
  - destruct (unwind_fix _ _ _ _ HT H) as [n Hn].
    apply (unwind_fixN _ n _ _ _ HT). apply (Hk _ _ (Happ n) s T HT), Hn.
Qed.

Lemma TT_fix_approx S M M' : TTclosed S -> (forall n, S (UFixN n M) (UFixN n M')) -> S (UFix M) (UFix M').
Proof.
  intros HS Happ. apply HS. intros k k' Hk s T HT. split; intros H.
  - destruct (unwind_fix _ _ _ _ HT H) as [n Hn].
    apply (unwind_fixN _ n _ _ _ HT). apply (Hk _ _ (Happ n) s T HT), Hn.
  - destruct (unwind_fix _ _ _ _ HT H) as [n Hn].
    apply (unwind_fixN _ n _ _ _ HT). apply (Hk _ _ (Happ n) s T HT), Hn.
Qed.
