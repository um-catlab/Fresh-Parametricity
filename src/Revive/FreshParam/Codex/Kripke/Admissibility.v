(* PL can establish admissibility at a particular world. Computation
   universals in the program model range over globally admissible spans.
   Relative biorthogonal closure extends a local predicate to such a span
   without changing its truth on typed arguments at any accessible world. *)
From Revive.FreshParam Require Import Syntax.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceSite SourceTypes.

Section closure.
Context (S : site).
Local Notation ws := (world S).
Local Notation rel := (property S cm).
Definition locally_closed (P Q R : rel) (w : ws) := forall u, next w u -> forall m n,
  P u m m -> Q u n n -> relative P Q R u m n -> R u m n.
Definition locally_agree {X} (P Q : property S X) (w : ws) := forall u, next w u -> forall x y, P u x y <-> Q u x y.
Lemma local_future {X} (P Q : property S X) w u : next w u -> locally_agree P Q w -> locally_agree P Q u.
Proof. intros H E v Hv. eapply E,follow; eassumption. Qed.
Lemma perp_agree (P Q : rel) w : locally_agree P Q w -> locally_agree (perp P) (perp Q) w.
Proof.
  intros H u Hu s t. split; intros HK j Hj m n HR; eapply HK; try exact Hj; apply (H j (follow _ _ _ Hu Hj)),HR.
Qed.
Lemma relative_agree (P P' Q Q' R R' : rel) w :
  locally_agree P P' w -> locally_agree Q Q' w -> locally_agree R R' w ->
  locally_agree (relative P Q R) (relative P' Q' R') w.
Proof.
  intros EP EQ ER u Hu m n. split; intros HC v Hv s t Hs Ht [HK [HJ HR]];
  eapply HC; try eassumption; split; try solve [apply (perp_agree _ _ _ EP v (follow _ _ _ Hu Hv)),HK];
  split; first [apply (perp_agree _ _ _ EQ v (follow _ _ _ Hu Hv)),HJ|apply (perp_agree _ _ _ ER v (follow _ _ _ Hu Hv)),HR].
Qed.
Lemma local_closed_iff P P' Q Q' R R' w :
  locally_agree P P' w -> locally_agree Q Q' w -> locally_agree R R' w ->
  locally_closed P Q R w <-> locally_closed P' Q' R' w.
Proof.
  intros EP EQ ER. pose proof (relative_agree _ _ _ _ _ _ _ EP EQ ER) as ET.
  split; intros H u Hu m n HP HQ HT; apply (ER _ Hu), H; try exact Hu;
      first [apply (EP _ Hu),HP|apply (EQ _ Hu),HQ|apply (ET _ Hu),HT].
Qed.
Lemma relative_idempotent (P Q R : rel) : contain (relative P Q (relative P Q R)) (relative P Q R).
Proof.
  intros w m n H u Hu s t Hs Ht HK. eapply H; try eassumption.
  destruct HK as [HL [HR Htest]]. split; [exact HL|split;[exact HR|]].
  intros v Hv p q Hpq. apply (Hpq v (stay v) s t); try (eapply legal_next; eassumption).
  split; [eapply perp_mono; eassumption|]. split; eapply perp_mono; eassumption.
Qed.
Theorem extend_admissible (P Q : cobject S) R w : monotone R -> locally_closed (ceq P) (ceq Q) R w ->
  exists T, comp_span S P Q T /\ forall u, next w u -> forall m n,
     ceq P u m m -> ceq Q u n n -> (R u m n <-> T u m n).
Proof.
  intros HM HC. exists (relative (ceq P) (ceq Q) R). split.
  - split; [apply tests_mono|]. split; [intro u; apply rel_tests_sat; apply cmono|].
    intros v m n _ _ HT. eapply relative_idempotent,HT.
  - intros u Hu m n Hp Hq. split; [eapply relative_intro,HM|apply HC;assumption].
Qed.
End closure.
Print Assumptions extend_admissible.
