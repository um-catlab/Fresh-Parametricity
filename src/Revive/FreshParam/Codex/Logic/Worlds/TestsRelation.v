(* What an admissible computation relation can see of a payload relation.
   Equality of observations makes every set of complete tests difunctional.
   The domain hypotheses below are precisely those of PL admissibility. *)
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceClosure.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.

Definition difunctional {X} (R : X -> X -> Prop) :=
  forall a b c d, R a b -> R c b -> R c d -> R a d.

Theorem tests_difunctional S (K : property S stack) w : difunctional (tests K w).
Proof.
  intros a b c d Hab Hcb Hcd v E s t Hs Ht Hst.
  eapply compare_trans; [exact (Hab v E s t Hs Ht Hst)|].
  eapply compare_trans; [apply compare_sym; exact (Hcb v E s t Hs Ht Hst)|exact (Hcd v E s t Hs Ht Hst)].
Qed.

Lemma closed_rectangle S (P Q R : property S cm) : monotone R -> closed P Q R ->
  forall w a b c d, P w a a -> Q w d d -> R w a b -> R w c b -> R w c d -> R w a d.
Proof.
  intros Hmono Hclosed w a b c d Ha Hd Hab Hcb Hcd.
  apply Hclosed; [exact Ha|exact Hd|].
  eapply (tests_difunctional S (stable P Q R) w); eapply relative_intro; eassumption.
Qed.

Theorem computation_rectangle S B e (H : lawful S e) w a b c d :
  comp_eq S B (left S e) w a a -> comp_eq S B (right S e) w d d ->
  comp S B e w a b -> comp S B e w c b -> comp S B e w c d -> comp S B e w a d.
Proof.
  apply closed_rectangle.
  - apply (proj2 (interpretation_future S)),future_law,H.
  - apply (proj2 (all_closure S B)),H.
Qed.
Print Assumptions computation_rectangle.
