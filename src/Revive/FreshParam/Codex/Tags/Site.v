(* The first coordinate counts remaining inspections, the second the allocated
   names. The labels of the operational heap do not enter step selection. *)
From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import Translate OblTests.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Sound.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceTypes SourceSite FreshElimination.
Import ListNotations.
Definition accessible (x y : nat * nat) := fst y <= fst x /\ snd x <= snd y.
Definition stages : Predicates.frame.
Proof.
 refine (Frame (nat*nat) accessible _ _); unfold accessible; intros;intuition lia.
Defined.
Definition finite_heaps : site.
Proof.
 refine (Site stages fst (fun w=>repeat TBool (snd w)) _ _).
 - intros w v H;apply H.
 - intros w v H; rewrite !repeat_length; apply H.
Defined.
Lemma allocate : allocatable finite_heaps.
Proof.
 intros [r n]. exists (r, S n). split; [change (r<=r /\ n<=S n);lia|].
 split;[reflexivity|change (length (repeat TBool (S n))=length (repeat TBool n)+1);rewrite !repeat_length;lia].
Qed.
Definition atom_eq : property finite_heaps vl := fun w x y =>
 exists i, i<snd w /\ x=VName i /\ y=VName i.
Lemma live i w : i<snd w -> sv finite_heaps w (VName i).
Proof. intros Hi f F;cbn;f_equal;apply F. change (i<length (repeat TBool (snd w)));now rewrite repeat_length. Qed.
Definition atom : vobject finite_heaps.
Proof.
 refine (VObj _ (TCase TBool) atom_eq _ _ _ _).
 - intros w u x y [_ Hu] (i & Hi & -> & ->);exists i;repeat split;try reflexivity;lia.
 - intros w x y (i & Hi & -> & ->);exists i;auto.
 - intros w x y z (i & Hi & -> & ->) (j & Hj & E & ->);injection E as ->;exists j;auto.
 - intros w x y (i & Hi & -> & ->);split;apply live,Hi.
Defined.
Print Assumptions allocate.
Print Assumptions atom.
