(* A script that names the wrong kind of command loops. At an allocation only create is
   read; at a match every command but create is read; on an exhausted script, which reads
   zeros, nothing is. So the realizer, run on a script, does exactly what the script's next
   command says (Match.v), or nothing. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO.Replay Require Import Code Script Methods Match.
Import ListNotations.

(* ---------- At an allocation ---------- *)



(* the allocation reads its kind: only 1 goes on *)
Lemma alloc_kind h κ s T :
  observes s (plug h (UApp (UForce allocV) κ)) T -> exists rest, strip 1 s = Some rest.
Proof.
  unfold allocV at 1.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Force _))).
  rewrite (observes_step h _ _ _ _ (US_Beta _ _)).
  rewrite subst_allocBody, choose_observes.
  destruct s as [|[] s]; cbn [select hd advance tl]; [intros H; apply Ω_no_observes in H; contradiction | | intros H; apply Ω_no_observes in H; contradiction].
  rewrite choose_observes.
  destruct s as [|[] s]; cbn [select hd advance tl strip];
    [eauto | intros H; apply Ω_no_observes in H; contradiction | eauto].
Qed.

Lemma alloc_only_create h M0 c rest T :
  observes (bits c ++ rest) (plug h (newU allocV M0)) T -> exists p, c = create p.
Proof.
  unfold newU. intros H. apply alloc_kind in H as [r E].
  destruct c; cbn [bits enc repeat app strip] in E; try discriminate; eauto.
Qed.

Lemma alloc_exhausted h M0 T : ~ observes [] (plug h (newU allocV M0)) T.
Proof. unfold newU. intros H. apply alloc_kind in H as [r E]. discriminate. Qed.

(* ---------- At a match ---------- *)

Ltac no_obs H := apply Ω_no_observes in H; contradiction.

(* the send reads its kind: only 2, 3 and 4 go on *)
Lemma match_kind h q p wq pq hq κq wp pp hp κp v M N s T :
  observes s (plug h (matchOf q p wq pq hq κq wp pp hp κp v M N)) T ->
  exists rest, strip 2 s = Some rest \/ strip 3 s = Some rest \/ strip 4 s = Some rest.
Proof.
  unfold matchOf, dictOf.
  run_to h (match_start (sendOf q wq pq hq κq) (recvOf q wq pq hq κq)
    (sendOf p wp pp hp κp) (recvOf p wp pp hp κp) v M N).
  unfold callSend. rewrite sendOf_eq, call2. unfold sendBody. compute_scope.
  intros H. rewrite choose_observes in H.
  destruct s as [|[] s]; cbn [select hd advance tl strip] in H |- *; [no_obs H | | no_obs H].
  rewrite choose_observes in H.
  destruct s as [|[] s]; cbn [select hd advance tl strip] in H |- *; [no_obs H | | no_obs H].
  rewrite choose_observes in H.
  destruct s as [|[] s]; cbn [select hd advance tl strip] in H |- *; [eauto | | eauto].
  rewrite choose_observes in H.
  destruct s as [|[] s]; cbn [select hd advance tl strip] in H |- *; [eauto | | eauto].
  rewrite choose_observes in H.
  destruct s as [|[] s]; cbn [select hd advance tl strip] in H |- *; [eauto | no_obs H | eauto].
Qed.

Lemma match_no_create h q p wq pq hq κq wp pp hp κp v M N c rest T :
  observes (bits (create c) ++ rest) (plug h (matchOf q p wq pq hq κq wp pp hp κp v M N)) T -> False.
Proof.
  intros H. apply match_kind in H as [r [E | [E | E]]]; cbn [bits enc repeat app strip] in E; discriminate.
Qed.

Lemma match_exhausted h q p wq pq hq κq wp pp hp κp v M N T :
  ~ observes [] (plug h (matchOf q p wq pq hq κq wp pp hp κp v M N)) T.
Proof. intros H. apply match_kind in H as [r [E | [E | E]]]; discriminate. Qed.
