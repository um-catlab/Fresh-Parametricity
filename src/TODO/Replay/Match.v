(* What a compiled match does on each command, and what a compiled allocation does.
   These put together the method lemmas of Methods.v. A compiled match
     recOSumU (dict of receiver copy q) (injU (dict of sender copy p) v) M N
   on the bits of one command does what the table in README.md says:
     miss p q       N
     deliver p q    M with the payload q carries
     take p         the saved receiver, on its own stack, with v
     push p c       back to just after the allocation of p's name, now as copy c carrying v
     pull p q c     back to just after the allocation of q's name, now as copy c waiting
                    with this receiver
   Each lemma also says which labels the script must name: on any other script the
   program loops. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO.Replay Require Import Code Script Methods.
Import ListNotations.

(* the dictionary of a copy: (send, recv) *)
Definition dictOf p wait pay here κ : uv := UPair (sendOf p wait pay here κ) (recvOf p wait pay here κ).

(* ---------- Labels on the script ---------- *)

Lemma strip_enc_inv m n s r : strip m (enc n ++ s) = Some r -> m = n /\ r = s.
Proof.
  revert m. induction n; intros [|m]; cbn; intros H; try discriminate.
  - inversion H; auto.
  - apply IHn in H as [-> ->]. auto.
Qed.

(* the script names copy n here *)
Lemma strip_names m n s r : strip m (enc n ++ s) = Some r <-> m = n /\ r = s.
Proof. split; [apply strip_enc_inv | intros [-> ->]; apply strip_enc]. Qed.

(* ---------- From the match to the send ---------- *)

(* the continuation the send gets: given the sender's tag, call the receiver *)
Definition ktOf (rcv : uv) (M N : uc) : uv :=
  UThunk (ULam (UApp (UApp (UApp (UForce (ren_uv shift rcv)) (var_uv 0))
                           (UThunk (ULam (ren_uc (up_ren shift) M))))
                     (UThunk (ren_uc shift N)))).

Lemma sh2_cancel X W V : subst_uv (scons W (scons V var_uv)) (ren_uv sh2 X) = X.
Proof. rewrite renSubst_uv. apply instId'_uv. Qed.

(* the shifts recOSumU puts on M and N, undone by the two components *)
Lemma sh3_M a b M :
  subst_uc (up_uv_uv (up_uv_uv (scons a (scons b var_uv)))) (ren_uc (up_ren sh3) M) = ren_uc (up_ren shift) M.
Proof.
  rewrite renSubst_uc, rinstInst'_uc. apply ext_uc. intros [|n]; reflexivity.
Qed.

Lemma sh3_N a b N :
  subst_uc (up_uv_uv (scons a (scons b var_uv))) (ren_uc sh3 N) = ren_uc shift N.
Proof.
  rewrite renSubst_uc, rinstInst'_uc. apply ext_uc. intros n; reflexivity.
Qed.

Lemma match_start snd rcv snd' rcv' v M N :
  recOSumU (UPair snd rcv) (injU (UPair snd' rcv') v) M N ⤳* callSend snd' v (ktOf rcv M N).
Proof.
  eapply USt_step; [apply US_RecProd |]. unfold usubst2. cbn [subst_uc]. rewrite sh2_cancel.
  unfold injU at 1.
  eapply USt_step; [apply US_App, US_Force |].
  eapply USt_step; [apply US_App, US_RecProd |]. unfold usubst2. cbn [subst_uc subst_uv].
  rewrite sh2_cancel, sh3_M, sh3_N. apply USt_refl.
Qed.

Lemma shift_N t N : subst_uc (scons t var_uv) (ren_uc shift N) = N.
Proof. rewrite renSubst_uc. apply instId'_uc. Qed.

Lemma shift_M t M : subst_uc (up_uv_uv (scons t var_uv)) (ren_uc (up_ren shift) M) = M.
Proof. rewrite renSubst_uc. apply idSubst_uc. intros [|n]; reflexivity. Qed.

Lemma kt_call rcv M N t :
  UApp (UForce (ktOf rcv M N)) t ⤳* callRecv rcv t (UThunk (ULam M)) (UThunk N).
Proof.
  eapply USt_step; [apply US_App, US_Force |].
  eapply USt_step; [apply US_Beta |]. unfold usubst1, callRecv. cbn [subst_uc subst_uv].
  rewrite subst_shift1, shift_M, shift_N. apply USt_refl.
Qed.

(* calling λx. M *)
Lemma enter M d : UApp (UForce (UThunk (ULam M))) d ⤳* usubst1 M d.
Proof. eapply USt_step; [apply US_App, US_Force |]. eapply USt_step; [apply US_Beta | apply USt_refl]. Qed.

(* a saved payload, given λx. M *)
Lemma single_give w M : UApp (UForce (single w)) (UThunk (ULam M)) ⤳* usubst1 M w.
Proof.
  eapply USt_step; [apply US_App, US_Force |]. eapply USt_step; [apply US_Beta |].
  unfold usubst1 at 1. cbn [subst_uc subst_uv]. rewrite subst_shift1. apply enter.
Qed.

Lemma force_thunk N : UForce (UThunk N) ⤳* N.
Proof. eapply USt_step; [apply US_Force | apply USt_refl]. Qed.

(* rewrite with a run of steps under the stack h *)
Ltac run_to h H := rewrite (usteps_observes _ _ _ (plug_usteps h _ _ H)).
Ltac run_in h H O := rewrite (usteps_observes _ _ _ (plug_usteps h _ _ H)) in O.

(* the compiled match, with receiver copy q and sender copy p *)
Definition matchOf (q p : nat) (wq pq hq κq wp pp hp κp v : uv) (M N : uc) : uc :=
  recOSumU (dictOf q wq pq hq κq) (injU (dictOf p wp pp hp κp) v) M N.

(* the start of every match: the send hands its tag to the receiver *)
Lemma match_recv h q p wq pq hq κq wp pp hp κp v M N s T :
  observes (enc 2 ++ s) (plug h (matchOf q p wq pq hq κq wp pp hp κp v M N)) T <->
  observes s (plug h (callRecv (recvOf q wq pq hq κq) (tag ⌜p⌝) (UThunk (ULam M)) (UThunk N))) T.
Proof.
  unfold matchOf, dictOf. run_to h (match_start (sendOf q wq pq hq κq) (recvOf q wq pq hq κq)
    (sendOf p wp pp hp κp) (recvOf p wp pp hp κp) v M N).
  rewrite send_go. run_to h (kt_call (recvOf q wq pq hq κq) M N (tag ⌜p⌝)). reflexivity.
Qed.

(* ---------- One lemma per command ---------- *)

(* miss a b: the names differ; run N *)
Lemma match_miss h q p wq pq hq κq wp pp hp κp v M N a b rest T :
  observes (bits (miss a b) ++ rest) (plug h (matchOf q p wq pq hq κq wp pp hp κp v M N)) T <->
  a = p /\ b = q /\ observes rest (plug h N) T.
Proof.
  cbn [bits]. rewrite <- !app_assoc, match_recv, recv_miss. split.
  - intros (r1 & r2 & E1 & E2 & O).
    apply strip_enc_inv in E1 as [-> ->]. apply strip_enc_inv in E2 as [-> ->].
    split; [reflexivity | split; [reflexivity |]]. run_in h (force_thunk N) O. exact O.
  - intros (-> & -> & O). exists (enc q ++ rest), rest. rewrite !strip_enc.
    split; [reflexivity | split; [reflexivity |]]. run_to h (force_thunk N). exact O.
Qed.

(* deliver a b: the receiver's copy carries w; run M with w *)
Lemma match_deliver h q p wq w hq κq wp pp hp κp v M N a b rest T :
  observes (bits (deliver a b) ++ rest) (plug h (matchOf q p wq (single w) hq κq wp pp hp κp v M N)) T <->
  a = p /\ b = q /\ observes rest (plug h (usubst1 M w)) T.
Proof.
  cbn [bits]. rewrite <- !app_assoc, match_recv, recv_deliver. split.
  - intros (r1 & r2 & E1 & E2 & O).
    apply strip_enc_inv in E1 as [-> ->]. apply strip_enc_inv in E2 as [-> ->].
    split; [reflexivity | split; [reflexivity |]]. run_in h (single_give w M) O. exact O.
  - intros (-> & -> & O). exists (enc q ++ rest), rest. rewrite !strip_enc.
    split; [reflexivity | split; [reflexivity |]]. run_to h (single_give w M). exact O.
Qed.

(* take a: the sender's copy holds a receiver λx. M0, saved with its stack h0; run M0 with v there *)
Lemma match_take h h0 M0 q p wq pq hq κq pp hp κp v M N a rest T : obs T ->
  observes (bits (take a) ++ rest)
    (plug h (matchOf q p wq pq hq κq (waiterOf (escape h0) (UThunk (ULam M0))) pp hp κp v M N)) T <->
  a = p /\ observes rest (plug h0 (usubst1 M0 v)) T.
Proof.
  intros HT. cbn [bits]. rewrite <- !app_assoc. unfold matchOf, dictOf.
  run_to h (match_start (sendOf q wq pq hq κq) (recvOf q wq pq hq κq)
    (sendOf p (waiterOf (escape h0) (UThunk (ULam M0))) pp hp κp)
    (recvOf p (waiterOf (escape h0) (UThunk (ULam M0))) pp hp κp) v M N).
  rewrite send_take. split.
  - intros (r & E & O). apply strip_enc_inv in E as [-> ->]. split; [reflexivity |].
    apply (waiter_jump h0 h _ _ _ _ HT) in O. run_in h0 (enter M0 v) O. exact O.
  - intros (-> & O). exists rest. rewrite strip_enc. split; [reflexivity |].
    apply (waiter_jump h0 h _ _ _ _ HT). run_to h0 (enter M0 v). exact O.
Qed.

(* push a c: save v, and go back to just after the allocation of the sender's name
   (stack hk, rest of the program λk. M0), as the new copy c carrying v *)
Lemma match_push h hk M0 q p wq pq hq κq wp pp v M N a c rest T : obs T ->
  observes (bits (push a c) ++ rest)
    (plug h (matchOf q p wq pq hq κq wp pp (escape hk) (UThunk (ULam M0)) v M N)) T <->
  a = p /\ observes rest
    (plug hk (usubst1 M0 (dictOf c emptyWait (single v) (escape hk) (UThunk (ULam M0))))) T.
Proof.
  intros HT. cbn [bits]. rewrite <- !app_assoc. unfold matchOf, dictOf at 2.
  run_to h (match_start (sendOf q wq pq hq κq) (recvOf q wq pq hq κq)
    (sendOf p wp pp (escape hk) (UThunk (ULam M0))) (recvOf p wp pp (escape hk) (UThunk (ULam M0))) v M N).
  rewrite (send_push h hk p wp pp (UThunk (ULam M0)) v _ _ T HT). split.
  - intros (r & E & O). apply strip_enc_inv in E as [-> ->]. split; [reflexivity |].
    rewrite run_read in O. run_in hk (enter M0 (dictOf c emptyWait (single v) (escape hk) (UThunk (ULam M0)))) O.
    exact O.
  - intros (-> & O). exists (enc c ++ rest). rewrite strip_enc. split; [reflexivity |].
    rewrite run_read. run_to hk (enter M0 (dictOf c emptyWait (single v) (escape hk) (UThunk (ULam M0)))).
    exact O.
Qed.

(* pull a b c: save this receiver (stack h, λx. M), and go back to just after the allocation
   of the receiver's name (stack hk, rest of the program λk. M0), as the new copy c waiting *)
Lemma match_pull h hk M0 q p wq pq wp pp hp κp v M N a b c rest T : obs T ->
  observes (bits (pull a b c) ++ rest)
    (plug h (matchOf q p wq pq (escape hk) (UThunk (ULam M0)) wp pp hp κp v M N)) T <->
  a = p /\ b = q /\ observes rest
    (plug hk (usubst1 M0 (dictOf c (waiterOf (escape h) (UThunk (ULam M))) emptyPay (escape hk) (UThunk (ULam M0))))) T.
Proof.
  intros HT. cbn [bits]. rewrite <- !app_assoc, match_recv.
  rewrite (recv_pull h hk q p wq pq (UThunk (ULam M0)) _ _ _ T HT). split.
  - intros (r1 & r2 & E1 & E2 & O).
    apply strip_enc_inv in E1 as [-> ->]. apply strip_enc_inv in E2 as [-> ->].
    split; [reflexivity | split; [reflexivity |]].
    rewrite run_read in O. run_in hk (enter M0 (dictOf c (waiterOf (escape h) (UThunk (ULam M))) emptyPay (escape hk) (UThunk (ULam M0)))) O.
    exact O.
  - intros (-> & -> & O). exists (enc q ++ enc c ++ rest), (enc c ++ rest). rewrite !strip_enc.
    split; [reflexivity | split; [reflexivity |]].
    rewrite run_read. run_to hk (enter M0 (dictOf c (waiterOf (escape h) (UThunk (ULam M))) emptyPay (escape hk) (UThunk (ULam M0)))).
    exact O.
Qed.

(* ---------- Allocation ---------- *)

(* create c: a new name, whose first copy c holds nothing; the rest of the program λk. M0
   runs with its dictionary, and the stack h is where later revisits come back to *)
Lemma new_create h M0 c rest T : obs T ->
  observes (bits (create c) ++ rest) (plug h (newU allocV M0)) T <->
  observes rest (plug h (usubst1 M0 (dictOf c emptyWait emptyPay (escape h) (UThunk (ULam M0))))) T.
Proof.
  intros HT. unfold newU. rewrite (alloc_create h (UThunk (ULam M0)) c rest T HT).
  run_to h (enter M0 (dictOf c emptyWait emptyPay (escape h) (UThunk (ULam M0)))). reflexivity.
Qed.
