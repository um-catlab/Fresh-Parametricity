(* What the library does on each command: one lemma per command, saying how the code
   behaves on that command's bits (Script.v). Completeness and reflection are both about
   these steps. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Fundamental.
From Revive.FreshParam.TODO.Replay Require Import Code Script.
Import ListNotations.

(* ---------- The dictionary of a copy ---------- *)

(* run, for the allocation whose escape is here and whose client is κ *)
Definition runIn (here κ : uv) : uc := subst_uc (scons here (scons κ var_uv)) runC.

(* the scope of the dictionary of copy p: tag, wait, pay, run, here, κ *)
Definition denv (p : nat) (wait pay here κ : uv) : nat -> uv :=
  scons (tag ⌜p⌝) (scons wait (scons pay (scons (UThunk (runIn here κ)) (scons here (scons κ var_uv))))).

Definition sendOf p wait pay here κ : uv := subst_uv (denv p wait pay here κ) sendV.
Definition recvOf p wait pay here κ : uv := subst_uv (denv p wait pay here κ) recvV.

(* calling send and recv *)
Definition callSend (snd v kt : uv) : uc := UApp (UApp (UForce snd) v) kt.
Definition callRecv (rcv t some none : uv) : uc := UApp (UApp (UApp (UForce rcv) t) some) none.

Lemma tag_ren m ξ : ren_uv ξ (tag ⌜m⌝) = tag ⌜m⌝.
Proof. rewrite rinstInst'_uv. apply tag_closed. Qed.

(* rewrite the program by one pure step under the stack, then compute its substitution *)
Lemma observes_step h M M' s T : M ⤳ M' -> observes s (plug h M) T <-> observes s (plug h M') T.
Proof. intros H. apply usteps_observes, plug_usteps, ustep1, H. Qed.

Ltac ostep tac :=
  etransitivity; [apply observes_step; tac | unfold usubst1, usubst2; cbn [subst_uc subst_uv]].

(* ---------- Calling a method ---------- *)

Lemma beta2 X v w : usubst1 (subst_uc (up_uv_uv (scons v var_uv)) X) w = subst_uc (scons w (scons v var_uv)) X.
Proof.
  unfold usubst1. rewrite substSubst_uc. apply ext_uc. intros [|[|n]]; cbn; [reflexivity | apply subst_shift1 | reflexivity].
Qed.

(* a method of two arguments, in the scope γ *)
Lemma call2 h γ B v w s T :
  observes s (plug h (UApp (UApp (UForce (UThunk (ULam (ULam (subst_uc (up_uv_uv (up_uv_uv γ)) B))))) v) w)) T <->
  observes s (plug h (subst_uc (scons w (scons v γ)) B)) T.
Proof.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))).
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Beta _ _))).
  unfold usubst1 at 1. cbn [subst_uc].
  rewrite (observes_step h _ _ _ _ (US_Beta _ _)).
  rewrite beta2. fold (usubst2 (subst_uc (up_uv_uv (up_uv_uv γ)) B) v w). rewrite usubst2_up. reflexivity.
Qed.

Lemma beta3 X u v w :
  usubst1 (subst_uc (up_uv_uv (scons v var_uv)) (subst_uc (up_uv_uv (up_uv_uv (scons u var_uv))) X)) w =
  subst_uc (scons w (scons v (scons u var_uv))) X.
Proof. rewrite beta2. exact (usubst2_up (scons u var_uv) X v w). Qed.

Lemma up3 γ M u v w :
  subst_uc (scons w (scons v (scons u var_uv))) (subst_uc (up_uv_uv (up_uv_uv (up_uv_uv γ))) M) =
  subst_uc (scons w (scons v (scons u γ))) M.
Proof.
  rewrite substSubst_uc. apply ext_uc. intros [|[|[|n]]]; try reflexivity.
  first [ (unfold up_uv_uv, funcomp; cbv [scons]; rewrite !renSubst_uv; apply instId'_uv) | (asimpl; reflexivity) | (unfold funcomp; asimpl; reflexivity) ].
Qed.

(* a method of three arguments, in the scope γ *)
Lemma call3 h γ B u v w s T :
  observes s (plug h (UApp (UApp (UApp (UForce (UThunk (ULam (ULam (ULam (subst_uc (up_uv_uv (up_uv_uv (up_uv_uv γ))) B)))))) u) v) w)) T <->
  observes s (plug h (subst_uc (scons w (scons v (scons u γ))) B)) T.
Proof.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _))))).
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Beta _ _)))).
  unfold usubst1 at 1. cbn [subst_uc].
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Beta _ _))).
  unfold usubst1 at 1. cbn [subst_uc].
  rewrite (observes_step h _ _ _ _ (US_Beta _ _)).
  rewrite beta3, up3. reflexivity.
Qed.

(* a tag checks its label, then forces what it was given *)
Lemma tag_check h p u s T :
  observes s (plug h (UApp (UForce (tag ⌜p⌝)) u)) T <->
  exists r, strip p s = Some r /\ observes r (plug h (UForce u)) T.
Proof. rewrite (usteps_observes _ _ _ (tag_force h p _)). apply chk_observes. Qed.

(* a tag checks its label, then runs what it was given *)
Lemma tag_then h p c s T :
  observes s (plug h (UApp (UForce (tag ⌜p⌝)) (UThunk c))) T <->
  exists r, strip p s = Some r /\ observes r (plug h c) T.
Proof.
  rewrite (usteps_observes _ _ _ (tag_force h p _)), chk_observes.
  split; intros (r & E & O); exists r; split; try exact E.
  - apply (observes_step h _ _ _ _ (US_Force _)), O.
  - apply (observes_step h _ _ _ _ (US_Force _)), O.
Qed.

(* the saved receiver: λx. esc (some x) *)
Definition waiterOf (esc some : uv) : uv :=
  UThunk (ULam (UApp (UForce (ren_uv shift esc)) (UThunk (UApp (UForce (ren_uv shift some)) (var_uv 0))))).

Lemma subst_catch σ B : subst_uc σ (UCatch B) = UCatch (subst_uc (up_uv_uv σ) B).
Proof. reflexivity. Qed.

Lemma Ω_closed σ : subst_uc σ Ω = Ω.
Proof. reflexivity. Qed.

Lemma subst_single σ v : subst_uv σ (single v) = single (subst_uv σ v).
Proof. unfold single. cbn [subst_uv subst_uc]. rewrite up_shift. reflexivity. Qed.

Lemma emptyWait_closed σ : subst_uv σ emptyWait = emptyWait.
Proof. reflexivity. Qed.

Lemma emptyPay_closed σ : subst_uv σ emptyPay = emptyPay.
Proof. reflexivity. Qed.

(* ---------- Send ---------- *)

Definition sendBody : uc := UChoose Ω (UChoose Ω (UChoose sendGo (UChoose sendPush (UChoose sendTake Ω)))).
Definition recvBody : uc :=
  UChoose Ω (UChoose Ω (UChoose Ω (UChoose Ω (UChoose Ω
    (UChoose recvMiss (UChoose recvDeliver (UChoose recvPull Ω))))))).

Lemma sendOf_eq p wait pay here κ :
  sendOf p wait pay here κ = UThunk (ULam (ULam (subst_uc (up_uv_uv (up_uv_uv (denv p wait pay here κ))) sendBody))).
Proof. reflexivity. Qed.

Lemma recvOf_eq p wait pay here κ :
  recvOf p wait pay here κ = UThunk (ULam (ULam (ULam (subst_uc (up_uv_uv (up_uv_uv (up_uv_uv (denv p wait pay here κ)))) recvBody)))).
Proof. reflexivity. Qed.

(* read the kind: take the branch it names *)
Ltac read_kind :=
  cbn [enc repeat app]; repeat (rewrite choose_observes; cbn [select hd advance tl]).

(* the scope of a method call, as a substitution *)
Ltac compute_scope :=
  cbn [subst_uc subst_uv scons denv]; rewrite ?Ω_closed, ?subst_single, ?emptyWait_closed, ?emptyPay_closed;
  cbn [subst_uv scons].

Lemma subst_waiter esc none some γ :
  subst_uv (scons esc (scons none (scons some γ))) waiter = waiterOf esc some.
Proof. reflexivity. Qed.

Lemma send_go h p wait pay here κ v kt s T :
  observes (enc 2 ++ s) (plug h (callSend (sendOf p wait pay here κ) v kt)) T <->
  observes s (plug h (UApp (UForce kt) (tag ⌜p⌝))) T.
Proof.
  unfold callSend. rewrite sendOf_eq, call2. unfold sendBody. compute_scope. read_kind.
  unfold sendGo. compute_scope. reflexivity.
Qed.

Lemma send_take h p wait pay here κ v kt s T :
  observes (enc 4 ++ s) (plug h (callSend (sendOf p wait pay here κ) v kt)) T <->
  exists r, strip p s = Some r /\ observes r (plug h (UApp (UForce wait) v)) T.
Proof.
  unfold callSend. rewrite sendOf_eq, call2. unfold sendBody. compute_scope. read_kind.
  unfold sendTake. compute_scope. apply tag_then.
Qed.

Lemma send_push h hk p wait pay κ v kt s T : obs T ->
  observes (enc 3 ++ s) (plug h (callSend (sendOf p wait pay (escape hk) κ) v kt)) T <->
  exists r, strip p s = Some r /\
    observes r (plug hk (UApp (UApp (runIn (escape hk) κ) (single v)) emptyWait)) T.
Proof.
  intros HT. unfold callSend. rewrite sendOf_eq, call2. unfold sendBody. compute_scope. read_kind.
  unfold sendPush. compute_scope. rewrite tag_then.
  split; intros (r & E & O); exists r; split; try exact E.
  - apply (escape_obsEq h hk _ r T HT) in O. apply (observes_step hk _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))), O.
  - apply (escape_obsEq h hk _ r T HT). apply (observes_step hk _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))), O.
Qed.


(* ---------- Receive ---------- *)

Lemma recv_miss h p q wait pay here κ some none s T :
  observes (enc 5 ++ s) (plug h (callRecv (recvOf p wait pay here κ) (tag ⌜q⌝) some none)) T <->
  exists r1 r2, strip q s = Some r1 /\ strip p r1 = Some r2 /\ observes r2 (plug h (UForce none)) T.
Proof.
  unfold callRecv. rewrite recvOf_eq, call3. unfold recvBody. compute_scope. read_kind.
  unfold recvMiss. compute_scope. rewrite tag_then.
  split; [intros (r1 & E1 & O); apply tag_check in O as (r2 & E2 & O); exists r1, r2; auto |].
  intros (r1 & r2 & E1 & E2 & O). exists r1. split; [exact E1 |]. apply tag_check. exists r2. auto.
Qed.

Lemma recv_deliver h p q wait pay here κ some none s T :
  observes (enc 6 ++ s) (plug h (callRecv (recvOf p wait pay here κ) (tag ⌜q⌝) some none)) T <->
  exists r1 r2, strip q s = Some r1 /\ strip p r1 = Some r2 /\ observes r2 (plug h (UApp (UForce pay) some)) T.
Proof.
  unfold callRecv. rewrite recvOf_eq, call3. unfold recvBody. compute_scope. read_kind.
  unfold recvDeliver. compute_scope. rewrite tag_then.
  split; [intros (r1 & E1 & O); apply tag_then in O as (r2 & E2 & O); exists r1, r2; auto |].
  intros (r1 & r2 & E1 & E2 & O). exists r1. split; [exact E1 |]. apply tag_then. exists r2. auto.
Qed.

Lemma recv_pull h hk p q wait pay κ some none s T : obs T ->
  observes (enc 7 ++ s) (plug h (callRecv (recvOf p wait pay (escape hk) κ) (tag ⌜q⌝) some none)) T <->
  exists r1 r2, strip q s = Some r1 /\ strip p r1 = Some r2 /\
    observes r2 (plug hk (UApp (UApp (runIn (escape hk) κ) emptyPay) (waiterOf (escape h) some))) T.
Proof.
  intros HT. unfold callRecv. rewrite recvOf_eq, call3. unfold recvBody. compute_scope. read_kind.
  unfold recvPull. rewrite subst_catch, (catch_obsEq h _ s T HT), usubst1_up.
  compute_scope. rewrite subst_waiter, tag_then.
  split.
  - intros (r1 & E1 & O). apply tag_then in O as (r2 & E2 & O). exists r1, r2.
    split; [exact E1 | split; [exact E2 |]].
    apply (escape_obsEq h hk _ r2 T HT) in O.
    apply (observes_step hk _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))), O.
  - intros (r1 & r2 & E1 & E2 & O). exists r1. split; [exact E1 |]. apply tag_then. exists r2. split; [exact E2 |].
    apply (escape_obsEq h hk _ r2 T HT).
    apply (observes_step hk _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))), O.
Qed.

(* the saved receiver, given a payload, jumps back to the receiver's stack *)
Lemma waiter_jump h h' some v s T : obs T ->
  observes s (plug h' (UApp (UForce (waiterOf (escape h) some)) v)) T <->
  observes s (plug h (UApp (UForce some) v)) T.
Proof.
  intros HT. unfold waiterOf.
  rewrite (observes_step h' _ _ _ _ (US_App _ _ _ (US_Force _))).
  rewrite (observes_step h' _ _ _ _ (US_Beta _ _)).
  unfold usubst1. cbn [subst_uc subst_uv]. rewrite !subst_shift1. cbn.
  apply (escape_obsEq h' h _ s T HT).
Qed.

(* ---------- Running a copy, and allocation ---------- *)

Definition runBody : uc := UApp (UForce readLabel) (UThunk (ULam (UApp (UForce (var_uv 5)) (UPair sendV recvV)))).

Lemma runIn_eq here κ :
  runIn here κ = UFix (ULam (ULam (subst_uc (up_uv_uv (up_uv_uv (up_uv_uv (scons here (scons κ var_uv))))) runBody))).
Proof. reflexivity. Qed.

Lemma subst_runBody τ :
  subst_uc τ runBody = UApp (UForce readLabel) (UThunk (ULam (subst_uc (up_uv_uv τ) (UApp (UForce (var_uv 5)) (UPair sendV recvV))))).
Proof. reflexivity. Qed.

(* two β-steps, in the scope γ *)
Lemma beta_both h γ B v w s T :
  observes s (plug h (UApp (UApp (ULam (ULam (subst_uc (up_uv_uv (up_uv_uv γ)) B))) v) w)) T <->
  observes s (plug h (subst_uc (scons w (scons v γ)) B)) T.
Proof.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Beta _ _))).
  unfold usubst1 at 1. cbn [subst_uc].
  rewrite (observes_step h _ _ _ _ (US_Beta _ _)).
  rewrite beta2. fold (usubst2 (subst_uc (up_uv_uv (up_uv_uv γ)) B) v w). rewrite usubst2_up. reflexivity.
Qed.

(* run pay wait reads the label p of the new copy, then gives κ its dictionary *)
Lemma run_read h here κ pay wait p s T :
  observes (enc p ++ s) (plug h (UApp (UApp (runIn here κ) pay) wait)) T <->
  observes s (plug h (UApp (UForce κ) (UPair (sendOf p wait pay here κ) (recvOf p wait pay here κ)))) T.
Proof.
  rewrite runIn_eq.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_App _ _ _ (US_Fix _)))).
  unfold usubst1 at 1. cbn [subst_uc].
  rewrite beta_both, up3, subst_runBody. unfold readLabel at 1.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Force _))).
  change UZero with ⌜0⌝. rewrite rd_observes, parse_enc. cbn [fst snd plus].
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Force _))).
  rewrite (observes_step h _ _ _ _ (US_Beta _ _)).
  rewrite usubst1_up. reflexivity.
Qed.

Lemma subst_allocBody κ :
  usubst1 (UChoose Ω (UChoose (UCatch (UApp (UApp runC emptyPay) emptyWait)) Ω)) κ =
  UChoose Ω (UChoose (UCatch (subst_uc (up_uv_uv (scons κ var_uv)) (UApp (UApp runC emptyPay) emptyWait))) Ω).
Proof. reflexivity. Qed.

(* create p: a new name, whose first copy p holds nothing *)
Lemma alloc_create h κ p s T : obs T ->
  observes (bits (create p) ++ s) (plug h (UApp (UForce allocV) κ)) T <->
  observes s (plug h (UApp (UForce κ)
    (UPair (sendOf p emptyWait emptyPay (escape h) κ) (recvOf p emptyWait emptyPay (escape h) κ)))) T.
Proof.
  intros HT. cbn [bits]. rewrite <- app_assoc. unfold allocV at 1.
  rewrite (observes_step h _ _ _ _ (US_App _ _ _ (US_Force _))).
  rewrite (observes_step h _ _ _ _ (US_Beta _ _)).
  rewrite subst_allocBody. read_kind.
  rewrite (catch_obsEq h _ _ T HT), beta2. cbn [subst_uc]. rewrite emptyPay_closed, emptyWait_closed.
  fold (runIn (escape h) κ). apply run_read.
Qed.
