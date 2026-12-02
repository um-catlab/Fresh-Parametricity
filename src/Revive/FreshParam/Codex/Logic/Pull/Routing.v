(* To reproduce a finite computation it suffices to transport ONE chosen
   occurrence of an atom through any prefix. A match has two sources of
   occurrences: freeze the source of the requested occurrence, then replay to
   the other endpoint. Its new request concerns one key in a shorter prefix. *)
From Stdlib Require Import List PeanoNat Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Import Bidirectional Charts.
Import ListNotations.

Arguments new_form {z w} _ _.
Arguments new_wire {z w} _ _.
Arguments test_form {z w} _ _.
Arguments test_wire {z w} _ _.
Arguments rx {z w} _.
Arguments tx {z w} _.

Definition predecessor {z w} (E:action z w) j : option nat :=
  match E with
  | quiet _ _ wire _ _ _ _ => Some (wire j)
  | allocate _ _ b => new_wire b j
  | mismatch _ _ s _ _ | match_keys _ _ s _ _ _ => Some (test_wire s j)
  end.
Lemma port_origin z w (e:action z w) j : j<width w ->
 match predecessor e j with
 | Some k => k<width z /\ label w j=label z k
 | None => length (memory z)<=label w j
 end.
Proof.
 intro J;destruct e as [wire R T H S|b|s N H|s side E H];cbn [predecessor].
 - apply R,J.
 - pose proof (new_routed _ _ b _ J) as R. destruct (new_wire b j);auto;lia.
 - apply test_routed,J.
 - apply test_routed,J.
Qed.
Lemma grows z w (e:action z w) : length (memory z)<=length (memory w).
Proof.
 destruct e as [wire R T H S|b|s N H|s side E H].
 - rewrite H;lia.
 - rewrite (new_memory _ _ b (fun x=>x)),length_app;lia.
 - rewrite (test_after_heap _ _ s);lia.
 - rewrite (test_after_heap _ _ s);lia.
Qed.
Lemma grows_to W a b : a<=b -> length (memory (pos W a))<=length (memory (pos W b)).
Proof. induction 1;[lia|eapply Nat.le_trans;[eassumption|exact (grows _ _ (edge W _))]]. Qed.

Section fixed_run.
Variable W:walk.
Local Abbreviation P := (pos W).
Local Abbreviation E := (edge W).

Inductive ancestor a x : nat -> nat -> Prop :=
| own : x<width (P a) -> ancestor a x a x
| through n j k : ancestor a x n k -> j<width (P (S n)) ->
   predecessor (E n) j=Some k -> ancestor a x (S n) j.
Lemma ancestor_forward a x b j : ancestor a x b j -> a<=b.
Proof. induction 1;lia. Qed.
Lemma ancestor_last a x n j : a<=n -> ancestor a x (S n) j ->
 exists k, ancestor a x n k /\ predecessor (E n) j=Some k.
Proof. intros L H;inversion H;subst;[lia|eauto]. Qed.
Lemma ancestor_self a x j : ancestor a x a j -> x=j.
Proof.
 intro H;inversion H;subst;[reflexivity|].
 match goal with A:ancestor _ _ _ _ |- _ => pose proof (ancestor_forward _ _ _ _ A);lia end.
Qed.
Lemma old_has_ancestor a b j : a<=b -> j<width (P b) -> label (P b) j < length (memory (P a)) ->
 exists x, ancestor a x b j /\ label (P a) x=label (P b) j.
Proof.
 intros H;revert j;induction H as [|b order IH];intros j J Old.
 - exists j;split;[constructor;exact J|reflexivity].
 - pose proof (port_origin _ _ (E b) _ J) as R.
   destruct (predecessor (E b) j) as [k|] eqn:K.
   + destruct R as [Live Same]. destruct (IH k Live ltac:(lia)) as (x & A & X).
     exists x;split;[econstructor;eassumption|congruence].
   + pose proof (grows_to W a b order);lia.
Qed.
Lemma ancestor_start_live a x n j : ancestor a x n j -> x<width (P a).
Proof. induction 1;assumption. Qed.

Definition extends (d e:table) := forall k, In k d -> In k e.
Lemma extends_refl d : extends d d.
Proof. firstorder. Qed.
Lemma extends_cons d a : extends d (a::d).
Proof. firstorder using in_cons. Qed.
Lemma extends_trans d e u : extends d e -> extends e u -> extends d u.
Proof. firstorder. Qed.
Definition valid (d:table) (z:point) (f:valuation) := forall j, j<width z ->
 logical (f j)=label z j /\ exists k, In (f j,k) d.
Lemma valid_grows d e z f : extends d e -> valid d z f -> valid e z f.
Proof. intros I V j H;destruct (V j H) as (S & k & A);split;[exact S|exists k;apply I,A]. Qed.
Definition registered d p k := exists u (b:birth_chart (P u) (P (S u))) f,
 valid d (P u) f /\ logical p=length (memory (P u)) /\ born k=new_form b f.
Definition archive (d:table) := forall p k, In (p,k) d -> registered d p k.
Lemma registered_grows d e p k : extends d e -> registered d p k -> registered e p k.
Proof. intros I (u & b & f & V & L & B). exists u,b,f;split;[eapply valid_grows;eassumption|auto]. Qed.
Lemma register d p k : archive d -> registered d p k -> archive ((p,k)::d).
Proof.
 intros D K q c [Eq|I];eapply registered_grows;[apply extends_cons| |apply extends_cons|apply D,I].
 injection Eq as <- <-;assumption.
Qed.
Lemma record_origin d p (b:creation) t t' : registered d p (Cell b t) ->
 forall q, logical q=logical p -> registered d q (Cell b t').
Proof.
 intros (u & s & f & V & Name & Birth) q L. exists u,s,f;split;[exact V|split;[congruence|exact Birth]].
Qed.
Lemma valid_install d e z w (b:birth_chart z w) f p k : valid d z f -> extends d e ->
 logical p=length (memory z) -> In (p,k) e -> valid e w (install (new_wire b) f p).
Proof.
 intros V I Pid In j H. pose proof (new_routed _ _ b j H) as R.
 unfold install;destruct (new_wire b j) as [x|].
 - destruct R as [K L]; destruct (V x K) as [Tag [c C]];split;[congruence|exists c;apply I,C].
 - split;[congruence|eauto].
Qed.
Lemma original_key u (b:birth_chart (P u) (P (S u))) x :
 x<width (P (S u)) -> label (P (S u)) x=length (memory (P u)) ->
 new_wire b x=None.
Proof.
 intros X Tag;pose proof (new_routed _ _ b x X) as R.
 destruct (new_wire b x) as [j|];[|reflexivity];destruct R as [J L].
 pose proof (live W u j J);lia.
Qed.
Lemma valid_route d z w (wire:nat->nat) f : routed z w wire -> valid d z f -> valid d w (route wire f).
Proof.
 intros R V j J. destruct (R j J) as [K L];unfold route;rewrite L;apply V,K.
Qed.
Lemma valid_mix d z w side wire f g : routed z w wire -> valid d z f -> valid d z g ->
 valid d w (mix side wire f g).
Proof.
 intros R F G j J. destruct (R j J) as [K L]. unfold mix;rewrite L;
 destruct (side j);[apply G|apply F];assumption.
Qed.

Definition at_point d n f := State d (stamp (P n)) (memory (P n)) (draw (P n) f).
Lemma one st st' : move st st' -> run st st'.
Proof. intro H;eapply more;[constructor|exact H]. Qed.
Lemma append_run st q v : run st q -> run q v -> run st v.
Proof. intros H K;induction K;eauto using run. Qed.
Definition endpoint d a f e b g := run (at_point d a f) (at_point e b g) /\
 extends d e /\ archive e /\ valid e (P b) g.
Definition advance b := forall a, a<=b -> forall d f j,
 archive d -> valid d (P a) f -> exists e g,
 endpoint d a f e b g /\ forall x, ancestor a x b j -> g j=f x.

Definition single_step n (a:action (P n) (P (S n))) := forall d f j,
 archive d -> valid d (P n) f -> exists e g,
 endpoint d n f e (S n) g /\ forall x, predecessor a j=Some x -> g j=f x.

Lemma quiet_step n wire R T H S : single_step n (quiet _ _ wire R T H S).
Proof.
 intros d f j D V. exists d,(route wire f);split.
 - unfold endpoint. split.
   + unfold at_point;rewrite T,H. destruct (S f) as [Same|Step].
     * rewrite Same;constructor.
     * apply one,internal,Step.
   + split;[apply extends_refl|split;[exact D|eapply valid_route;eassumption]].
 - intros k K;cbn in K;injection K as <-;reflexivity.
Qed.
Lemma birth_step n (s:birth_chart (P n) (P (S n))) : single_step n (allocate _ _ s).
Proof.
 intros d f j D V.
 set (c:=new_form s f).
 set (p:=physical (length (memory (P n))) (length d)).
 set (v:=Cell c idle).
 set (e:=(p,v)::d).
 assert (lp:logical p=length (memory (P n))) by apply logical_physical.
 assert (added:registered d p v).
 { exists n,s,f;exact (conj V (conj lp eq_refl)). }
 exists e,(install (new_wire s) f p);split.
 - split.
   + apply one. unfold at_point,e,v,c,p.
     pose proof (generate d (new_form s f) (new_strict _ _ s f)) as G. cbn zeta in G.
     rewrite (new_clock _ _ s f), (new_heap _ _ s f), (new_redex _ _ s f), (new_result _ _ s f) in G.
     rewrite (new_time _ _ s),(new_memory _ _ s f). exact G.
   + split;[apply extends_cons|split;[apply register;assumption|]].
     eapply valid_install;[exact V|apply extends_cons|apply lp|left;reflexivity].
 - intros x K;change (new_wire s j=Some x) in K;unfold install;now rewrite K.
Qed.
Lemma miss_step n s N F : single_step n (mismatch _ _ s N F).
Proof.
 intros d f j D V. exists d,(route (test_wire s) f);split.
 - split.
   + apply one. pose proof (proj1 (V _ (rx_live _ _ s))) as L.
     pose proof (proj1 (V _ (tx_live _ _ s))) as R.
     assert (ne:logical (receiver (test_form s f))<>logical (sender (test_form s f))).
     { rewrite (test_rx _ _ s f),(test_tx _ _ s f),L,R;assumption. }
     pose proof (miss d (test_form s f) (test_strict _ _ s f) ne) as M.
     rewrite (test_clock _ _ s f),(test_memory _ _ s f),(test_redex _ _ s f),F in M.
     unfold at_point;rewrite (test_after_clock _ _ s),(test_after_heap _ _ s);exact M.
   + split;[apply extends_refl|split;[exact D|eapply valid_route;[apply test_routed|assumption]]].
 - intros x K;cbn in K;injection K as <-;reflexivity.
Qed.

(* The two labels coincide in the native match. 'hold' records which side
   contains the designated surviving occurrence, independent of its type. *)
Definition first_slot {z w} (s:test_chart z w) (hold:bool) := if hold then tx s else rx s.
Definition other_slot {z w} (s:test_chart z w) (hold:bool) := if hold then rx s else tx s.
Definition offered (hold:bool) (t:inspection) := if hold then carrying t else waiting t.
Lemma first_live z w (s:test_chart z w) hold : first_slot s hold<width z.
Proof. destruct hold;apply tx_live || apply rx_live. Qed.
Lemma other_live z w (s:test_chart z w) hold : other_slot s hold<width z.
Proof. destruct hold;apply rx_live || apply tx_live. Qed.
Lemma slots_agree z w (s:test_chart z w) hold : label z (rx s)=label z (tx s) ->
 label z (first_slot s hold)=label z (other_slot s hold).
Proof. destruct hold;cbn;congruence. Qed.

Lemma rewind n (s:test_chart (P n) (P (S n))) hold d f u
 (b:birth_chart (P u) (P (S u))) h old :
 let q:=f (first_slot s hold) in
 let c:=new_form b h in let t:=test_form s f in
 In (q,Cell c old) d ->
 let p:=physical (logical q) (length d) in
 move (at_point d n f)
   (at_point ((p,Cell c (offered hold t))::d) (S u) (install (new_wire b) h p)).
Proof.
 cbn zeta. intros Found. unfold at_point.
 rewrite (new_time _ _ b),(new_memory _ _ b h).
 destruct hold;cbn [first_slot offered] in *.
 - rewrite <-(test_tx _ _ s f) in Found |- *.
   pose proof (push d (test_form s f) (new_form b h) old (test_strict _ _ s f) Found) as U.
   cbn zeta in U;rewrite (test_clock _ _ s f),(test_memory _ _ s f),(test_redex _ _ s f),
     (new_clock _ _ b h),(new_heap _ _ b h),(new_result _ _ b h) in U;exact U.
 - rewrite <-(test_rx _ _ s f) in Found |- *.
   pose proof (pull d (test_form s f) (new_form b h) old (test_strict _ _ s f) Found) as U.
   cbn zeta in U;rewrite (test_clock _ _ s f),(test_memory _ _ s f),(test_redex _ _ s f),
     (new_clock _ _ b h),(new_heap _ _ b h),(new_result _ _ b h) in U;exact U.
Qed.

Lemma prepare_other n (s:test_chart (P n) (P (S n))) hold d f :
 advance n -> label (P n) (rx s)=label (P n) (tx s) -> archive d -> valid d (P n) f ->
 exists e g c, endpoint d n f e n g /\
 In (g (other_slot s hold),Cell c (offered hold (test_form s f))) e.
Proof.
 intros IH Eq D V. set (q:=f (first_slot s hold)).
 destruct (V _ (first_live _ _ s hold)) as [Tag [[c old] Found]].
 change (logical q=label (P n) (first_slot s hold)) in Tag.
 change (In (q,Cell c old) d) in Found.
 destruct (D _ _ Found) as (u & b & h & Old & Id & Origin);cbn in Origin;subst c.
 assert (Name:label (P n) (other_slot s hold)=length (memory (P u))).
 { rewrite <-(slots_agree _ _ s hold Eq),<-Tag;exact Id. }
 pose proof (live W n _ (other_live _ _ s hold)) as NativeLive.
 assert (Before:S u<=n).
 { destruct (Nat.lt_ge_cases u n) as [K|K];[lia|].
   pose proof (grows_to W n u K);lia. }
 set (c:=new_form b h). set (p:=physical (logical q) (length d)).
 set (cell':=Cell c (offered hold (test_form s f))).
 set (e0:=(p,cell')::d).
 set (h':=install (new_wire b) h p).
 assert (Pid:logical p=length (memory (P u))) by (unfold p;rewrite logical_physical;exact Id).
 assert (C:registered d p cell') by (exists u,b,h;exact (conj Old (conj Pid eq_refl))).
 assert (D0:archive e0) by (apply register;assumption).
 assert (V0:valid e0 (P (S u)) h').
 { eapply valid_install;[exact Old|apply extends_cons|exact Pid|left;reflexivity]. }
 destruct (IH (S u) Before e0 h' (other_slot s hold) D0 V0)
   as (e & g & (Replay & Inc & Db & Vb) & Mark).
 assert (Prior:label (P n) (other_slot s hold)<length (memory (P (S u)))).
 { rewrite (new_memory _ _ b h),length_app;cbn;lia. }
 destruct (old_has_ancestor (S u) n _ Before (other_live _ _ s hold) Prior) as (x & Anc & Lab).
 assert (Key : g (other_slot s hold)=p).
 { rewrite (Mark _ Anc). unfold h',install.
   rewrite (original_key _ b _ (ancestor_start_live _ _ _ _ Anc) ltac:(lia));reflexivity. }
 exists e,g,c;split.
 - split.
   + eapply append_run;[apply one;exact (rewind n s hold d f u b h old Found)|exact Replay].
   + split;[eapply extends_trans;[apply extends_cons|exact Inc]|auto].
 - rewrite Key;apply Inc;left;reflexivity.
Qed.

Definition filled (hold:bool) (side:nat->bool) wire (saved replayed:valuation) :=
 if hold then mix side wire replayed saved else mix side wire saved replayed.
Lemma rendezvous n (s:test_chart (P n) (P (S n))) side hold d f g c :
 (forall l r, resume (test_form s l) (payload (test_form s r))=
     draw (P (S n)) (mix side (test_wire s) l r)) ->
 In (g (other_slot s hold),Cell c (offered hold (test_form s f))) d ->
 move (at_point d n g) (at_point d (S n) (filled hold side (test_wire s) f g)).
Proof.
 intros Mix Found;unfold at_point. rewrite (test_after_clock _ _ s),(test_after_heap _ _ s).
 assert (Time:inspected (test_form s g)=inspected (test_form s f)) by now rewrite !(test_clock _ _ s).
 destruct hold;cbn [other_slot offered filled] in *.
 - rewrite <-(test_rx _ _ s g) in Found.
   pose proof (deliver d (test_form s g) c (test_form s f) (test_strict _ _ s g) Found Time) as U.
   rewrite !(test_clock _ _ s),!(test_memory _ _ s),(test_redex _ _ s g),Mix in U;exact U.
 - rewrite <-(test_tx _ _ s g) in Found.
   pose proof (take d (test_form s g) c (test_form s f) (test_strict _ _ s g) Found Time) as U.
   rewrite !(test_clock _ _ s),!(test_memory _ _ s),(test_redex _ _ s g),Mix in U;exact U.
Qed.

Lemma hit_step n (s:test_chart (P n) (P (S n))) side Eq Mix :
 advance n -> single_step n (match_keys _ _ s side Eq Mix).
Proof.
 intros IH d f j D V.
 destruct (prepare_other n s (side j) d f IH Eq D V) as (e & g & c & (Prepare & Inc & Db & Vb) & Ready).
 exists e,(filled (side j) side (test_wire s) f g);split.
 - split.
   + eapply more;[exact Prepare|eapply rendezvous;[exact Mix|exact Ready]].
   + split;[exact Inc|split;[exact Db|]]. pose proof (valid_grows _ _ _ _ Inc V) as Va.
     unfold filled;destruct (side j);eapply valid_mix;[exact (test_routed _ _ s)|exact Vb|exact Va|exact (test_routed _ _ s)|exact Va|exact Vb].
 - intros x K;cbn [predecessor] in K;injection K as <-.
   unfold filled;destruct (side j) eqn:Side;unfold mix;rewrite Side;reflexivity.
Qed.

Lemma at_home n d f j : archive d -> valid d (P n) f ->
 endpoint d n f d n f /\ forall x, ancestor n x n j -> f j=f x.
Proof.
 intros D V. split.
 - split;[constructor|split;[apply extends_refl|auto]].
 - intros x A;now rewrite (ancestor_self _ _ _ A).
Qed.
Theorem cover n : advance n.
Proof.
 induction n as [|n IH];intros a Before d f j D V.
 - assert (a=0) by lia;subst;exists d,f;apply at_home;assumption.
 - destruct (Nat.eq_dec a (S n)) as [->|Earlier];[exists d,f;apply at_home;assumption|].
   assert (Sg:single_step n (E n)).
   { destruct (E n);eauto using quiet_step,birth_step,miss_step,hit_step. }
   set (k:=match predecessor (E n) j with Some x=>x | None=>0 end).
   assert (An:a<=n) by lia.
   destruct (IH a An d f k D V) as (e & g & (R & I & C & G) & Prefix).
   destruct (Sg e g j C G) as (u & h & (R' & I' & C' & G') & Last).
   exists u,h;split.
   + split;[eapply append_run;eassumption|split;[eapply extends_trans;eassumption|auto]].
   + intros x A. destruct (ancestor_last _ _ _ _ An A) as (y & AY & Link).
     rewrite (Last _ Link). unfold k in Prefix;rewrite Link in Prefix;apply Prefix,AY.
Qed.
End fixed_run.

Theorem routing_complete W n m : stamp (pos W 0)=0 -> memory (pos W 0)= [] ->
 names (pos W 0)= [] -> (forall f,draw (pos W 0) f=m) ->
 exists d g,run (start m) (at_point W d n g).
Proof.
 intros T L N M. set (f:=fun _ : nat=>0).
 assert (C:archive W []) by (intros p k []).
 assert (V:valid [] (pos W 0) f) by (intros j H;unfold width in H;rewrite N in H;cbn in H;lia).
 destruct (cover W n 0 ltac:(lia) [] f 0 C V) as (d & g & (R & _) & _). exists d,g.
 unfold at_point in R at 1;rewrite T,L,M in R;exact R.
Qed.
Print Assumptions routing_complete.
