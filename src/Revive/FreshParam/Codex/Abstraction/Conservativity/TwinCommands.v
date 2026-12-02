(* Public interaction for bidirectional replay. The encoder may capture its
   typed input before calling the decoder. Consequently its push and take
   packets identify only the sender. A decoder verifies both physical labels.
   Clocks and logical names are checked on the script, never by a method at X. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Commands Native Completeness.
From Revive.FreshParam.Codex.Logic.Pull Require Export Bidirectional.
Import ListNotations.

Inductive packet :=
| create (fresh:nat)
| miss (from into:nat)
| pull (from into fresh:nat)
| push (from fresh:nat)
| take (from:nat)
| deliver (from into:nat).
Definition wire p := repeat true p ++ [false].
Definition generating := [true;false;false].
Definition sending := [true;false;true].
Definition receiving := [true;true;false].
Definition to_sender s := sending ++ wire s.
Definition to_receiver s r := to_sender s ++ [false] ++ receiving ++ wire r ++ wire s.
Definition bits op := match op with
 | create p => generating ++ wire p
 | miss s r => to_receiver s r ++ [false]
 | pull s r p => to_receiver s r ++ [true;true] ++ wire p
 | push s p => to_sender s ++ [true;true] ++ wire p
 | take s => to_sender s ++ [true;false]
 | deliver s r => to_receiver s r ++ [true;false]
 end.
Definition encode s := concat (map bits s).

Inductive dialogue : state -> option packet -> state -> Prop :=
| d_internal d n L m q : ordinary m q ->
    dialogue (State d n L m) None (State d n L q)
| d_create d c p : Forall strict (before_new c) ->
    dialogue (State d (created c) (old_heap c) (create_redex c)) (Some (create p))
      (State ((p,Cell c idle)::d) (created c) (old_heap c++[payload_type c]) (give c p))
| d_miss d t : Forall strict (before_cast t) ->
    dialogue (State d (inspected t) (test_heap t) (cast_redex t)) (Some (miss (sender t) (receiver t)))
      (State d (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t)))
| d_pull d t c old p : Forall strict (before_cast t) -> In (receiver t, Cell c old) d ->
    dialogue (State d (inspected t) (test_heap t) (cast_redex t)) (Some (pull (sender t) (receiver t) p))
      (State ((p,Cell c (waiting t))::d) (created c) (old_heap c++[payload_type c]) (give c p))
| d_push d t c old p : Forall strict (before_cast t) -> In (sender t, Cell c old) d ->
    dialogue (State d (inspected t) (test_heap t) (cast_redex t)) (Some (push (sender t) p))
      (State ((p,Cell c (carrying t))::d) (created c) (old_heap c++[payload_type c]) (give c p))
| d_take d t c u : Forall strict (before_cast t) -> In (sender t, Cell c (waiting u)) d ->
    dialogue (State d (inspected t) (test_heap t) (cast_redex t)) (Some (take (sender t)))
      (State d (S (inspected u)) (test_heap u) (resume u (payload t)))
| d_deliver d t c u : Forall strict (before_cast t) -> In (receiver t, Cell c (carrying u)) d ->
    dialogue (State d (inspected t) (test_heap t) (cast_redex t)) (Some (deliver (sender t) (receiver t)))
      (State d (S (inspected t)) (test_heap t) (resume t (payload u))).

Record point := Point { tick:nat; supply:nat }.
Inductive marker := unmarked | at_receiver (when:point) | at_sender (when:point).
Record memo := Memo { born_at:point; mark:marker }.
Record control := Control { current:point; database:list (nat*memo) }.
Definition birth_point c := Point (created c) (length (old_heap c)).
Definition test_point t := Point (inspected t) (length (test_heap t)).
Definition stamp k := match k with
 | idle=>unmarked | waiting t=>at_receiver (test_point t) | carrying t=>at_sender (test_point t) end.
Definition public d := map (fun item:nat*cell => let '(p,c):=item in
 (p, Memo (birth_point (born c)) (stamp (armed c)))) d.
Definition project q := Control (Point (clock q) (length (heap q))) (public (registry q)).
Definition initial := Control (Point 0 0) [].
Definition next a db := Control (Point (S (tick a)) (supply a)) db.
Definition fresh_point a := Point (tick a) (S (supply a)).
Definition register d i b m :=
 Control (fresh_point b) ((physical i (length d), Memo b m)::d).

Inductive protocol : control -> packet -> control -> Prop :=
| p_create a d : protocol (Control a d) (create (physical (supply a) (length d)))
                         (register d (supply a) a unmarked)
| p_miss a d s r : logical r<>logical s ->
    protocol (Control a d) (miss s r) (next a d)
| p_pull a d s r b old : In (r,Memo b old) d ->
    protocol (Control a d) (pull s r (physical (logical r) (length d)))
       (register d (logical r) b (at_receiver a))
| p_push a d s b old : In (s,Memo b old) d ->
    protocol (Control a d) (push s (physical (logical s) (length d)))
       (register d (logical s) b (at_sender a))
| p_take a d s b u : In (s,Memo b (at_receiver u)) d -> tick a=tick u ->
    protocol (Control a d) (take s) (next u d)
| p_deliver a d s r b u : In (r,Memo b (at_sender u)) d -> tick a=tick u ->
    protocol (Control a d) (deliver s r) (next a d).
Definition signal a op b := match op with Some p=>protocol a p b | None=>a=b end.

Inductive script_from : control -> list packet -> Prop :=
| eof a : script_from a []
| issue a p b tail : protocol a p b -> script_from b tail -> script_from a (p::tail).
Definition certified := script_from initial.
Definition issue_optional (op:option packet) tail := match op with None=>tail|Some p=>p::tail end.
Inductive plays : state -> list packet -> state -> list packet -> Prop :=
| stop st tail : plays st tail st tail
| play st q z op tail rest : dialogue st op q -> plays q tail z rest ->
      plays st (issue_optional op tail) z rest.

Lemma public_length d : length (public d)=length d.
Proof. apply length_map. Qed.
Lemma public_lookup d p c k : In (p,Cell c k) d ->
 In (p,Memo (birth_point c) (stamp k)) (public d).
Proof.
 intros I; change (In ((fun item:nat*cell => let '(p,c):=item in
 (p, Memo (birth_point (born c)) (stamp (armed c)))) (p,Cell c k)) (public d)).
 apply in_map,I.
Qed.
Lemma public_keys d : Commands.keys (public d)=Commands.keys d.
Proof. induction d as [|[p c] d IH];[reflexivity|cbn;f_equal;assumption]. Qed.
Lemma project_state d n L m : project (State d n L m)=Control (Point n (length L)) (public d).
Proof. reflexivity. Qed.
Lemma project_new d c i k : project (State ((physical i (length d),Cell c k)::d)
 (created c) (old_heap c++[payload_type c]) (give c (physical i (length d)))) =
 register (public d) i (birth_point c) (stamp k).
Proof.
 unfold project,register,fresh_point,birth_point;cbn [registry clock heap tick supply].
 rewrite public_length,length_app,Nat.add_1_r;reflexivity.
Qed.
Lemma key_invariant st q : move st q -> Commands.good_keys (registry st) ->
 Commands.good_keys (registry q).
Proof. destruct 1;cbn [registry];intros Hk;exact Hk || apply Commands.good_push,Hk. Qed.

Lemma emit st q : move st q -> exists op, dialogue st op q /\ signal (project st) op (project q).
Proof.
 destruct 1 as [d h L m n O|d c S|d t S N|d t c k S I|d t c k S I|d t c u S I T|d t c u S I T].
 - exists None;split;[constructor;assumption|reflexivity].
 - exists (Some (create (physical (length (old_heap c)) (length d))));split;[constructor;assumption|].
   cbn [signal];unfold p;rewrite project_new,project_state,<-public_length at 1;apply p_create.
 - eexists;split;[apply d_miss,S|apply p_miss,N].
 - eexists;split;[eapply d_pull;eassumption|].
   cbn [signal];unfold p;rewrite project_new,project_state.
   rewrite <-(public_length d) at 1; eapply p_pull;apply public_lookup,I.
 - eexists;split;[eapply d_push;eassumption|].
   cbn [signal];unfold p;rewrite project_new,project_state.
   rewrite <-(public_length d) at 1; eapply p_push;apply public_lookup,I.
 - eexists;split;[eapply d_take;eassumption|].
   eapply p_take with (b:=birth_point c) (u:=test_point u);[exact (public_lookup d _ c (waiting u) I)|exact T].
 - eexists;split;[eapply d_deliver;eassumption|].
   eapply p_deliver with (b:=birth_point c) (u:=test_point u);[exact (public_lookup d _ c (carrying u) I)|exact T].
Qed.

Lemma identify d p c k b m : Commands.good_keys d -> In (p,Cell c k) d ->
 In (p,Memo b m) (public d) -> b=birth_point c /\ m=stamp k.
Proof.
 intros [D _] I J. assert (U:NoDup (Commands.keys (public d))) by (rewrite public_keys;assumption).
 pose proof (Commands.map_unique _ _ _ _ U J (public_lookup _ _ _ _ I)) as E. now injection E.
Qed.

Lemma consume st op q : dialogue st op q -> Commands.good_keys (registry st) ->
 forall view, signal (project st) op view -> move st q /\ project q=view.
Proof.
 destruct 1 as [d h L m n O|d c p S|d t S|d t c k p S I|d t c k p S I|d t c u S I|d t c u S I];
 intros G view E; cbn [signal] in E;rewrite project_state in E;cbn [registry] in G.
 - split;[constructor;exact O|exact E].
 - inversion E;subst. cbn [supply] in *. rewrite public_length in *.
   split;[apply generate;assumption|apply project_new].
 - inversion E;subst;split;[apply Bidirectional.miss;assumption|reflexivity].
 - inversion E;subst. rewrite public_length in *.
   match goal with H : In (_, Memo _ _) (public d) |- _ => destruct (identify d _ _ _ _ _ G I H) as [-> ->] end.
   split;[eapply Bidirectional.pull;eassumption|apply project_new].
 - inversion E;subst. rewrite public_length in *.
   match goal with H : In (_, Memo _ _) (public d) |- _ => destruct (identify d _ _ _ _ _ G I H) as [-> ->] end.
   split;[eapply Bidirectional.push;eassumption|apply project_new].
 - inversion E;subst.
   match goal with H : In (_, Memo _ _) (public d) |- _ =>
    destruct (identify d _ _ _ _ _ G I H) as [_ Mark]; injection Mark as -> end.
   split;[eapply Bidirectional.take;eassumption|reflexivity].
 - inversion E;subst.
   match goal with H : In (_, Memo _ _) (public d) |- _ =>
    destruct (identify d _ _ _ _ _ G I H) as [_ Mark]; injection Mark as -> end.
   split;[eapply Bidirectional.deliver;eassumption|reflexivity].
Qed.

Lemma start_then st q z : move st q -> run q z -> run st z.
Proof. intros E P;induction P;eauto using run. Qed.
Theorem accepts_only_schedules st word q rest : plays st word q rest ->
 Commands.good_keys (registry st) -> script_from (project st) word -> run st q.
Proof.
 induction 1;intros G W;[constructor|].
 destruct op as [p|];cbn [issue_optional] in W.
 - inversion W;subst. match goal with E:protocol _ _ ?a |- _ =>
   destruct (consume _ _ _ H G a E) as [S <-] end.
   eapply start_then;[exact S|apply IHplays;[eapply key_invariant;eassumption|assumption]].
 - destruct (consume _ _ _ H G (project st) eq_refl) as [S Eq].
   eapply start_then;[exact S|apply IHplays;[eapply key_invariant;eassumption|now rewrite Eq]].
Qed.
Lemma concatenate st word q r : plays st word q r -> forall z rest, plays q r z rest -> plays st word z rest.
Proof. induction 1;intros z' t P;[exact P|eapply play;[exact H|apply IHplays,P]]. Qed.
Lemma describe st z : run st z -> exists word,
 (forall tail, script_from (project z) tail -> script_from (project st) (word++tail)) /\
 (forall tail, plays st (word++tail) z tail).
Proof.
 induction 1 as [|q z P IH S].
 - exists [];split;intros;[assumption|constructor].
 - destruct IH as (word & Valid & Play).
   destruct (emit _ _ S) as (op & D & E).
   exists (word++issue_optional op []). split.
   + intros tail W;rewrite <-app_assoc;apply Valid.
     destruct op;cbn in *;[eapply issue;eassumption|rewrite E;exact W].
   + intros tail;rewrite <-app_assoc; eapply concatenate;[apply Play|].
     destruct op as [p|];cbn;[eapply (play _ _ _ (Some p))|eapply (play _ _ _ None)]; exact D || constructor.
Qed.
Theorem schedule_has_script m z : run (start m) z -> exists word, certified word /\ plays (start m) word z [].
Proof.
 intros P;destruct (describe _ _ P) as (word & V & Play).
 exists word;rewrite <-(app_nil_r word);split;[apply V;constructor|apply Play].
Qed.

Corollary accepted_start m z word rest : plays (start m) word z rest -> certified word -> run (start m) z.
Proof. intros D W;eapply accepts_only_schedules;[exact D|apply Commands.good_empty|exact W]. Qed.
Print Assumptions accepted_start.
Print Assumptions schedule_has_script.

Corollary reflected_dialogue m word z rest o :
 plays (start m) word z rest -> certified word ->
 program z = observation o -> reaches [] (erase m) o.
Proof.
 intros P W O;apply (reflects _ _ _ (accepted_start _ _ _ _ P W) O).
Qed.
Print Assumptions reflected_dialogue.


Lemma initial_erase m B : FPL ∣ [] ∣ [] ⊢c m:B -> erase m=m.
Proof. intro T;apply (Native.typed_support _ _ _ T logical);intros i H;inversion H. Qed.

Lemma erased_typing m B z : FPL ∣ [] ∣ [] ⊢c m:B -> run (start m) z ->
 FPL ∣ heap z ∣ [] ⊢c erase (program z):B.
Proof.
 intros T R. pose proof (initial_erase _ _ T) as E.
 assert (C:coherent m (start m)) by (split;[unfold here;cbn [start clock heap program];rewrite E;constructor|constructor]).
 destruct (run_preserves _ _ _ R C) as [P _].
 exact (steps_typed _ _ _ _ _ (forget_cost _ _ _ _ _ P) _ T).
Qed.
Corollary native_dialogue m word z rest o : FPL ∣ [] ∣ [] ⊢c m:TObs ->
 plays (start m) word z rest -> certified word -> program z=observation o ->
 reaches [] m o.
Proof. intros T P W O;rewrite <-(initial_erase _ _ T);exact (reflected_dialogue _ _ _ _ _ P W O). Qed.
Print Assumptions erased_typing.


Theorem native_iff_public_dialogue m o : FPL ∣ [] ∣ [] ⊢c m:TObs ->
 (reaches [] m o <->
  exists word z, certified word /\ plays (start m) word z [] /\ program z=observation o).
Proof.
 intro T;split.
 - intro E;destruct (Completeness.complete _ _ T E) as (z & Run & End).
   destruct (schedule_has_script _ _ Run) as (word & W & P).
   exists word,z;auto.
 - intros (word & z & W & P & End);exact (native_dialogue _ _ _ _ _ T P W End).
Qed.
Print Assumptions native_iff_public_dialogue.
