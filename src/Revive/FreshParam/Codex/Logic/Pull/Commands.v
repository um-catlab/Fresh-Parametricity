(* A finite script never reads the program's heap or an abstract X.
   The script validates the physical sender and receiver labels as they
   are actually called. Capture happens before the receiver is entered. *)
From Stdlib Require Import List PeanoNat Lia Arith.Cantor.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Export Histories.
Import ListNotations.

Inductive packet :=
| create (p:nat)
| mismatch (from into:nat)
| replay (from into fresh:nat)
| catch (from slot:nat).
Definition numeral p : list bool := repeat true p ++ [false].
Definition bits op :=
 match op with
 | create p => [true;false;false] ++ numeral p
 | mismatch s r => [true;false;true] ++ numeral s ++ [false;true;true;false] ++ numeral r ++ numeral s ++ [false]
 | replay s r p => [true;false;true] ++ numeral s ++ [false;true;true;false] ++ numeral r ++ numeral s ++ [true] ++ numeral p
 | catch s j => [true;false;true] ++ numeral s ++ [true] ++ numeral j
 end.
Record point := Point { tick:nat; supply:nat }.
Record memo := Memo { created_at:point; stops:list point }.
Record control := Control { current:point; table:list (nat*memo) }.
Definition project c :=
 Control (Point (ticks c) (length (memory c)))
  (map (fun item=>let '(p,r):=item in
    (p,Memo (Point (created (birth r)) (length (old_heap (birth r))))
      (map (fun t=>Point (inspected t) (length (test_heap t))) (responders r)))) (copies c)).
Definition succeeded a := Point (S (tick a)) (supply a).
Definition allocated a := Point (tick a) (S (supply a)).
Definition after_allocate db c handlers := Control (allocated c)
 ((physical (supply c) (length db),Memo c handlers)::db).
Inductive protocol : control -> packet -> control -> Prop :=
| make a d : protocol (Control a d) (create (physical (supply a) (length d)))
   (after_allocate d a [])
| fail a d s r : logical r<>logical s -> protocol (Control a d) (mismatch s r) (Control (succeeded a) d)
| again a d c old s r : logical r=logical s -> In (r,Memo c old) d -> supply c=logical r ->
   protocol (Control a d) (replay s r (physical (logical r) (length d))) (after_allocate d c (a::old))
| return_to a d c old s j u : In (s,Memo c old) d -> nth_error old j=Some u -> tick a=tick u ->
   protocol (Control a d) (catch s j) (Control (succeeded u) d).

(* Observable interaction with a raw program. As for the typed dictionary,
   the replay arm and the numeric slot are selected by the pending input.
   No guard here checks logical key equality or compares clocks. *)
Inductive dialogue : config -> option packet -> config -> Prop :=
| silent d n L m q : ordinary m q -> dialogue (Config d n L m) None (Config d n L q)
| fresh d c p : Forall strict (before_new c) ->
    dialogue (Config d (created c) (old_heap c) (create_redex c)) (Some (create p))
      (Config ((p,History c [])::d) (created c) (old_heap c++[payload_type c]) (give c p))
| no d t : Forall strict (before_cast t) ->
    dialogue (Config d (inspected t) (test_heap t) (cast_redex t)) (Some (mismatch (sender t) (receiver t)))
      (Config d (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t)))
| copy d t c old p : Forall strict (before_cast t) -> In (receiver t,History c old) d ->
    dialogue (Config d (inspected t) (test_heap t) (cast_redex t)) (Some (replay (sender t) (receiver t) p))
      (Config ((p,History c (t::old))::d) (created c) (old_heap c++[payload_type c]) (give c p))
| dispatch d t c old j u : Forall strict (before_cast t) -> In (sender t,History c old) d ->
    nth_error old j=Some u ->
    dialogue (Config d (inspected t) (test_heap t) (cast_redex t)) (Some (catch (sender t) j))
      (Config d (S (inspected u)) (test_heap u) (resume u (payload t))).

Definition public d := table (project (Config d 0 [] Err)).
Lemma public_length d : length (public d)=length d.
Proof. apply length_map. Qed.
Lemma public_lookup d p c old : In (p,History c old) d ->
 In (p,Memo (Point (created c) (length (old_heap c))) (map (fun t=>Point (inspected t) (length (test_heap t))) old)) (public d).
Proof. intro H;apply in_map with (f:=fun item=>let '(p,r):=item in
 (p,Memo (Point (created (birth r)) (length (old_heap (birth r))))
 (map (fun t=>Point (inspected t) (length (test_heap t))) (responders r)))) in H;exact H. Qed.
Definition keys {A:Type} (d:list (nat*A)) := map fst d.
Definition older {A:Type} (d:list (nat*A)) := forall i e, In (i,e) d -> snd (Cantor.of_nat i)<length d.
Definition good_keys {A:Type} (d:list (nat*A)) := NoDup (keys d) /\ older d.
Lemma good_empty {A}:good_keys ([]:list (nat*A)).
Proof. split;[constructor|intros i e H;inversion H]. Qed.
Lemma good_push {A} a (d:list (nat*A)) e : good_keys d -> good_keys ((physical a (length d),e)::d).
Proof.
 intros [D O]. assert (S:snd (Cantor.of_nat (physical a (length d)))=length d) by (unfold physical;rewrite Cantor.cancel_of_to;reflexivity).
 split.
 - constructor;[|exact D];intros I;apply in_map_iff in I. destruct I as ([k v]&E&V);change (k=physical a (length d)) in E;subst k.
   specialize (O _ _ V);lia.
 - intros i v [H|H];[injection H as <- <-;change (snd (Cantor.of_nat (physical a (length d))) < Datatypes.S (length d));lia|specialize (O _ _ H);cbn;lia].
Qed.
Lemma map_unique {A} (d:list (nat*A)) k a b : NoDup (keys d) -> In (k,a) d -> In (k,b) d -> a=b.
Proof.
 induction d as [|[j x] d IH];[intros _ []|]. simpl;intros D;inversion D;subst.
 intros [E|E] [F|F];try congruence.
 - injection E as <- <-. exfalso;apply H1;apply in_map with (f:=@fst nat A) in F;exact F.
 - injection F as <- <-. exfalso;apply H1;apply in_map with (f:=@fst nat A) in E;exact E.
 - eapply IH;eassumption.
Qed.
Lemma public_keys d : keys (public d)=keys d.
Proof. induction d as [|[p h] d IH];[reflexivity|change (p::keys (public d)=p::keys d);f_equal;assumption]. Qed.

Lemma projection d h L m : project (Config d h L m)=Control (Point h (length L)) (public d).
Proof. reflexivity. Qed.
Lemma projection_cons p c old d : public ((p,History c old)::d) = (p,Memo (Point (created c) (length (old_heap c))) (map (fun t=>Point (inspected t) (length (test_heap t))) old))::public d.
Proof. reflexivity. Qed.
Definition signal (w:control) (op:option packet) (w':control) :=
 match op with Some p=>protocol w p w' | None=>w=w' end.
Lemma run_keys st st' : transition st st' -> good_keys (copies st) -> good_keys (copies st').
Proof. destruct 1;cbn [copies];intros G;exact G || apply good_push,G. Qed.
Lemma emit M st st' : transition st st' -> Histories.sound M st ->
 exists op, dialogue st op st' /\ signal (project st) op (project st').
Proof.
 destruct 1 as [d n L m q O|d c S|d t S N|d t c old S E H|d t c old u S H U E];intros HS.
 - exists None. split;[constructor;exact O|reflexivity].
 - eexists. split;[apply fresh;exact S|].
   cbn [signal];rewrite !projection,projection_cons;unfold p.
   rewrite length_app;cbn [length];rewrite Nat.add_1_r, <-public_length. constructor.
 - eexists. split;[apply no;exact S|apply fail;exact N].
 - pose proof (lookup _ _ _ _ (proj2 HS) H) as [P _];cbn [birth] in P.
   eexists. split;[eapply copy;[exact S|exact H]|].
   cbn [signal];rewrite !projection,projection_cons;unfold p.
   rewrite length_app;cbn [length];rewrite Nat.add_1_r, <-public_length.
   rewrite <-P. eapply again with (c:=Point (created c) (logical (receiver t)));[exact E|rewrite P;apply public_lookup,H|reflexivity].
 - destruct (In_nth_error _ _ U) as [j J]. eexists. split;[eapply dispatch;eassumption|].
   eapply return_to with (u:=Point (inspected u) (length (test_heap u)));[apply public_lookup,H|rewrite nth_error_map,J;reflexivity|exact E].
Qed.
Lemma consume st op q : dialogue st op q -> good_keys (copies st) ->
 forall w, signal (project st) op w -> transition st q /\ project q=w.
Proof.
 destruct 1 as [d n L m q O|d c p S|d t S|d t c old p S H|d t c old j u S H J];
    intros [D Okeys] w Act.
 - split;[apply internal,O|exact Act].
 - inversion Act;subst. change (length (public d)) with (length (table (project (Config d 0 [] Err)))) in *.
   rewrite public_length in *.
   split;[apply generate,S|unfold project,after_allocate,allocated;cbn [current ticks memory code supply copies tick table];rewrite length_app,Nat.add_1_r,public_length;reflexivity].
 - inversion Act;subst. split;[apply miss;assumption|reflexivity].
 - inversion Act;subst.
   assert (D' : NoDup (keys (public d))) by (rewrite public_keys;assumption).
   match goal with U:In (_,Memo _ _) _ |- _=>pose proof (map_unique _ _ _ _ D' U (public_lookup _ _ _ _ H)) as Eq end.
   injection Eq as E1 E2; subst.
   rewrite public_length in *. split;[eapply restart;eassumption|].
   unfold project,after_allocate,allocated;cbn [current ticks memory code supply copies tick table];rewrite length_app,Nat.add_1_r,public_length.
   cbn [map birth responders]. match goal with HE : supply _ = logical _ |- _=>cbn [supply] in HE;rewrite HE end;reflexivity.
 - inversion Act;subst.
   assert (D' : NoDup (keys (public d))) by (rewrite public_keys;assumption).
   match goal with U:In (_,Memo _ _) _ |- _=>pose proof (map_unique _ _ _ _ D' U (public_lookup _ _ _ _ H)) as Eq end.
   injection Eq as E1 E2; subst.
   match goal with K:nth_error (map _ _) _ = Some _ |- _=>rewrite nth_error_map,J in K;injection K as <- end.
   split;[eapply capture;[exact S|exact H|eapply nth_error_In;exact J|assumption]|reflexivity].
Qed.

Inductive script_from : control -> list packet -> Prop :=
| eof a : script_from a []
| issued a p b tail : protocol a p b -> script_from b tail -> script_from a (p::tail).
Definition add_packet (op:option packet) tail := match op with Some p=>p::tail|None=>tail end.
Inductive plays : config -> list packet -> config -> list packet -> Prop :=
| stop st tail : plays st tail st tail
| play st q v op s out : dialogue st op q -> plays q s v out -> plays st (add_packet op s) v out.
(* The public monitor is independent of program syntax. Every accepted
   prefix of a certified word gives a valid replay path, including in a
   second, different program. *)
Lemma first_move st q z : transition st q -> runs q z -> runs st z.
Proof. intros T R;induction R;eauto using runs. Qed.
Theorem accepts_only_schedules st s z rest : plays st s z rest -> good_keys (copies st) ->
 script_from (project st) s -> runs st z.
Proof.
 induction 1;intros G W;[constructor|].
 destruct op as [p|];cbn [add_packet] in W.
 - inversion W;subst. match goal with HP:protocol _ _ ?w |- _=>
     destruct (consume _ _ _ H G w HP) as [T <-] end.
   specialize (IHplays (run_keys _ _ T G) ltac:(assumption)).
   eapply first_move;eassumption.
 - destruct (consume _ _ _ H G (project st) eq_refl) as [T E].
   specialize (IHplays (run_keys _ _ T G) ltac:(rewrite E;exact W)).
   eapply first_move;eassumption.
Qed.
Theorem reflected_dialogue m s z rest o : plays (initial m) s z rest ->
 script_from (project (initial m)) s -> code z=observation o -> reaches [] (erase m) o.
Proof. intros P W O;eapply reflects;[eapply accepts_only_schedules;[exact P|apply good_empty|exact W]|exact O]. Qed.
Lemma plays_trans st s q r : plays st s q r -> forall z t, plays q r z t -> plays st s z t.
Proof. induction 1;intros z t K;[exact K|eapply play;[exact H|apply IHplays,K]]. Qed.
Lemma describe M st z : runs st z -> sound M st ->
 exists s, (forall tail, script_from (project z) tail -> script_from (project st) (s++tail)) /\
           (forall tail, plays st (s++tail) z tail).
Proof.
 induction 1 as [|q z R IH Step];intros Good.
 - exists [];split;intros;[assumption|constructor].
 - destruct (IH Good) as (s & Valid & Play).
   destruct (emit M _ _ Step (runs_preserve _ _ _ R Good)) as (op & D & S).
   exists (s++add_packet op []). split.
   + intros tail W;rewrite <-app_assoc;apply Valid. destruct op as [p|];cbn in *;[eapply issued;eassumption|rewrite S;assumption].
   + intros tail;rewrite <-app_assoc.
     pose proof (Play (add_packet op []++tail)) as Prefix.
     assert (Last:plays q (add_packet op []++tail) z tail).
     { destruct op;cbn;[eapply (play _ _ _ (Some p))|eapply (play _ _ _ None)];[exact D|constructor|exact D|constructor]. }
     eapply plays_trans;[exact Prefix|exact Last].
Qed.
Theorem schedule_has_script m z : runs (initial m) z ->
 exists s, script_from (project (initial m)) s /\ plays (initial m) s z [].
Proof.
 intros R. destruct (describe (erase m) _ _ R ltac:(split;constructor)) as (s & V & P).
 exists s;rewrite <-(app_nil_r s);split;[apply V;constructor|apply P].
Qed.
Print Assumptions reflected_dialogue.
Print Assumptions schedule_has_script.

