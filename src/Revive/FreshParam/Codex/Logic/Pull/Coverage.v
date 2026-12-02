(* Greedy replay is complete for any finite run in which successful casts
   transport name-free payloads. The proof permits arbitrary computations,
   failed casts, and arbitrarily many old or newly generated names. At each
   success the computation replayed from its creator ends one native step
   earlier than the enclosing simulation. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Export Traces.
Import ListNotations.

Definition section f := forall i, logical (f i)=i.
Definition represents d f z := State d (count z) (store z) (atomsC f (term z)).
Definition includes (d e:database) := forall k, In k d -> In k e.
Definition available (d:database) (L:list vty) (f:nat->nat) := forall i, i<length L -> exists a, In (f i,a) d.
Definition preserves (L:list vty) (f g:nat->nat) := forall i, i<length L -> g i=f i.
Lemma includes_refl d : includes d d.
Proof. firstorder. Qed.
Lemma includes_cons d e : includes d (e::d).
Proof. intros k H;right;assumption. Qed.
Lemma includes_trans d e q : includes d e -> includes e q -> includes d q.
Proof. firstorder. Qed.
Lemma available_in d e L f : includes d e -> available d L f -> available e L f.
Proof. intros I A i Hi. destruct (A i Hi) as [a H];exists a;apply I,H. Qed.
Lemma section_update f i p : section f -> logical p=i -> section (update f i p).
Proof. intros F E n;destruct (Nat.eq_dec n i) as [->|N];[rewrite update_same;assumption|rewrite update_other by assumption;apply F]. Qed.
Lemma update_available d L A f p x : available d L f ->
 available ((p,x)::d) (L++[A]) (update f (length L) p).
Proof.
 intros H i Hi. rewrite length_app in Hi;cbn in Hi. destruct (Nat.eq_dec i (length L)) as [->|N].
 - exists x. rewrite update_same;left;reflexivity.
 - rewrite update_other by assumption. destruct (H i ltac:(lia)) as [j Hj];exists j;right;assumption.
Qed.
Lemma run_join st t u : run st t -> run t u -> run st u.
Proof. intros H K;induction K;eauto using run. Qed.
Lemma single st t : move st t -> run st t.
Proof. intros H;eapply run_next;[constructor|apply H]. Qed.

Section coverage.
Variable T : trace.
Local Abbreviation pos := (position T).
Record birth_at n c := BirthAt {
 prior : n<horizon T; prior_conf : pos n=before c; later_conf : pos (S n)=after c;
 strict_origin : Forall strict (before_new c)
}.
Definition certificate d p a := exists n c f, birth_at n c /\ section f /\ available d (old_heap c) f /\
 origin a=rename_birth f c /\ logical p=length (old_heap c).
Definition archive d := forall p a, In (p,a) d -> certificate d p a.
Lemma cert_in d e p a : includes d e -> certificate d p a -> certificate e p a.
Proof. intros I (n & c & f & Hb & F & A & E & P). exists n,c,f. split;[exact Hb|split;[exact F|split;[eapply available_in;eassumption|auto]]]. Qed.
Lemma archive_add d p a : archive d -> certificate d p a -> archive ((p,a)::d).
Proof.
 intros H C j k [E|E];eapply cert_in;[apply includes_cons| |apply includes_cons|apply H,E].
 injection E as <- <-;assumption.
Qed.
Lemma birth_support n c : birth_at n c -> supported_c (old_heap c) (create_redex c).
Proof. intros [Hi E _ _]. pose proof (support T n ltac:(lia)) as K;rewrite E in K;exact K. Qed.
Lemma give_repr n c f p d : birth_at n c ->
 represents d (update f (length (old_heap c)) p) (after c)=
 State d (created c) (old_heap c++[payload_type c]) (give (rename_birth f c) p).
Proof.
 intro H. unfold represents,after;cbn [count store term]. rewrite after_birth by apply (strict_origin _ _ H).
 rewrite update_same, (birth_ext _ f c (strict_origin _ _ H) (update_supported _ _ f p (birth_support _ _ H))); reflexivity.
Qed.
Definition endpoint a b d f e g :=
 run (represents d f (pos a)) (represents e g (pos b)) /\
 includes d e /\ archive e /\ section g /\ available e (store (pos b)) g /\ preserves (store (pos a)) f g.
Lemma base_at a d f : archive d -> section f -> available d (store (pos a)) f -> endpoint a a d f d f.
Proof. intros H F A;split;[constructor|split;[apply includes_refl|split;[exact H|split;[exact F|split;[exact A|red;auto]]]]]. Qed.
Lemma concatenate a b k d f e g q h : a<=b -> b<=horizon T ->
 endpoint a b d f e g -> endpoint b k e g q h -> endpoint a k d f q h.
Proof.
 intros A B (R & I & _ & _ & _ & P) (R' & I' & C & F & Av & P'). unfold endpoint.
 split;[eapply run_join;eassumption|split;[eapply includes_trans;eassumption|]]. split;[assumption|split;[assumption|split;[assumption|]]].
 intros j Hj;rewrite P';[apply P,Hj|pose proof (grows_to T a b A B);lia].
Qed.

Lemma simple_at n h L m q d f : pos n=Conf h L m ->
 pos (S n)=Conf h L q -> ordinary m q -> archive d ->section f ->available d L f ->
 endpoint n (S n) d f d f.
Proof.
 intros B A H C F V. unfold endpoint;rewrite A,B.
 cbn [store count term represents];split;[apply single,internal|].
 - split;[eapply ordinary_under;exact H|rewrite atoms_cost;apply H].
 - split;[apply includes_refl|split;[exact C|split;[exact F|split;[exact V|red;auto]]]].
Qed.
Lemma normal_birth n c d f : birth_at n c -> archive d -> section f -> available d (old_heap c) f ->
 exists e g, endpoint n (S n) d f e g.
Proof.
 intros H C F A. set (p:=physical (length (old_heap c)) (length d));set (k:=Entry (rename_birth f c) None).
 exists ((p,k)::d),(update f (length (old_heap c)) p). unfold endpoint;rewrite (prior_conf _ _ H),(later_conf _ _ H), (give_repr _ _ _ _ _ H).
 split.
 - apply single. change (move (State d (created c) (old_heap c) (atomsC f (create_redex c)))
     (State ((p,k)::d) (created c) (old_heap c++[payload_type c]) (give (rename_birth f c) p))).
   rewrite at_birth by apply (strict_origin _ _ H). apply (generate d (rename_birth f c)),renamed_strict,(strict_origin _ _ H).
 - split;[apply includes_cons|split;[apply archive_add;[exact C|]|split;[apply section_update;[exact F|apply logical_physical]|split]]].
   + exists n,c,f. repeat split; try assumption;try apply logical_physical;apply H.
   + apply update_available,A.
   + intros i Hi;apply update_other;cbn in Hi;lia.
Qed.

Lemma mismatch_at n t d f : pos n=checking t -> pos (S n)=result t (execute (before_cast t) (failure t)) ->
 Forall strict (before_cast t) -> receiver t<>sender t ->
 archive d -> section f -> available d (test_heap t) f -> endpoint n (S n) d f d f.
Proof.
 intros B A Strict Ne C F V;unfold endpoint;rewrite B,A.
 split.
 - apply single. unfold represents,checking,result;cbn [count store term]. rewrite at_cast,rename_spine by assumption.
   apply (miss d (rename_test f t));[apply renamed_strict,Strict|cbn;now rewrite !F].
 - split;[apply includes_refl|split;[exact C|split;[exact F|split;[exact V|red;auto]]]].
Qed.
Definition advance b := forall a, a<=b -> forall d f,
 archive d -> section f -> available d (store (pos a)) f -> exists e g, endpoint a b d f e g.
Lemma matched_at n t d f : n<horizon T -> advance n ->
 pos n=checking t -> pos (S n)=result t (resume t (payload t)) ->
 Forall strict (before_cast t) -> receiver t=sender t ->
 archive d -> section f -> available d (test_heap t) f -> exists e g, endpoint n (S n) d f e g.
Proof.
 intros N IH B A Hs Eq C F V.
 assert (Live : receiver t < length (test_heap t)).
 { apply receiver_live;[exact Hs|]. pose proof (support T n ltac:(lia)) as H;rewrite B in H;exact H. }
 destruct (V _ Live) as [[ic old] D].
 destruct (C _ _ D) as (u & c & f0 & Hb & F0 & V0 & Origin & Hp).
 cbn in Origin;subst ic. rewrite F in Hp.
 assert (Earlier : u<n).
 { destruct (Nat.lt_ge_cases u n) as [OK|K];[exact OK|].
   pose proof (grows_to T n u K (Nat.lt_le_incl _ _ (prior _ _ Hb))) as G.
   rewrite B,(prior_conf _ _ Hb) in G;cbn in G;lia. }
 set (p := physical (receiver t) (length d)).
 set (k := Entry (rename_birth f0 c) (Some (rename_test f t))).
 set (d1 := (p,k)::d).
 set (g1 := update f0 (length (old_heap c)) p).
 assert (P : logical p=length (old_heap c)) by (unfold p;rewrite logical_physical;exact Hp).
 assert (R : move (represents d f (pos n)) (represents d1 g1 (pos (S u)))).
 { rewrite B,(later_conf _ _ Hb). unfold g1;rewrite (give_repr _ _ _ _ _ Hb).
   unfold represents,checking;cbn [count store term]. rewrite at_cast by assumption.
   pose proof (restart d (rename_test f t) (rename_birth f0 c) old (renamed_strict _ _ Hs)
     ltac:(cbn;rewrite !F;exact Eq) D) as R.
   change (move (State d (inspected t) (test_heap t) (cast_redex (rename_test f t))) (State ((physical (logical (f (receiver t))) (length d),k)::d) (created c) (old_heap c++[payload_type c]) (give (rename_birth f0 c) (physical (logical (f (receiver t))) (length d))))) in R. rewrite F in R;exact R. }
 assert (C1 : archive d1).
 { apply archive_add;[exact C|]. exists u,c,f0;split;[exact Hb|split;[exact F0|split;[exact V0|split;[reflexivity|exact P]]]]. }
 assert (V1 : available d1 (store (pos (S u))) g1).
 { rewrite (later_conf _ _ Hb);apply update_available,V0. }
 destruct (IH (S u) ltac:(lia) d1 g1 C1 (section_update _ _ _ F0 P) V1)
   as (e & g & Replay & Inc & Ce & G & Ve & Pres).
 assert (Sender : g (sender t)=p).
 { rewrite <-Eq. rewrite Pres.
   - unfold g1;rewrite Hp. apply update_same.
   - rewrite (later_conf _ _ Hb);cbn. rewrite length_app;cbn;lia. }
 assert (Ticket : In (sender (rename_test g t), k) e).
 { cbn;rewrite Sender;apply Inc;unfold d1;left;reflexivity. }
 assert (Close : move (represents e g (pos n)) (represents e f (pos (S n)))).
 { rewrite B,A. unfold represents,checking,result;cbn [count store term].
   rewrite at_cast,on_success by assumption.
   assert (Opaque : opaque_payload (payload t)) by (apply (payloads T n N t B Hs Eq)).
   replace (atomsV f (payload t)) with (payload (rename_test g t)) by (cbn;rewrite !Opaque;reflexivity).
   apply (capture e (rename_test g t) (rename_birth f0 c) (rename_test f t));[apply renamed_strict,Hs|cbn;now rewrite !G|exact Ticket|reflexivity]. }
 exists e,f. unfold endpoint.
 split;[apply (run_next _ _ _ (run_join _ _ _ (single _ _ R) Replay) Close)|].
 assert (I : includes d e) by (eapply includes_trans;[apply includes_cons|exact Inc]).
 split;[exact I|split;[exact Ce|split;[exact F|split;[rewrite A;eapply available_in;eassumption|red;auto]]]].
Qed.
Theorem cover_prefix b : b<=horizon T -> advance b.
Proof.
 induction b as [|n IH];intros Bound a Before d f C F V.
 - assert (a=0) by lia;subst;exists d,f;apply base_at;assumption.
 - destruct (Nat.eq_dec a (S n)) as [->|Earlier];[exists d,f;apply base_at;assumption|].
   specialize (IH ltac:(lia)).
   destruct (IH a ltac:(lia) d f C F V) as (e & g & Prefix).
   destruct Prefix as (R & I & Ce & G & Ve & Pres).
   assert (Part : endpoint a n d f e g) by (unfold endpoint;auto 8).
   assert (Step : exists q h, endpoint n (S n) e g q h).
   { pose proof (actions T n ltac:(lia)) as K.
     remember (pos n) as z eqn:Z in K. remember (pos (S n)) as z' eqn:Z' in K.
     symmetry in Z,Z'. rewrite Z in Ve.
     destruct K as [j L m v O|c S|t S NE|t S EQ].
     - exists e,g;eapply simple_at;eassumption.
     - eapply normal_birth;[constructor;eassumption || lia|exact Ce|exact G|exact Ve].
     - exists e,g;eapply mismatch_at;eassumption.
     - eapply matched_at;eassumption || lia. }
   destruct Step as (q & h & K);exists q,h;eapply (concatenate a n (S n) d f e g q h);[lia|lia|exact Part|exact K].
Qed.
End coverage.

Theorem complete_for_opaque_payloads T m o :
 position T 0=Conf 0 [] m ->
 term (position T (horizon T))=observation o ->
 exists st, run (start m) st /\ program st=observation o.
Proof.
 intros Start End. set (f:=fun i=>physical i 0).
 assert (A:archive T []) by (intros i c E;inversion E).
 assert (F:section f) by (red;intros;apply logical_physical).
 assert (V:available [] (store (position T 0)) f) by (rewrite Start;intros i H;cbn in H;lia).
 destruct (cover_prefix T (horizon T) ltac:(lia) 0 ltac:(lia) [] f A F V)
   as (e & g & H & _).
 exists (represents e g (position T (horizon T)));split.
 - rewrite Start in H. pose proof (support T 0 (Nat.le_0_l _)) as S;
   rewrite Start in S;unfold represents in H;cbn [count store term] in *.
   rewrite (S f ltac:(intros i K;cbn in K;lia)) in H;exact H.
 - unfold represents;cbn [program];rewrite End,atoms_observation;reflexivity.
Qed.
Print Assumptions complete_for_opaque_payloads.
