(* Physical copies of a generated key keep the same logical name. A decoder
   can restart the key's creation with an armed receiver. An encoder can
   resume that receiver at the same dynamic sum inspection. Only inspections
   count toward the clock, so pure administrative reduction is invisible. *)
From Stdlib Require Import List PeanoNat Lia Arith.Cantor.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
Import ListNotations.

Definition logical p := fst (Cantor.of_nat p).
Definition physical i serial := Cantor.to_nat (i,serial).
Lemma logical_physical i k : logical (physical i k) = i.
Proof. unfold logical,physical. rewrite Cantor.cancel_of_to; reflexivity. Qed.
Definition erase := atomsC logical.
Definition rename_frame (f : nat->nat) k :=
 match k with argument v => argument (atomsV f v) | _ => k end.
Lemma rename_spine f s m : Forall strict s ->
 atomsC f (execute s m) = execute (map (rename_frame f) s) (atomsC f m).
Proof. intros H; revert m; induction H; intros m; cbn; [reflexivity|].
 rewrite IHForall. destruct x; cbn in *; contradiction || reflexivity. Qed.
Lemma renamed_strict f s : Forall strict s -> Forall strict (map (rename_frame f) s).
Proof. induction 1; cbn; constructor; [destruct x;cbn in *;assumption|assumption]. Qed.
Fixpoint active_head m := match m with App n _ | TAppV n _ | TAppC n _ => active_head n | _ => m end.
Lemma head_spine s m : Forall strict s -> active_head (execute s m) = active_head m.
Proof. intros H; revert m; induction H; intros; cbn; [reflexivity|].
 rewrite IHForall. destruct x; cbn in *; contradiction || reflexivity. Qed.

Definition ordinary m n := step [] m [] n /\ cast_cost m=0.
Lemma ordinary_under f m n : ordinary m n -> forall L, step L (atomsC f m) L (atomsC f n).
Proof.
 intros [H E]. remember [] as a in H at 1; remember [] as b in H at 1.
 induction H; intros; cbn in *; rewrite ?atoms_vsubst1,?atoms_vsubst2,?atoms_tsubstV,?atoms_tsubstC;
   try discriminate; try solve [constructor]; try solve [constructor; apply IHstep; assumption].
 apply (f_equal (@length vty)) in Heqb. rewrite length_app in Heqb;cbn in Heqb;lia.
Qed.

Record creation := Creation {
 created : nat; old_heap : list vty; before_new : stack; payload_type : vty; body : cm
}.
Definition create_redex c := execute (before_new c) (New (payload_type c) (body c)).
Definition give c p := execute (before_new c) (vsubst1 (body c) (VName p)).
Record inspection := Inspection {
 inspected : nat; test_heap : list vty; before_cast : stack;
 receiver : nat; sender : nat; payload : vl; success : cm; failure : cm
}.
Definition cast_redex t := execute (before_cast t)
  (RecOSum (VName (receiver t)) (VInj (VName (sender t)) (payload t)) (success t) (failure t)).
Definition resume t x := execute (before_cast t) (vsubst1 (success t) x).
Record entry := Entry { origin : creation; armed : option inspection }.
Definition database := list (nat * entry).
Record state := State { registry : database; clock : nat; heap : list vty; program : cm }.

Inductive move : state -> state -> Prop :=
| internal d n L m m' : ordinary m m' -> move (State d n L m) (State d n L m')
| generate d c : Forall strict (before_new c) ->
    let p := physical (length (old_heap c)) (length d) in
    move (State d (created c) (old_heap c) (create_redex c))
      (State ((p,Entry c None)::d) (created c) (old_heap c++[payload_type c]) (give c p))
| miss d t : Forall strict (before_cast t) -> logical (receiver t) <> logical (sender t) ->
    move (State d (inspected t) (test_heap t) (cast_redex t))
      (State d (S (inspected t)) (test_heap t) (execute (before_cast t) (failure t)))
| restart d t c old : Forall strict (before_cast t) -> logical (receiver t) = logical (sender t) ->
    In (receiver t,Entry c old) d ->
    let p := physical (logical (receiver t)) (length d) in
    move (State d (inspected t) (test_heap t) (cast_redex t))
      (State ((p,Entry c (Some t))::d) (created c) (old_heap c++[payload_type c]) (give c p))
| capture d t c u : Forall strict (before_cast t) -> logical (receiver t) = logical (sender t) ->
    In (sender t,Entry c (Some u)) d -> inspected t = inspected u ->
    move (State d (inspected t) (test_heap t) (cast_redex t))
      (State d (S (inspected u)) (test_heap u) (resume u (payload t))).

Lemma cast_meter t : Forall strict (before_cast t) -> cast_cost (erase (cast_redex t)) = 1.
Proof. intro H. unfold erase,cast_redex; rewrite atoms_cost,strict_cost; auto. Qed.
Lemma birth_meter c : Forall strict (before_new c) -> cast_cost (erase (create_redex c)) = 0.
Proof. intro H. unfold erase,create_redex; rewrite atoms_cost,strict_cost; auto. Qed.
Lemma native_create c p : Forall strict (before_new c) -> logical p=length (old_heap c) ->
 step (old_heap c) (erase (create_redex c)) (old_heap c++[payload_type c]) (erase (give c p)).
Proof. intros H E. unfold erase,create_redex,give. rewrite !rename_spine by assumption.
 rewrite atoms_vsubst1;cbn; rewrite E. apply strict_step; [apply renamed_strict,H|constructor]. Qed.
Lemma native_miss t : Forall strict (before_cast t) -> logical (receiver t) <> logical (sender t) ->
 step (test_heap t) (erase (cast_redex t)) (test_heap t) (erase (execute (before_cast t) (failure t))).
Proof. intros H E;unfold cast_redex,erase. rewrite !rename_spine by assumption. cbn.
 apply strict_step; [apply renamed_strict,H|constructor;assumption]. Qed.
Lemma native_hit t : Forall strict (before_cast t) -> logical (receiver t) = logical (sender t) ->
 step (test_heap t) (erase (cast_redex t)) (test_heap t) (erase (resume t (payload t))).
Proof. intros H E;unfold cast_redex,resume,erase. rewrite !rename_spine by assumption. rewrite atoms_vsubst1;cbn.
 rewrite E. apply strict_step; [apply renamed_strict,H|constructor]. Qed.
Lemma same_payload t u : Forall strict (before_cast t) -> Forall strict (before_cast u) ->
 erase (cast_redex t) = erase (cast_redex u) -> atomsV logical (payload t)=atomsV logical (payload u).
Proof. intros Ht Hu E. unfold erase,cast_redex in E;rewrite !rename_spine in E by assumption.
 apply (f_equal active_head) in E. rewrite !head_spine in E by (apply renamed_strict; assumption). cbn in E. congruence. Qed.
Lemma same_resume t x y : Forall strict (before_cast t) -> atomsV logical x=atomsV logical y -> erase (resume t x)=erase (resume t y).
Proof. intros H E;unfold erase,resume;rewrite !rename_spine by assumption;rewrite !atoms_vsubst1,E;reflexivity. Qed.

(* Determinism fixes the redex at the nth inspection, independently of the
   intervening number of ordinary reductions and allocations. *)
Lemma zero_from_cast L m K q : cast_cost m=1 -> path L m 0 K q -> L=K /\ m=q.
Proof. intros H E. inversion E; subst; [auto|lia]. Qed.
Lemma unique_inspection L m c K q : path L m c K q -> forall J r,
 path L m c J r -> cast_cost q=1 -> cast_cost r=1 -> K=J /\ q=r.
Proof.
 intro H; induction H; intros J' r E Hq Hr.
 - eapply zero_from_cast; eassumption.
 - inversion E;subst.
   + lia.
   + match goal with Hs : step L M _ _, Hs' : step L M _ _ |- _ =>
        destruct (step_det _ _ _ _ Hs _ _ Hs') as [E1 E2]; subst end.
     eapply IHpath; [|exact Hq|exact Hr]. match goal with Hk : path _ _ _ _ r |- _ =>
       replace c with ltac:(lazymatch type of Hk with path _ _ ?n _ _ => exact n end) by lia; exact Hk end.
Qed.
Lemma snoc L m n J p K q : path L m n J p -> step J p K q -> path L m (n+cast_cost p) K q.
Proof.
 induction 1; intro E.
 - cbn;rewrite <-(Nat.add_0_r (cast_cost M));eapply path_more;[exact E|constructor].
 - rewrite <-Nat.add_assoc. eapply path_more; [eassumption|apply IHpath,E].
Qed.

Section invariant.
Variable M : cm.
Definition here n L m := path [] M n L (erase m).
Definition good_birth c := Forall strict (before_new c) /\ here (created c) (old_heap c) (create_redex c).
Definition good_hit i t :=
  Forall strict (before_cast t) /\ logical (receiver t)=i /\ logical (sender t)=i /\
  here (inspected t) (test_heap t) (cast_redex t).
Definition good_cell item := let '(p,k) := item in
  logical p=length (old_heap (origin k)) /\ good_birth (origin k) /\
  match armed k with None=>True | Some t=>good_hit (logical p) t end.
Definition consistent st := here (clock st) (heap st) (program st) /\ Forall good_cell (registry st).

Lemma birth_reached c p : logical p=length (old_heap c) -> good_birth c ->
 here (created c) (old_heap c++[payload_type c]) (give c p).
Proof.
 intros E [Hs H]. unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (native_create c p Hs E)) as K.
 now rewrite (birth_meter _ Hs), Nat.add_0_r in K.
Qed.
Lemma database_member d p k : Forall good_cell d -> In (p,k) d -> good_cell (p,k).
Proof. rewrite Forall_forall;auto. Qed.
Theorem move_preserves st st' : move st st' -> consistent st -> consistent st'.
Proof.
 induction 1 as [d n L m m' E|d c Hs|d t Hs E|d t c old Hs E Hk|d t c u Hs E Hk Hu];
   intros [H Hd]; cbn [clock heap registry program] in *; split; cbn [clock heap registry program]; try exact Hd.
 - unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (ordinary_under logical m m' E L)) as K.
   unfold erase in K. rewrite atoms_cost, (proj2 E),Nat.add_0_r in K. exact K.
 - apply birth_reached; [apply logical_physical|split;assumption].
 - constructor; [|exact Hd]. split; [apply logical_physical|]. exact (conj (conj Hs H) I).
 - unfold here in *. pose proof (snoc _ _ _ _ _ _ _ H (native_miss t Hs E)) as K.
   rewrite (cast_meter _ Hs),Nat.add_1_r in K;exact K.
 - destruct (database_member _ _ _ Hd Hk) as [Hi [HB _]]. apply birth_reached; [unfold p; rewrite logical_physical;exact Hi|exact HB].
 - destruct (database_member _ _ _ Hd Hk) as [Hi [HB _]]. constructor;[|exact Hd]. unfold good_cell; cbn [origin armed].
   unfold p; rewrite logical_physical. split;[exact Hi|split;[exact HB|]]. unfold good_hit;auto.
 - destruct (database_member _ _ _ Hd Hk) as [_ [_ [Hr [Hi [Hj HK]]]]].
   assert (EH : erase (cast_redex t)=erase (cast_redex u)).
   { unfold here in *. rewrite Hu in H. apply (proj2 (unique_inspection _ _ _ _ _ H _ _ HK
       (cast_meter _ Hs) (cast_meter _ Hr))). }
   unfold here in *. rewrite (same_resume u _ _ Hr (same_payload t u Hs Hr EH)).
   pose proof (snoc _ _ _ _ _ _ _ HK (native_hit u Hr ltac:(congruence))) as J.
   rewrite (cast_meter _ Hr), Nat.add_1_r in J; exact J.
Qed.

Inductive run st : state -> Prop :=
| run_done : run st st
| run_next u v : run st u -> move u v -> run st v.
Theorem run_preserves st v : run st v -> consistent st -> consistent v.
Proof. induction 1;eauto using move_preserves. Qed.
End invariant.

Definition start m := State [] 0 [] m.
Theorem schedule_reflects m st o : run (start m) st -> program st=observation o -> reaches [] (erase m) o.
Proof.
 intros R E. assert (H : consistent (erase m) (start m)) by (split;constructor).
 destruct (run_preserves _ _ _ R H) as [Hend _]. unfold here in Hend. rewrite E in Hend.
 exists (heap st). unfold erase in Hend. rewrite atoms_observation in Hend. apply forget_cost in Hend;exact Hend.
Qed.
Print Assumptions schedule_reflects.
