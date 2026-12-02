(* Truncate a computation just before its first dynamic match. In native
   mode names and allocations remain native. In pure mode names/dynamic
   values collapse to true and allocation becomes a single beta step.
   Both modes preserve and reflect each zero-match observation. *)
From Stdlib Require Import List Lia PeanoNat Arith.Wf_nat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceOperations.
Import ListNotations.

Inductive mode := native | pure.
Definition allocation h A m := match h with native => New A m | pure => App (Lam TBool m) VTru end.
Definition atom h i := match h with native => VName i | pure => VTru end.

Inductive valrel (h : mode) : vl -> vl -> Prop :=
| rvar i : valrel h (var_vl i) (var_vl i)
| rtrue : valrel h VTru VTru
| rfalse : valrel h VFls VFls
| rpair v p w q : valrel h v p -> valrel h w q -> valrel h (VPair v w) (VPair p q)
| rthunk m n : cmrel h m n -> valrel h (VThunk m) (VThunk n)
| rinj v p w q : h=native -> valrel h v p -> valrel h w q -> valrel h (VInj v w) (VInj p q)
| rseal v w : h=pure -> valrel h (VInj v w) VTru
| rname i : valrel h (VName i) (atom h i)
with cmrel (h : mode) : cm -> cm -> Prop :=
| rforce v p : valrel h v p -> cmrel h (Force v) (Force p)
| rlam A A' m n : cmrel h m n -> cmrel h (Lam A m) (Lam A' n)
| rapp m n v p : cmrel h m n -> valrel h v p -> cmrel h (App m v) (App n p)
| rtlv m n : cmrel h m n -> cmrel h (TLamV m) (TLamV n)
| rtav m n A A' : cmrel h m n -> cmrel h (TAppV m A) (TAppV n A')
| rtlc m n : cmrel h m n -> cmrel h (TLamC m) (TLamC n)
| rtac m n B B' : cmrel h m n -> cmrel h (TAppC m B) (TAppC n B')
| rbool v p m n u t : valrel h v p -> cmrel h m n -> cmrel h u t -> cmrel h (RecB v m u) (RecB p n t)
| rsplit v p m n : valrel h v p -> cmrel h m n -> cmrel h (RecProd v m) (RecProd p n)
| rhalt v p : valrel h v p -> cmrel h (Halt v) (Halt p)
| rerr : cmrel h Err Err
| rfix B B' m n : cmrel h m n -> cmrel h (Fix B m) (Fix B' n)
| rnew A A' m n : cmrel h m n -> cmrel h (New A m) (allocation h A' n)
| rcase s v m n B : cmrel h (RecOSum s v m n) (loop B).
Scheme vrel_ind := Induction for valrel Sort Prop with crel_ind := Induction for cmrel Sort Prop.
Combined Scheme rel_ind from vrel_ind,crel_ind.

Section relation.
Context (h : mode).
Lemma renamed :
 (forall x y, valrel h x y -> forall a b i a' b', valrel h (ren_vl a b i x) (ren_vl a' b' i y)) /\
 (forall m n, cmrel h m n -> forall a b i a' b', cmrel h (ren_cm a b i m) (ren_cm a' b' i n)).
Proof.
 apply rel_ind; intros; cbn [ren_vl ren_cm].
 all: try solve [constructor; eauto]. 
 - destruct h; apply rname.
 - destruct h; [eapply (rnew native _ (ren_vty a' b' A'))|eapply (rnew pure _ TBool)]; eauto.
Qed.
Definition subst_pair (g g' : nat -> vl) := forall i, valrel h (g i) (g' i).
Lemma under_x g g' : subst_pair g g' -> subst_pair (up_vl_vl g) (up_vl_vl g').
Proof. intros H [|i]; [constructor|apply (proj1 renamed),H]. Qed.
Lemma under_V g g' : subst_pair g g' -> subst_pair (up_vty_vl g) (up_vty_vl g').
Proof. intro H;intro i;apply (proj1 renamed),H. Qed.
Lemma under_C g g' : subst_pair g g' -> subst_pair (up_cty_vl g) (up_cty_vl g').
Proof. intro H;intro i;apply (proj1 renamed),H. Qed.
Lemma substituted :
 (forall x y, valrel h x y -> forall a b g a' b' g', subst_pair g g' -> valrel h (subst_vl a b g x) (subst_vl a' b' g' y)) /\
 (forall m n, cmrel h m n -> forall a b g a' b' g', subst_pair g g' -> cmrel h (subst_cm a b g m) (subst_cm a' b' g' n)).
Proof.
 apply rel_ind; intros; cbn [subst_vl subst_cm].
 all: try solve [apply H|constructor;eauto using under_x,under_V,under_C].
 - destruct h; apply rname.
 - destruct h; [eapply (rnew native _ (subst_vty a' b' A'))|eapply (rnew pure _ TBool)]; eauto using under_x.
Qed.
Lemma sub_one m n v p : cmrel h m n -> valrel h v p -> cmrel h (vsubst1 m v) (vsubst1 n p).
Proof. intros T V. apply (proj2 substituted); [exact T|intros [|i]; [exact V|constructor]]. Qed.
Lemma sub_two m n v p w q : cmrel h m n -> valrel h v p -> valrel h w q -> cmrel h (vsubst2 m v w) (vsubst2 n p q).
Proof. intros T V W. apply (proj2 substituted); [exact T|intros [|[|i]]; [exact W|exact V|constructor]]. Qed.
Lemma sub_tv m n A A' : cmrel h m n -> cmrel h (tsubstV m A) (tsubstV n A').
Proof. intros T. apply (proj2 substituted); [exact T|intros i;constructor]. Qed.
Lemma sub_tc m n B B' : cmrel h m n -> cmrel h (tsubstC m B) (tsubstC n B').
Proof. intros T. apply (proj2 substituted); [exact T|intros i;constructor]. Qed.
End relation.
Definition heaps h (L K : list vty) := h=pure \/ length L=length K.
Create HintDb truncated.
Local Hint Constructors step valrel cmrel : truncated.
Local Hint Resolve sub_one sub_two sub_tv sub_tc : truncated.

Lemma zero_step h L m L' m' : step L m L' m' -> cast_cost m=0 ->
 forall K p, heaps h L K -> cmrel h m p ->
 exists K' p', step K p K' p' /\ heaps h L' K' /\ cmrel h m' p'.
Proof.
 induction 1; intros Z K p HK T; cbn in Z; try discriminate; inversion T; subst.
 all: repeat match goal with
 | H : valrel _ (VThunk _) _ |- _ => inversion H;subst;clear H
 | H : valrel _ (VPair _ _) _ |- _ => inversion H;subst;clear H
 | H : valrel _ VTru _ |- _ => inversion H;subst;clear H
 | H : valrel _ VFls _ |- _ => inversion H;subst;clear H
 | H : cmrel _ (Lam _ _) _ |- _ => inversion H;subst;clear H
 | H : cmrel _ (TLamV _) _ |- _ => inversion H;subst;clear H
 | H : cmrel _ (TLamC _) _ |- _ => inversion H;subst;clear H
 | H : cmrel _ Err _ |- _ => inversion H;subst;clear H end.
 all: try solve [eexists _,_;split; [eauto with truncated|split; eauto with truncated]].
 { destruct h; cbn [allocation].
   + destruct HK as [X|X]; [discriminate|]. eexists _,_. split; [apply S_New|].
     split; [right;rewrite !length_app,X;reflexivity|]. rewrite X; apply sub_one; [assumption|apply (rname native)].
   + eexists _,_. split; [apply S_Beta|]. split; [left;reflexivity|apply sub_one; [assumption|apply (rname pure)]]. }
 Unshelve.
 all: match goal with IH : _ -> forall _ _, _ -> cmrel _ ?M _ -> _, T : cmrel _ ?M _ |- _ =>
   destruct (IH Z _ _ HK T) as (K' & q & Hs & HK' & Hq);
   eexists _,_; split; [first [apply S_App,Hs|apply S_AppV,Hs|apply S_AppC,Hs]|split;eauto with truncated] end.
Qed.

Lemma match_blocks h m n : cmrel h m n -> cast_cost m<>0 ->
 exists B s, Forall strict s /\ n=execute s (loop B).
Proof.
 intros H. induction H; cbn [cast_cost]; intros K; try contradiction.
 - destruct (IHcmrel K) as (B & s & L & ->). exists B,(s++[argument p]); split; [apply Forall_app;split;[exact L|repeat constructor]|rewrite run_join;reflexivity].
 - destruct (IHcmrel K) as (B & s & L & ->). exists B,(s++[value_instance A']); split; [apply Forall_app;split;[exact L|repeat constructor]|rewrite run_join;reflexivity].
 - destruct (IHcmrel K) as (D & s & L & ->). exists D,(s++[comp_instance B']); split; [apply Forall_app;split;[exact L|repeat constructor]|rewrite run_join;reflexivity].
 - exists B,[]; split;constructor.
Qed.
Lemma outcome_related h o p : cmrel h (observation o) p -> p=observation o.
Proof. destruct o; inversion 1; subst; try reflexivity; match goal with H : valrel _ _ _ |- _ => inversion H;reflexivity end. Qed.
Lemma low_zero h L M K N o : cmrel h M N -> heaps h L K -> at_cost L M 0 o -> reaches K N o.
Proof.
 intros T E [L' H]. remember 0 as z; remember (observation o) as r. revert K N T E Heqz Heqr.
 induction H; intros TgtHeap p T E Z R.
 - exists TgtHeap. rewrite R in T;rewrite (outcome_related _ _ _ T);constructor.
 - assert (C:cast_cost M=0) by lia. destruct (zero_step _ _ _ _ _ H C TgtHeap p E T) as (J' & p' & A & K' & P).
   destruct (IHpath J' p' P K' ltac:(lia) R) as [K'' F]. exists K''. econstructor; eassumption.
Qed.

Lemma reflect_path h fuel : forall K p K' o, Simulation.path fuel K p K' (observation o) -> forall L m,
  FPL ∣ L ∣ [] ⊢c m:TObs -> heaps h L K -> cmrel h m p -> at_cost L m 0 o.
Proof.
 induction fuel as [fuel IH] using lt_wf_ind. intros K p K' o Hrun L m T HK H.
 destruct (progress _ _ _ _ T) as [Ht|(L' & m' & D)].
 - destruct (terminal_obs _ _ _ T Ht) as [[b ->]| ->].
   + assert (b=VTru \/ b=VFls) as [->| ->] by (inversion T;subst;eapply canon_bool;eassumption);
     [rewrite (outcome_related _ yes _ H) in Hrun|rewrite (outcome_related _ no _ H) in Hrun].
     all: exists L; rewrite <-(terminal_path_eq _ _ _ _ _ Ht Hrun); constructor.
   + rewrite (outcome_related _ Replay.error _ H) in Hrun. exists L; rewrite <-(terminal_path_eq _ _ _ _ _ Ht Hrun); constructor.
 - destruct (Nat.eq_dec (cast_cost m) 0) as [HC|HC].
   + destruct (zero_step _ _ _ _ _ D HC K _ HK H) as (J & q & D' & HI & R).
     destruct (path_terminal_prefix _ _ _ _ _ (pathS _ _ _ _ _ _ _ D' (path0 _ _)) _ _ _ Hrun
       ltac:(destruct o;constructor)) as (k & Hlen & Hr).
     destruct (IH k ltac:(lia) J q K' o Hr L' m' (preservation _ _ _ _ _ D _ _ T) HI R) as (Z & W).
     exists Z. replace 0 with (cast_cost m+0) at 1 by lia. econstructor; eassumption.
   + destruct (match_blocks _ _ _ H HC) as (B & s & Hs & ->). exfalso.
     destruct (CastDepth.measure _ _ _ _ (from_path _ _ _ _ _ Hrun)) as (c & HP).
     apply (loop_stuck K B s o c Hs). exists K';exact HP.
Qed.
Theorem zero_observation h L m K p o : FPL ∣ L ∣ [] ⊢c m:TObs -> heaps h L K -> cmrel h m p ->
  (at_cost L m 0 o <-> reaches K p o).
Proof.
 intros T E R; split; [eapply low_zero; eassumption|]. intros [K' F]. destruct (to_path _ _ _ _ F) as [k Hk].
 exact (reflect_path h k K p K' o Hk L m T E R).
Qed.
Print Assumptions zero_observation.
