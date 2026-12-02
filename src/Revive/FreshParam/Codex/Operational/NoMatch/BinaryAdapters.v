(* A native presentation change preserves the existence of a pair of
   semantically equal pure observations. This includes both directions
   when arguments and results cross a higher-order interface. *)
From Stdlib Require Import List Bool Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate Adequacy.
From Revive.FreshParam.Codex.Bridge Require Import Adapters.
From Revive.FreshParam.Codex.Operational.NoMatch Require Export Compatible.
Import ListNotations.
Lemma intro_compatible tag G B m n : biC (inner_env tag G) (viewC tag B) m n ->
 biC G (viewC tag (TAllV B)) (introV tag m) (introV tag n).
Proof. intros H;destruct tag;[apply btlv,blam,H|apply btlv,H]. Qed.
Lemma elim_compatible made called G B m n :
 biC G (viewC called (TAllV B)) m n -> biC (inner_env made G) (viewC called B) (elimV made called m) (elimV made called n).
Proof.
 intros R;destruct called.
 - change (biC G (TAllV (TArr (TCase (var_vty 0)) (trC B))) m n) in R.
   destruct made; cbn [elimV inner_env viewC];apply bnew.
   all: eapply bapp with (A:=TCase (var_vty 0));[|apply variable;reflexivity].
   all: rewrite <-(vinst_ren_up (trC B));
    change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC B)) (var_vty 0)))
    with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC B))) (var_vty 0)).
   all: eapply btav; eapply (bi_rename G _ shift id _ m n (TAllV (TArr (TCase (var_vty 0)) (trC B))));[intros i;cbn;unfold shiftV;rewrite nth_error_map;reflexivity|exact R].
 - change (biC G (TAllV B) m n) in R. destruct made;cbn [inner_env elimV viewC].
   all: rewrite <-(vinst_ren_up B);eapply btav; eapply (bi_rename G _ shift id _ m n (TAllV B));
   [intros i;cbn;unfold shiftV;rewrite nth_error_map;reflexivity|exact R].
Qed.

Definition assemble i := scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n))))) i.
Lemma assemble_related i : valrel pure (assemble i) (assemble i).
Proof. destruct i;cbn [assemble];repeat constructor. Qed.
Lemma assemble_typed A B A0 B0 G i X : nth_error (TProd A B::G) i=Some X ->
 cg (B::A::B0::A0::G) ⊢PLv assemble i : cv X.
Proof. intros H;destruct i;cbn in H;[injection H as <-;apply T_Pair;apply T_Var;reflexivity|].
 apply T_Var. change (nth_error (cg G) i=Some (cv X)); unfold cg,tG;rewrite nth_error_map,H;reflexivity. Qed.
Lemma pair_arguments G A B A0 B0 U m n : biC (TProd A B::G) U m n ->
 biC (B::A::B0::A0::G) U (subst_cm var_vty var_cty assemble m) (subst_cm var_vty var_cty assemble n).
Proof. intro R; apply bi_sub with (G:=TProd A B::G) (e:=assemble) (f:=assemble);
 [apply assemble_related|apply assemble_related| |exact R].
 intros i X E; pose proof (assemble_typed _ _ A0 B0 _ _ _ E) as T;split;[exact T|split;[exact T|apply vrefl,T]]. Qed.

Lemma adapters_compatible :
 (forall A s d G v w k l B, biV G (viewV s A) v w ->
   biC (viewV d A::G) B k l -> biC G B (adaptV s d A v k) (adaptV s d A w l)) /\
 (forall B s d G m n, biC G (viewC s B) m n -> biC G (viewC d B) (adaptC s d B m) (adaptC s d B n)).
Proof.
 apply vty_cty_ind;intros;cbn [adaptV adaptC] in *;rewrite ?viewV_pair,?viewV_thunk,?viewC_arr,?viewC_allC in *.
 all: try solve [destruct s,d;eapply bi_one;eassumption|destruct s,d;assumption].
 - eapply bsplit; [eassumption|]. eapply H; [apply variable;reflexivity|].
   eapply H0;[apply variable;reflexivity|].
   apply pair_arguments;assumption.
 - eapply bi_one;[eassumption|apply bthunk,H,bforce;assumption].
 - apply blam,H;[apply variable;reflexivity|]. apply H0.
   eapply bapp;[eapply bi_cren;[reflexivity|eassumption]|apply variable;reflexivity].
 - eapply intro_compatible,H,elim_compatible;assumption.
 - apply btlc,H. rewrite <-(cinst_ren_up (viewC s c)). apply btac.
   eapply (bi_rename G _ id shift id m n (TAllC (viewC s c)));[intros i;unfold shiftC;rewrite nth_error_map;reflexivity|].
   exact H0.
Qed.
