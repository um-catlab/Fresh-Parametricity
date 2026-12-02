(* A pair of native programs admits compatible pure truncations when their
   pure realizations are related in the ordinary PL model. Substitution
   and variance-directed adapters preserve this binary property. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy Translate.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codex.Operational.NoMatch Require Export Contexts.
Import ListNotations.

Definition cv := tV pure.
Definition cc := tC pure.
Definition cg := tG pure.
Lemma cv_ren a b A : cv (ren_vty a b A)=ren_vty a b (cv A).
Proof. unfold cv,tV. rewrite output_renV. apply (proj1 input_ren);repeat split;reflexivity. Qed.
Lemma cc_ren a b B : cc (ren_cty a b B)=ren_cty a b (cc B).
Proof. unfold cc,tC. rewrite output_renC. apply (proj2 input_ren);repeat split;reflexivity. Qed.
Lemma cg_ren a b g G D : ren_ok a b g G D -> ren_ok a b g (cg G) (cg D).
Proof. intros E i;unfold cg,tG;rewrite !nth_error_map,E. destruct (nth_error G i);[cbn;f_equal;apply cv_ren|reflexivity]. Qed.

Definition biV G A v w := exists p q, valrel pure v p /\ valrel pure w q /\
 cg G ⊢PLv p:cv A /\ cg G ⊢PLv q:cv A /\ vequiv (cg G) p q (cv A).
Definition biC G B m n := exists p q, cmrel pure m p /\ cmrel pure n q /\
 cg G ⊢PLc p:cc B /\ cg G ⊢PLc q:cc B /\ cequiv (cg G) p q (cc B).

Lemma semantic_rename G D a b g p q B : ren_ok a b g G D ->
 cequiv G p q B -> cequiv D (ren_cm a b g p) (ren_cm a b g q) (ren_cty a b B).
Proof.
 intros E R ρ γ γ' W HG. rewrite !(proj2 erase_ren), !renSubst_uc. apply (proj2 sem_ren B).
 apply R.
 - destruct W as [WV WC]; split;intro i;[exact (WV (a i))|exact (WC (b i))].
 - intros i A H. specialize (E i);rewrite H in E. destruct (HG (g i) _ E) as (T & L & K).
   split; [apply (proj1 sem_ren A a b ρ),T|split;apply (sem_renP_V A a b);assumption].
Qed.
Lemma bi_rename G D a b g m n B : ren_ok a b g G D -> biC G B m n ->
 biC D (ren_cty a b B) (ren_cm a b g m) (ren_cm a b g n).
Proof.
 intros E (p & q & LM & LN & TP & TQ & R). exists (ren_cm a b g p),(ren_cm a b g q).
 repeat split.
 - apply (proj2 (renamed pure));assumption.
 - apply (proj2 (renamed pure));assumption.
 - rewrite cc_ren. exact (proj2 (typed_ren PL) _ _ _ _ TP a b g _ (cg_ren _ _ _ _ _ E)).
 - rewrite cc_ren. exact (proj2 (typed_ren PL) _ _ _ _ TQ a b g _ (cg_ren _ _ _ _ _ E)).
 - rewrite cc_ren. eapply semantic_rename; [apply cg_ren,E|exact R].
Qed.
Lemma bi_cren G D g m n B : (forall i, nth_error D (g i)=nth_error G i) ->
 biC G B m n -> biC D B (ren_cm id id g m) (ren_cm id id g n).
Proof. intros E R. rewrite <-(rinstId'_cty B) at 1. eapply bi_rename;[|exact R].
 intros i;rewrite E;destruct (nth_error G i);[cbn;now rewrite rinstId'_vty|reflexivity]. Qed.

Lemma semantic_substitution G D e f p q B :
 (forall i A, nth_error G i=Some A -> vequiv D (e i) (f i) A) ->
 cequiv G p q B -> cequiv D (subst_cm var_vty var_cty e p) (subst_cm var_vty var_cty f q) B.
Proof.
 intros E R ρ γ γ' W HG. rewrite !(proj2 erase_subst), !substSubst_uc. apply R; [exact W|].
 intros i A Hi; specialize (E i A Hi). split;[apply E;assumption|exact (vequiv_dom _ _ _ _ _ _ _ E W HG)].
Qed.
Lemma cg_lookup G i A : nth_error (cg G) i=Some A -> exists X, nth_error G i=Some X /\ A=cv X.
Proof. unfold cg,tG;rewrite nth_error_map;destruct (nth_error G i) eqn:E;cbn;[intros [= <-];eauto|discriminate]. Qed.
Lemma bi_sub G D m n B l r e f :
 (forall i, valrel pure (l i) (e i)) -> (forall i, valrel pure (r i) (f i)) ->
 (forall i A, nth_error G i=Some A -> cg D ⊢PLv e i:cv A /\ cg D ⊢PLv f i:cv A /\ vequiv (cg D) (e i) (f i) (cv A)) ->
 biC G B m n -> biC D B (subst_cm var_vty var_cty l m) (subst_cm var_vty var_cty r n).
Proof.
 intros L R E (p & q & LM & LN & TP & TQ & EQ).
 exists (subst_cm var_vty var_cty e p),(subst_cm var_vty var_cty f q). repeat split.
 - apply (proj2 (substituted pure));assumption.
 - apply (proj2 (substituted pure));assumption.
 - eapply typed_csubst;[|exact TP]. intros i A H;destruct (cg_lookup _ _ _ H) as (X & F & ->);apply (E _ _ F).
 - eapply typed_csubst;[|exact TQ]. intros i A H;destruct (cg_lookup _ _ _ H) as (X & F & ->);apply (E _ _ F).
 - apply semantic_substitution with (G:=cg G);[|exact EQ]. intros i A H;destruct (cg_lookup _ _ _ H) as (X & F & ->);apply (E _ _ F).
Qed.
Lemma variable G x A : nth_error G x=Some A -> biV G A (var_vl x) (var_vl x).
Proof. intro E;exists (var_vl x),(var_vl x). assert (T:cg G ⊢PLv var_vl x:cv A).
 { apply T_Var;unfold cg,tG;rewrite nth_error_map,E;reflexivity. } repeat split;auto using rvar,vrefl. Qed.
Lemma bi_one G A B m n v w : biC (A::G) B m n -> biV G A v w ->
 biC G B (vsubst1 m v) (vsubst1 n w).
Proof.
 intros T (p & q & L & R & TP & TQ & E).
 eapply bi_sub with (e:=scons p var_vl) (f:=scons q var_vl);[intros [|i];cbn;[exact L|constructor]|
 intros [|i];cbn;[exact R|constructor]| |exact T].
 intros [|i] X H;cbn in *; [injection H as <-;auto|].
 assert (K : cg G ⊢PLv var_vl i:cv X) by (apply T_Var;unfold cg,tG;rewrite nth_error_map,H;reflexivity).
 auto using vrefl.
Qed.

Ltac unpack_bi := repeat match goal with
 | H : biC _ _ _ _ |- _ => destruct H as (? & ? & ? & ? & ? & ? & ?)
 | H : biV _ _ _ _ |- _ => destruct H as (? & ? & ? & ? & ? & ? & ?) end.
Lemma bpair G A B v w x y : biV G A v w -> biV G B x y -> biV G (TProd A B) (VPair v x) (VPair w y).
Proof. intros;unpack_bi. eexists _,_; repeat split; [apply rpair|apply rpair|apply T_Pair|apply T_Pair|apply v_pair]; eassumption. Qed.
Lemma bsplit G A B D v w m n : biV G (TProd A B) v w -> biC (B::A::G) D m n -> biC G D (RecProd v m) (RecProd w n).
Proof. intros;unpack_bi. eexists _,_; repeat split; [apply rsplit|apply rsplit|eapply T_RecProd|eapply T_RecProd|eapply c_recProd]; eassumption. Qed.
Lemma bthunk G B m n : biC G B m n -> biV G (TU B) (VThunk m) (VThunk n).
Proof. intros;unpack_bi. eexists _,_;repeat split;[apply rthunk|apply rthunk|apply T_Thunk|apply T_Thunk|apply v_thunk];eassumption. Qed.
Lemma bforce G B v w : biV G (TU B) v w -> biC G B (Force v) (Force w).
Proof. intros;unpack_bi. eexists _,_;repeat split;[apply rforce|apply rforce|apply T_Force|apply T_Force|apply c_force];eassumption. Qed.
Lemma blam G A B m n : biC (A::G) B m n -> biC G (TArr A B) (Lam A m) (Lam A n).
Proof. intros;unpack_bi. eexists (Lam (cv A) _),(Lam (cv A) _); repeat split;
 [apply rlam|apply rlam|apply T_Lam|apply T_Lam|apply c_lam];first [eassumption|exact (protectV pure A)]. Qed.
Lemma bapp G A B x y v w : biC G (TArr A B) x y -> biV G A v w -> biC G B (App x v) (App y w).
Proof. intros;unpack_bi. eexists _,_; repeat split;[eapply rapp|eapply rapp|eapply T_App|eapply T_App|eapply c_app];eassumption. Qed.
Lemma bnew G A B m n : biC (TCase A::G) B m n -> biC G B (New A m) (New A n).
Proof.
 intros;unpack_bi. eexists (App (Lam TBool _) VTru),(App (Lam TBool _) VTru);repeat split;
 [apply (rnew pure A TBool)|apply (rnew pure A TBool)|eapply T_App|eapply T_App|eapply c_app];
 first [eassumption|apply T_Lam;[reflexivity|eassumption]|apply T_True|apply c_lam;eassumption|apply vrefl,T_True].
Qed.
Lemma btlv G B m n : biC (shiftV G) B m n -> biC G (TAllV B) (TLamV m) (TLamV n).
Proof.
 intros;unpack_bi. unfold biC,cg,cc in *;autorewrite with trunc_types in *. eexists _,_;repeat split;
 [apply rtlv|apply rtlv|apply T_TLamV|apply T_TLamV|apply c_tlamV];eassumption.
Qed.
Lemma btlc G B m n : biC (shiftC G) B m n -> biC G (TAllC B) (TLamC m) (TLamC n).
Proof.
 intros;unpack_bi. unfold biC,cg,cc in *;autorewrite with trunc_types in *. eexists _,_;repeat split;
 [apply rtlc|apply rtlc|apply T_TLamC|apply T_TLamC|apply c_tlamC];eassumption.
Qed.
Lemma btav G A B m n : biC G (TAllV B) m n -> biC G (vinst B A) (TAppV m A) (TAppV n A).
Proof.
 intros;unpack_bi. unfold biC,cg,cc in *;autorewrite with trunc_types in *.
 eexists (TAppV _ (cv A)),(TAppV _ (cv A)); repeat split;
 [apply rtav|apply rtav|apply T_TAppV|apply T_TAppV|apply c_tappV];first [eassumption|exact (protectV pure A)].
Qed.
Lemma btac G A B m n : biC G (TAllC B) m n -> biC G (cinst B A) (TAppC m A) (TAppC n A).
Proof.
 intros;unpack_bi. unfold biC,cg,cc in *;autorewrite with trunc_types in *.
 eexists (TAppC _ (cc A)),(TAppC _ (cc A)); repeat split;
 [apply rtac|apply rtac|apply T_TAppC|apply T_TAppC|apply c_tappC];first [eassumption|exact (protectC pure A)].
Qed.
