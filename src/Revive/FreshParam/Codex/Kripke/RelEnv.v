(* Relate a PL tuple of open syntactic relations to an arbitrary semantic
   environment. Only related arguments on the two unary domains are tested.
   This lets impredicative quantification choose genuinely different types
   and arbitrary, possibly non-transitive, relations between them. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceSubst.
From Revive.FreshParam.Codex.Kripke Require Export SiteSubst Connectives.
Import ListNotations.

Section realization.
Context (S : site).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation ev := (denote I).
Definition added (γ : nat -> vl) (xs : list vl) := fold_right scons γ xs.
Lemma skip_added γ xs i : added γ xs (length xs+i) = γ i.
Proof. induction xs; [reflexivity|exact IHxs]. Qed.
Record tracks (ρ : PLLogic.renv) η γ δ (e : SourceTypes.env S) w := Tracks {
  tracks_left : match_types S (vL ρ) (cL ρ) η (left S e);
  tracks_right : match_types S (vR ρ) (cR ρ) η (right S e);
  tracks_val : forall u, next w u -> forall i x y, veq (vobj S (left S e) i) u x x ->
     veq (vobj S (right S e) i) u y y -> (ev η γ δ (vRel ρ i) K2 x y u <-> vr S e i u x y);
  tracks_comp : forall u, next w u -> forall i m n, ceq (cobj S (left S e) i) u m m ->
     ceq (cobj S (right S e) i) u n n -> (ev η γ δ (cRel ρ i) K2 (VThunk m) (VThunk n) u <-> cr S e i u m n)
}.
Lemma tracks_later ρ η γ δ e w u : next w u -> tracks ρ η γ δ e w -> tracks ρ η γ δ e u.
Proof. intros H [Hl Hr Hv Hc]. constructor; try exact Hl; try exact Hr; intros t E;
 [apply Hv|apply Hc]; eapply follow; eassumption. Qed.
Lemma tracks_added ρ η γ δ e w xs : regular δ -> tracks ρ η γ δ e w ->
 tracks (envV (length xs) ρ) η (added γ xs) δ e w.
Proof.
 intros Hr [L R V C]. constructor; [exact L|exact R| |].
 all: intros u Hu i x y Hx Hy; cbn [envV vRel cRel]; unfold lift_vln.
 - apply iff_trans with (ev η γ δ (vRel ρ i) K2 x y u); [|apply V;assumption].
   exact (rename I J _ id id (fun n=>length xs+n) id
     (Traversal.Env I η (added γ xs) δ) (Traversal.Env I η γ δ) (ident I J η)
     (skip_added γ xs) (fun i=>aligned_refl δ i Hr) K2 x y u).
 - apply iff_trans with (ev η γ δ (cRel ρ i) K2 (VThunk x) (VThunk y) u); [|apply C;assumption].
   exact (rename I J _ id id (fun n=>length xs+n) id
     (Traversal.Env I η (added γ xs) δ) (Traversal.Env I η γ δ) (ident I J η)
     (skip_added γ xs) (fun i=>aligned_refl δ i Hr) K2 (VThunk x) (VThunk y) u).
Qed.
Lemma tracks_diag η γ δ w : tracks eqEnv η γ δ (diagonal S η) w.
Proof.
 constructor; [apply (ident I J)|apply (ident I J)| |].
 - intros u _ i x y Hx Hy. change (sv S u x /\ sv S u y /\ veq (vobj S η i) u x y <-> veq (vobj S η i) u x y). split; [tauto|intro H; split; [eapply vsupport,Hx|split; [eapply vsupport,Hy|exact H]]].
 - intros u _ i m n Hm Hn. change (eq_v S η (TU (var_cty i)) u (VThunk m) (VThunk n) <-> ceq (cobj S η i) u m n).
   cbn. split.
   + intros [_ [_ (a & b & H & K & _ & _ & HT)]]. congruence.
   + intro H. destruct (csupport S _ _ _ _ H) as [Hl Hr]. split; [intros f E;cbn;f_equal;apply Hl,E|].
     split; [intros f E;cbn;f_equal;apply Hr,E|]. exists m,n; unfold scoped; auto.
Qed.
Lemma tracks_typev ρ η γ δ e w A : tracks ρ η γ δ e w ->
 SourceSubst.agree S (eq_v S η (tLV ρ A)) (eq_v S (left S e) A) /\
 SourceSubst.agree S (eq_v S η (PLLogic.tRV ρ A)) (eq_v S (right S e) A).
Proof. intros [L R _ _]; split; apply (proj1 (sub_types S)),sdiag; [apply L|apply R]. Qed.
Lemma tracks_typec ρ η γ δ e w B : tracks ρ η γ δ e w ->
 SourceSubst.agree S (eq_c S η (tLC ρ B)) (eq_c S (left S e) B) /\
 SourceSubst.agree S (eq_c S η (PLLogic.tRC ρ B)) (eq_c S (right S e) B).
Proof. intros [L R _ _]; split; apply (proj2 (sub_types S)),sdiag; [apply L|apply R]. Qed.
End realization.
Print Assumptions tracks_diag.
