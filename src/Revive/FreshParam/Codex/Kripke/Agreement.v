(* The formula relV/relC and the heterogeneous program relation agree on
   their two unary domains. The induction hypotheses are indexed by the
   realization of the free type and relation variables. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceOperations FreshElimination.
From Revive.FreshParam.Codex.Kripke Require Export RelBinders.
Import ListNotations.

Section agreement.
Context (S : site).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation ev := (denote I).
Local Notation VV := (SourceTypes.value S).
Local Notation CC := (SourceTypes.comp S).
Definition AV A := forall ρ η γ δ e w x y, regular δ -> lawful S e -> tracks S ρ η γ δ e w ->
  eq_v S (left S e) A w x x -> eq_v S (right S e) A w y y ->
  (ev η γ δ (relV A ρ) K2 x y w <-> VV A e w x y).
Definition AC B := forall ρ η γ δ e w m n, regular δ -> lawful S e -> tracks S ρ η γ δ e w ->
  eq_c S (left S e) B w m m -> eq_c S (right S e) B w n n ->
  (ev η γ δ (relC B ρ) K2 (VThunk m) (VThunk n) w <-> CC B e w m n).
Lemma thunk_iff B e w m n : VV (TU B) e w (VThunk m) (VThunk n) <-> CC B e w m n.
Proof.
 split; [intros [_ [_ (a & b & H & K & HC)]];congruence|].
 intro H; destruct (comp_support S _ _ _ _ _ H) as [L R]. split; [apply support_thunk,L|split; [apply support_thunk,R|]]. exists m,n;auto.
Qed.
Lemma mixed_later {X} (R : property S X) w u x y : monotone R -> next w u -> R w x y -> R u x y.
Proof. firstorder. Qed.
Lemma value_later A e w u x y : lawful S e -> next w u -> VV A e w x y -> VV A e u x y.
Proof. intros H. eapply mixed_later,(proj1 (interpretation_future S)),future_law,H. Qed.
Lemma comp_later B e w u x y : lawful S e -> next w u -> CC B e w x y -> CC B e u x y.
Proof. intros H. eapply mixed_later,(proj2 (interpretation_future S)),future_law,H. Qed.
Lemma agreement_value_var i : AV (var_vty i).
Proof.
 intros ρ η γ δ e w x y Hr HE K [Hx [_ L]] [_ [Hy D]].
 pose proof (tracks_val S _ _ _ _ _ _ K w (stay w) i x y L D) as H.
 change (ev η γ δ (vRel ρ i) K2 x y w <-> sv S w x /\ sv S w y /\ vr S e i w x y). rewrite <-H;tauto.
Qed.
Lemma agreement_comp_var i : AC (var_cty i).
Proof.
 intros ρ η γ δ e w x y Hr HE K [Hx [_ L]] [_ [Hy D]].
 pose proof (tracks_comp S _ _ _ _ _ _ K w (stay w) i x y L D) as H.
 change (ev η γ δ (cRel ρ i) K2 (VThunk x) (VThunk y) w <-> sc S w x /\ sc S w y /\ cr S e i w x y). rewrite <-H;tauto.
Qed.
Lemma agreement_bool : AV TBool.
Proof. intros ρ η γ δ e w x y Hr HE K Hx Hy; reflexivity. Qed.
Lemma agreement_case A : AV (TCase A).
Proof. intros ρ η γ δ e w x y _ _ _ Hx Hy; reflexivity. Qed.
Lemma agreement_osum : AV TOSum.
Proof. intros ρ η γ δ e w x y _ _ _ Hx Hy; reflexivity. Qed.
Lemma agreement_obs : AC TObs.
Proof. intros ρ η γ δ e w m n Hr HE K Hl Hr'. apply (thunk_iff TObs (diagonal S η)). Qed.
Lemma agreement_thunk B : AC B -> AV (TU B).
Proof.
 intros IH ρ η γ δ e w x y Hr HE K Hx Hy.
 destruct Hx as [_ [_ (m & m' & -> & H & Hl)]]. injection H as <-.
 destruct Hy as [_ [_ (n & n' & -> & H & Hd)]]. injection H as <-.
 rewrite thunk_iff. eapply IH; eassumption.
Qed.

Definition wrapped_force m := Force (VThunk m).
Lemma force_domain η B w m : eq_c S η B w m m -> eq_c S η B w (wrapped_force m) (wrapped_force m).
Proof.
 intro H. destruct (comp_support S _ _ _ _ _ H) as [Hs _].
 exact (double_replace S (SourceClosure.comp_object S η B) _ _ _ _ _
   (support_force _ _ Hs) (support_force _ _ Hs) (same_silent S _ _ _ (silent_force _))
   (same_silent S _ _ _ (silent_force _)) H).
Qed.
Lemma same_backward w m n : testsame S w m n -> testsame S w n m.
Proof. intros H u Hu s Hs; apply compare_sym,H; assumption. Qed.
Lemma force_equivalent B e w m n : lawful S e -> eq_c S (left S e) B w m m -> eq_c S (right S e) B w n n ->
  (CC B e w (wrapped_force m) (wrapped_force n) <-> CC B e w m n).
Proof.
 intros He Hm Hn.
 set (P := SourceClosure.comp_object S (left S e) B). set (Q := SourceClosure.comp_object S (right S e) B).
 destruct (comp_support S _ _ _ _ _ Hm) as [Lm _]. destruct (comp_support S _ _ _ _ _ Hn) as [Ln _].
 pose proof (same_silent S w _ _ (silent_force m)) as Em. pose proof (same_silent S w _ _ (silent_force n)) as En.
 pose proof (proj2 (interpretation_future S) B e (future_law S _ He)) as Mon.
 assert (Cl : locally_closed S (ceq P) (ceq Q) (CC B e) w)
  by (intros u Hu; apply (proj2 (all_closure S B)),He).
 split; intro H.
 - apply (proj2 (proj2 (triple_replace S P Q _ _ _ _ _ _ Lm Ln (same_backward _ _ _ Em)
     (same_backward _ _ _ En) Mon Cl (conj (force_domain _ _ _ _ Hm) (conj (force_domain _ _ _ _ Hn) H))))).
 - apply (proj2 (proj2 (triple_replace S P Q _ _ _ _ _ _ (support_force _ _ Lm) (support_force _ _ Ln)
     Em En Mon Cl (conj Hm (conj Hn H))))).
Qed.
End agreement.
Print Assumptions force_equivalent.
