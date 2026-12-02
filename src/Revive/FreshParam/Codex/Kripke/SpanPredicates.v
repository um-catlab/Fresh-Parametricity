(* A relational argument to a universal can be presented either as a
   logical predicate respecting its domains or as a semantic span.
   Local relations are extended outside the current cone by saturation
   for values and relative stack closure for computations. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceOperations.
From Revive.FreshParam.Codex.Kripke Require Export Agreement.
Section spans.
Context (S : site).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation pred := (@carrier (order S) K2).
Definition at_values (P Q : vobject S) w (p : pred) := forall u, next w u ->
 forall x x' y y', veq P u x x' -> veq Q u y y' -> (p x y u <-> p x' y' u).
Lemma variables_value η i w x y : eq_v S η (var_vty i) w x y <-> veq (vobj S η i) w x y.
Proof. split; [intros [_ [_ H]];exact H|intro H; destruct (vsupport S _ _ _ _ H); split;auto]. Qed.
Lemma variables_comp η i w m n : eq_c S η (var_cty i) w m n <-> ceq (cobj S η i) w m n.
Proof. split; [intros [_ [_ H]];exact H|intro H;destruct (csupport S _ _ _ _ H); split;auto]. Qed.
Lemma vgood η P Q w (p : pred) :
 good_logical I (Rel (var_vty 1) (var_vty 0)) (under_two_v S η P Q) w (existT _ K2 p) <-> at_values P Q w p.
Proof.
 split.
 - intros [_ [_ H]] u Hu x x' y y' Hx Hy.
   apply (H u Hu x x' (proj2 (variables_value (under_two_v S η P Q) 1 u x x') Hx)
            u (stay u) y y' (proj2 (variables_value (under_two_v S η P Q) 0 u y y') Hy) u (stay u)).
 - intros H. split; [reflexivity|split; [intros x y u;reflexivity|]].
   intros u Hu x x' Hx v Hv y y' Hy t Ht. apply (H t (follow _ _ _ Hu (follow _ _ _ Hv Ht))).
   + eapply (vmono S P); [exact (follow _ _ _ Hv Ht)|apply (variables_value (under_two_v S η P Q) 1),Hx].
   + eapply (vmono S Q); [exact Ht|apply (variables_value (under_two_v S η P Q) 0),Hy].
Qed.
Definition predicate_value (R : property S vl) (M : monotone R) : pred :=
 fun x y => Truth (fun w=>R w x y) (fun w u E=>M w u x y E).
Lemma span_good (P Q : vobject S) R M : vsat P Q R -> forall w, at_values P Q w (predicate_value R M).
Proof.
 intros H w u Hu x x' y y' Hx Hy. destruct (H u) as [L D]. split; intro HR.
 - eapply D; [eapply L; [apply (vsym S P),Hx|exact HR]|exact Hy].
 - eapply D; [eapply L; [exact Hx|exact HR]|apply (vsym S Q),Hy].
Qed.
Definition sat_value (P Q : vobject S) (p : pred) : property S vl :=
 fun u x y => exists a b, veq P u x a /\ p a b u /\ veq Q u b y.
Lemma extend_value P Q p w : at_values P Q w p ->
 value_span S P Q (sat_value P Q p) /\ forall u, next w u -> forall x y, veq P u x x -> veq Q u y y ->
 (p x y u <-> sat_value P Q p u x y).
Proof.
 intro H. split; [split|].
 - intros u v E1 E2 D (a & b & L & H1 & K). exists a,b. split; [eapply vmono; eassumption|].
   split; [eapply persists; eassumption|eapply vmono; eassumption].
 - intro u. split; [intros x y z H1 (a & b & H2 & H3 & H4)|intros x y z (a & b & H2 & H3 & H4) H1];
     exists a,b; split; [eapply vtrans; eassumption|auto|exact H2|split; [exact H3|eapply vtrans;eassumption]].
 - intros u Hu x y Hx Hy. split; [intro Hp; exists x,y;auto|].
   intros (a & b & L & Hp & K). eapply (H u Hu a x b y (vsym S P u _ _ L) K),Hp.
Qed.

Definition at_comps (P Q : cobject S) w (p : pred) := forall u, next w u ->
 forall m m' n n', ceq P u m m' -> ceq Q u n n' ->
 (p (VThunk m) (VThunk n) u <-> p (VThunk m') (VThunk n') u).
Lemma cgood η P Q w (p : pred) :
 good_logical I (CRel (var_cty 1) (var_cty 0)) (under_two_c S η P Q) w (existT _ K2 p) <-> at_comps P Q w p.
Proof.
 set (ζ:=under_two_c S η P Q). split.
 - intros [_ [_ H]] u Hu m m' n n' Hm Hn.
   apply (H u Hu (VThunk m) (VThunk m') (proj2 (thunk_iff S _ _ _ _ _) (proj2 (variables_comp ζ 1 _ _ _) Hm))
       u (stay u) (VThunk n) (VThunk n') (proj2 (thunk_iff S _ _ _ _ _) (proj2 (variables_comp ζ 0 _ _ _) Hn)) u (stay u)).
 - intros H; split; [reflexivity|split;[intros x y u;reflexivity|]].
   intros u Hu a a' Hm v Hv b b' Hn t Ht.
   destruct Hm as [_ [_ (m & m' & -> & -> & _ & _ & Hm)]]. destruct Hn as [_ [_ (n & n' & -> & -> & _ & _ & Hn)]].
   eapply (H t (follow _ _ _ Hu (follow _ _ _ Hv Ht)));
   [eapply (cmono S P); [exact (follow _ _ _ Hv Ht)|exact Hm]|eapply (cmono S Q); eassumption].
Qed.
Definition predicate_comp (R : property S cm) (M : monotone R) : pred :=
 fun x y => Truth (fun w=>exists m n, x=VThunk m /\ y=VThunk n /\ R w m n)
    (fun w u E H=>match H with ex_intro _ m (ex_intro _ n (conj L (conj D HR))) =>
      ex_intro _ m (ex_intro _ n (conj L (conj D (M _ _ _ _ E HR)))) end).
Lemma from_thunks R M m n u : predicate_comp R M (VThunk m) (VThunk n) u <-> R u m n.
Proof. split; [intros (a & b & H & K & HR);congruence|intro H;exists m,n;auto]. Qed.
Lemma comp_span_good (P Q : cobject S) R M : csat P Q R -> forall w, at_comps P Q w (predicate_comp R M).
Proof.
 intros H w u Hu x x' y y' Hx Hy. rewrite !from_thunks. destruct (H u) as [L D]. split; intro HR.
 - eapply D; [eapply L; [apply (csym S P),Hx|exact HR]|exact Hy].
 - eapply D; [eapply L; [exact Hx|exact HR]|apply (csym S Q),Hy].
Qed.
End spans.
Print Assumptions extend_value.
