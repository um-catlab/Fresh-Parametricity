(* Changing the type environment commutes with the heap-indexed protected
   semantics. Concrete target type annotations are kept alongside their
   equality carriers, so specialization performs the instantiation actually
   used by the translated program. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Export Protected.

Section subst.
Context (G : geometry).
Local Abbreviation VV := (value G).
Local Abbreviation CC := (computation G).
Definition unary_v a A u := VV A (diagonal G a) (identity G u).
Definition unary_c a B u := CC B (diagonal G a) (identity G u).

Definition ty_v a i := value_repr G (vobject_at G a i).
Definition ty_c a i := comp_repr G (cobject_at G a i).
Definition actual_v a A := subst_vty (ty_v a) (ty_c a) (trV A).
Definition actual_c a B := subst_cty (ty_v a) (ty_c a) (trC B).

Definition object_v a A : vobject G :=
  VObj G (actual_v a A) (unary_v a A) (fun u => proj1 (value_per G A a u))
       (fun u => proj2 (value_per G A a u)).
Definition object_c a B : cobject G :=
  CObj G (actual_c a B) (unary_c a B) (fun u => proj1 (computation_per G B a u))
       (fun u => proj2 (computation_per G B a u)) (proj1 (computation_closure G B) a).

Definition ren_side u v a b :=
  (forall i k, equivalent (veq G (vobject_at G a (u i)) k) (veq G (vobject_at G b i) k)) /\
  (forall i k, equivalent (ceq G (cobject_at G a (v i)) k) (ceq G (cobject_at G b i) k)).
Definition ren_match u v e f :=
  ren_side u v (left_a G e) (left_a G f) /\ ren_side u v (right_a G e) (right_a G f) /\
  (forall i w, equivalent (vr G e (u i) w) (vr G f i w)) /\
  (forall i w, equivalent (cr G e (v i) w) (cr G f i w)).

Lemma ren_diag u v a b : ren_side u v a b -> ren_match u v (diagonal G a) (diagonal G b).
Proof. intros H. split; [exact H|split; [exact H|split; intros; apply H]]. Qed.
Lemma ren_side_v u v a b P : ren_side u v a b -> ren_side (up_ren u) v (add_v G P a) (add_v G P b).
Proof. intros [Hv Hc]. split; [intros [|i] k x y; [reflexivity|apply Hv] | exact Hc]. Qed.
Lemma ren_side_c u v a b P : ren_side u v a b -> ren_side u (up_ren v) (add_c G P a) (add_c G P b).
Proof. intros [Hv Hc]. split; [exact Hv|intros [|i] k x y; [reflexivity|apply Hc]]. Qed.
Lemma ren_v u v e f P Q R : ren_match u v e f ->
  ren_match (up_ren u) v (bind_v G P Q R e) (bind_v G P Q R f).
Proof.
  intros [Hl [Hr [Hm Hd]]]. split; [apply ren_side_v,Hl |split; [apply ren_side_v,Hr|]].
  split; [intros [|i] k x y; [reflexivity|apply Hm] | exact Hd].
Qed.
Lemma ren_c u v e f P Q R : ren_match u v e f ->
  ren_match u (up_ren v) (bind_c G P Q R e) (bind_c G P Q R f).
Proof.
  intros [Hl [Hr [Hm Hd]]]. split; [apply ren_side_c,Hl |split; [apply ren_side_c,Hr|]].
  split; [exact Hm |intros [|i] k x y; [reflexivity|apply Hd]].
Qed.

Lemma interpret_ren :
 (forall A u v e f, ren_match u v e f -> forall w, equivalent (VV (ren_vty u v A) e w) (VV A f w)) /\
 (forall B u v e f, ren_match u v e f -> forall w, equivalent (CC (ren_cty u v B) e w) (CC B f w)).
Proof.
  apply vty_cty_ind; cbn; intros.
  - apply H.
  - intros a b; reflexivity.
  - intros a b. split; intros (x & y & z & t & -> & -> & HX & HY); exists x,y,z,t.
    all: split; [reflexivity|]; split; [reflexivity|]; split.
    all: first [apply (H _ _ _ _ H1) | apply (H0 _ _ _ _ H1)]; assumption.
  - intros a b. split; intros (m & n & -> & -> & HX); exists m,n; repeat split; apply (H _ _ _ _ H0); assumption.
  - intros a b; reflexivity.
  - intros a b; reflexivity.
  - apply H.
  - intros a b; reflexivity.
  - intros m n. split; intros F a b La Lb Ha Hb Hab; apply (H0 _ _ _ _ H1); apply F; try assumption;
      first [apply (H _ _ _ _ (ren_diag _ _ _ _ (proj1 H1))) |
             apply (H _ _ _ _ (ren_diag _ _ _ _ (proj1 (proj2 H1)))) | apply (H _ _ _ _ H1)]; assumption.
  - intros m n. split; intros F P Q R HR; apply (H _ _ _ _ (ren_v _ _ _ _ P Q R H0)), F,HR.
  - intros m n. split; intros F P Q R HR HC; apply (H _ _ _ _ (ren_c _ _ _ _ P Q R H0)), F; assumption.
Qed.

Lemma shift_v e P Q R : ren_match shift id (bind_v G P Q R e) e.
Proof. repeat split; intros; assumption. Qed.
Lemma shift_c e P Q R : ren_match id shift (bind_c G P Q R e) e.
Proof. repeat split; intros; assumption. Qed.

Definition sub_side tv tc a b k :=
  (forall i, equivalent (unary_v a (tv i) k) (veq G (vobject_at G b i) k)) /\
  (forall i, equivalent (unary_c a (tc i) k) (ceq G (cobject_at G b i) k)).
Definition sub_match tv tc e f w :=
  sub_side tv tc (left_a G e) (left_a G f) (origin G w) /\ sub_side tv tc (right_a G e) (right_a G f) (destination G w) /\
  (forall i, equivalent (VV (tv i) e w) (vr G f i w)) /\
  (forall i, equivalent (CC (tc i) e w) (cr G f i w)).
Lemma sub_diag tv tc a b k : sub_side tv tc a b k -> sub_match tv tc (diagonal G a) (diagonal G b) (identity G k).
Proof.
  intros H. unfold sub_match; cbn. rewrite id_src,id_dst. split; [exact H|split; [exact H|]]. exact H.
Qed.

Lemma drop_v a P : ren_side shift id (add_v G P a) a.
Proof. split; intros i k x y; reflexivity. Qed.
Lemma drop_c a P : ren_side id shift (add_c G P a) a.
Proof. split; intros i k x y; reflexivity. Qed.
Lemma sub_side_v tv tc a b k P : sub_side tv tc a b k ->
  sub_side (up_vty_vty tv) (up_vty_cty tc) (add_v G P a) (add_v G P b) k.
Proof.
  intros [Hv Hc]. split.
  - intros [|i] x y; [unfold unary_v; cbn; rewrite id_src; reflexivity|].
    change (VV (ren_vty shift id (tv i)) (diagonal G (add_v G P a)) (identity G k) x y <-> veq G (vobject_at G b i) k x y).
    rewrite (proj1 interpret_ren _ _ _ _ _ (ren_diag _ _ _ _ (drop_v a P)) (identity G k) x y). apply Hv.
  - intros i x y. unfold unary_c, up_vty_cty, funcomp.
    rewrite (proj2 interpret_ren _ _ _ _ _ (ren_diag _ _ _ _ (drop_v a P)) (identity G k) x y). apply Hc.
Qed.
Lemma sub_side_c tv tc a b k P : sub_side tv tc a b k ->
  sub_side (up_cty_vty tv) (up_cty_cty tc) (add_c G P a) (add_c G P b) k.
Proof.
  intros [Hv Hc]. split.
  - intros i x y. unfold unary_v, up_cty_vty, funcomp.
    rewrite (proj1 interpret_ren _ _ _ _ _ (ren_diag _ _ _ _ (drop_c a P)) (identity G k) x y). apply Hv.
  - intros [|i] x y; [unfold unary_c; cbn; rewrite id_src; reflexivity|].
    change (CC (ren_cty id shift (tc i)) (diagonal G (add_c G P a)) (identity G k) x y <-> ceq G (cobject_at G b i) k x y).
    rewrite (proj2 interpret_ren _ _ _ _ _ (ren_diag _ _ _ _ (drop_c a P)) (identity G k) x y). apply Hc.
Qed.
Lemma sub_v tv tc e f w P Q R : sub_match tv tc e f w ->
  sub_match (up_vty_vty tv) (up_vty_cty tc) (bind_v G P Q R e) (bind_v G P Q R f) w.
Proof.
  intros [Hl [Hr [Hmix Hcom]]]. split; [apply sub_side_v,Hl|split; [apply sub_side_v,Hr|]]. split.
  - intros [|i] x y; [reflexivity|]. change (VV (ren_vty shift id (tv i)) (bind_v G P Q R e) w x y <-> vr G f i w x y).
    rewrite (proj1 interpret_ren _ _ _ _ _ (shift_v e P Q R) w x y). apply Hmix.
  - intros i x y. unfold up_vty_cty, funcomp. rewrite (proj2 interpret_ren _ _ _ _ _ (shift_v e P Q R) w x y). apply Hcom.
Qed.
Lemma sub_c tv tc e f w P Q R : sub_match tv tc e f w ->
  sub_match (up_cty_vty tv) (up_cty_cty tc) (bind_c G P Q R e) (bind_c G P Q R f) w.
Proof.
  intros [Hl [Hr [Hmix Hcom]]]. split; [apply sub_side_c,Hl|split; [apply sub_side_c,Hr|]]. split.
  - intros i x y. unfold up_cty_vty, funcomp. rewrite (proj1 interpret_ren _ _ _ _ _ (shift_c e P Q R) w x y). apply Hmix.
  - intros [|i] x y; [reflexivity|]. change (CC (ren_cty id shift (tc i)) (bind_c G P Q R e) w x y <-> cr G f i w x y).
    rewrite (proj2 interpret_ren _ _ _ _ _ (shift_c e P Q R) w x y). apply Hcom.
Qed.

Lemma interpret_sub :
 (forall A tv tc e f w, sub_match tv tc e f w -> equivalent (VV (subst_vty tv tc A) e w) (VV A f w)) /\
 (forall B tv tc e f w, sub_match tv tc e f w -> equivalent (CC (subst_cty tv tc B) e w) (CC B f w)).
Proof.
  apply vty_cty_ind; cbn; intros.
  - apply H.
  - intros a b; reflexivity.
  - intros a b. split; intros (x & y & z & t & -> & -> & HX & HY); exists x,y,z,t.
    all: split; [reflexivity|]; split; [reflexivity|]; split.
    all: first [apply (H _ _ _ _ _ H1) | apply (H0 _ _ _ _ _ H1)]; assumption.
  - intros a b. split; intros (m & n & -> & -> & HX); exists m,n; repeat split; apply (H _ _ _ _ _ H0); assumption.
  - intros a b; reflexivity.
  - intros a b; reflexivity.
  - apply H.
  - intros a b; reflexivity.
  - intros m n. split; intros F a b La Lb Ha Hb Hab; apply (H0 _ _ _ _ _ H1); apply F; try assumption;
      first [apply (H _ _ _ _ _ (sub_diag _ _ _ _ _ (proj1 H1))) |
             apply (H _ _ _ _ _ (sub_diag _ _ _ _ _ (proj1 (proj2 H1)))) | apply (H _ _ _ _ _ H1)]; assumption.
  - intros m n. split; intros F P Q R HR; apply (H _ _ _ _ _ (sub_v _ _ _ _ _ P Q R H0)), F,HR.
  - intros m n. split; intros F P Q R HR HC; apply (H _ _ _ _ _ (sub_c _ _ _ _ _ P Q R H0)), F; assumption.
Qed.
End subst.

Print Assumptions interpret_sub.
