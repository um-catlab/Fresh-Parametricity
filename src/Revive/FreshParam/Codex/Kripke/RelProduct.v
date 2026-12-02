From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceSubst.
From Revive.FreshParam.Codex.Kripke Require Export Agreement.
Import ListNotations.
Open Scope prop_scope.
Section product.
Context (S : site).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation VV := (SourceTypes.value S).
Lemma pair_fields A B e w x x' y y' :
 VV (TProd A B) e w (VPair x y) (VPair x' y') <-> VV A e w x x' /\ VV B e w y y'.
Proof.
 split.
 - intros [_ [_ (a & b & c & d & El & Er & H1 & H2)]]. injection El as <- <-. injection Er as <- <-. auto.
 - intros [H1 H2]. destruct (value_support S _ _ _ _ _ H1) as [L R].
   destruct (value_support S _ _ _ _ _ H2) as [L' R'].
   split; [intros f H;cbn;rewrite L,L';auto|split;[intros f H;cbn;rewrite R,R';auto|]]. exists x,y,x',y';auto.
Qed.
Lemma saturated_move A e w x x' y y' : lawful S e -> eq_v S (left S e) A w x x' ->
 eq_v S (right S e) A w y y' -> VV A e w x' y' -> VV A e w x y.
Proof.
 intros H Hl Hr Hxy. destruct (proj1 (interpretation_saturated S) A e H w) as [L R].
 eapply R; [eapply L; eassumption|eapply (proj1 (value_per S _ _ _)),Hr].
Qed.
Lemma agreement_product A B : AV S A -> AV S B -> AV S (TProd A B).
Proof.
 intros H1 H2 ρ η γ δ e w x y Hr He K Hx Hy.
 destruct Hx as [_ [_ (a & b & a' & b' & -> & H & Ha & Hb)]]. injection H as <- <-.
 destruct Hy as [_ [_ (c & d & c' & d' & -> & H & Hc & Hd)]]. injection H as <- <-.
 set (x:=VPair a b). set (y:=VPair c d).
 pose (D := fun Z => tracks_typev S _ _ _ _ _ _ Z K).
 assert (EX : forall γ' A φ, forcing I η γ' δ (PExV A φ) w <-> exists z,eq_v S η A w z z /\ forcing I η (scons z γ') δ φ w)
    by (intros; apply (existential I J),Hr).
 assert (AND : forall γ' φ ψ, forcing I η γ' δ (PAnd φ ψ) w <-> forcing I η γ' δ φ w /\ forcing I η γ' δ ψ w)
    by (intros; apply (conjunction I J),Hr).
 change (forcing I η (scons y (scons x γ)) δ
      (∃ᵥ tLV ρ A, ∃ᵥ tLV ρ B, ∃ᵥ PLLogic.tRV ρ A, ∃ᵥ PLLogic.tRV ρ B,
       (var_vl 5 =[tLV ρ (TProd A B)] VPair (var_vl 3) (var_vl 2)) ∧
       (var_vl 4 =[PLLogic.tRV ρ (TProd A B)] VPair (var_vl 1) (var_vl 0)) ∧
       app2 (relV A (envV 6 ρ)) (var_vl 3) (var_vl 1) ∧
       app2 (relV B (envV 6 ρ)) (var_vl 2) (var_vl 0)) w <-> VV (TProd A B) e w x y).
 split.
 - intros H. apply EX in H as (a' & Hal & H). apply EX in H as (b' & Hbl & H).
   apply EX in H as (c' & Hcr & H). apply EX in H as (d' & Hdr & H).
   apply AND in H as [Hl H]. apply AND in H as [Hd' H]. apply AND in H as [HA HB].
   assert (L : eq_v S (left S e) (TProd A B) w x (VPair a' b')) by (apply (proj1 (D _) w _ _);exact Hl).
   assert (R : eq_v S (right S e) (TProd A B) w y (VPair c' d')) by (apply (proj2 (D _) w _ _);exact Hd').
   apply (pair_fields _ _ _ _ _ _ _ _) in L as [La Lb], R as [Rc Rd].
   pose (xs := [d';c';b';a';y;x]). pose proof (tracks_added S _ _ _ _ _ _ xs Hr K) as K'.
   apply (pair_fields _ _ _ _ _ _ _ _). split.
   + eapply saturated_move; [exact He|exact La|exact Rc|].
     eapply (proj1 (H1 _ _ _ _ _ _ a' c' Hr He K' (proj1 (proj1 (D _) w _ _) Hal) (proj1 (proj2 (D _) w _ _) Hcr))).
     exact HA.
   + eapply saturated_move; [exact He|exact Lb|exact Rd|].
     eapply (proj1 (H2 _ _ _ _ _ _ b' d' Hr He K' (proj1 (proj1 (D _) w _ _) Hbl) (proj1 (proj2 (D _) w _ _) Hdr))).
     exact HB.
 - intros H. apply (pair_fields _ _ _ _ _ _ _ _) in H as [HA HB].
   apply EX. exists a; split; [apply (proj1 (D _) w _ _),Ha|].
   apply EX. exists b; split; [apply (proj1 (D _) w _ _),Hb|].
   apply EX. exists c; split; [apply (proj2 (D _) w _ _),Hc|].
   apply EX. exists d; split; [apply (proj2 (D _) w _ _),Hd|].
   apply AND. split; [apply (proj1 (D (TProd A B)) w x x);apply pair_fields;auto|].
   apply AND. split; [apply (proj2 (D (TProd A B)) w y y);apply pair_fields;auto|].
   apply AND. pose proof (tracks_added S _ _ _ _ _ _ [d;c;b;a;y;x] Hr K) as K'.
   split; [exact (proj2 (H1 _ _ _ _ _ _ a c Hr He K' Ha Hc) HA)|exact (proj2 (H2 _ _ _ _ _ _ b d Hr He K' Hb Hd) HB)].
Qed.
End product.
Print Assumptions agreement_product.
