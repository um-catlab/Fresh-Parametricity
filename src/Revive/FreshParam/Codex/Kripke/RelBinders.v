(* The syntactic relational universal introduces two object types and one
   logical relation. The semantic universal extends one comparison with
   those two objects. This is the change of environment between the two. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceSubst.
From Revive.FreshParam.Codex.Kripke Require Export RelEnv.
Section binders.
Context (S : site).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation ev := (denote I).
Definition under_two_v η P Q := add_v S Q (add_v S P η).
Definition under_two_c η P Q := add_c S Q (add_c S P η).
Lemma double_v η P Q : rside S sh2 id (under_two_v η P Q) η.
Proof. split; intros i w x y; reflexivity. Qed.
Lemma double_c η P Q : rside S id sh2 (under_two_c η P Q) η.
Proof. split; intros i w x y; reflexivity. Qed.
Lemma shift_vv η P Q A : actual_v S (under_two_v η P Q) (ren_vty sh2 id A) = actual_v S η A.
Proof. unfold actual_v. rewrite (proj1 tr_ren),renSubst_vty. reflexivity. Qed.
Lemma shift_vc η P Q B : actual_c S (under_two_v η P Q) (ren_cty sh2 id B) = actual_c S η B.
Proof. unfold actual_c. rewrite (proj2 tr_ren),renSubst_cty. reflexivity. Qed.
Lemma shift_cv η P Q A : actual_v S (under_two_c η P Q) (ren_vty id sh2 A) = actual_v S η A.
Proof. unfold actual_v. rewrite (proj1 tr_ren),renSubst_vty. reflexivity. Qed.
Lemma shift_cc η P Q B : actual_c S (under_two_c η P Q) (ren_cty id sh2 B) = actual_c S η B.
Proof. unfold actual_c. rewrite (proj2 tr_ren),renSubst_cty. reflexivity. Qed.
Lemma side_new_v a b η ζ P Q k Z :
  vobj S (under_two_v η P Q) k = Z -> match_types S a b η ζ ->
  match_types S (scons (var_vty k) (fun i => ren_vty sh2 id (a i))) (fun i => ren_cty sh2 id (b i))
    (under_two_v η P Q) (add_v S Z ζ).
Proof.
  intros <- [[V C] [Hv Hc]]. split; split.
  - intros [|i] w x y; [reflexivity|].
    exact (iff_trans (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (double_v _ _ _)) w x y) (V i w x y)).
  - intros i w x y. exact (iff_trans (proj2 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (double_v _ _ _)) w x y) (C i w x y)).
  - intros [|i]; [reflexivity|]. cbn [scons]. rewrite shift_vv. apply Hv.
  - intro i. rewrite shift_vc. apply Hc.
Qed.
Lemma side_new_c a b η ζ P Q k Z :
  cobj S (under_two_c η P Q) k = Z -> match_types S a b η ζ ->
  match_types S (fun i => ren_vty id sh2 (a i)) (scons (var_cty k) (fun i => ren_cty id sh2 (b i)))
    (under_two_c η P Q) (add_c S Z ζ).
Proof.
  intros <- [[V C] [Hv Hc]]. split; split.
  - intros i w x y. exact (iff_trans (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (double_c _ _ _)) w x y) (V i w x y)).
  - intros [|i] w x y; [reflexivity|].
    exact (iff_trans (proj2 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (double_c _ _ _)) w x y) (C i w x y)).
  - intro i. rewrite shift_cv. apply Hv.
  - intros [|i]; [reflexivity|]. cbn [scons]. rewrite shift_cc. apply Hc.
Qed.
Lemma drop_match_v η P Q : matching I J (funcomp var_vty sh2) (funcomp var_cty id) (under_two_v η P Q) η.
Proof. split; [apply double_v|split;reflexivity]. Qed.
Lemma drop_match_c η P Q : matching I J (funcomp var_vty id) (funcomp var_cty sh2) (under_two_c η P Q) η.
Proof. split; [apply double_c|split;reflexivity]. Qed.
Lemma weaken_body_v η γ δ P Q (p : @carrier (order S) K2) φ : regular δ ->
 same K2 (ev (under_two_v η P Q) γ (add_logical K2 p δ) (ren_ltm sh2 id id shift φ) K2) (ev η γ δ φ K2).
Proof. intro H. apply (rename I J φ sh2 id id shift
 (Traversal.Env I (under_two_v η P Q) γ (add_logical K2 p δ)) (Traversal.Env I η γ δ));
 [apply drop_match_v|reflexivity|intro i;exact (aligned_refl δ i H)]. Qed.
Lemma weaken_body_c η γ δ P Q (p : @carrier (order S) K2) φ : regular δ ->
 same K2 (ev (under_two_c η P Q) γ (add_logical K2 p δ) (ren_ltm id sh2 id shift φ) K2) (ev η γ δ φ K2).
Proof. intro H. apply (rename I J φ id sh2 id shift
 (Traversal.Env I (under_two_c η P Q) γ (add_logical K2 p δ)) (Traversal.Env I η γ δ));
 [apply drop_match_c|reflexivity|intro i;exact (aligned_refl δ i H)]. Qed.
Lemma tracks_ext_v ρ η γ δ e w P Q (p : @carrier (order S) K2) R :
 regular δ -> tracks S ρ η γ δ e w ->
 (forall u, next w u -> forall x y, veq P u x x -> veq Q u y y -> (p x y u <-> R u x y)) ->
 tracks S (extV ρ) (under_two_v η P Q) γ (add_logical K2 p δ) (bind_v S P Q R e) w.
Proof.
 intros Hr [L D V C] H. constructor.
 - apply (side_new_v _ _ _ _ _ _ 1 P eq_refl L).
 - apply (side_new_v _ _ _ _ _ _ 0 Q eq_refl D).
 - intros u Hu [|i] x y Hx Hy.
   + cbn [extV vRel denote add_logical scons projT1 projT2]. rewrite transport_id. apply H; assumption.
   + apply iff_trans with (ev η γ δ (vRel ρ i) K2 x y u); [apply weaken_body_v,Hr|apply V;assumption].
 - intros u Hu i x y Hx Hy. apply iff_trans with (ev η γ δ (cRel ρ i) K2 (VThunk x) (VThunk y) u);
   [apply weaken_body_v,Hr|apply C;assumption].
Qed.
Lemma tracks_ext_c ρ η γ δ e w P Q (p : @carrier (order S) K2) R :
 regular δ -> tracks S ρ η γ δ e w ->
 (forall u, next w u -> forall m n, ceq P u m m -> ceq Q u n n -> (p (VThunk m) (VThunk n) u <-> R u m n)) ->
 tracks S (extC ρ) (under_two_c η P Q) γ (add_logical K2 p δ) (bind_c S P Q R e) w.
Proof.
 intros Hr [L D V C] H. constructor.
 - apply (side_new_c _ _ _ _ _ _ 1 P eq_refl L).
 - apply (side_new_c _ _ _ _ _ _ 0 Q eq_refl D).
 - intros u Hu i x y Hx Hy. apply iff_trans with (ev η γ δ (vRel ρ i) K2 x y u);
   [apply weaken_body_c,Hr|apply V;assumption].
 - intros u Hu [|i] x y Hx Hy.
   + cbn [extC cRel denote add_logical scons projT1 projT2]. rewrite transport_id. apply H; assumption.
   + apply iff_trans with (ev η γ δ (cRel ρ i) K2 (VThunk x) (VThunk y) u); [apply weaken_body_c,Hr|apply C;assumption].
Qed.
End binders.
Print Assumptions tracks_ext_c.
