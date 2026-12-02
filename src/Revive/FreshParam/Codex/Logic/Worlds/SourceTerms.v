(* Interpretation of the actual source syntax and the substitutions introduced
   by each binder. A typed environment carries the two individual domain
   proofs needed for higher-order elimination as well as the mixed relation. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Admissibility.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceOperations FreshElimination Support.
Require Revive.FreshParam.Codex.Bridge.WrapperSubst.
Import ListNotations.

Section language.
Context (S : site).
Definition tv a i := vrepr (vobj S a i).
Definition tc a i := crepr (cobj S a i).
Definition vv a γ V := subst_vl (tv a) (tc a) γ (trv V).
Definition cc a γ M := subst_cm (tv a) (tc a) γ (trc M).
Definition domains e w A x y :=
 value S A (diagonal S (left S e)) w x x /\ value S A (diagonal S (right S e)) w y y /\ value S A e w x y.
Definition complete e w B m n :=
 comp S B (diagonal S (left S e)) w m m /\ comp S B (diagonal S (right S e)) w n n /\ comp S B e w m n.
Definition bindings Γ e w γ δ := forall i A, nth_error Γ i=Some A -> domains e w A (γ i) (δ i).
Lemma diagonal_l Γ e w γ δ : bindings Γ e w γ δ -> bindings Γ (diagonal S (left S e)) w γ γ.
Proof. intros H i A E. destruct (H i A E) as [HP _]. exact (conj HP (conj HP HP)). Qed.
Lemma diagonal_r Γ e w γ δ : bindings Γ e w γ δ -> bindings Γ (diagonal S (right S e)) w δ δ.
Proof. intros H i A E. destruct (H i A E) as [_ [HQ _]]. exact (conj HQ (conj HQ HQ)). Qed.
Lemma bound_left Γ e w γ δ : bindings Γ e w γ δ -> bounded (store S w) Γ γ.
Proof.
 intros H i Hlen. destruct (nth_error Γ i) as [A|] eqn:E; [|apply nth_error_None in E;lia].
 apply (proj1 (value_support S _ _ _ _ _ (proj1 (H i A E)))).
Qed.
Lemma bound_right Γ e w γ δ : bindings Γ e w γ δ -> bounded (store S w) Γ δ.
Proof. intros H. exact (bound_left _ _ _ _ _ (diagonal_r _ _ _ _ _ H)). Qed.
Lemma bindings_future Γ e w u γ δ : lawful S e -> next w u -> bindings Γ e w γ δ -> bindings Γ e u γ δ.
Proof.
 intros HE E H i A Ei. destruct (H i A Ei) as [HP [HQ HR]]. split; [|split];
  (eapply (proj1 (interpretation_future S)); [first [apply future_diag|apply future_law,HE]|exact E|assumption]).
Qed.
Lemma bounds_push Γ e w γ δ A x y : domains e w A x y -> bindings Γ e w γ δ -> bindings (A::Γ) e w (scons x γ) (scons y δ).
Proof. intros HR H [|i] B E; cbn in E; [injection E as <-; exact HR|apply H,E]. Qed.
Lemma bounds_shift_v Γ e w γ δ P Q R : bindings Γ e w γ δ -> bindings (shiftV Γ) (bind_v S P Q R e) w γ δ.
Proof.
 intros HG i X Hx. unfold shiftV in Hx; rewrite nth_error_map in Hx.
 destruct (nth_error Γ i) as [A|] eqn:E; [|discriminate]. injection Hx as <-.
 destruct (HG _ _ E) as [HP [HQ HR]]. split; [|split].
 - apply (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (drop_sidev S _ P)) w), HP.
 - apply (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (drop_sidev S _ Q)) w), HQ.
 - apply (proj1 (ren_types S) _ _ _ _ _ (drop_v S e P Q R) w), HR.
Qed.
Lemma bounds_shift_c Γ e w γ δ P Q R : bindings Γ e w γ δ -> bindings (shiftC Γ) (bind_c S P Q R e) w γ δ.
Proof.
 intros HG i X Hx. unfold shiftC in Hx; rewrite nth_error_map in Hx.
 destruct (nth_error Γ i) as [A|] eqn:E; [|discriminate]. injection Hx as <-.
 destruct (HG _ _ E) as [HP [HQ HR]]. split; [|split].
 - apply (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (drop_sidec S _ P)) w), HP.
 - apply (proj1 (ren_types S) _ _ _ _ _ (rdiag S _ _ _ _ (drop_sidec S _ Q)) w), HQ.
 - apply (proj1 (ren_types S) _ _ _ _ _ (drop_c S e P Q R) w), HR.
Qed.

Definition good_v Γ V A := forall e w γ δ, lawful S e -> bindings Γ e w γ δ ->
  value S A e w (vv (left S e) γ V) (vv (right S e) δ V).
Definition good_c Γ M B := forall e w γ δ, lawful S e -> bindings Γ e w γ δ ->
  comp S B e w (cc (left S e) γ M) (cc (right S e) δ M).
Lemma good_domains Γ V A e w γ δ : good_v Γ V A -> lawful S e -> bindings Γ e w γ δ ->
 domains e w A (vv (left S e) γ V) (vv (right S e) δ V).
Proof. intros H HE HG. split;[apply (H (diagonal S (left S e)));[apply lawful_diag|eapply diagonal_l,HG]|split].
 - apply (H (diagonal S (right S e)));[apply lawful_diag|eapply diagonal_r,HG].
 - apply H; assumption.
Qed.
Lemma good_complete Γ M B e w γ δ : good_c Γ M B -> lawful S e -> bindings Γ e w γ δ ->
 complete e w B (cc (left S e) γ M) (cc (right S e) δ M).
Proof. intros H HE HG. split;[apply (H (diagonal S (left S e)));[apply lawful_diag|eapply diagonal_l,HG]|split].
 - apply (H (diagonal S (right S e)));[apply lawful_diag|eapply diagonal_r,HG].
 - apply H; assumption.
Qed.
Lemma local_type e B w : lawful S e -> locally_closed S
 (comp S B (diagonal S (left S e))) (comp S B (diagonal S (right S e))) (comp S B e) w.
Proof. intros H u E. apply (proj2 (all_closure S B)),H. Qed.
Lemma closed_equality e w B m n a b : lawful S e -> sc S w m -> sc S w n ->
 testsame S w m a -> testsame S w n b -> complete e w B a b -> complete e w B m n.
Proof.
 intros HE HP HQ HL HR HC. apply (triple_replace S (comp_object S (left S e) B) (comp_object S (right S e) B)
   (comp S B e) w m n a b HP HQ HL HR); [apply (proj2 (interpretation_future S)),future_law,HE|apply local_type,HE|exact HC].
Qed.
Lemma expand e w B m n a b : lawful S e -> sc S w m -> sc S w n -> silent m a -> silent n b ->
 complete e w B a b -> comp S B e w m n.
Proof. intros HE HP HQ HL HR HC. exact (proj2 (proj2 (closed_equality e w B m n a b HE HP HQ (same_silent S w _ _ HL) (same_silent S w _ _ HR) HC))). Qed.

Lemma beta_lam a γ A M v : silent (App (cc a γ (Lam A M)) v) (cc a (scons v γ) M).
Proof. apply silent_once; [intro J; unfold cc; cbn [trc subst_cm]; rewrite <- sub_vl1; apply S_Beta|reflexivity]. Qed.
Lemma beta_allc a γ M P : silent (TAppC (cc a γ (TLamC M)) (crepr P)) (cc (add_c S P a) γ M).
Proof.
 apply silent_once; [intro J|reflexivity]. unfold cc; cbn [trc subst_cm].
 replace (subst_cm (tv (add_c S P a)) (tc (add_c S P a)) γ (trc M)) with
  (tsubstC (subst_cm (up_cty_vty (tv a)) (up_cty_cty (tc a)) (up_cty_vl γ) (trc M)) (crepr P))
  by (rewrite sub_tyC;apply ext_cm; intros [|i]; reflexivity).
 apply S_BetaC.
Qed.
Lemma beta_allv a γ M P i : silent (at_name (cc a γ (TLamV M)) (vrepr P) i) (cc (add_v S P a) γ M).
Proof.
 intros J. unfold at_name,cc; cbn [trc subst_cm].
 match goal with |- path ?J ?m _ _ _ => eapply (path_more J m _ _ 0); [apply S_App,S_BetaV|] end.
 rewrite Boundary.tsubstV_lam.
 match goal with |- path ?J ?m _ _ _ => eapply (path_more J m _ _ 0); [apply S_Beta|] end.
 rewrite (WrapperSubst.subst_under_lamV (WrapperSubst.Close (tv a) (tc a) γ)).
 unfold WrapperSubst.comp, WrapperSubst.push, WrapperSubst.typeV. cbn [WrapperSubst.tc WrapperSubst.tv WrapperSubst.val].
 rewrite renSubst_cm. replace (subst_cm _ _ _ (trc M)) with
  (subst_cm (tv (add_v S P a)) (tc (add_v S P a)) γ (trc M)); [constructor|].
 apply ext_cm; intros [|k]; reflexivity.
Qed.
Lemma special_c a γ M A : cc a γ (TAppC M A) = TAppC (cc a γ M) (actual_c S a A).
Proof. reflexivity. Qed.
Lemma special_v a γ M A : cc a γ (TAppV M A) = perform (fresh_instance (actual_v S a A)) (cc a γ M).
Proof. apply Fresh.subst_fresh_app. Qed.
Lemma beta_prod a γ V M x y : vv a γ V = VPair x y ->
 silent (cc a γ (RecProd V M)) (cc a (scons y (scons x γ)) M).
Proof. intros E. apply silent_once;[intro J|reflexivity]. unfold vv in E; unfold cc; cbn [trc subst_cm].
 rewrite E, <-sub_vl2; constructor. Qed.
Lemma beta_fix a γ M q :
 vsubst1 (subst_cm (up_vl_vty (tv a)) (up_vl_cty (tc a)) (up_vl_vl γ) (trc M)) (VThunk q) =
 cc a (scons (VThunk q) γ) M.
Proof. apply sub_vl1. Qed.
End language.
