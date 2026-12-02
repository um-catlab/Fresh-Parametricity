(* Agreement at a value universal, including the fresh application which
   occurs inside the syntactic relation at each chosen instantiation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Import FreshElimination SourceOperations.
From Revive.FreshParam.Codex.Kripke Require Export SpanPredicates.
Import ListNotations.
Section universal.
Context (S : site) (HA : allocatable S).
Local Notation I := (model S).
Local Notation CC := (SourceTypes.comp S).
Local Notation pred := (@carrier (order S) K2).
Local Notation VC := (Rel (var_vty 1) (var_vty 0)).
Local Notation EV := (denote I).
Lemma realize_logical k (p : @carrier (order S) k) δ : same k p p -> regular δ -> regular (add_logical k p δ).
Proof. apply regular_add. Qed.
Lemma predicates_regular (p : pred) : same K2 p p.
Proof. intros x y u;reflexivity. Qed.
Lemma quantify_v η γ δ w φ :
 forcing I η γ δ (PAllTV (PAllTV (PAllL VC φ))) w <->
 forall u, next w u -> forall P Q (p : pred), at_values S P Q u p ->
 forcing I (under_two_v S η P Q) γ (add_logical K2 p δ) φ u.
Proof.
 split.
 - intros H u Hu P Q p Hgood. apply (H u Hu P Logic.I u (stay u) Q Logic.I u (stay u) (existT _ K2 p)).
   apply vgood,Hgood.
 - intros H u Hu P _ v Hv Q _ t Ht [k p] [Hk [Hx Hr]]. cbn in Hk. subst k. apply H.
   + exact (follow _ _ _ Hu (follow _ _ _ Hv Ht)).
   + apply (vgood S η); split;[reflexivity|auto].
Qed.
Definition specialized m (P : vobject S) := perform (fresh_instance (vrepr P)) (wrapped_force m).
Lemma close_fresh η γ (P Q : vobject S) m n k Z :
  vobj S (under_two_v S η P Q) k = Z ->
  program_value S (under_two_v S η P Q) (scons (VThunk n) (scons (VThunk m) γ))
   (VThunk (TAppV (Force (var_vl 1)) (var_vty k))) = VThunk (specialized m Z).
Proof.
 intros <-. cbn [program_value trv trc subst_vl subst_cm ren_cm ren_vl shift scons up_vl_vl funcomp].
 unfold specialized,wrapped_force,perform. cbn. unfold up_vl_vty,funcomp. rewrite rinstId'_vty. reflexivity.
Qed.
Lemma close_fresh_right η γ (P Q : vobject S) m n k Z :
  vobj S (under_two_v S η P Q) k = Z ->
  program_value S (under_two_v S η P Q) (scons (VThunk n) (scons (VThunk m) γ))
   (VThunk (TAppV (Force (var_vl 0)) (var_vty k))) = VThunk (specialized n Z).
Proof.
 intros <-. cbn [program_value trv trc subst_vl subst_cm ren_cm ren_vl shift scons up_vl_vl funcomp].
 unfold specialized,wrapped_force,perform. cbn. unfold up_vl_vty,funcomp. rewrite rinstId'_vty. reflexivity.
Qed.
Lemma agreement_universal_value B : AC S B -> AC S (TAllV B).
Proof.
 intros IH ρ η γ δ e w m n Hr He K L D.
 set (g:=added γ [VThunk n;VThunk m]).
 set (ρ':=envV 2 ρ).
 change (forcing I η g δ (PAllTV (PAllTV (PAllL VC
      (appC (relC B (extV ρ')) (TAppV (Force (var_vl 1)) (var_vty 1))
                            (TAppV (Force (var_vl 0)) (var_vty 0)))))) w <-> CC (TAllV B) e w m n).
 rewrite quantify_v.
 assert (body : forall u P Q (p : pred),
  (forcing I (under_two_v S η P Q) g (add_logical K2 p δ)
    (appC (relC B (extV ρ')) (TAppV (Force (var_vl 1)) (var_vty 1))
                             (TAppV (Force (var_vl 0)) (var_vty 0))) u <->
   EV (under_two_v S η P Q) g (add_logical K2 p δ) (relC B (extV ρ')) K2
       (VThunk (specialized m P)) (VThunk (specialized n Q)) u)).
 { intros u P Q p. rewrite <- (close_fresh η γ P Q m n 1 P eq_refl),
       <- (close_fresh_right η γ P Q m n 0 Q eq_refl). reflexivity. }
 pose proof (tracks_added S _ _ _ _ _ _ [VThunk n;VThunk m] Hr K) as KT.
 pose proof (force_domain S _ _ _ _ L) as L'. pose proof (force_domain S _ _ _ _ D) as D'.
 assert (dom : forall u, next w u -> forall P Q, eq_c S (add_v S P (left S e)) B u (specialized m P) (specialized m P) /\
                                     eq_c S (add_v S Q (right S e)) B u (specialized n Q) (specialized n Q)).
 { intros u Hu P Q. split; apply (fresh_diagonal S HA); eapply comp_later; [apply lawful_diag|exact Hu|exact L'|apply lawful_diag|exact Hu|exact D']. }
 rewrite <- (force_equivalent S _ _ _ _ _ He L D).
 split.
 - intros H. apply (fresh_to_raw S HA _ _ _ _ _ He L' D'). intros u Hu P Q R [M HS].
   set (p:=predicate_value S R M). pose proof (span_good S P Q R M HS u) as HG.
   specialize (H u Hu P Q p HG). apply body in H.
   pose proof (tracks_ext_v S ρ' η g δ e u P Q p R Hr (tracks_later S _ _ _ _ _ _ _ Hu KT)
     (fun _ _ _ _ _ _ => iff_refl _)) as K'.
   destruct (dom u Hu P Q) as [HL HR].
   exact (proj1 (IH _ _ _ _ _ _ _ _ (regular_add _ _ _ (predicates_regular p) Hr)
     (lawful_v S _ _ _ _ He (conj M HS)) K' HL HR) H).
 - intros H u Hu P Q p HG. apply body. destruct (extend_value S P Q p u HG) as [HS HR].
   pose proof (tracks_ext_v S ρ' η g δ e u P Q p _ Hr (tracks_later S _ _ _ _ _ _ _ Hu KT) HR) as K'.
   destruct (dom u Hu P Q) as [HL HD]. apply (IH _ _ _ _ _ _ _ _ (regular_add _ _ _ (predicates_regular p) Hr)
     (lawful_v S _ _ _ _ He HS) K' HL HD).
   apply (raw_to_fresh S HA); try exact He; try exact HS; eapply comp_later;
      first [apply lawful_diag|exact He|exact Hu|exact L'|exact D'|exact H].
Qed.
End universal.
Print Assumptions agreement_universal_value.
