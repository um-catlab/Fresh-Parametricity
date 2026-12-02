From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceOperations.
From Revive.FreshParam.Codex.Kripke Require Export Agreement.
Import ListNotations.
Section arrow.
Context (S : site).
Local Notation I := (model S).
Local Notation VV := (SourceTypes.value S).
Local Notation CC := (SourceTypes.comp S).
Local Notation F := (forcing I).
Lemma pair_premise η γ δ w A D φ ψ :
 F η γ δ (PAllV A (PAllV D (PImp φ ψ))) w <->
 forall u, next w u -> forall x y, eq_v S η A u x x -> eq_v S η D u y y ->
 F η (scons y (scons x γ)) δ φ u -> F η (scons y (scons x γ)) δ ψ u.
Proof.
 split.
 - intros H u Hu x y Hx Hy HP. exact (H u Hu x Hx u (stay u) y Hy u (stay u) HP).
 - intros H u Hu x Hx v Hv y Hy t Ht Hφ. eapply H; [exact (follow _ _ _ Hu (follow _ _ _ Hv Ht))| | |exact Hφ].
   + exact (persists (equality S η A x x) u t (follow _ _ _ Hv Ht) Hx).
   + exact (persists (equality S η D y y) v t Ht Hy).
Qed.
Lemma app_domain η A B w m : eq_c S η (TArr A B) w m m ->
 forall u, next w u -> forall x, eq_v S η A u x x -> eq_c S η B u (App m x) (App m x).
Proof. intros [_ [_ H]] u Hu x Hx. exact (H u Hu x x Hx Hx Hx). Qed.
Lemma agreement_arrow A B : AV S A -> AC S B -> AC S (TArr A B).
Proof.
 intros H1 H2 ρ η γ δ e w m n Hr He K L R.
 change (F η (scons (VThunk n) (scons (VThunk m) γ)) δ
  (PAllV (tLV ρ A) (PAllV (PLLogic.tRV ρ A)
   (PImp (app2 (relV A (envV 4 ρ)) (var_vl 1) (var_vl 0))
         (appC (relC B (envV 4 ρ)) (App (Force (var_vl 3)) (var_vl 1)) (App (Force (var_vl 2)) (var_vl 0)))))) w
  <-> CC (TArr A B) e w m n).
 rewrite pair_premise, <- (force_equivalent S _ _ _ _ _ He L R).
 pose (D := tracks_typev S _ _ _ _ _ _ A K).
 pose proof (force_domain S _ _ _ _ L) as Hm. pose proof (force_domain S _ _ _ _ R) as Hn.
 split.
 - intros H. split; [apply Hm|split;[apply Hn|]]. intros u Hu x y Hx Hy Hxy.
   pose (xs:=[y;x;VThunk n;VThunk m]).
   pose proof (tracks_added S _ _ _ _ _ _ xs Hr (tracks_later S _ _ _ _ _ _ _ Hu K)) as K'.
   pose proof (app_domain _ _ _ _ _ Hm u Hu x Hx) as Hl. pose proof (app_domain _ _ _ _ _ Hn u Hu y Hy) as Hd.
   apply (H2 _ _ _ _ _ _ _ _ Hr He K' Hl Hd).
   apply (H u Hu x y (proj2 (proj1 D u _ _) Hx) (proj2 (proj2 D u _ _) Hy)).
   exact (proj2 (H1 _ _ _ _ _ _ _ _ Hr He K' Hx Hy) Hxy).
 - intros [_ [_ H]] u Hu x y Hl Hd HP.
   apply (proj1 D u x x) in Hl. apply (proj2 D u y y) in Hd.
   pose (xs:=[y;x;VThunk n;VThunk m]).
   pose proof (tracks_added S _ _ _ _ _ _ xs Hr (tracks_later S _ _ _ _ _ _ _ Hu K)) as K'.
   pose proof (app_domain _ _ _ _ _ Hm u Hu x Hl) as Hm'. pose proof (app_domain _ _ _ _ _ Hn u Hu y Hd) as Hn'.
   apply (H2 _ _ _ _ _ _ _ _ Hr He K' Hm' Hn'). apply (H u Hu x y Hl Hd).
   exact (proj1 (H1 _ _ _ _ _ _ _ _ Hr He K' Hl Hd) HP).
Qed.
End arrow.
Print Assumptions agreement_arrow.
