(* Base change for the concrete Kripke interpretation. A substituted type
   must have both the prescribed equality and the prescribed runtime code. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Ground Require Import Translation.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceSubst.
From Revive.FreshParam.Codex.Kripke Require Export SiteModel.

Section substitution.
Context (S : site).
Local Notation md := (model S).
Definition match_types a b η ζ := sside S a b η ζ /\ repr_side S a b η ζ.
Lemma rep_drop_v P η :
 (forall A, actual_v S (add_v S P η) (ren_vty shift id A) = actual_v S η A) /\
 (forall B, actual_c S (add_v S P η) (ren_cty shift id B) = actual_c S η B).
Proof.
 split; intro X.
 - unfold actual_v. rewrite (proj1 tr_ren),renSubst_vty. reflexivity.
 - unfold actual_c. rewrite (proj2 tr_ren),renSubst_cty. reflexivity.
Qed.
Lemma rep_drop_c P η :
 (forall A, actual_v S (add_c S P η) (ren_vty id shift A) = actual_v S η A) /\
 (forall B, actual_c S (add_c S P η) (ren_cty id shift B) = actual_c S η B).
Proof.
 split; intro X.
 - unfold actual_v. rewrite (proj1 tr_ren),renSubst_vty. reflexivity.
 - unfold actual_c. rewrite (proj2 tr_ren),renSubst_cty. reflexivity.
Qed.
Lemma concrete_reindexing : reindexing md.
Proof.
 refine (Reindexing md match_types _ _ _ _ _ _ _ _ _ _ _).
 - intro η. split; split; repeat intro; try reflexivity.
 - intros a b c d η ζ Ha Hb [[Hv Hc] [Ev Ec]]. split; split; intro i;
     [rewrite <-Ha;apply Hv|rewrite <-Hb;apply Hc|rewrite <-Ha;apply Ev|rewrite <-Hb;apply Ec].
 - intros a b η ζ P [H [Hv Hc]]. split; [apply sside_v,H|split; [intros [|i];[reflexivity|]|intros i]].
   + change (vrepr (vobj S ζ i) = actual_v S (add_v S P η) (ren_vty shift id (a i))).
     rewrite (proj1 (rep_drop_v _ _)); apply Hv.
   + change (crepr (cobj S ζ i) = actual_c S (add_v S P η) (ren_cty shift id (b i))). rewrite (proj2 (rep_drop_v _ _)); apply Hc.
 - intros a b η ζ P [H [Hv Hc]]. split; [apply sside_c,H|split; [intros i|intros [|i];[reflexivity|]]].
   + change (vrepr (vobj S ζ i) = actual_v S (add_c S P η) (ren_vty id shift (a i))). rewrite (proj1 (rep_drop_c _ _)); apply Hv.
   + change (crepr (cobj S ζ i) = actual_c S (add_c S P η) (ren_cty id shift (b i))).
     rewrite (proj2 (rep_drop_c _ _)); apply Hc.
 - intros a b η ζ A x y w [H _]. apply (proj1 (sub_types S) _ _ _ _ _ (sdiag S _ _ _ _ H)).
 - intros a b η ζ B B' P Q [H _] HP w. set (K := proj2 (sub_types S)).
   pose proof (K B _ _ _ _ (sdiag S _ _ _ _ H)) as H1. pose proof (K B' _ _ _ _ (sdiag S _ _ _ _ H)) as H2.
   apply local_closed_iff; [intros u _;apply H1|intros u _;apply H2|].
   intros u _ m n. unfold restrict_pred,eq_c. rewrite (H1 u m m), (H2 u n n), HP. reflexivity.
 - intros a b σ η ζ γ γ' V [_ [H1 H2]] Hv. change (program_value S η γ (subst_vl a b σ V) = program_value S ζ γ' V).
   unfold program_value. rewrite (proj1 trt_subst),substSubst_vl. apply ext_vl; intro i.
   + symmetry; apply H1.
   + symmetry; apply H2.
   + apply Hv.
 - reflexivity.
 - intros. unfold program_value. cbn [model meaning]. unfold program_value. rewrite (proj1 trt_ren),renSubst_vl. reflexivity.
 - intros. cbn [model meaning]. unfold program_value. rewrite (proj1 trt_ren),renSubst_vl. reflexivity.
 - intros. cbn [model meaning]. unfold program_value. rewrite (proj1 trt_ren),renSubst_vl. reflexivity.
Defined.
Lemma concrete_specialization : type_specialization md concrete_reindexing.
Proof.
 constructor.
 - intros η P. split; split; repeat intro; try reflexivity.
 - intros η P. split; split; repeat intro; try reflexivity.
 - intros η A _. exists (SourceClosure.value_object S η A). split; [apply (proj1 (match_inst_v S (diagonal S η) A))|split; [intros [|i]|intro i]; reflexivity].
 - intros η B _. exists (SourceClosure.comp_object S η B). split; [apply (proj1 (match_inst_c S (diagonal S η) B))|split; [intro i|intros [|i]]; reflexivity].
Defined.
End substitution.
Print Assumptions concrete_specialization.
