(* The adapters are natural in term substitutions, and the open interface is
   natural in extensions of its surrounding (unused) environment. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Bridge Require Import ContextPath OpenAdapters WrapperSubst Adapters.
Import ListNotations.

Lemma fixes_under ζ b : fixes_types ζ -> fixes_types (lift_slot b ζ).
Proof. intros HT. assert (H : neutral 0 ζ) by (split;[exact HT|intros;lia]). exact (proj1 (neutral_lift _ b _ H)). Qed.
Lemma fixed_view ζ dst A : fixes_types ζ -> subst_vty (tv ζ) (tc ζ) (viewV dst A)=viewV dst A.
Proof. apply fixed_vty. Qed.
Lemma closes_one ζ k v : comp ζ (vsubst1 k v) = vsubst1 (comp (lift_slot term ζ) k) (value ζ v).
Proof. apply sub_beta. Qed.
Definition intro_env tag ζ := if tag : bool then lift_slot term (lift_slot valtype ζ) else lift_slot valtype ζ.
Lemma closes_intro ζ tag m : comp ζ (introV tag m) = introV tag (comp (intro_env tag ζ) m).
Proof. destruct tag;reflexivity. Qed.
Lemma fixes_intro tag ζ : fixes_types ζ -> fixes_types (intro_env tag ζ).
Proof. destruct tag; intro HT;[exact (fixes_under _ term (fixes_under _ valtype HT))|exact (fixes_under _ valtype HT)]. Qed.

Ltac scoped :=
 intros i;unfold lift_slot in *; cbn [tv tc val]; unfold_ups;unfold funcomp;cbn;
 asimpl; try reflexivity.
Lemma closes_elim ζ intro tag m : comp (intro_env intro ζ) (elimV intro tag m)=elimV intro tag (comp ζ m).
Proof.
 destruct intro,tag;unfold comp,intro_env,lift_slot,elimV;cbn [tv tc val subst_cm subst_vty subst_vl];
  repeat f_equal; rewrite renSubst_cm substRen_cm;apply ext_cm;scoped.
Qed.
Lemma closes_atC ζ m : comp (lift_slot comptype ζ)
 (TAppC (ren_cm id unscoped.shift id m) (var_cty 0)) =
 TAppC (ren_cm id unscoped.shift id (comp ζ m)) (var_cty 0).
Proof. unfold comp,lift_slot;cbn [tv tc val subst_cm subst_cty];f_equal;rewrite renSubst_cm substRen_cm;apply ext_cm;scoped. Qed.
Lemma closes_arg ζ m : comp (lift_slot term (lift_slot term ζ))
 (App (ren_cm id id (fun n => S (S n)) m) (var_vl 0)) =
 App (ren_cm id id (fun n=>S (S n)) (comp ζ m)) (var_vl 0).
Proof. unfold comp,lift_slot;cbn [tv tc val subst_cm subst_vl];f_equal;rewrite renSubst_cm substRen_cm;apply ext_cm;scoped. Qed.
Lemma closes_pair ζ k : comp (lift_slot term (lift_slot term (lift_slot term (lift_slot term ζ))))
  (subst_cm var_vty var_cty pair_sub k) =
 subst_cm var_vty var_cty pair_sub (comp (lift_slot term ζ) k).
Proof.
 unfold comp,lift_slot;cbn [tv tc val];rewrite !substSubst_cm;apply ext_cm;intros [|i];
 unfold pair_sub,funcomp;unfold_ups;cbn;asimpl;try reflexivity.
 unfold funcomp. rewrite rinstInst'_vl. apply ext_vl;reflexivity.
Qed.

Theorem adapter_sub :
 (forall A s d ζ v k, fixes_types ζ ->
     comp ζ (adaptV s d A v k) = adaptV s d A (value ζ v) (comp (lift_slot term ζ) k)) /\
 (forall B s d ζ m, fixes_types ζ -> comp ζ (adaptC s d B m) = adaptC s d B (comp ζ m)).
Proof.
 apply vty_cty_ind.
 - intros;apply closes_one.
 - intros;apply closes_one.
 - intros A HA D HD s d ζ v k HT. cbn [adaptV]. 
   set (ζ2:=lift_slot term (lift_slot term ζ)).
   change (RecProd (value ζ v) (comp ζ2 (adaptV s d A (var_vl 1)
      (adaptV s d D (var_vl 1) (subst_cm var_vty var_cty pair_sub k)))) =
    RecProd (value ζ v) (adaptV s d A (var_vl 1)
      (adaptV s d D (var_vl 1) (subst_cm var_vty var_cty pair_sub (comp (lift_slot term ζ) k))))).
   assert (H2 := fixes_under _ term (fixes_under _ term HT)).
   rewrite (HA s d ζ2 _ _ H2) (HD s d (lift_slot term ζ2) _ _ (fixes_under _ term H2)).
   unfold ζ2. rewrite closes_pair. reflexivity.
 - intros B HB s d ζ v k HT. cbn [adaptV]. rewrite closes_one. f_equal.
   change (VThunk (comp ζ (adaptC s d B (Force v))) = VThunk (adaptC s d B (Force (value ζ v)))).
   now rewrite (HB s d ζ _ HT).
 - intros;apply closes_one.
 - intros;apply closes_one.
 - reflexivity.
 - reflexivity.
 - intros A HA B HB s d ζ m HT. cbn [adaptC]. set (ζ1:=lift_slot term ζ).
   set (h:=App (ren_cm id id (fun i=>S(S i)) m) (var_vl 0)).
   change (Lam (subst_vty (tv ζ) (tc ζ) (viewV d A)) (comp ζ1 (adaptV d s A (var_vl 0) (adaptC s d B h))) =
      Lam (viewV d A) (adaptV d s A (var_vl 0) (adaptC s d B (App (ren_cm id id (fun i=>S(S i)) (comp ζ m)) (var_vl 0))))).
   rewrite (fixed_view _ _ _ HT) (HA d s ζ1 _ _ (fixes_under _ term HT))
      (HB s d (lift_slot term ζ1) _ (fixes_under _ term (fixes_under _ term HT))).
   unfold h,ζ1. rewrite closes_arg. reflexivity.
 - intros B HB s d ζ m HT. cbn [adaptC]. rewrite closes_intro (HB s d _ _ (fixes_intro _ _ HT)) closes_elim. reflexivity.
 - intros B HB s d ζ m HT. cbn [adaptC].
   change (TLamC (comp (lift_slot comptype ζ) (adaptC s d B (TAppC (ren_cm id unscoped.shift id m) (var_cty 0)))) =
      TLamC (adaptC s d B (TAppC (ren_cm id unscoped.shift id (comp ζ m)) (var_cty 0)))).
   rewrite (HB s d _ _ (fixes_under _ comptype HT)) closes_atC. reflexivity.
Qed.
