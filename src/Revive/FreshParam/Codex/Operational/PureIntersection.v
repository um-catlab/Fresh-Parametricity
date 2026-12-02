(* Value PERs in the realizer model may be discrete on observationally
   indistinguishable representations. Church lifting tests these values by
   continuations. Arbitrary intersections thus need not survive even in the
   source PER model, independently of allocation.

   We use two closed thunks that differ only in an unreachable else branch.
   All realizer programs, including programs untyped at PL, observe them alike. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Fundamental Adequacy.
Import ListNotations.

Inductive indist_v : uv -> uv -> Prop :=
| same_var i : indist_v (var_uv i) (var_uv i)
| same_true : indist_v UTru UTru
| same_false : indist_v UFls UFls
| same_pair a a' b b' : indist_v a a' -> indist_v b b' -> indist_v (UPair a b) (UPair a' b')
| same_thunk m m' : indist_c m m' -> indist_v (UThunk m) (UThunk m')
with indist_c : uc -> uc -> Prop :=
| same_force v v' : indist_v v v' -> indist_c (UForce v) (UForce v')
| same_lam m m' : indist_c m m' -> indist_c (ULam m) (ULam m')
| same_app m m' v v' : indist_c m m' -> indist_v v v' -> indist_c (UApp m v) (UApp m' v')
| same_choice v v' m m' n n' : indist_v v v' -> indist_c m m' -> indist_c n n' ->
    indist_c (URecB v m n) (URecB v' m' n')
| dead_else m m' n n' : indist_c m m' -> indist_c (URecB UTru m n) (URecB UTru m' n')
| same_split v v' m m' : indist_v v v' -> indist_c m m' -> indist_c (URecProd v m) (URecProd v' m')
| same_halt v v' : indist_v v v' -> indist_c (UHalt v) (UHalt v')
| same_error : indist_c UErr UErr
| same_fix m m' : indist_c m m' -> indist_c (UFix m) (UFix m')
| same_approx i m m' : indist_c m m' -> indist_c (UFixN i m) (UFixN i m').

Scheme iv_ind := Induction for indist_v Sort Prop with ic_ind := Induction for indist_c Sort Prop.
Combined Scheme indist_ind from iv_ind, ic_ind.

Lemma indist_refl : (forall v, indist_v v v) /\ (forall c, indist_c c c).
Proof. apply uv_uc_ind; intros; constructor; auto. Qed.
Lemma indist_sym : (forall v w, indist_v v w -> indist_v w v) /\
                  (forall m n, indist_c m n -> indist_c n m).
Proof. apply indist_ind; intros; try solve [constructor; auto]; apply dead_else; assumption. Qed.
Lemma indist_ren :
  (forall v w, indist_v v w -> forall ξ, indist_v (ren_uv ξ v) (ren_uv ξ w)) /\
  (forall m n, indist_c m n -> forall ξ, indist_c (ren_uc ξ m) (ren_uc ξ n)).
Proof. apply indist_ind; intros; cbn; try solve [constructor; auto]; apply dead_else; auto. Qed.

Definition sub_related (σ τ : nat -> uv) := forall i, indist_v (σ i) (τ i).
Lemma sub_related_up σ τ : sub_related σ τ -> sub_related (up_uv_uv σ) (up_uv_uv τ).
Proof. intros H [|i]; [constructor|]. unfold up_uv_uv, funcomp; cbn. apply (proj1 indist_ren), H. Qed.
Lemma indist_subst :
  (forall v w, indist_v v w -> forall σ τ, sub_related σ τ -> indist_v (subst_uv σ v) (subst_uv τ w)) /\
  (forall m n, indist_c m n -> forall σ τ, sub_related σ τ -> indist_c (subst_uc σ m) (subst_uc τ n)).
Proof.
  apply indist_ind; intros; cbn;
    eauto 8 using same_true, same_false, same_error, same_pair, same_thunk,
      same_force, same_lam, same_app, same_choice, dead_else, same_split,
      same_halt, same_fix, same_approx, sub_related_up.
Qed.
Lemma indist_sub1 m m' v v' : indist_c m m' -> indist_v v v' ->
    indist_c (usubst1 m v) (usubst1 m' v').
Proof. intros H Hv. apply (proj2 indist_subst _ _ H). intros [|i]; [exact Hv|constructor]. Qed.
Lemma indist_sub2 m m' v v' w w' : indist_c m m' -> indist_v v v' -> indist_v w w' ->
    indist_c (usubst2 m v w) (usubst2 m' v' w').
Proof. intros H Hv Hw. apply (proj2 indist_subst _ _ H). intros [|[|i]]; [exact Hw|exact Hv|constructor]. Qed.

Lemma indist_sim m n : m ⤳ n -> forall a, indist_c m a -> exists b, a ⤳ b /\ indist_c n b.
Proof.
  induction 1; intros a Hab; inversion Hab; subst;
    repeat match goal with
    | K : indist_v (UThunk _) _ |- _ => inversion K; subst; clear K
    | K : indist_v (UPair _ _) _ |- _ => inversion K; subst; clear K
    | K : indist_v UTru _ |- _ => inversion K; subst; clear K
    | K : indist_v UFls _ |- _ => inversion K; subst; clear K
    | K : indist_c (ULam _) _ |- _ => inversion K; subst; clear K
    | K : indist_c UErr _ |- _ => inversion K; subst; clear K
    end; try solve [eexists; split; [constructor|assumption]];
    try solve [eexists; split; [constructor|eapply indist_sub1; eauto using same_thunk, same_fix, same_approx]];
    try solve [eexists; split; [constructor|eapply indist_sub2; eauto]];
    try solve [eexists; split; [constructor|constructor; assumption]].
  match goal with K : indist_c M _ |- _ => destruct (IHustep _ K) as (b & st & rel) end.
  eexists; split; [apply US_App, st | constructor; assumption].
Qed.

Lemma indist_steps m n : m ⤳* n -> forall a, indist_c m a -> exists b, a ⤳* b /\ indist_c n b.
Proof.
  induction 1; intros a Hc; [exists a; split; [constructor|assumption]|].
  destruct (indist_sim _ _ H _ Hc) as (r & Hs & Hr).
  destruct (IHusteps _ Hr) as (b & Hss & Hb). exists b; split; [econstructor; eassumption|exact Hb].
Qed.

Lemma indist_observation O P : obs O -> indist_c O P -> P = O.
Proof.
  intros [-> | [-> | ->]] H; inversion H; subst; try reflexivity;
    match goal with K : indist_v _ _ |- _ => inversion K; reflexivity end.
Qed.
Lemma indist_obs m n : indist_c m n -> obsEq m n.
Proof.
  intros H O HO. split; intros [Hs HT].
  - destruct (indist_steps _ _ Hs _ H) as (b & Hb & Hr). rewrite (indist_observation _ _ HO Hr) in Hb. split; assumption.
  - destruct (indist_steps _ _ Hs _ (proj2 indist_sym _ _ H)) as (b & Hb & Hr).
    rewrite (indist_observation _ _ HO Hr) in Hb. split; assumption.
Qed.
Lemma indist_stacks k m n : indist_c m n -> indist_c (plug k m) (plug k n).
Proof. revert m n. induction k; intros; cbn; [assumption|]. apply IHk, same_app; [assumption|apply (proj1 indist_refl)]. Qed.

Definition va := UThunk (URecB UTru (UHalt UTru) (UHalt UTru)).
Definition vb := UThunk (URecB UTru (UHalt UTru) UErr).
Lemma witnesses_differ : va <> vb.
Proof. discriminate. Qed.
Lemma witnesses_indist : indist_v va vb.
Proof. constructor. apply dead_else. apply (proj2 indist_refl). Qed.

(* Put the closed values va and vb in the discrete PER. The carrier is a
   legal interpretation of an abstract PL value type X. In particular its
   arbitrary saturated relations may select either of these values. *)
Definition discrete : VPER :=
  {| vper := eq; vper_sym := @eq_sym uv; vper_trans := @eq_trans uv |}.
Definition point v : vrel := fun l r => l = v /\ r = UTru.
Lemma point_sat v : vsat discrete discrete (point v).
Proof. split; cbn; intros; subst; assumption. Qed.
Definition together : vrel := fun l r => point va l r /\ point vb l r.
Lemma together_sat : vsat discrete discrete together.
Proof. split; cbn; intros; subst; assumption. Qed.

Definition carrier := PEnv (fun _ => discrete) (fun _ => obsC).
Definition env (R : vrel) := Model.REnv carrier carrier (fun _ => R) (fun _ => cper obsC).
Definition church_source R := tRC (semC (FTy (var_vty 0))) (env R).
Definition return_code v := ULam (UApp (UForce (var_uv 0)) (ren_uv shift v)).

Lemma return_steps v k :
  UApp (return_code v) (UThunk k) ⤳* UApp k v.
Proof.
  econstructor; [apply US_Beta|]. unfold usubst1; cbn. asimpl.
  econstructor; [apply US_App, US_Force|constructor].
Qed.

(* Binary facts about arbitrary result-domain PERs are invariant under
   replacing unreachable code on either side. *)
Lemma indist_per (P : CPER) c c' : indist_c c c' -> P c' c' -> P c c'.
Proof.
  intros Hr Hd. apply cper_closed. intros k k' HK.
  eapply obsEq_trans; [apply indist_obs, indist_stacks, Hr|apply HK, Hd].
Qed.

Lemma discrete_lift v :
  indist_v va v -> church_source (point v) (return_code va) (return_code UTru).
Proof.
  intros Hval P Q R HR HC a b Ha Hb Hab.
  destruct Ha as (f & f' & Ea & Ea' & Hf).
  destruct Hb as (g & g' & Eb & Eb' & Hg). subst a b.
  injection Ea' as <-. injection Eb' as <-.
  destruct Hab as (f' & g' & Ef & Eg & Hfg). injection Ef as <-. injection Eg as <-.
  assert (Hleft : P (UApp f va) (UApp f v)).
  { apply indist_per; [constructor; [apply (proj2 indist_refl)|exact Hval]|].
    apply Hf; reflexivity. }
  destruct HR as [HL _].
  assert (Htarget : R (UApp f va) (UApp g UTru)).
  { apply (HL _ _ _ Hleft). apply Hfg; [reflexivity|reflexivity|split; reflexivity]. }
  eapply closedR_expand; [exact HC| | |apply return_steps|apply return_steps|exact Htarget].
  - eapply per_expand; [apply return_steps|apply return_steps|apply Hf; reflexivity].
  - eapply per_expand; [apply return_steps|apply return_steps|apply Hg; reflexivity].
Qed.

Lemma ret_case_true : church_source (point va) (return_code va) (return_code UTru).
Proof. apply discrete_lift, (proj1 indist_refl). Qed.
Lemma ret_case_false : church_source (point vb) (return_code va) (return_code UTru).
Proof. apply discrete_lift, witnesses_indist. Qed.

Definition yes := ULam (UHalt UTru).
Definition no := ULam (UHalt UFls).
Lemma const_yes v : UApp yes v ⤳* UHalt UTru.
Proof. econstructor; [apply US_Beta|constructor]. Qed.
Lemma const_no v : UApp no v ⤳* UHalt UFls.
Proof. econstructor; [apply US_Beta|constructor]. Qed.
Lemma halt_obs b : bool_rel b b -> cper obsC (UHalt b) (UHalt b).
Proof.
  intros Hb. apply TT_incl. right; right. exists (UHalt b), (UHalt b).
  repeat split; try discriminate; try constructor; eexists; eauto.
Qed.

Theorem church_source_fails_meet :
  ~ church_source together (return_code va) (return_code UTru).
Proof.
  intros H. specialize (H obsC obsC obsC (csat_per _) (closedR_per _) (UThunk yes) (UThunk no)).
  assert (HD : cper obsC (UApp (return_code va) (UThunk yes)) (UApp (return_code UTru) (UThunk no))).
  { apply H.
    - exists yes,yes. split; [reflexivity|]. split; [reflexivity|].
      intros v w Hv Hw Hvw. eapply per_expand; [apply const_yes|apply const_yes|].
      apply halt_obs; left; auto.
    - exists no,no. split; [reflexivity|]. split; [reflexivity|].
      intros v w Hv Hw Hvw. eapply per_expand; [apply const_no|apply const_no|].
      apply halt_obs; right; auto.
    - exists yes,no. split; [reflexivity|]. split; [reflexivity|].
      intros v w Hv Hw [[H1 _] [H2 _]]. exfalso. apply witnesses_differ. congruence. }
  specialize (HD [] [] perp_obs (UHalt UTru) (or_introl eq_refl)). cbn [plug] in HD.
  assert (HY : UApp (return_code va) (UThunk yes) ⇓ UHalt UTru).
  { split; [eapply usteps_trans; [apply return_steps|apply const_yes]|constructor]. }
  assert (HN : UApp (return_code UTru) (UThunk no) ⇓ UHalt UFls).
  { split; [eapply usteps_trans; [apply return_steps|apply const_no]|constructor]. }
  discriminate (ueval_det _ _ _ (proj1 HD HY) HN).
Qed.

Print Assumptions church_source_fails_meet.
Print Assumptions ret_case_false.
