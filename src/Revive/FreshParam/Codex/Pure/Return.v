(* Observation of a successful Church computation factors through an actual
   invocation of its continuation. The proof follows that finite observation
   backwards and makes no termination decision. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived OblTests.
From Revive.FreshParam.Codex.Pure Require Import Church.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Definition fill_with tv C k := subst_cm tv (scons C var_cty) (scons k var_vl).
Lemma fill_with_generic tv C k p : fill_with tv C k (generic p) =
  App (TAppC (subst_cm tv var_cty var_vl p) C) k.
Proof. unfold fill_with, generic. cbn. f_equal; f_equal. rewrite renSubst_cm; apply ext_cm; reflexivity. Qed.
Lemma fill_step tv C k M N : ⟨[] ∣ M⟩ ↦ ⟨[] ∣ N⟩ ->
  ⟨[] ∣ fill_with tv C k M⟩ ↦ ⟨[] ∣ fill_with tv C k N⟩.
Proof.
  intro H. destruct (step_instance tv (scons C var_cty) (scons k var_vl) _ _ _ _ H [] eq_refl) as ([|x L] & E & Hs); [exact Hs|discriminate].
Qed.
Lemma callback_prefix A tv C k b n : forall M S, [callback (shift_answer A)] ⊢PLc M : answer ->
  path n [] (fill_with tv C k M) S (Halt b) -> exists v,
    [callback (shift_answer A)] ⊢PLv v : shift_answer A /\
    ⟨[] ∣ M⟩ ↦* ⟨[] ∣ call v⟩ /\ ⟨[] ∣ App (Force k) (subst_vl tv (scons C var_cty) (scons k var_vl) v)⟩ ↦* ⟨S ∣ Halt b⟩.
Proof.
  induction n; intros M S HT Hrun;
    destruct (answer_progress _ _ HT) as [->|[(v & -> & Hv)|(N & Hs)]].
  - inversion Hrun; discriminate.
  - exists v; repeat split; [assumption|constructor|eapply from_path; exact Hrun].
  - exfalso.
    inversion Hrun; subst. pose proof (fill_step tv C k _ _ Hs) as Hfill.
    match goal with Eq : _ = Halt _ |- _ => rewrite Eq in Hfill | Eq : Halt _ = _ |- _ => rewrite <-Eq in Hfill end.
    eapply terminal_no_step; [apply Te_Halt|exact Hfill].
  - apply (terminal_path_eq _ _ _ _ _ Te_Err) in Hrun. discriminate.
  - exists v; repeat split; [assumption|constructor|eapply from_path; exact Hrun].
  - inversion Hrun; subst. pose proof (fill_step tv C k _ _ Hs) as Hfill.
    match goal with H : step [] (fill_with tv C k M) _ _ |- _ =>
      first [constr_eq H Hfill; fail 1|destruct (step_det _ _ _ _ H _ _ Hfill) as [-> ->]] end.
    destruct (IHn N S (preservation _ _ _ _ _ Hs _ _ HT) ltac:(assumption)) as (v & Hv & Hnext & Htail).
    exists v; repeat split; eauto using St_step.
Qed.

Theorem halt_comes_from_callback p A k b : [] ⊢PLc p : FTy A ->
  halts (App (TAppC p TObs) k) b -> exists v,
    [callback (shift_answer A)] ⊢PLv v : shift_answer A /\
    ⟨[] ∣ generic p⟩ ↦* ⟨[] ∣ call v⟩ /\ halts (App (Force k) (fill_payload TObs k v)) b.
Proof.
  intros HP (S & Hrun). destruct (to_path _ _ _ _ Hrun) as (n & Hn).
  rewrite <-(fill_generic TObs k p) in Hn.
  destruct (callback_prefix A var_vty _ _ _ n _ _ (generic_typed _ _ HP) Hn) as (v & Hv & Hsteps & Htail).
  exists v. repeat split; eauto. exists S; exact Htail.
Qed.
Corollary bind_halts p A body b : [] ⊢PLc p : FTy A -> plV A = true -> [A] ⊢PLc body : TObs ->
  halts (bind A TObs p body) b -> exists v, [] ⊢PLv v : A /\ halts (vsubst1 body v) b.
Proof.
  intros Hp HA Hbody Hhalt. set (k := VThunk (Lam A body)).
  destruct (halt_comes_from_callback _ _ k _ Hp Hhalt) as (w & Hw & _ & S & Htail).
  set (v := fill_payload TObs k w). exists v. split.
  - apply fill_scoped; [reflexivity|apply T_Thunk,T_Lam|]; assumption.
  - apply to_path in Htail as (n & Hn).
    assert (H0 : path 2 [] (App (Force k) v) [] (vsubst1 body v))
      by (econstructor; [apply S_App,S_Force|]; econstructor; [apply S_Beta|constructor]).
    destruct (path_terminal_prefix _ _ _ _ _ H0 n _ _ Hn (Te_Halt b)) as (m & _ & Hrest).
    exists S; eapply from_path; exact Hrest.
Qed.
Print Assumptions halt_comes_from_callback.

Theorem halt_after_type_substitution p A tv k b : [] ⊢PLc p : FTy A ->
  halts (App (TAppC (subst_cm tv var_cty var_vl p) TObs) k) b ->
  exists v, [callback (shift_answer A)] ⊢PLv v : shift_answer A /\ ⟨[] ∣ generic p⟩ ↦* ⟨[] ∣ call v⟩.
Proof.
  intros Hp (S & Hrun). destruct (to_path _ _ _ _ Hrun) as (n & Hn). rewrite <-fill_with_generic in Hn.
  destruct (callback_prefix A _ _ _ _ _ _ _ (generic_typed _ _ Hp) Hn) as (v & Hv & Hsteps & _). eauto.
Qed.
Corollary no_abstract_result p X tv k b : [] ⊢PLc p : FTy (var_vty X) ->
  ~ halts (App (TAppC (subst_cm tv var_cty var_vl p) TObs) k) b.
Proof.
  intros Hp H. destruct (halt_after_type_substitution _ _ _ _ _ Hp H) as (v & Hv & _).
  change ([callback (var_vty X)] ⊢PLv v : var_vty X) in Hv.
  inversion Hv; subst; try discriminate. match goal with E : nth_error _ _ = _ |- _ =>
    destruct (singleton_value _ _ _ E) as [_ Eq]; discriminate end.
Qed.
