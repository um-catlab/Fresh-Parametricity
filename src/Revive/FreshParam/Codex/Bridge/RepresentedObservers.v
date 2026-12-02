(* Every ordinary test which supplies an arbitrary FPL observation callback
   has one representative in the original PL realizer model. The higher-order
   source implementation being tested is completely unknown to that realizer. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy Translate CtxEquiv FPLSubst.
From Revive.FreshParam.Codex.Logic Require Import FirstOrder.
From Revive.FreshParam.Codex.Ground Require Import Translation.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Staging.
From Revive.FreshParam.Codex.Bridge Require Import Observers ObserverClients RealizerTest Run.
Import ListNotations.

Definition input_type ds := TArr (provider ds) TObs.
Definition test_with f := CAppL CHole (VThunk f).
Definition wrapped ds f := vsubst1 (Wc (iface ds) (Force (var_vl 0))) (VThunk f).
Definition source_call M := App (ren_cm id id unscoped.shift M) (var_vl 0).
Definition pure_test r := ULam (UApp (UForce (var_uv 0)) (up (UThunk r))).
Definition rep ds f := observer ds (wrapped ds f) var_uv [] [].

Lemma wrapped_typed ds f : FPL ∣ [] ∣ [] ⊢c f : iface ds -> FPL ∣ [] ∣ [] ⊢c wrapped ds f : iface ds.
Proof.
  intro Hf. unfold wrapped. eapply (typed_vsubst1 FPL [] [] (provider ds)); [|constructor; exact Hf].
  rewrite <-(iface_tr ds) at 2. apply (proj2 W_typed). rewrite iface_tr.
  eapply T_Force, T_Var. reflexivity.
Qed.
Lemma wrapped_run ds M f S : step S (cplug (test_with f) (WG [] (input_type ds) M))
  S (App M (VThunk (wrapped ds f))).
Proof.
  unfold test_with,input_type,provider,WG,wrapped. cbn [cplug Wvars Wc Wv].
  match goal with |- step _ (App (Lam _ ?body) ?v) _ ?out =>
    replace out with (vsubst1 body v); [constructor|] end.
  unfold vsubst1. cbn [subst_cm subst_vl]. rewrite renSubst_cm, substSubst_cm. f_equal; apply idSubst_cm; reflexivity.
Qed.
Lemma source_call_typed ds M : [] ⊢PLc M : input_type ds -> providers [ds] ⊢PLc source_call M : TObs.
Proof.
  intros HM. eapply T_App; [|eapply T_Var;reflexivity].
  eapply typed_cren; [|exact HM]. intros [|i]; reflexivity.
Qed.
Lemma target_call ds M f :
  subst_cm var_vty var_cty (close_target [ds] (fun _ => f)) (trc (source_call M)) =
  App (trc M) (VThunk f).
Proof.
  cbn [source_call trc subst_cm]. rewrite (proj2 trt_ren),renSubst_cm. f_equal.
  apply idSubst_cm; try reflexivity. intros i. unfold close_target. destruct i; reflexivity.
Qed.
Lemma pure_call ds M f :
  subst_uc (close_pure [ds] (fun _ => f) []) (erc (source_call M)) =
  UApp (erc M) (UThunk (observer ds f var_uv [] [])).
Proof.
  cbn [source_call erc subst_uc]. rewrite (proj2 erase_ren),renSubst_uc. f_equal.
  apply idSubst_uc. intros i. unfold close_pure. destruct i; reflexivity.
Qed.
Lemma test_evaluates r m :
  UApp (pure_test r) (UThunk m) ⤳* UApp m (UThunk r).
Proof.
  eapply USt_step; [apply US_Beta|]. cbn [pure_test usubst1 subst_uc subst_uv].
  rewrite drop1. eapply USt_step; [apply US_App, US_Force|constructor].
Qed.
Lemma test_domain ds r η : tPC (semC (iface ds)) η r r ->
  tPC (semC (test_type [] (input_type ds))) η (pure_test r) (pure_test r).
Proof.
  intros Hr a b _ _ (p & q & -> & -> & Hpq).
  eapply per_expand; [apply test_evaluates|apply test_evaluates|].
  assert (Hv : tPV (semV (provider ds)) η (UThunk r) (UThunk r)).
  { exists r,r. auto. }
  exact (Hpq _ _ Hv Hv Hv).
Qed.
Lemma all_uobservations t : obs t -> exists o, t = uobservation o.
Proof. intros [->|[->| ->]]; [exists yes|exists no|exists error]; reflexivity. Qed.
Lemma target_test_typed ds f M : FPL ∣ [] ∣ [] ⊢c f : iface ds -> [] ⊢PLc M : input_type ds ->
  FPL ∣ [] ∣ [] ⊢c cplug (test_with f) (WG [] (input_type ds) (trc M)) : TObs.
Proof.
  intros Hf HM. eapply T_App; [apply (trW_typed [] _ _ HM)|].
  cbn [input_type provider trC trV]. rewrite iface_tr. constructor;exact Hf.
Qed.
Theorem represented_observer ds f η : FPL ∣ [] ∣ [] ⊢c f : iface ds ->
  represents [] (input_type ds) (test_with f) η (pure_test (rep ds f)).
Proof.
  intros Hf. split.
  - apply test_domain. exact (observer_typed ds [] _ [] [] η (wrapped_typed _ _ Hf) (Forall2_nil _)).
  - intros M HM t Ht. destruct (all_uobservations _ Ht) as (o & ->).
    change (start (cplug (test_with f) (WG [] (input_type ds) (trc M))) ⇓ uobservation o <->
            UApp (pure_test (rep ds f)) (UThunk (erc M)) ⇓ uobservation o).
    rewrite (ueval_steps _ _ _ (test_evaluates _ _)),
            (ground_machine _ _ o (target_test_typed _ _ _ Hf HM)),
            (observe_prefix _ _ _ _ (St_step _ _ _ _ _ _ (wrapped_run ds (trc M) f []) (St_refl _ _)) o).
    rewrite <- (target_call ds M (wrapped ds f)). unfold rep. rewrite <- (pure_call ds M (wrapped ds f)).
    apply uniform_callbacks; [|apply source_call_typed,HM|lia].
    intros [|[|i]] a E; try discriminate. inversion E; subst. now apply wrapped_typed.
Qed.
Print Assumptions represented_observer.
