(* An actual nonderivability result for the current PL calculus: knowing that
   two Church returns lift P, and that they lift Q, does not license lifting
   their conjunction. Both values have the same abstract source type X. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Adequacy.
From Revive.FreshParam.Codex.Operational Require Import PureIntersection.
Import ListNotations.

Definition X := var_vty 0.
Definition liftEnv r := PLLogic.REnv var_vty var_vty (fun _ => r)
  var_cty var_cty (fun i => eqR (TU (var_cty i))).
Definition lifted r := appC (relC (FTy X) (liftEnv r)) (ret X (var_vl 0)) (ret X (var_vl 1)).
Definition both := LLamV X (LLamV X
  (PAnd (app2 (var_ltm 0) (var_vl 1) (var_vl 0)) (app2 (var_ltm 1) (var_vl 1) (var_vl 0)))).
Definition Γ := [X;X].
Definition Δ := [Rel X X; Rel X X].

Definition γ : nat -> uv := scons va (fun _ => UTru).
Definition δ : senv := dcons K2 (point va) (dcons K2 (point vb) Adequacy.δ0).

Lemma well_logical : Dwf δ.
Proof. apply Dwf_dcons; [cbn; tauto|]. apply Dwf_dcons; [cbn; tauto|apply Dwf_δ0]. Qed.
Lemma good_variables : GrelP carrier Γ γ γ.
Proof. intros [|[|[|i]]] A H; cbn in H; try discriminate; inversion H; subst; reflexivity. Qed.
Lemma good_logical_variables : DrelP carrier Δ δ δ.
Proof.
  intros [|[|[|i]]] τ H; cbn in H; try discriminate; inversion H; subst.
  all: do 2 eexists; split; [reflexivity|]; split; [reflexivity|];
    intros a b -> c d ->; reflexivity.
Qed.

Lemma env_agrees r R :
  (forall v w, den carrier γ δ r K2 v w <-> R v w) ->
  req (srenv carrier γ δ (liftEnv r)) (env R).
Proof.
  intros HR. pose proof (srenv_eqEnv carrier γ δ) as [HL [HH [HV HC]]].
  split; [exact HL|]. split; [exact HH|]. split; [|exact HC].
  intros n v w. change ((v=v /\ w=w /\ den carrier γ δ r K2 v w) <-> R v w).
  specialize (HR v w). tauto.
Qed.

Lemma wf_env R : vsat discrete discrete R -> wf (env R).
Proof. intros HS; split; intros i; [exact HS|split; [apply csat_per|apply closedR_per]]. Qed.

Lemma meaning r R :
  (forall v w, den carrier γ δ r K2 v w <-> R v w) -> vsat discrete discrete R ->
  (holds carrier γ δ (lifted r) <-> church_source R (return_code va) (return_code UTru)).
Proof.
  intros HR Hsat. pose proof (env_agrees r R HR) as He.
  assert (Hw : wf (srenv carrier γ δ (liftEnv r)))
    by (eapply wf_req; [apply req_sym, He|apply wf_env, Hsat]).
  assert (HL : tPC (semC (FTy X)) (eL (srenv carrier γ δ (liftEnv r))) (return_code va) (return_code va)).
  { exact (fund_comp Γ (ret X (var_vl 0)) (FTy X) carrier γ γ ltac:(tc) good_variables). }
  assert (HR' : tPC (semC (FTy X)) (eR (srenv carrier γ δ (liftEnv r))) (return_code UTru) (return_code UTru)).
  { exact (fund_comp Γ (ret X (var_vl 1)) (FTy X) carrier γ γ ltac:(tc) good_variables). }
  change (den carrier γ δ (relC (FTy X) (liftEnv r)) K2
             (UThunk (return_code va)) (UThunk (return_code UTru)) <-> church_source R (return_code va) (return_code UTru)).
  rewrite (proj2 agree _ (liftEnv r) carrier γ δ _ _ well_logical Hw HL HR').
  apply (tRC_ext (semC (FTy X))), He.
Qed.

Lemma meaning_both a b : den carrier γ δ both K2 a b <-> together a b.
Proof.
  change (holds carrier (scons b (scons a γ)) δ (PAnd (app2 (var_ltm 0) (var_vl 1) (var_vl 0)) (app2 (var_ltm 1) (var_vl 1) (var_vl 0))) <-> together a b).
  rewrite holds_PAnd by apply well_logical. reflexivity.
Qed.

Theorem not_derivable :
  ~ deriv Γ Δ [lifted (var_ltm 0); lifted (var_ltm 1)] (lifted both).
Proof.
  intros H.
  assert (H0 : holds carrier γ δ (lifted (var_ltm 0))).
  { apply (meaning _ (point va)); [reflexivity|apply point_sat|apply ret_case_true]. }
  assert (H1 : holds carrier γ δ (lifted (var_ltm 1))).
  { apply (meaning _ (point vb)); [reflexivity|apply point_sat|apply ret_case_false]. }
  assert (hyp : forall ψ, In ψ [lifted (var_ltm 0); lifted (var_ltm 1)] -> holds carrier γ δ ψ).
  { intros ψ [<- | [<- | []]]; assumption. }
  pose proof (soundness _ _ _ _ H carrier γ δ well_logical good_variables good_logical_variables hyp) as conclusion.
  apply church_source_fails_meet.
  exact (proj1 (meaning _ together meaning_both together_sat) conclusion).
Qed.

Print Assumptions not_derivable.
