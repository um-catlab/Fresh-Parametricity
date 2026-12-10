From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Typing.
From EqTheory Require Import EqTheory.
From LogicShallow Require Import Interface Derived RelInterp.
Import ListNotations.

(* Generic proofs: each holds in every instance of the interface. *)

Section Examples.
Context {L : ParamLogic}.

(* Pure logic. *)
Lemma and_comm Φ φ ψ : Φ ⊩ pAnd φ ψ ⇒ pAnd ψ φ.
Proof.
  apply l_imp_intro.
  apply l_and_intro; [exact (l_and_elim2 _ _ _ (l_hyp0 _ _)) | exact (l_and_elim1 _ _ _ (l_hyp0 _ _))].
Qed.

(* An axiom of the equational theory, closed: force (thunk M) = M. *)
Lemma beta_force Φ M B η γ :
  [] ⊢c M : B ->
  Φ ⊩ pEq (tyV η (TU B)) (vI η γ (VThunk (Force (VThunk M)))) (vI η γ (VThunk M)).
Proof. intro H. apply l_eq_ax_c_closed, E_BetaU, H. Qed.

(* Equal values have equal returns. *)
Lemma ret_cong Φ η A v w :
  Φ ⊩ pEq (tyV η A) v w -> Φ ⊩ pEqC (tyC η (TF A)) (cret v) (cret w).
Proof. apply l_ret_resp. Qed.

End Examples.

(* ---- A free theorem, in any instance with identity extension -------- *)

Section FreeTheorem.
Context {L : ParamLogic} {IE : ParamLogicIE}.

(* U (∀X. X → F X) *)
Definition TId : vty := TU (TAllV (TArr (var_vty 0) (TF (var_vty 0)))).

(* A value f in U (∀X. X → F X) returns its argument, at every semantic
   type Y. Take the relation R x y := x = v ∧ y = v at X := Y, and use
   that f is related to itself. *)
Lemma free_theorem_id Φ η f Y v :
  Φ ⊩ pIn (tyV η TId) f -> Φ ⊩ pIn Y v ->
  Φ ⊩ pEqC (tyC (scons Y η) (TF (var_vty 0))) (capp (ctapp (cforce f) Y) v) (cret v).
Proof.
  intros Hf Hv.
  set (R := fun x y : Val => pAnd (pEq Y x v) (pEq Y y v)).
  (* Identity extension: f is related to itself. *)
  pose proof (l_iff_elim2 _ _ _ (l_idext Φ η TId f f) Hf) as H0.
  cbn [relV relC TId] in H0.
  (* Instantiate X with (Y, Y, R). *)
  pose proof (l_all_elim _ _ _ R (l_all_elim _ _ _ Y (l_all_elim _ _ _ Y H0))) as H1.
  cbn beta in H1.
  assert (HR : RespRel Y Y R).
  { split.
    - intros w Ψ x y He H. apply l_and_intro; [| exact (l_and_elim2 _ _ _ H)].
      eapply l_eq_trans; [apply l_eq_sym, He | exact (l_and_elim1 _ _ _ H)].
    - intros x Ψ y z He H. apply l_and_intro; [exact (l_and_elim1 _ _ _ H) |].
      eapply l_eq_trans; [apply l_eq_sym, He | exact (l_and_elim2 _ _ _ H)]. }
  pose proof (l_imp_elim _ _ _ H1 (l_pure_intro _ _ HR)) as H2.
  cbn [relV relC rcons rL rR rRel idEnv] in H2.
  (* v is in tyV (scons Y η) X, which is Y. *)
  assert (Hv' : Φ ⊩ pIn (tyV (scons Y η) (var_vty 0)) v) by (rewrite ty_var; exact Hv).
  (* Apply it to v and v, which R relates. *)
  pose proof (l_allin_elim _ _ _ v H2 Hv') as H3. cbn beta in H3.
  pose proof (l_allin_elim _ _ _ v H3 Hv') as H4. cbn beta in H4.
  pose proof (l_imp_elim _ _ _ H4 (l_and_intro _ _ _ Hv Hv)) as H5.
  cbn [relV relC rRel] in H5.
  (* The result returns some v1 with R v1 w1, so v1 = v. *)
  apply (l_exin_elim _ _ _ _ H5). intros v1.
  apply (l_exin_elim _ _ _ _ (l_hyp0 _ _)). intros w1.
  set (Ψ := _ :: _ :: _ :: _ :: Φ).
  pose proof (l_and_elim1 _ _ _ (l_hyp0 _ _) : Ψ ⊩ _) as E1.
  pose proof (l_and_elim1 _ _ _ (l_and_elim2 _ _ _ (l_and_elim2 _ _ _ (l_hyp0 _ _))) : Ψ ⊩ _)
    as E2.
  cbn beta in E2.
  assert (E2' : Ψ ⊩ pEq (tyV (scons Y η) (var_vty 0)) v1 v) by (rewrite ty_var; exact E2).
  exact (l_eqC_trans _ _ _ _ _ E1 (l_ret_resp _ _ _ _ _ E2')).
Qed.

(* The same theorem for 𝓛 syntax: a closed f : U (∀X. X → F X), applied
   at A to a closed v : A, returns v. *)
Lemma free_theorem_id_syntax Φ η γ f A v :
  [] ⊢v f : TId -> [] ⊢v v : A ->
  Φ ⊩ pEqC (tyC (scons (tyV η A) η) (TF (var_vty 0)))
          (cI η γ (App (TAppV (Force f) A) v)) (cI η γ (Ret v)).
Proof.
  intros Hf Hv. rewrite cI_app, cI_tapp, cI_force, cI_ret.
  apply free_theorem_id; apply l_fund_closed; assumption.
Qed.

End FreeTheorem.
