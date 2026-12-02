(* A sufficient condition for transferring the original logic, stated wholly
   in its pre-existing realizer PER model. The witness is one pure realizer
   per target context, independent of the source programs being compared. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy Translate CtxEquiv PLLogic.
From Revive.FreshParam.Codex.Bridge Require Import Run.
Import ListNotations.

Fixpoint abstract (Γ : list vty) M :=
  match Γ with [] => M | A :: Γ' => abstract Γ' (Lam A M) end.
Fixpoint abstract_type (Γ : list vty) B :=
  match Γ with [] => B | A :: Γ' => abstract_type Γ' (TArr A B) end.
Lemma abstract_cequiv Γ B M N : cequiv Γ M N B ->
  cequiv [] (abstract Γ M) (abstract Γ N) (abstract_type Γ B).
Proof. revert B M N. induction Γ; intros; [assumption|]. apply IHΓ, c_lam; assumption. Qed.

Lemma proof_cequiv Γ B M N : Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N -> cequiv Γ M N B.
Proof.
  intros HN HD ρ γ γ' Hρ HG. assert (HGP : GrelP (eL ρ) Γ γ γ).
  { intros x A E. exact (proj1 (proj2 (HG x A E))). }
  pose proof (soundness _ _ _ _ HD (eL ρ) γ Adequacy.δ0 Dwf_δ0 HGP
               ltac:(intros [|i] τ E; discriminate) ltac:(intros ψ [])) as He.
  apply holds_PEqC in He. destruct (tRC_sat (semC B) ρ Hρ) as [Hl _].
  eapply Hl; [exact He|exact (proj2 fundamental _ _ _ _ HN ρ γ γ' Hρ HG)].
Qed.

Definition tested (f : uc) Γ M := UApp f (UThunk (erc (abstract Γ M))).
Definition test_type Γ B := TArr (TU (abstract_type Γ B)) TObs.

(* A representation relates the concrete encoded target run to a well-defined
   map from the original source PER into observations. No syntactic PL typing
   requirement is imposed on the pure implementation of the map. *)
Definition represents Γ B C (η : penv) (f : uc) :=
  tPC (semC (test_type Γ B)) η f f /\
  forall M, Γ ⊢PLc M : B ->
    obsEq (Encode.start (cplug C (WG Γ B (trc M)))) (tested f Γ M).

Lemma test_respects Γ B M N η f :
  tPC (semC (test_type Γ B)) η f f -> cequiv Γ M N B ->
  obsEq (tested f Γ M) (tested f Γ N).
Proof.
  intros Hf Hmn. pose proof (abstract_cequiv _ _ _ _ Hmn (diag η) var_uv var_uv (wf_diag _)
    ltac:(intros [|i] A E; discriminate)) as Ha. rewrite !instId'_uc in Ha.
  apply diag_domC in Ha.
  set (P := tPV (semV (TU (abstract_type Γ B))) η).
  assert (Hvw : P (UThunk (erc (abstract Γ M))) (UThunk (erc (abstract Γ N)))).
  { do 2 eexists. split; [reflexivity|split; [reflexivity|exact Ha]]. }
  exact (Hf _ _ (vdom_l _ _ _ Hvw) (vdom_r _ _ _ Hvw) Hvw [] [] perp_obs).
Qed.

Theorem representable_transfer Γ B M N :
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> Γ ⨾ [] ⨾ [] ⊩ PEqC B M N ->
  (forall C, ctx_typed FPL C (map trV Γ) (trC B) -> exists η f, represents Γ B C η f) ->
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
Proof.
  intros HM HN HD Hrep.
  pose proof (trW_typed _ _ _ HM) as Hm. pose proof (trW_typed _ _ _ HN) as Hn.
  split; [exact Hm|split; [exact Hn|]]. intros C HC.
  destruct (Hrep C HC) as (η & f & Hf & Hrun).
  apply (proj2 (Run.compare _ _ (proj1 (plug_typed _ _ _ _ Hm) _ _ _ HC)
                                (proj1 (plug_typed _ _ _ _ Hn) _ _ _ HC))).
  eapply obsEq_trans; [apply Hrun, HM|]. eapply obsEq_trans; [|apply obsEq_sym, Hrun, HN].
  apply (test_respects _ _ _ _ _ _ Hf), (proof_cequiv _ _ _ _ HN HD).
Qed.
Print Assumptions representable_transfer.
