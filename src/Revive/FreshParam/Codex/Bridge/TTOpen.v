(* The contextual wrapping theorem factors through open relatedness in J.
   All free program variables are wrapped at the boundary. *)
From Stdlib Require Import Lia.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv PLLogic Translate.
From Revive.FreshParam.Codex.Bridge Require Import Fresh Stacks TTSound TTBoundary TTWrapper WrapperSubst.

Definition setval ζ γ := Close (tv ζ) (WrapperSubst.tc ζ) γ.
Definition replace_at {X} k (v : X) (γ : nat → X) :=
  fun i => if Nat.eqb i k then v else γ i.

Lemma comp_swap ζ k v M :
  comp (push ζ v) (ren_cm id id (swap0 k) M) = comp (setval ζ (replace_at k v (val ζ))) M.
Proof.
  unfold comp, push, setval, replace_at. cbn [tv WrapperSubst.tc val]. rewrite renSubst_cm.
  apply ext_cm; try reflexivity. intros i. unfold funcomp,swap0. destruct (Nat.eqb i k); reflexivity.
Qed.

Section open_relation.
Context `{fplG Σ}.
Definition env_rel native k Γ δ γ γ' : iProp Σ :=
  □ ∀ i A, ⌜nth_error Γ i = Some A⌝ → TTBoundary.rv native A δ (γ (k+i), γ' (k+i)).

Definition Jopen Γ M N B : iProp Σ := qC false Γ M N B.

Lemma wrap_environment Γ k δ ζ ξ : Forall (fun A => plV A = true) Γ →
  env_rel true k Γ δ (val ζ) (val ξ) -∗
  ∃ γ γ', env_rel false k Γ δ γ γ' ∗
    ⌜(∀ i, i < k → γ i = val ζ i) ∧ (∀ i, i < k → γ' i = val ξ i)⌝ ∗
    ⌜(∀ M, pure_steps (comp ζ (Wvars k Γ M)) (comp (setval ζ γ) M)) ∧
      (∀ N, pure_steps (comp ξ (Wvars k Γ N)) (comp (setval ξ γ') N))⌝.
Proof.
  intros HΓ. revert k. induction HΓ as [|A Γ HA HΓ IH]; iIntros (k) "#G".
  - iExists (val ζ),(val ξ). iSplit.
    { iIntros "!>" (i B Hi). destruct i; discriminate. }
    iSplit; iPureIntro; split; intros; try reflexivity; constructor.
  - iDestruct (IH (S k) with "[]") as (γ γ') "(#Gtail & %Hpre & %Hrest)".
    { iIntros "!>" (i B Hi).
      replace (S k + i) with (k + S i) by lia. iApply ("G" $! (S i) B); done. }
    destruct Hpre as [Hl Hr]. destruct Hrest as [Hml Hmr].
    iAssert (TTBoundary.rv true A δ (γ k,γ' k))%I as "#Ha".
    { rewrite (Hl k ltac:(lia)) (Hr k ltac:(lia)).
      replace k with (k+0) at 1 2 by lia. iApply ("G" $! 0 A); done. }
    iDestruct (proj1 wrapper_conversion A HA true δ (setval ζ γ) (setval ξ γ') (var_vl k) (var_vl k)
      with "Ha") as (a b) "(#Hab & %Hal & %Har)".
    iExists (replace_at k a γ),(replace_at k b γ'). iSplit.
    { iIntros "!>" ([|i] B Hnth).
      - injection Hnth as <-. rewrite Nat.add_0_r /replace_at Nat.eqb_refl. done.
      - unfold replace_at. assert (Nat.eqb (k+S i) k = false) as -> by (apply Nat.eqb_neq; lia).
        replace (k+S i) with (S k+i) by lia. iApply ("Gtail" $! i B); done. }
    iSplit; iPureIntro.
    + split; intros i Hi; unfold replace_at;
        assert (Nat.eqb i k = false) as -> by (apply Nat.eqb_neq; lia); auto with arith.
    + split; intro M; cbn [Wvars].
      * eapply pure_comp; [apply Hml|]. unfold Wvar.
        eapply pure_comp; [apply Hal|]. rewrite comp_swap. constructor.
      * eapply pure_comp; [apply Hmr|]. unfold Wvar.
        eapply pure_comp; [apply Har|]. rewrite comp_swap. constructor.
Qed.

Lemma open_boundary Γ B M N :
  Forall (fun A => plV A = true) Γ → plC B = true →
  Jopen Γ M N B -∗ qC true (map trV Γ) (WG Γ B M) (WG Γ B N) (trC B).
Proof.
  intros HΓ HB. iIntros "#H !>" (δ ζ ξ) "#G".
  iDestruct (wrap_environment Γ 0 δ ζ ξ HΓ with "[]") as (α β) "(#GJ & _ & %Hred)".
  { iIntros "!>" (i A Hi). iApply ("G" $! i (trV A)). iPureIntro. rewrite nth_error_map Hi. done. }
  destruct Hred as [Hl Hr]. unfold WG.
  iApply (TT_expand _ _ _ _ _ (Hl (Wc B M)) (Hr (Wc B N))).
  iPoseProof (proj2 wrapper_conversion B HB false δ (setval ζ α) (setval ξ β) M N with "[]") as "#HE".
  { iApply ("H" $! δ (setval ζ α) (setval ξ β) with "GJ"). }
  iExact "HE".
Qed.

End open_relation.

Theorem wrapped_contextual Γ B M N :
  Forall (fun A => plV A = true) Γ → plC B = true →
  Γ ⊢PLc M : B → Γ ⊢PLc N : B →
  (∀ Σ `{fplG Σ}, ⊢ Jopen Γ (trc M) (trc N) B) →
  (∀ Σ `{fplG Σ}, ⊢ Jopen Γ (trc N) (trc M) B) →
  map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
Proof.
  intros HΓ HB HM HN H1 H2. apply native_sound; try by apply trW_typed.
  - intros Σ HG. iApply (open_boundary _ _ _ _ HΓ HB). iApply H1.
  - intros Σ HG. iApply (open_boundary _ _ _ _ HΓ HB). iApply H2.
Qed.

Print Assumptions wrapped_contextual.
