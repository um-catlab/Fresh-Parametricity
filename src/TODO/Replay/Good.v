(* alloc is in the PER of Alloc = U(∀X. F(Dict X)).
   The proof follows the code (Code.v) piece by piece, one lemma for each, by the
   compatibility lemmas of L (Model/Fundamental.v), those of choose and catch (Effects.v),
   and the two facts about labels (Labels.v): a tag is in the PER of Tag, and the label
   reader in the PER of U(F Tag).
   The escape here is given the result type ∀Z̲. Z̲, so that a send can use it at its own
   result type. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToL.
From Revive.FreshParam.Model Require Import Fundamental AllocOk.
From Revive.FreshParam.TODO.Replay Require Import Effects Code.
Import ListNotations.

(* ---------- Helpers ---------- *)

Lemma compat_fix0 Γ M B : Γ ⊨c UFixN 0 M : B.
Proof.
  intros ρ γ γ' Hρ HG. cbn.
  exact (closedR_fix0 _ _ _ _ _ (relC_closed (denC B) ρ Hρ) (per_fix0 _ _ _) (per_fix0 _ _ _)).
Qed.

Lemma Ω_good Γ B : Γ ⊨c Ω : B.
Proof. apply compat_fix0. Qed.

Lemma compat_tappC' Γ M B B' C : Γ ⊨c M : TAllC B -> cinst B B' = C -> Γ ⊨c M : C.
Proof. intros H <-. apply compat_tappC, H. Qed.

Lemma FTy_ren A ξv ξc : ren_cty ξv ξc (FTy A) = FTy (ren_vty ξv ξc A).
Proof. unfold FTy. asimpl. reflexivity. Qed.

(* the body of Tag = U(∀X̲. U X̲ → X̲), and of ∀Z̲. Z̲ *)
Definition tagBodyTy : cty := TArr (TU (var_cty 0)) (var_cty 0).

Lemma UFTy_ren A ξv ξc : ren_vty ξv ξc (TU (FTy A)) = TU (FTy (ren_vty ξv ξc A)).
Proof. unfold FTy. asimpl. reflexivity. Qed.

(* a tag passes control on, at any result type *)
Lemma tag_use Γ n B : nth_error Γ n = Some Tag -> Γ ⊨c UForce (var_uv n) : TArr (TU B) B.
Proof.
  intros E. apply (compat_tappC' _ _ tagBodyTy B); [apply compat_force, compat_var, E | reflexivity].
Qed.

(* ---------- Saved items ---------- *)

Definition WaitTy (A : vty) : vty := TU (TArr A (TAllC (var_cty 0))).

Lemma emptyPay_good Γ A : Γ ⊨v emptyPay : TU (FTy A).
Proof. apply compat_thunk, compat_tlamC, compat_lam, Ω_good. Qed.

Lemma emptyWait_good Γ A : Γ ⊨v emptyWait : WaitTy A.
Proof. apply compat_thunk, compat_lam, Ω_good. Qed.

Lemma single_good Γ A n : nth_error Γ n = Some A -> Γ ⊨v single (var_uv n) : TU (FTy A).
Proof.
  intros Hn. unfold single. cbn [ren_uv]. apply compat_thunk.
  unfold FTy at 1. apply compat_tlamC, compat_lam.
  eapply compat_app; [apply compat_force, compat_var; reflexivity |].
  apply compat_var. cbn. unfold shiftC. rewrite nth_error_map, Hn. reflexivity.
Qed.

(* ---------- The dictionary of a copy ---------- *)

Definition PayTy : vty := TU (FTy (var_vty 0)).
Definition HereTy : vty := TU (TArr (TU (var_cty 0)) (TAllC (var_cty 0))).
Definition RunTy : vty := TU (TArr PayTy (TArr (WaitTy (var_vty 0)) (var_cty 0))).
Definition KappaTy : vty := TU (TArr (Dict (var_vty 0)) (var_cty 0)).

(* the scope of a dictionary: tag, wait, pay, run, here, κ *)
Definition Γdict : list vty := [Tag; WaitTy (var_vty 0); PayTy; RunTy; HereTy; KappaTy].

Lemma send_good : Γdict ⊨v sendV : TU (TArr (var_vty 0) (FTy Tag)).
Proof.
  apply compat_thunk, compat_lam. unfold FTy at 1. apply compat_tlamC, compat_lam.
  do 2 (apply compat_choose; [apply Ω_good |]).
  apply compat_choose; [| apply compat_choose; [| apply compat_choose; [| apply Ω_good]]].
  - (* go on: return the tag *)
    eapply compat_app; [apply compat_force, compat_var; reflexivity | apply compat_var; reflexivity].
  - (* push: the tag checks s, then here (run (v) empty) *)
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    apply (compat_tappC' _ _ (var_cty 0) (var_cty 0)); [| reflexivity].
    eapply compat_app; [apply compat_force, compat_var; reflexivity |]. apply compat_thunk.
    eapply compat_app; [eapply compat_app; [apply compat_force, compat_var; reflexivity |] |].
    + apply (single_good _ (var_vty 0) 1). reflexivity.
    + apply emptyWait_good.
  - (* take: the tag checks s, then the saved receiver gets v *)
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    apply (compat_tappC' _ _ (var_cty 0) (var_cty 0)); [| reflexivity].
    eapply compat_app; [apply compat_force, compat_var; reflexivity | apply compat_var; reflexivity].
Qed.

Lemma recv_good : Γdict ⊨v recvV : TU (TArr Tag (Opt (var_vty 0))).
Proof.
  apply compat_thunk, compat_lam. unfold Opt. apply compat_tlamC, compat_lam, compat_lam.
  do 5 (apply compat_choose; [apply Ω_good |]).
  apply compat_choose; [| apply compat_choose; [| apply compat_choose; [| apply Ω_good]]].
  - (* miss: t checks s, our tag checks r, then none *)
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    eapply compat_app; [apply tag_use; reflexivity | apply compat_var; reflexivity].
  - (* deliver: t checks s, our tag checks r, then the saved payload *)
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    apply (compat_bind _ _ _ _ _ (var_vty 0)); [apply compat_force, compat_var; reflexivity |].
    apply compat_var; reflexivity.
  - (* pull: save this receiver, then revisit the allocation *)
    apply (compat_catch _ _ _ _ (TAllC (var_cty 0))).
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    eapply compat_app; [apply tag_use; reflexivity |]. apply compat_thunk.
    apply (compat_tappC' _ _ (var_cty 0) (var_cty 0)); [| reflexivity].
    eapply compat_app; [apply compat_force, compat_var; reflexivity |]. apply compat_thunk.
    eapply compat_app; [eapply compat_app; [apply compat_force, compat_var; reflexivity |] |].
    + apply (emptyPay_good _ (var_vty 0)).
    + (* the saved receiver λx. esc (some x) *)
      apply compat_thunk, compat_lam.
      eapply compat_app; [apply compat_force, compat_var; reflexivity |]. apply compat_thunk.
      eapply compat_app; [apply compat_force, compat_var; reflexivity | apply compat_var; reflexivity].
Qed.

(* ---------- alloc ---------- *)

Lemma readLabel_good Γ : Γ ⊨v readLabel : TU (FTy Tag).
Proof. apply models_closed; [exact readLabel_closed | apply readLabel_rel]. Qed.

Lemma run_good : [HereTy; KappaTy] ⊨c runC : TArr PayTy (TArr (WaitTy (var_vty 0)) (var_cty 0)).
Proof.
  apply compat_fix, compat_lam, compat_lam.
  apply (compat_bind _ _ _ _ _ Tag); [apply compat_force, readLabel_good |].
  apply compat_thunk, compat_lam.
  eapply compat_app; [apply compat_force, compat_var; reflexivity |].
  unfold Dict. apply compat_pair; [apply send_good | apply recv_good].
Qed.

Lemma allocV_good : [] ⊨v allocV : Alloc.
Proof.
  unfold Alloc. apply compat_thunk, compat_tlamV. unfold FTy at 1. apply compat_tlamC, compat_lam.
  apply compat_choose; [apply Ω_good |]. apply compat_choose; [| apply Ω_good].
  apply (compat_catch _ _ _ _ (TAllC (var_cty 0))).
  eapply compat_app; [eapply compat_app; [apply run_good | apply emptyPay_good] | apply emptyWait_good].
Qed.

Theorem alloc_good : alloc_ok allocV.
Proof.
  split; [exact allocV_closed |]. intros ρ Hρ.
  pose proof (allocV_good ρ var_uv var_uv Hρ) as H.
  rewrite allocV_closed in H. apply H. intros [|x] A E; discriminate.
Qed.
