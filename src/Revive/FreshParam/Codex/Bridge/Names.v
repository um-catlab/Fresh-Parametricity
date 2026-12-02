(* Private case names and equality of names, realized in the pure untyped
   CBPV used by the existing PL soundness proof. An integer is a tagged chain
   of pairs. The equality realizer receives two suspended branches. *)
From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Realizers.
From Revive.FreshParam Require Import Soundness.
Import ListNotations.

Definition successor v := UPair UTru v.
Fixpoint number (n : nat) : uv :=
  match n with O => UPair UFls UFls | S i => successor (number i) end.

Definition call4 f a b c d := UApp (UApp (UApp (UApp f a) b) c) d.
Definition v (x : nat) := var_uv x.

(* After opening a and b, the variables are respectively b's predecessor,
   its tag, a's predecessor, its tag, the two branches, b, a, and self. *)
Definition equal_body :=
  ULam (ULam (ULam (ULam
    (URecProd (v 3) (URecProd (v 4)
      (URecB (v 3)
        (URecB (v 1) (call4 (UForce (v 8)) (v 2) (v 0) (v 5) (v 4)) (UForce (v 4)))
        (URecB (v 1) (UForce (v 4)) (UForce (v 5))))))))).
Definition equal_names := UForce (UThunk (UFix equal_body)).
Definition choose a b y n := call4 equal_names a b y n.
Definition branch a b (M N : uc) := choose a b (UThunk M) (UThunk N).

Lemma num_subst n σ : subst_uv σ (number n) = number n.
Proof. induction n; cbn [number successor subst_uv]; rewrite ?IHn; reflexivity. Qed.
Lemma branch_subst a b M N σ :
  subst_uc σ (branch a b M N) = branch (subst_uv σ a) (subst_uv σ b) (subst_uc σ M) (subst_uc σ N).
Proof. reflexivity. Qed.

Lemma steps_force M : UForce (UThunk M) ⤳* M.
Proof. econstructor; [constructor|constructor]. Qed.

Lemma usub_step σ M N : M ⤳ N -> subst_uc σ M ⤳ subst_uc σ N.
Proof.
  induction 1; cbn; try solve [constructor; assumption | constructor].
  all: first [rewrite sub1, <-usubst1_up | rewrite sub2, <-usubst2_up]; constructor.
Qed.
Lemma usub_steps σ M N : M ⤳* N -> subst_uc σ M ⤳* subst_uc σ N.
Proof. induction 1; [constructor|econstructor; [apply usub_step; eassumption|assumption]]. Qed.

Lemma choose_unfold :
  choose (UPair (v 0) (v 1)) (UPair (v 2) (v 3)) (v 4) (v 5) ⤳*
   URecB (v 0) (URecB (v 2) (choose (v 1) (v 3) (v 4) (v 5)) (UForce (v 5)))
               (URecB (v 2) (UForce (v 5)) (UForce (v 4))).
Proof.
  eapply USt_step; [apply US_App,US_App,US_App,US_App,US_Force|].
  eapply USt_step; [apply US_App,US_App,US_App,US_App,US_Fix|].
  eapply USt_step; [apply US_App,US_App,US_App,US_Beta|].
  eapply USt_step; [apply US_App,US_App,US_Beta|].
  eapply USt_step; [apply US_App,US_Beta|].
  eapply USt_step; [apply US_Beta|].
  eapply USt_step; [apply US_RecProd|].
  eapply USt_step; [apply US_RecProd|].
  vm_compute. apply USt_refl.
Qed.

Lemma branch_unfold i a j b M N :
  branch (UPair i a) (UPair j b) M N ⤳*
    URecB i (URecB j (branch a b M N) (UForce (UThunk N)))
            (URecB j (UForce (UThunk N)) (UForce (UThunk M))).
Proof.
  exact (usub_steps (scons i (scons a (scons j (scons b
      (scons (UThunk M) (scons (UThunk N) var_uv)))))) _ _ choose_unfold).
Qed.

Lemma branch_numbers n m M N : branch (number n) (number m) M N ⤳* if Nat.eqb n m then M else N.
Proof.
  revert m. induction n as [|n IH]; intros [|m]; cbn [number successor Nat.eqb].
  all: eapply usteps_trans; [apply branch_unfold|].
  all: eapply USt_step; [first [apply US_RecF|apply US_RecT]|].
  all: eapply USt_step; [first [apply US_RecF|apply US_RecT]|].
  all: try apply steps_force. apply IH.
Qed.
