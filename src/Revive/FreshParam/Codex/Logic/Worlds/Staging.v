(* Complete tests contain fresh type applications, which allocate before
   evaluating their operator. Stage these allocations from the outside in.
   What remains is an ordinary evaluation spine in the extended heap. This
   makes the order of allocation explicit in operational β and η laws. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Testing.
Import ListNotations.

Definition strict k := match k with fresh_instance _ => False | _ => True end.

Fixpoint prepare L (s : stack) : list vty * stack :=
  match s with
  | [] => (L,[])
  | k :: t =>
    let '(K,r) := prepare L t in
    match k with
    | fresh_instance A => (K ++ [A],value_instance A :: argument (VName (length K)) :: r)
    | _ => (K,k::r)
    end
  end.

Lemma strict_step s : Forall strict s -> forall L M K N, step L M K N ->
  step L (execute s M) K (execute s N).
Proof. induction 1; intros; cbn; [assumption |]. apply IHForall. destruct x; cbn in *; contradiction || constructor; assumption. Qed.
Lemma strict_steps s L M K N : Forall strict s -> steps L M K N ->
  steps L (execute s M) K (execute s N).
Proof. intros Hs; induction 1; eauto using steps,strict_step. Qed.
Lemma steps_join L M K N J Q : steps L M K N -> steps K N J Q -> steps L M J Q.
Proof. induction 1; eauto using steps. Qed.

Lemma staging L s : forall K t, prepare L s = (K,t) ->
  Forall strict t /\ length L <= length K /\ forall M, steps L (execute s M) K (execute t M).
Proof.
  induction s as [|k s IH]; intros K t H; cbn in H.
  - injection H as <- <-. repeat split; constructor.
  - destruct (prepare L s) as [J r] eqn:F. destruct (IH J r eq_refl) as (Hr & Hlen & Hrt).
    destruct k; injection H as <- <-; cbn; try (split; [constructor; [exact I|exact Hr]|]; auto; fail).
    split; [constructor; [exact I|constructor; [exact I|exact Hr]]|].
    split; [rewrite length_app; cbn; lia|]. intros M. eapply steps_join; [apply Hrt|].
    apply strict_steps; [exact Hr|]. eapply St_step; [apply S_New|].
    unfold vsubst1. asimpl. constructor.
Qed.

Lemma support_v_grows L K v : length L <= length K -> supported_v L v -> supported_v K v.
Proof. intros H Hs f Hf. apply Hs. intros i Hi. apply Hf. lia. Qed.
Lemma support_c_grows L K m : length L <= length K -> supported_c L m -> supported_c K m.
Proof. intros H Hs f Hf. apply Hs. intros i Hi. apply Hf. lia. Qed.
Lemma support_stack_grows L K s : length L <= length K -> supported_stack L s -> supported_stack K s.
Proof.
  intros Hlen Hs. eapply Forall_impl; [|exact Hs]. intros k H. destruct k; cbn in *; eauto using support_v_grows.
Qed.
Lemma staged_support L s : supported_stack L s -> forall K t,
  prepare L s = (K,t) -> supported_stack K t.
Proof.
  induction 1 as [|k s Hk Hs IH]; intros K t Eq; cbn in Eq.
  - injection Eq as <- <-. constructor.
  - destruct (prepare L s) as [J r] eqn:F. specialize (IH _ _ eq_refl).
    destruct (staging _ _ _ _ F) as [_ [Hlen _]].
    destruct k; injection Eq as <- <-; constructor; cbn in *; try exact I; try assumption; try (eapply support_v_grows; eassumption).
    constructor.
    + intros f Hf. cbn. f_equal. apply Hf. rewrite length_app; cbn; lia.
    + eapply support_stack_grows; [|exact IH]. rewrite length_app; cbn; lia.
Qed.

Lemma atoms_perform f k m : (match k with argument v => atomsV f v = v | _ => True end) ->
  atomsC f (perform k m) = perform k (atomsC f m).
Proof. destruct k; cbn; intros; try congruence. rewrite (proj2 (atoms_ren f)); reflexivity. Qed.
Lemma support_execute L s m : supported_stack L s -> supported_c L m -> supported_c L (execute s m).
Proof.
  intro HS. revert m. induction HS as [|k s Hk Hs IH]; intros m Hm; [exact Hm|].
  cbn. apply IH. intros f Hf. rewrite atoms_perform, Hm; [reflexivity|exact Hf|].
  destruct k; cbn in *; auto.
Qed.

Lemma observe_prefix L M K N : steps L M K N -> observe L K M N.
Proof.
  intros HS o; split; intros [J Hr].
  - destruct (to_path _ _ _ _ HS) as [i Hi]. destruct (to_path _ _ _ _ Hr) as [j Hj].
    destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hj ltac:(destruct o; constructor)) as [k [_ Hk]].
    exists J. eapply from_path; eassumption.
  - exists J. eapply steps_join; eassumption.
Qed.

Lemma garbage L K M : length L <= length K -> supported_c L M -> observe L K M M.
Proof.
  intros Hlen Hm. set (f := continue_names (length L) (length K) id).
  assert (Hfix : fixes L f).
  { intros i Hi. unfold f, continue_names. apply Nat.ltb_lt in Hi. now rewrite Hi. }
  rewrite <- (Hm f Hfix) at 2. apply replay_observations; [|apply continue_future].
  unfold f. apply continue_injective.
  - intros i Hi. change (i < length K). lia.
  - intros i j _ _ Hij. exact Hij.
Qed.

Definition tested_equal L M N := forall s, supported_stack L s -> observe L L (execute s M) (execute s N).

Lemma tested_expand L M N : (forall J, steps J M J N) -> tested_equal L M N.
Proof.
  intros H s Hs. destruct (prepare L s) as [K t] eqn:F.
  destruct (staging _ _ _ _ F) as (Ht & Hlen & Hst).
  eapply obs_trans; [apply observe_prefix, Hst|].
  eapply obs_trans; [apply observe_prefix, strict_steps; [exact Ht|apply H]|].
  apply obs_sym,observe_prefix, Hst.
Qed.

(* A fresh administrative prefix may allocate a private cell. *)
Lemma tested_private L M N : supported_c L N ->
  (forall J, exists K, length J <= length K /\ steps J M K N) -> tested_equal L M N.
Proof.
  intros HN H s Hs. destruct (prepare L s) as [J t] eqn:F.
  destruct (staging _ _ _ _ F) as (Ht & Hlen & Hst).
  destruct (H J) as (K & HK & HM).
  eapply obs_trans; [apply observe_prefix, Hst|].
  eapply obs_trans; [apply observe_prefix,strict_steps; [exact Ht|exact HM]|].
  eapply obs_trans; [apply obs_sym,garbage; [exact HK |]|apply obs_sym, observe_prefix, Hst].
  apply support_execute; [eapply staged_support; eassumption|]. eapply support_c_grows; eassumption.
Qed.

(* Irrespective of head termination, all eliminated computations that have
   the same supported observations belong to exactly the same closed PER. *)
Theorem closed_left L K P Q R M N N' :
  closed L K P Q R -> P M M -> Q N' N' -> R N N' -> tested_equal L M N -> R M N'.
Proof.
  intros HC HM HN HR He. apply HC; try assumption. intros s t Hs Ht [_ [_ Hst]].
  eapply obs_trans; [apply He,Hs | exact (Hst _ _ HR)].
Qed.
Theorem closed_replace L K P Q R M M' N N' :
  closed L K P Q R -> P M M -> Q M' M' -> R N N' ->
  tested_equal L M N -> tested_equal K M' N' -> R M M'.
Proof.
  intros HC HM HM' HR Hl Hr. apply HC; try assumption. intros s t Hs Ht [_ [_ Hst]].
  eapply obs_trans; [apply Hl,Hs|]. eapply obs_trans; [exact (Hst _ _ HR)|apply obs_sym,Hr,Ht].
Qed.

Print Assumptions tested_private.
