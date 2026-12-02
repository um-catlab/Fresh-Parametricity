(* A heap-indexed stack guard at a single Church interface. The same
   wrapped native import which defeats fix-continuous relations satisfies
   the Church clause when answer relations must be closed under stacks. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
Import ListNotations.

Inductive frame := argument (v:vl) | value_type (A:vty) | comp_type (B:cty).
Definition frame_apply e m := match e with argument v => App m v | value_type A => TAppV m A | comp_type B => TAppC m B end.
Fixpoint apply_stack (k:list frame) m :=
  match k with [] => m | e::k => apply_stack k (frame_apply e m) end.
Lemma stack_step k s m t n : step s m t n -> step s (apply_stack k m) t (apply_stack k n).
Proof. revert m n. induction k; intros m n S; [exact S|apply IHk; destruct a; constructor; exact S]. Qed.
Lemma stack_steps k s m t n : steps s m t n -> steps s (apply_stack k m) t (apply_stack k n).
Proof. induction 1; [constructor|econstructor; [apply stack_step|]; eassumption]. Qed.

Lemma head_prefix s m t n : steps s m t n -> forall o, reached s m o <-> reached t n o.
Proof.
  intros E o. split.
  - intros (u & T). destruct (to_path _ _ _ _ E) as (i & I), (to_path _ _ _ _ T) as (j & J).
    assert (terminal (final o)) by (destruct o as [[|]|]; constructor).
    destruct (path_terminal_prefix _ _ _ _ _ I _ _ _ J H) as (l & _ & L). exists u. apply from_path in L; exact L.
  - intros (u & T). exists u. destruct (to_path _ _ _ _ E) as (i & I), (to_path _ _ _ _ T) as (j & J). exact (from_path _ _ _ _ _ (path_cat _ _ _ _ _ _ _ _ I J)).
Qed.

Definition future s t := exists suffix : list vty, t=s++suffix.
Definition computation_family := list vty -> cm -> cm -> Prop.
Definition stable (R : computation_family) s k k' := forall t, future s t -> forall m n,
  R t m n -> forall o, reached t (apply_stack k m) o <-> reached t (apply_stack k' n) o.
Definition biorthogonal (R : computation_family) s m n := forall k k', stable R s k k' ->
  forall o, reached s (apply_stack k m) o <-> reached s (apply_stack k' n) o.
Definition stack_closed (R : computation_family) := forall s m n, biorthogonal R s m n -> R s m n.

Lemma close_fresh (R : computation_family) s a m n m' n' :
  stack_closed R -> steps s m (s++[a]) m' -> steps s n (s++[a]) n' ->
  R (s++[a]) m' n' -> R s m n.
Proof.
  intros closed L D E. apply closed. intros k k' S o.
  rewrite (head_prefix _ _ _ _ (stack_steps k _ _ _ _ L) o),
          (head_prefix _ _ _ _ (stack_steps k' _ _ _ _ D) o).
  exact (S _ (ex_intro _ [a] eq_refl) _ _ E o).
Qed.

(* The same import and wrapper used by the restricted archival G audit.
   Here the Church answer variable ranges over stack-closed families. *)
Definition wrapped_name := subst_cm (fun _=>token) (fun _=>TObs)
  (scons (VThunk (newF TBool)) var_vl) (Wc (FTy (var_vty 0)) (Force (var_vl 0))).
Definition invoke m B k := App (TAppC m B) k.
Definition apply_callback k v := App (Force k) v.

Lemma wrapped_prefix s B k : steps s (invoke wrapped_name B k)
  (s++[TBool]) (apply_callback k (VName (length s))).
Proof.
  unfold invoke,wrapped_name,apply_callback. cbn.
  repeat (eapply St_step; [solve [repeat econstructor; try (intros ?; discriminate)] | cbn]).
  asimpl. apply St_refl.
Qed.

Definition name_at s v w := exists i, nth_error s i=Some TBool /\ v=VName i /\ w=VName i.
Definition church_names s p q := forall B C (R : computation_family),
  stack_closed R -> forall k k', (forall t, future s t -> forall v w,
    name_at t v w -> R t (apply_callback k v) (apply_callback k' w)) ->
  R s (invoke p B k) (invoke q C k').

Theorem fresh_stack_good s : church_names s wrapped_name wrapped_name.
Proof.
  intros B C R closed k k' K.
  eapply close_fresh; [exact closed|apply wrapped_prefix|apply wrapped_prefix|].
  apply K; [exists [TBool]; reflexivity|].
  exists (length s). split; [rewrite nth_error_app2, PeanoNat.Nat.sub_diag; reflexivity|auto].
Qed.
Print Assumptions fresh_stack_good.

Definition nonlinear_family : computation_family := fun s m n =>
  forall o, reached s (once m) o <-> reached s (twice n) o.
Lemma nonlinear_preserves_limits s : chain_closed s (nonlinear_family s).
Proof.
  intros xs ys x y L R E o.
  rewrite (L once once_compatible o), (R twice twice_compatible o).
  split; intros [i H]; exists i; apply (E i o), H.
Qed.

Definition direct := New TBool (ret token (var_vl 0)).
Lemma single_return s i : steps s (once (ret token (VName i))) s (Halt VTru).
Proof. unfold once,bind,check_same,ret,token. run. Qed.
Lemma double_return s i : steps s (twice (ret token (VName i))) s (Halt VTru).
Proof. unfold twice,bind,check_same,ret,token. run. Qed.
Lemma returned_pair s i : nonlinear_family s (ret token (VName i)) (ret token (VName i)).
Proof.
  intro o. rewrite (head_prefix _ _ _ _ (single_return s i) o),
    (head_prefix _ _ _ _ (double_return s i) o). reflexivity.
Qed.

Theorem nonlinear_is_not_stack_closed : ~ stack_closed nonlinear_family.
Proof.
  intros closed.
  assert (E : nonlinear_family [] direct direct).
  { eapply (close_fresh _ [] TBool direct direct _ _ closed).
    - eapply St_step; [apply S_New|apply St_refl].
    - eapply St_step; [apply S_New|apply St_refl].
    - apply returned_pair. }
  assert (once_true : halts (once direct) VTru) by (eexists; unfold once,direct; run).
  assert (twice_false : halts (twice direct) VFls) by (eexists; unfold twice,direct; run).
  discriminate (halts_det _ _ _ (proj1 (E (boolean true)) once_true) twice_false).
Qed.
Print Assumptions nonlinear_is_not_stack_closed.
