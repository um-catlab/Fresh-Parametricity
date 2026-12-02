(* The control for an open first-order hole retains its free data in an
   unused tuple. Typing of that tuple certifies that both computations receive
   the same closed data even after capture, substitution and duplication. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Logic Require Import Marked FirstOrder.
Import ListNotations.

Fixpoint env_shape (ds : list data) : data :=
  match ds with [] => Boolean | d :: rest => Product d (env_shape rest) end.
Fixpoint env_tuple (ds : list data) (g : nat -> vl) : vl :=
  match ds with [] => VTru | _ :: rest => VPair (g 0) (env_tuple rest (fun i => g (S i))) end.
Definition open_control inputs ds :=
  App (Lam (dtype (env_shape inputs)) (control ds)) (env_tuple inputs var_vl).

Lemma env_tuple_sub inputs g tv tc h :
  subst_vl tv tc h (env_tuple inputs g) =
  env_tuple inputs (fun i => subst_vl tv tc h (g i)).
Proof. revert g; induction inputs; intros; cbn; [reflexivity | now rewrite IHinputs]. Qed.

Lemma tuple_typed inputs S Γ g :
  (forall i d, nth_error inputs i = Some d -> FPL ∣ S ∣ Γ ⊢v g i : dtype d) ->
  FPL ∣ S ∣ Γ ⊢v env_tuple inputs g : dtype (env_shape inputs).
Proof.
  revert g. induction inputs; cbn; intros; constructor.
  - exact (H 0 a eq_refl).
  - apply IHinputs; intros i d E. exact (H (Datatypes.S i) d E).
Qed.

Lemma open_control_typed inputs ds :
  FPL ∣ [] ∣ map dtype inputs ⊢c open_control inputs ds : iface ds.
Proof.
  unfold open_control. econstructor; [constructor; [exact I | apply control_typed] |].
  apply tuple_typed; intros i d H. constructor. now rewrite nth_error_map, H.
Qed.

Lemma tuple_projects inputs S gm :
  FPL ∣ S ∣ [] ⊢v env_tuple inputs gm : dtype (env_shape inputs) ->
  forall i d, nth_error inputs i = Some d -> FPL ∣ S ∣ [] ⊢v gm i : dtype d.
Proof.
  revert gm. induction inputs as [|a ds IH]; intros gm H [|i] d Hd; cbn in Hd; try discriminate;
  cbn in H; inversion H; subst.
  - injection Hd as <-; assumption.
  - eapply (IH (fun n => gm (Datatypes.S n))); eassumption.
Qed.

Lemma open_control_inputs inputs ds L R tv tc gm g h S B :
  (forall i, markV (open_control inputs ds) L R (gm i) (g i) (h i)) ->
  FPL ∣ S ∣ [] ⊢c subst_cm tv tc gm (open_control inputs ds) : B ->
  B = iface ds /\ closes_data inputs g h.
Proof.
  intros Hag HT. unfold open_control in HT. cbn [subst_cm] in HT.
  rewrite control_sub, dtype_sub, env_tuple_sub in HT.
  inversion HT; subst. match goal with Hl : _ ∣ _ ∣ _ ⊢c Lam _ _ : _ |- _ => inversion Hl; subst end.
  split; [eapply control_unique; eassumption |]. intros i d Ei.
  match goal with Hv : _ ∣ _ ∣ [] ⊢v env_tuple _ _ : _ |- _ =>
    pose proof (tuple_projects _ _ _ Hv i d Ei) as Hx
  end.
  cbn in Hx. destruct (data_exact _ _ _ _ _ _ _ _ Hx (Hag i)) as [Hd [Ex Ey]].
  rewrite <- Ex, <- Ey. auto.
Qed.

Theorem data_context inputs ds P Q :
  FPL ∣ [] ∣ map dtype inputs ⊢c P : iface ds ->
  FPL ∣ [] ∣ map dtype inputs ⊢c Q : iface ds ->
  (forall vs, arguments ds vs -> forall tv tc g tv' tc' g' S o, closes_data inputs g g' ->
    ground_outcome S (apps (subst_cm tv tc g P) vs) o <->
    ground_outcome S (apps (subst_cm tv' tc' g' Q) vs) o) ->
  map dtype inputs ⊢FPL P ≅ Q : iface ds.
Proof.
  apply (first_order_marked_context _ inputs _ (open_control inputs ds));
    [apply open_control_typed | apply open_control_inputs].
Qed.

Print Assumptions data_context.

Lemma reduce_var d S k tv tc g M : datum d (g k) ->
  steps S (subst_cm tv tc g (Wvar k (dtype d) M)) S (subst_cm tv tc g M).
Proof.
  intro Hd. unfold Wvar. eapply steps_append.
  - eapply reduce_data; [exact Hd | reflexivity].
  - rewrite renSubst_cm. erewrite ext_cm; [constructor | reflexivity | reflexivity |].
    intros n. unfold funcomp, swap0. destruct (Nat.eqb n k) eqn:E; [apply PeanoNat.Nat.eqb_eq in E; subst |]; reflexivity.
Qed.

Lemma reduce_env inputs k tv tc g S M :
  (forall i d, nth_error inputs i = Some d -> datum d (g (k + i))) ->
  steps S (subst_cm tv tc g (Wvars k (map dtype inputs) M)) S (subst_cm tv tc g M).
Proof.
  revert k M. induction inputs as [|d rest IH]; cbn [map Wvars]; intros k M H.
  - constructor.
  - eapply steps_append; [apply IH | apply reduce_var].
    + intros i a Ei. rewrite PeanoNat.Nat.add_succ_comm. apply (H (Datatypes.S i) a Ei).
    + rewrite <- (PeanoNat.Nat.add_0_r k). apply (H 0 d eq_refl).
Qed.
