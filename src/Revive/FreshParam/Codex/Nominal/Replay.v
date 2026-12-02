(* A copied middle run can start with a different heap of private names.
   A name embedding renumbers its old names injectively and sends its stream
   of future allocations to the other run's stream, in order. The small-step
   semantics then admits exact forward and backward simulation. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
Import ListNotations.

Fixpoint atomsV (f : nat -> nat) V :=
  match V with
  | var_vl i => var_vl i | VTru => VTru | VFls => VFls
  | VPair v w => VPair (atomsV f v) (atomsV f w)
  | VThunk m => VThunk (atomsC f m)
  | VInj t v => VInj (atomsV f t) (atomsV f v)
  | VName n => VName (f n)
  end
with atomsC (f : nat -> nat) M :=
  match M with
  | Force v => Force (atomsV f v) | Lam A m => Lam A (atomsC f m)
  | App m v => App (atomsC f m) (atomsV f v)
  | TLamV m => TLamV (atomsC f m) | TAppV m A => TAppV (atomsC f m) A
  | TLamC m => TLamC (atomsC f m) | TAppC m A => TAppC (atomsC f m) A
  | RecB v m n => RecB (atomsV f v) (atomsC f m) (atomsC f n)
  | RecProd v m => RecProd (atomsV f v) (atomsC f m)
  | Halt v => Halt (atomsV f v) | Err => Err | Fix B m => Fix B (atomsC f m)
  | New A m => New A (atomsC f m)
  | RecOSum t v m n => RecOSum (atomsV f t) (atomsV f v) (atomsC f m) (atomsC f n)
  end.
Scheme vl_atoms_ind := Induction for vl Sort Prop with cm_atoms_ind := Induction for cm Sort Prop.
Combined Scheme atom_ind from vl_atoms_ind, cm_atoms_ind.

Lemma atoms_ren f :
  (forall v a b c, atomsV f (ren_vl a b c v) = ren_vl a b c (atomsV f v)) /\
  (forall m a b c, atomsC f (ren_cm a b c m) = ren_cm a b c (atomsC f m)).
Proof. apply atom_ind; cbn; intros; f_equal; auto. Qed.

Definition sub_names f (s t : nat -> vl) := forall i, atomsV f (s i) = t i.
Lemma sub_names_vl f s t : sub_names f s t -> sub_names f (up_vl_vl s) (up_vl_vl t).
Proof. intros H [|i]; [reflexivity|]. unfold up_vl_vl,funcomp; cbn. rewrite (proj1 (atoms_ren f)), H. reflexivity. Qed.
Lemma sub_names_vty f s t : sub_names f s t -> sub_names f (up_vty_vl s) (up_vty_vl t).
Proof. intros H i. unfold up_vty_vl,funcomp; cbn. rewrite (proj1 (atoms_ren f)), H. reflexivity. Qed.
Lemma sub_names_cty f s t : sub_names f s t -> sub_names f (up_cty_vl s) (up_cty_vl t).
Proof. intros H i. unfold up_cty_vl,funcomp; cbn. rewrite (proj1 (atoms_ren f)), H. reflexivity. Qed.
Lemma atoms_sub f :
  (forall v a b s t, sub_names f s t -> atomsV f (subst_vl a b s v) = subst_vl a b t (atomsV f v)) /\
  (forall m a b s t, sub_names f s t -> atomsC f (subst_cm a b s m) = subst_cm a b t (atomsC f m)).
Proof. apply atom_ind; cbn; intros; f_equal; eauto using sub_names_vl, sub_names_vty, sub_names_cty. Qed.
Lemma atoms_vsubst1 f m v : atomsC f (vsubst1 m v) = vsubst1 (atomsC f m) (atomsV f v).
Proof. apply (proj2 (atoms_sub f)); intros [|i]; reflexivity. Qed.
Lemma atoms_vsubst2 f m v w : atomsC f (vsubst2 m v w) = vsubst2 (atomsC f m) (atomsV f v) (atomsV f w).
Proof. apply (proj2 (atoms_sub f)); intros [|[|i]]; reflexivity. Qed.
Lemma atoms_tsubstV f m A : atomsC f (tsubstV m A) = tsubstV (atomsC f m) A.
Proof. apply (proj2 (atoms_sub f)); intro i; reflexivity. Qed.
Lemma atoms_tsubstC f m B : atomsC f (tsubstC m B) = tsubstC (atomsC f m) B.
Proof. apply (proj2 (atoms_sub f)); intro i; reflexivity. Qed.

Definition injective (f : nat -> nat) := forall i j, f i = f j -> i = j.
Definition future (f : nat -> nat) (L K : list vty) := forall j, f (length L + j) = length K + j.
Lemma current_name f L K : future f L K -> f (length L) = length K.
Proof. intros H. specialize (H 0). now rewrite !Nat.add_0_r in H. Qed.
Lemma future_push f L K A : future f L K -> future f (L++[A]) (K++[A]).
Proof. intros H j. rewrite !app_length. cbn. replace (length L + 1 + j) with (length L + S j) by lia.
  rewrite H. lia. Qed.

Theorem replay_step f L M L' M' : ⟨L ∣ M⟩ ↦ ⟨L' ∣ M'⟩ -> injective f -> forall K,
  future f L K -> exists K', ⟨K ∣ atomsC f M⟩ ↦ ⟨K' ∣ atomsC f M'⟩ /\ future f L' K'.
Proof.
  induction 1; intros Hinj K Hfuture; cbn; rewrite ?atoms_vsubst1, ?atoms_vsubst2, ?atoms_tsubstV, ?atoms_tsubstC;
    try solve [exists K; split; [constructor; auto|assumption]].
  - exists (K ++ [A]); split; [|now apply future_push]. cbn. rewrite (current_name _ _ _ Hfuture). constructor.
  - destruct (IHstep Hinj K Hfuture) as (K' & Hs & Hk). exists K'; split; [apply S_App|]; assumption.
  - destruct (IHstep Hinj K Hfuture) as (K' & Hs & Hk). exists K'; split; [apply S_AppV|]; assumption.
  - destruct (IHstep Hinj K Hfuture) as (K' & Hs & Hk). exists K'; split; [apply S_AppC|]; assumption.
Qed.

(* Readiness depends only on constructor shape. In particular both outcomes
   of testing two case names give a reduction. This also covers open or
   ill-typed realizers, for which a progress assumption would be excessive. *)
Definition fun_redex M := match M with Lam _ _ | Err => true | _ => false end.
Definition tyV_redex M := match M with TLamV _ | Err => true | _ => false end.
Definition tyC_redex M := match M with TLamC _ | Err => true | _ => false end.
Fixpoint ready M :=
  match M with
  | Force v => match v with VThunk _ => true | _ => false end
  | App m _ => fun_redex m || ready m
  | TAppV m _ => tyV_redex m || ready m
  | TAppC m _ => tyC_redex m || ready m
  | RecB v _ _ => match v with VTru | VFls => true | _ => false end
  | RecProd v _ => match v with VPair _ _ => true | _ => false end
  | Fix _ _ | New _ _ => true
  | RecOSum (VName _) (VInj (VName _) _) _ _ => true
  | _ => false
  end%bool.
Lemma renaming_ready f M : ready (atomsC f M) = ready M.
Proof.
  induction M; cbn [ready atomsC]; try reflexivity;
    try solve [f_equal; [destruct M; reflexivity|assumption]];
    repeat match goal with v : vl |- context[match atomsV _ ?v with _ => _ end] => destruct v; cbn end; reflexivity.
Qed.
Lemma step_ready L M K N : ⟨L ∣ M⟩ ↦ ⟨K ∣ N⟩ -> ready M = true.
Proof. induction 1; cbn; try reflexivity; now apply Bool.orb_true_iff; right. Qed.
Lemma ready_step L M : ready M = true -> exists K N, ⟨L ∣ M⟩ ↦ ⟨K ∣ N⟩.
Proof.
  induction M; cbn [ready]; intros H; try discriminate;
    try solve [repeat eexists; constructor];
    try solve [destruct v; try discriminate; repeat eexists; constructor].
  - apply Bool.orb_true_iff in H as [H|H].
    + destruct M; try discriminate; repeat eexists; first [apply S_Beta|apply S_ErrApp].
    + destruct (IHM H) as (K & N & Hs). repeat eexists. apply S_App, Hs.
  - apply Bool.orb_true_iff in H as [H|H].
    + destruct M; try discriminate; repeat eexists; first [apply S_BetaV|apply S_ErrAppV].
    + destruct (IHM H) as (K & N & Hs). repeat eexists. apply S_AppV, Hs.
  - apply Bool.orb_true_iff in H as [H|H].
    + destruct M; try discriminate; repeat eexists; first [apply S_BetaC|apply S_ErrAppC].
    + destruct (IHM H) as (K & N & Hs). repeat eexists. apply S_AppC, Hs.
  - destruct v; try discriminate. destruct v0; try discriminate. destruct v0_1; try discriminate.
    destruct (Nat.eq_dec n n0) as [->|Hneq]; repeat eexists; [apply S_Match|apply S_NoMatch,Hneq].
Qed.

Theorem reflect_step f L K M K' N : injective f -> future f L K ->
  ⟨K ∣ atomsC f M⟩ ↦ ⟨K' ∣ N⟩ ->
  exists L' M', ⟨L ∣ M⟩ ↦ ⟨L' ∣ M'⟩ /\ atomsC f M' = N /\ future f L' K'.
Proof.
  intros Hinj Hf Hs. pose proof (step_ready _ _ _ _ Hs) as Hr. rewrite renaming_ready in Hr.
  destruct (ready_step L M Hr) as (L' & M' & Hs').
  destruct (replay_step _ _ _ _ _ Hs' Hinj _ Hf) as (K'' & Hs'' & Hf').
  destruct (step_det _ _ _ _ Hs'' _ _ Hs) as [Ek Em]. subst K''. exists L', M'; auto.
Qed.

Lemma replay_steps f L M L' M' : ⟨L ∣ M⟩ ↦* ⟨L' ∣ M'⟩ -> injective f -> forall K,
  future f L K -> exists K', ⟨K ∣ atomsC f M⟩ ↦* ⟨K' ∣ atomsC f M'⟩ /\ future f L' K'.
Proof.
  induction 1; intros Hinj K Hf.
  - exists K; split; [constructor|assumption].
  - destruct (replay_step _ _ _ _ _ H Hinj K Hf) as (K' & Hstep & Hf').
    destruct (IHsteps Hinj K' Hf') as (K'' & Hsteps & Hf''). exists K''; split; [econstructor;eassumption|assumption].
Qed.
Lemma reflect_steps f K N K' N' : ⟨K ∣ N⟩ ↦* ⟨K' ∣ N'⟩ -> injective f -> forall L M,
  future f L K -> N = atomsC f M -> exists L' M',
    ⟨L ∣ M⟩ ↦* ⟨L' ∣ M'⟩ /\ N' = atomsC f M' /\ future f L' K'.
Proof.
  induction 1; intros Hinj L Q Hf ->.
  - exists L, Q; auto using St_refl.
  - destruct (reflect_step _ _ _ _ _ _ Hinj Hf H) as (L' & Q' & Hstep & E & Hf').
    destruct (IHsteps Hinj L' Q' Hf' (eq_sym E)) as (L'' & Q'' & Hsteps & E' & Hf'').
    exists L'', Q''; split; [econstructor;eassumption|auto].
Qed.

Inductive observed := yes | no | error.
Definition observation o := match o with yes => Halt VTru | no => Halt VFls | error => Err end.
Definition reaches L M o := exists L', ⟨L ∣ M⟩ ↦* ⟨L' ∣ observation o⟩.
Definition agree_observations L M K N := forall o, reaches L M o <-> reaches K N o.
Lemma atoms_observation f o : atomsC f (observation o) = observation o.
Proof. destruct o; reflexivity. Qed.
Lemma observation_reflects f o M : observation o = atomsC f M -> M = observation o.
Proof. destruct o, M; cbn; try discriminate; try reflexivity; destruct v; discriminate || reflexivity. Qed.
Theorem replay_observations f L K M : injective f -> future f L K ->
  agree_observations L M K (atomsC f M).
Proof.
  intros Hinj Hf o. split; intros (S & Hsteps).
  - destruct (replay_steps _ _ _ _ _ Hsteps Hinj K Hf) as (T & H & _).
    exists T. now rewrite atoms_observation in H.
  - destruct (reflect_steps _ _ _ _ _ Hsteps Hinj L M Hf eq_refl) as (T & Q & H & E & _).
    exists T. now rewrite (observation_reflects _ _ _ E) in H.
Qed.

(* Both copies of a middle computation arise from the same supported test.
   Each may carry its own unreachable garbage. This composition principle
   includes arbitrary allocating, recursive target computations. *)
Theorem splice_observations K M f g K1 K2 L P S Q :
  injective f -> future f K K1 -> injective g -> future g K K2 ->
  agree_observations L P K1 (atomsC f M) ->
  agree_observations K2 (atomsC g M) S Q -> agree_observations L P S Q.
Proof.
  intros Hf HF Hg HG HP HQ o. rewrite (HP o), <-(replay_observations f K K1 M Hf HF o),
    (replay_observations g K K2 M Hg HG o), (HQ o). reflexivity.
Qed.

(* Any injection on the old finite heap which lands inside the new finite
   heap has a canonical extension to the two streams of future names. *)
Definition continue_names (a b : nat) (h : nat -> nat) i := if i <? a then h i else b + (i - a).
Lemma continue_injective a b h : (forall i, i < a -> h i < b) ->
  (forall i j, i < a -> j < a -> h i = h j -> i = j) -> injective (continue_names a b h).
Proof.
  intros Hbound Hinj i j. unfold continue_names.
  destruct (i <? a) eqn:Hi, (j <? a) eqn:Hj;
    apply Nat.ltb_lt in Hi || apply Nat.ltb_ge in Hi;
    apply Nat.ltb_lt in Hj || apply Nat.ltb_ge in Hj; intro E.
  - now apply Hinj.
  - specialize (Hbound i Hi). lia.
  - specialize (Hbound j Hj). lia.
  - lia.
Qed.
Lemma continue_future L K h : future (continue_names (length L) (length K) h) L K.
Proof. intros i. unfold continue_names. destruct (_ <? _) eqn:E; [apply Nat.ltb_lt in E|]; lia. Qed.

Print Assumptions splice_observations.
