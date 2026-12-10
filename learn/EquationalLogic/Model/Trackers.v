From Stdlib Require Import Lia.
Require Import core unscoped Syntax Untyped.
From Language Require Import Scoping Erasure OpSem ClosedReturns Subst.

(* Trackers: erase, then close. eraseCl V σ = er(V)[σ], and the lemmas
   that compute with it. Nothing here mentions a type denotation. *)


(* Under a binder, the new variable stays at 0 and the old indices shift. *)
Local Lemma up_in_bounds n k (r : nat -> nat) :
  (forall i, i < n -> r i < k) ->
  forall i, i < S n -> upRen_uvl_uvl r i < S k.
Proof.
  intros H [|i] Hi.
  - change (0 < S k). lia.
  - change (S (r i) < S k). specialize (H i ltac:(lia)). lia.
Qed.

Local Fixpoint scoped_ren_vl n v (H : scoped_vl n v) {struct H} :
  forall k r, (forall i, i < n -> r i < k) -> scoped_vl k (ren_uvl r v)
with scoped_ren_cm n m (H : scoped_cm n m) {struct H} :
  forall k r, (forall i, i < n -> r i < k) -> scoped_cm k (ren_ucm r m).
Proof.
  all: destruct H; intros depth r Hr; cbn; constructor;
    eauto using scoped_ren_vl, scoped_ren_cm, up_in_bounds.
Qed.

Local Lemma lift_scoped n (s : nat -> uvl) :
  (forall i, scoped_vl n (s i)) -> forall i, scoped_vl (S n) (up_uvl_uvl s i).
Proof.
  intros H [|i]; cbn.
  - constructor. unfold var_zero. lia.
  - eapply scoped_ren_vl; [apply H |]. unfold shift. intros; lia.
Qed.

(* Substituting values scoped at depth k gives a term scoped at depth k. *)
Local Fixpoint scoped_sub_vl (v : uvl) :
  forall k s, (forall i, scoped_vl k (s i)) -> scoped_vl k (subst_uvl s v)
with scoped_sub_cm (m : ucm) :
  forall k s, (forall i, scoped_vl k (s i)) -> scoped_cm k (subst_ucm s m).
Proof.
  - destruct v; intros k s Hs; cbn; try apply Hs; constructor;
      eauto using scoped_sub_vl, scoped_sub_cm.
  - destruct m; intros k s Hs; cbn; constructor;
      eauto using scoped_sub_vl, scoped_sub_cm, lift_scoped.
Qed.

(* Erase, then close: eraseCl V σ = er(V)[σ]. These are the raw trackers;
   the typed denotations are den_vtm and den_ctm in Fundamental.v. *)
Definition eraseCl_vl' (V : vl) (σ : ClosingSub) : uvl :=
  subst_uvl (fun i => proj1_sig (σ i)) (erase_vl V).

Definition eraseCl_cm' (M : cm) (σ : ClosingSub) : ucm :=
  subst_ucm (fun i => proj1_sig (σ i)) (erase_cm M).

Definition eraseCl_vl (V : vl) (σ : ClosingSub) : ClosedVal :=
  exist _ (eraseCl_vl' V σ)
    (scoped_sub_vl (erase_vl V) 0 _ (fun i => proj2_sig (σ i))).

Definition eraseCl_cm (M : cm) (σ : ClosingSub) : ClosedComp :=
  exist _ (eraseCl_cm' M σ)
    (scoped_sub_cm (erase_cm M) 0 _ (fun i => proj2_sig (σ i))).

(* ---- Closing under binders -------------------------------------- *)

Lemma close_subst1 M (σ : ClosingSub) V :
  subst_ucm (scons (proj1_sig V) var_uvl)
    (subst_ucm (up_uvl_uvl (fun i => proj1_sig (σ i))) (erase_cm M)) =
  eraseCl_cm' M (scons V σ).
Proof.
  unfold eraseCl_cm'. apply compSubstSubst_ucm.
  intros [|i]; [reflexivity |].
  unfold funcomp, up_uvl_uvl; cbn. rewrite renSubst_uvl.
  apply idSubst_uvl. reflexivity.
Qed.

Lemma close_subst2 M (σ : ClosingSub) (V W : ClosedVal) :
  subst_ucm (scons (proj1_sig W) (scons (proj1_sig V) var_uvl))
    (subst_ucm (up_uvl_uvl (up_uvl_uvl (fun i => proj1_sig (σ i)))) (erase_cm M)) =
  eraseCl_cm' M (scons W (scons V σ)).
Proof.
  unfold eraseCl_cm'. apply compSubstSubst_ucm.
  intros [|[|i]]; try reflexivity.
  unfold funcomp, up_uvl_uvl; cbn. rewrite !renSubst_uvl.
  apply idSubst_uvl. reflexivity.
Qed.

(* ---- Erase-and-close on term formers ---------------------------- *)

Lemma eraseCl_vl_var n σ : eraseCl_vl (var_vl n) σ = σ n.
Proof. apply closed_val_ext. reflexivity. Qed.

Lemma eraseCl_vl_pair V W σ :
  eraseCl_vl (VPair V W) σ = closed_pair (eraseCl_vl V σ) (eraseCl_vl W σ).
Proof. apply closed_val_ext. reflexivity. Qed.

Lemma eraseCl_vl_inl V σ : eraseCl_vl (VInl V) σ = closed_inl (eraseCl_vl V σ).
Proof. apply closed_val_ext. reflexivity. Qed.

Lemma eraseCl_vl_inr V σ : eraseCl_vl (VInr V) σ = closed_inr (eraseCl_vl V σ).
Proof. apply closed_val_ext. reflexivity. Qed.

Lemma eraseCl_cm_force V σ :
  eraseCl_cm (Force V) σ = closed_force (eraseCl_vl V σ).
Proof. apply closed_comp_ext. reflexivity. Qed.

Lemma eraseCl_cm_app M V σ :
  eraseCl_cm (App M V) σ = closed_app (eraseCl_cm M σ) (eraseCl_vl V σ).
Proof. apply closed_comp_ext. reflexivity. Qed.


(* ---- Steps of closed trackers ----------------------------------- *)

Lemma den_lam_step A M σ V :
  step (UApp (eraseCl_cm' (Lam A M) σ) (proj1_sig V)) (eraseCl_cm' M (scons V σ)).
Proof. rewrite <- close_subst1. apply StepBeta. Qed.

Lemma den_bind_steps M N σ V :
  closed_returns (eraseCl_cm M σ) V ->
  steps (eraseCl_cm' (Bind M N) σ) (eraseCl_cm' N (scons V σ)).
Proof. rewrite <- close_subst1. apply bind_returns_steps. Qed.

Lemma den_recprod_step P M σ V W :
  eraseCl_vl P σ = closed_pair V W ->
  step (eraseCl_cm' (RecProd P M) σ) (eraseCl_cm' M (scons W (scons V σ))).
Proof.
  intro H. apply (f_equal (@proj1_sig _ closed_vl)) in H.
  change (eraseCl_vl' P σ = UPair (proj1_sig V) (proj1_sig W)) in H.
  change (eraseCl_cm' (RecProd P M) σ) with
    (URecProd (eraseCl_vl' P σ)
      (subst_ucm (up_uvl_uvl (up_uvl_uvl (fun i => proj1_sig (σ i)))) (erase_cm M))).
  rewrite H, <- close_subst2. apply StepSplit.
Qed.

Lemma den_case_inl_step P M N σ V :
  eraseCl_vl P σ = closed_inl V ->
  step (eraseCl_cm' (Case P M N) σ) (eraseCl_cm' M (scons V σ)).
Proof.
  intro H. apply (f_equal (@proj1_sig _ closed_vl)) in H.
  change (eraseCl_vl' P σ = UInl (proj1_sig V)) in H.
  change (eraseCl_cm' (Case P M N) σ) with
    (UCase (eraseCl_vl' P σ)
      (subst_ucm (up_uvl_uvl (fun i => proj1_sig (σ i))) (erase_cm M))
      (subst_ucm (up_uvl_uvl (fun i => proj1_sig (σ i))) (erase_cm N))).
  rewrite H, <- close_subst1. apply StepCaseInl.
Qed.

Lemma den_case_inr_step P M N σ W :
  eraseCl_vl P σ = closed_inr W ->
  step (eraseCl_cm' (Case P M N) σ) (eraseCl_cm' N (scons W σ)).
Proof.
  intro H. apply (f_equal (@proj1_sig _ closed_vl)) in H.
  change (eraseCl_vl' P σ = UInr (proj1_sig W)) in H.
  change (eraseCl_cm' (Case P M N) σ) with
    (UCase (eraseCl_vl' P σ)
      (subst_ucm (up_uvl_uvl (fun i => proj1_sig (σ i))) (erase_cm M))
      (subst_ucm (up_uvl_uvl (fun i => proj1_sig (σ i))) (erase_cm N))).
  rewrite H, <- close_subst1. apply StepCaseInr.
Qed.

(* ---- Erase-and-close commutes with the substitutions in the rules -- *)

Lemma eraseCl_cm_inst1 V M σ :
  eraseCl_cm (inst1 V M) σ = eraseCl_cm M (scons (eraseCl_vl V σ) σ).
Proof.
  apply closed_comp_ext.
  change (eraseCl_cm' (inst1 V M) σ = eraseCl_cm' M (scons (eraseCl_vl V σ) σ)).
  unfold eraseCl_cm', inst1.
  rewrite (proj2 erase_subst M var_vty (scons V var_vl) (scons (erase_vl V) var_uvl))
    by (intros [|i]; reflexivity).
  apply compSubstSubst_ucm. intros [|i]; reflexivity.
Qed.

Lemma eraseCl_cm_inst2 V W M σ :
  eraseCl_cm (inst2 V W M) σ
  = eraseCl_cm M (scons (eraseCl_vl W σ) (scons (eraseCl_vl V σ) σ)).
Proof.
  apply closed_comp_ext.
  change (eraseCl_cm' (inst2 V W M) σ
          = eraseCl_cm' M (scons (eraseCl_vl W σ) (scons (eraseCl_vl V σ) σ))).
  unfold eraseCl_cm', inst2.
  rewrite (proj2 erase_subst M var_vty (scons W (scons V var_vl))
             (scons (erase_vl W) (scons (erase_vl V) var_uvl)))
    by (intros [|[|i]]; reflexivity).
  apply compSubstSubst_ucm. intros [|[|i]]; reflexivity.
Qed.

(* Type substitution is invisible after erasure. *)
Lemma eraseCl_cm_instT A M σ :
  eraseCl_cm (instT A M) σ = eraseCl_cm (TAppV (TLamV M) A) σ.
Proof.
  apply closed_comp_ext.
  change (eraseCl_cm' (instT A M) σ = eraseCl_cm' M σ).
  unfold eraseCl_cm', instT.
  rewrite (proj2 erase_subst M (scons A var_vty) var_vl var_uvl) by (intro; reflexivity).
  rewrite (idSubst_ucm var_uvl (fun _ => eq_refl)). reflexivity.
Qed.

(* General forms: a renaming or substitution of the term becomes a
   change of closing substitution, given pointwise. *)
Lemma eraseCl_cm_ren M ξt ξv (σ τ : ClosingSub) :
  (forall i, σ (ξv i) = τ i) ->
  eraseCl_cm (ren_cm ξt ξv M) σ = eraseCl_cm M τ.
Proof.
  intro H. apply closed_comp_ext.
  change (eraseCl_cm' (ren_cm ξt ξv M) σ = eraseCl_cm' M τ).
  unfold eraseCl_cm'. rewrite (proj2 erase_ren).
  apply compRenSubst_ucm. intro i. exact (f_equal (@proj1_sig _ _) (H i)).
Qed.

Lemma eraseCl_cm_subst M θ τv (σ σ' : ClosingSub) :
  (forall i, eraseCl_vl (τv i) σ = σ' i) ->
  eraseCl_cm (subst_cm θ τv M) σ = eraseCl_cm M σ'.
Proof.
  intro H. apply closed_comp_ext.
  change (eraseCl_cm' (subst_cm θ τv M) σ = eraseCl_cm' M σ').
  unfold eraseCl_cm'.
  rewrite (proj2 erase_subst M θ τv (fun i => erase_vl (τv i))) by (intro; reflexivity).
  apply compSubstSubst_ucm. intro i. exact (f_equal (@proj1_sig _ _) (H i)).
Qed.

Lemma eraseCl_vl_ren V ξt ξv (σ τ : ClosingSub) :
  (forall i, σ (ξv i) = τ i) ->
  eraseCl_vl (ren_vl ξt ξv V) σ = eraseCl_vl V τ.
Proof.
  intro H. apply closed_val_ext.
  change (eraseCl_vl' (ren_vl ξt ξv V) σ = eraseCl_vl' V τ).
  unfold eraseCl_vl'. rewrite (proj1 erase_ren).
  apply compRenSubst_uvl. intro i. exact (f_equal (@proj1_sig _ _) (H i)).
Qed.

Lemma eraseCl_vl_subst V θ τv (σ σ' : ClosingSub) :
  (forall i, eraseCl_vl (τv i) σ = σ' i) ->
  eraseCl_vl (subst_vl θ τv V) σ = eraseCl_vl V σ'.
Proof.
  intro H. apply closed_val_ext.
  change (eraseCl_vl' (subst_vl θ τv V) σ = eraseCl_vl' V σ').
  unfold eraseCl_vl'.
  rewrite (proj1 erase_subst V θ τv (fun i => erase_vl (τv i))) by (intro; reflexivity).
  apply compSubstSubst_uvl. intro i. exact (f_equal (@proj1_sig _ _) (H i)).
Qed.

Lemma eraseCl_cm_wkV M V σ : eraseCl_cm (wkV M) (scons V σ) = eraseCl_cm M σ.
Proof. apply eraseCl_cm_ren. intro; reflexivity. Qed.

Lemma eraseCl_cm_wkT M σ : eraseCl_cm (wkT M) σ = eraseCl_cm M σ.
Proof. apply eraseCl_cm_ren. intro; reflexivity. Qed.

Lemma erase_cm_wkT M : erase_cm (wkT M) = erase_cm M.
Proof. unfold wkT. rewrite (proj2 erase_ren). apply rinstId'_ucm. Qed.

Lemma eraseCl_cm_pair_sub M a b σ :
  eraseCl_cm (subst_cm var_vty pair_sub M) (scons b (scons a σ))
  = eraseCl_cm M (scons (closed_pair a b) σ).
Proof. apply eraseCl_cm_subst. intros [|i]; apply closed_val_ext; reflexivity. Qed.

Lemma eraseCl_cm_inl_sub M a σ :
  eraseCl_cm (subst_cm var_vty (inj_sub VInl) M) (scons a σ)
  = eraseCl_cm M (scons (closed_inl a) σ).
Proof. apply eraseCl_cm_subst. intros [|i]; apply closed_val_ext; reflexivity. Qed.

Lemma eraseCl_cm_inr_sub M b σ :
  eraseCl_cm (subst_cm var_vty (inj_sub VInr) M) (scons b σ)
  = eraseCl_cm M (scons (closed_inr b) σ).
Proof. apply eraseCl_cm_subst. intros [|i]; apply closed_val_ext; reflexivity. Qed.
