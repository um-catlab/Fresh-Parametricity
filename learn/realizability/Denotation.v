From Stdlib Require Import List Lia.
Require Import core unscoped PER Scoping PCBPV UCBPV Erasure OpSem ClosedReturns.


Definition VRel : Type := ClosedVal -> ClosedVal -> Prop.
Definition CRel : Type := ClosedComp -> ClosedComp -> Prop.
Definition CtxRel : Type := ClosingSub -> ClosingSub -> Prop. 


Definition VPER : Type := PER ClosedVal.
Definition CPER : Type := PER ClosedComp.

Definition tyenv : Type := nat -> VPER.


(* 
  Notice how these are 'type' operations on relations
  Unit is a 'base' relation
  product and arrow take in two relations and return a relation
  U and F take a relation and return a relation


  UnitRel :=  () ~ () 
  R x Q := fun p p' =>  
    exists V V' W W',  
      p = (V , W) /\ p' = (V' , W') /\ R(V , V') /\ Q(W , W')


  U R := fun V W => 
    R(force V , force W)


  R -> Q := fun M N => 
    forall V W, R(V , W) -> Q(M V , N W)

  All X. B := fun M N => 
    forall R : VRel, B R M N 

      note B : VRel -> CRel, 
        B has a value type variable 
        X \vdash B : CType

  F R := fun M N => 
    exists V W, M |->^* ret V /\ N |->^* ret W /\ R(V , W)

  R + Q := fun p p' =>
    (exists V V', p = inl V /\ p' = inl V' /\ R(V , V')) \/
    (exists W W', p = inr W /\ p' = inr W' /\ Q(W , W'))
  

*)

Definition den_TUnit' : VRel := 
fun V W => proj1_sig V = UUnit /\ proj1_sig W = UUnit.

Definition den_TProd' (R Q : VRel) : VRel := fun (p p' : ClosedVal) => 
  exists v w v' w' : ClosedVal,
    p  = closed_pair v w /\
    p' = closed_pair v' w' /\
    R v v' /\ Q w w'.

Definition den_TAarr' (R : VRel)(Q : CRel) : CRel := fun M N => 
  forall V W, R V W -> Q (closed_app M V) (closed_app N W).

Definition den_TAllV' (B : VPER -> CPER) : CRel :=
  fun M N => forall R : VPER, B R M N.

Definition den_TSum' (R Q : VRel) : VRel := fun (p p' : ClosedVal) =>
  (exists v v' : ClosedVal, p = closed_inl v /\ p' = closed_inl v' /\ R v v') \/
  (exists w w' : ClosedVal, p = closed_inr w /\ p' = closed_inr w' /\ Q w w').

Definition den_TF' (R : VRel) : CRel := fun M N =>
  exists V W : ClosedVal,
    closed_returns M V /\ closed_returns N W /\ R V W.


(* Proofs that the above relations are symmetric and transitive *)

Definition den_TUnit : VPER.
Proof.
  refine {| related := den_TUnit' |}.
  - intros v w [Hv Hw]. exact (conj Hw Hv).
  - intros v w u [Hv _] [_ Hu]. exact (conj Hv Hu).
Defined.

Definition den_TProd : VPER -> VPER -> VPER.
Proof.
  intros R Q.
  refine {| related := den_TProd' R Q |}.
- intros p p' H.
  destruct H as (v & w & v' & w' & Hp & Hp' & HR & HQ).
  exists v' , w', v, w . split.
  exact Hp'. split. exact Hp. split.
  + exact (rsym R HR).
  + exact (rsym Q HQ).
- intros p q r Hpq Hqr.
  destruct Hpq as (v1 & w1 & v2 & w2 & Hp & Hq & HR12 & HQ12).
  destruct Hqr as (v2' & w2' & v3 & w3 & Hq' & Hr & HR23 & HQ23).
  (* Both decompositions of q have the same two components. *)
  rewrite Hq in Hq'.
  pose (components (p : ClosedVal) :=
    match proj1_sig p as t return closed_vl t -> option (ClosedVal * ClosedVal) with
    | UPair v w => fun h =>
        Some (exist closed_vl v ltac:(inversion h; subst; assumption),
              exist closed_vl w ltac:(inversion h; subst; assumption))
    | _ => fun _ => None
    end (proj2_sig p)).
  apply (f_equal components) in Hq'. cbn in Hq'.
  rewrite <- !sig_eta in Hq'. injection Hq' as -> ->.
  exists v1, w1, v3, w3. split. exact Hp. split. exact Hr. split.
  + exact (rtrans R HR12 HR23).
  + exact (rtrans Q HQ12 HQ23).
Defined.

(* The injections are injective and disjoint on closed values. *)
Lemma closed_inl_inj v w : closed_inl v = closed_inl w -> v = w.
Proof.
  intro H. apply (f_equal (@proj1_sig _ _)) in H. cbn in H.
  injection H as E. apply closed_val_ext, E.
Qed.

Lemma closed_inr_inj v w : closed_inr v = closed_inr w -> v = w.
Proof.
  intro H. apply (f_equal (@proj1_sig _ _)) in H. cbn in H.
  injection H as E. apply closed_val_ext, E.
Qed.

Lemma closed_inl_inr v w : closed_inl v <> closed_inr w.
Proof. intro H. apply (f_equal (@proj1_sig _ _)) in H. discriminate H. Qed.

Definition den_TSum : VPER -> VPER -> VPER.
Proof.
  intros R Q.
  refine {| related := den_TSum' R Q |}.
  - intros p p' [(v & v' & Hp & Hp' & HR) | (w & w' & Hp & Hp' & HQ)].
    + left. exists v', v. split; [exact Hp' | split; [exact Hp | exact (rsym R HR)]].
    + right. exists w', w. split; [exact Hp' | split; [exact Hp | exact (rsym Q HQ)]].
  - intros p q r [(v1 & v2 & Hp & Hq & H12) | (w1 & w2 & Hp & Hq & H12)]
                 [(v2' & v3 & Hq' & Hr & H23) | (w2' & w3 & Hq' & Hr & H23)];
      rewrite Hq in Hq'.
    + apply closed_inl_inj in Hq'. subst v2'.
      left. exists v1, v3. split; [exact Hp | split; [exact Hr | exact (rtrans R H12 H23)]].
    + exfalso. exact (closed_inl_inr _ _ Hq').
    + exfalso. exact (closed_inl_inr _ _ (eq_sym Hq')).
    + apply closed_inr_inj in Hq'. subst w2'.
      right. exists w1, w3. split; [exact Hp | split; [exact Hr | exact (rtrans Q H12 H23)]].
Defined.

(* U R relates V and W when force V and force W are related in R. *)
Definition den_TU (R : CPER) : VPER := Pull closed_force R.


Definition den_Tarr (R : VPER)(Q : CPER) : CPER.
Proof.
  refine {| related := den_TAarr' R Q |}.
  - intros M N H V W VRW. eapply (rsym Q).
  apply rsym in VRW.
  exact (H _ _ VRW).
  - intros M N P HMN HNP V W VRW.
    pose proof (rtrans R (rsym R VRW) VRW) as WRW.
    exact (rtrans Q (HMN V W VRW) (HNP W W WRW)).
Defined.


Definition den_TAllV (B : VPER -> CPER) : CPER.
Proof. 
  refine {| related := den_TAllV' B |}.
  - intros M N H R. 
    eapply (rsym (B R)).  
    apply (H R).
  - intros M N P H H' R. 
    eapply (rtrans (B R)).
    + apply (H R).
    + apply (H' R).
Defined.
  

Definition den_TF (R : VPER) : CPER.
Proof.
  refine {| related := den_TF' R |}.
  - intros M N (V & W & HM & HN & HR).
    exists W, V. repeat split; try assumption. exact (rsym R HR).
  - intros M N P (V & W & HM & HNW & HVW) (W' & X & HNW' & HP & HWX).
    pose proof (closed_returns_unique N W W' HNW HNW') as E. subst W'.
    exists V, X. repeat split; try assumption. exact (rtrans R HVW HWX).
Defined.

Fixpoint den_vty (ρ : tyenv) (A : vty) {struct A} : VPER :=
  match A with
  | var_vty i => ρ i
  | TUnit => den_TUnit
  | TProd A A' => den_TProd (den_vty ρ A) (den_vty ρ A')
  | TU B => den_TU (den_cty ρ B)
  | TSum A A' => den_TSum (den_vty ρ A) (den_vty ρ A')
  end
with den_cty (ρ : tyenv) (B : cty) {struct B} : CPER :=
  match B with
  | TArr A B' => den_Tarr (den_vty ρ A) (den_cty ρ B')
  | TAllV body => den_TAllV (fun R => den_cty (unscoped.scons R ρ) body)
  | TF A => den_TF (den_vty ρ A)
  end.



Definition den_Ctx' (ρ : tyenv) (Γ : list vty) : CtxRel :=
  fun σ τ => forall i A, nth_error Γ i = Some A ->
    den_vty ρ A (σ i) (τ i).

Definition den_Ctx (ρ : tyenv) (Γ : list vty) : PER ClosingSub.
Proof.
  refine {| related := den_Ctx' ρ Γ |}.
  - intros σ τ H i A Hi. exact (rsym (den_vty ρ A) (H i A Hi)).
  - intros σ τ υ H K i A Hi.
    exact (rtrans (den_vty ρ A) (H i A Hi) (K i A Hi)).
Defined.

(* ---- Denotations of judgments ---------------------------------- *)

(* [[Θ;Γ ⊢ A]] := ⋂ (ρ : [[Θ]]). [[Γ]]ρ ⇒ [[A]]ρ, a PER on trackers.
   A morphism is a tracker related to itself; two morphisms are equal when
   they are related. There is no Θ: a tyenv gives a VPER to every type
   variable. *)
Definition den_vj (Γ : list vty) (A : vty) : PER (ClosingSub -> ClosedVal) :=
  All (fun ρ : tyenv => Arr (den_Ctx ρ Γ) (den_vty ρ A)).

(* [[Θ;Γ ⊢ B]] := ⋂ (ρ : [[Θ]]). [[Γ]]ρ ⇒ [[B]]ρ, a PER on computation trackers. *)
Definition den_cj (Γ : list vty) (B : cty) : PER (ClosingSub -> ClosedComp) :=
  All (fun ρ : tyenv => Arr (den_Ctx ρ Γ) (den_cty ρ B)).

(* [[Θ;Γ ⊢ U B]] = Pull (force ∘ –) [[Θ;Γ ⊢ B]]. This holds by definition:
   Pull commutes with Arr and All. It is an equation of relations; the PER
   records differ in their proof fields. *)
Lemma den_vj_TU Γ B (f g : ClosingSub -> ClosedVal) :
  den_vj Γ (TU B) f g
  = den_cj Γ B (fun σ => closed_force (f σ)) (fun σ => closed_force (g σ)).
Proof. reflexivity. Qed.

(* ---- Trackers --------------------------------------------------- *)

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
