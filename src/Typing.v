(* Typing for L and L_OSum: one judgment indexed by the language.
     ℓ ∣ Σ ∣ Γ ⊢v V : A        ℓ ∣ Σ ∣ Γ ⊢c M : B̲
   Γ lists term-variable types, innermost first; type variables are implicit.
   Σ lists the types of allocated case names: name n has type Case (Σ n).
   The rules for Case, OSum and new, and case names, exist only at ℓ = L_OSum;
   at ℓ = L every type annotation must be a type of L. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.FreshParam Require Export Syntax.
Import ListNotations.

Inductive lang := L | L_OSum.

Definition okV (ℓ : lang) (A : vty) : Prop := match ℓ with L => plV A = true | L_OSum => True end.
Definition okC (ℓ : lang) (B : cty) : Prop := match ℓ with L => plC B = true | L_OSum => True end.

Reserved Notation "ℓ ∣ Σ ∣ Γ ⊢v V : A" (at level 70, Σ at next level, Γ at next level, V at next level).
Reserved Notation "ℓ ∣ Σ ∣ Γ ⊢c M : B" (at level 70, Σ at next level, Γ at next level, M at next level).

Inductive vtyped (ℓ : lang) : list vty -> list vty -> vl -> vty -> Prop :=
| T_Var Σ Γ n A :
    nth_error Γ n = Some A ->
    ℓ ∣ Σ ∣ Γ ⊢v var_vl n : A
| T_True Σ Γ :  ℓ ∣ Σ ∣ Γ ⊢v VTru : TBool
| T_False Σ Γ : ℓ ∣ Σ ∣ Γ ⊢v VFls : TBool
| T_Pair Σ Γ V W A A' :
    ℓ ∣ Σ ∣ Γ ⊢v V : A -> ℓ ∣ Σ ∣ Γ ⊢v W : A' ->
    ℓ ∣ Σ ∣ Γ ⊢v VPair V W : TProd A A'
| T_Thunk Σ Γ M B :
    ℓ ∣ Σ ∣ Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢v VThunk M : TU B
| T_Inj Σ Γ s V A :
    ℓ = L_OSum -> ℓ ∣ Σ ∣ Γ ⊢v s : TCase A -> ℓ ∣ Σ ∣ Γ ⊢v V : A ->
    ℓ ∣ Σ ∣ Γ ⊢v VInj s V : TOSum
| T_Name Σ Γ n A :
    ℓ = L_OSum -> nth_error Σ n = Some A ->
    ℓ ∣ Σ ∣ Γ ⊢v VName n : TCase A
| T_Pack Σ Γ A A' V :
    okV ℓ A' -> ℓ ∣ Σ ∣ Γ ⊢v V : einst A A' ->
    ℓ ∣ Σ ∣ Γ ⊢v VPack A A' V : TEx A
with ctyped (ℓ : lang) : list vty -> list vty -> cm -> cty -> Prop :=
| T_Force Σ Γ V B :
    ℓ ∣ Σ ∣ Γ ⊢v V : TU B ->
    ℓ ∣ Σ ∣ Γ ⊢c Force V : B
| T_Lam Σ Γ A M B :
    okV ℓ A -> ℓ ∣ Σ ∣ A :: Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢c Lam A M : TArr A B
| T_App Σ Γ M V A B :
    ℓ ∣ Σ ∣ Γ ⊢c M : TArr A B -> ℓ ∣ Σ ∣ Γ ⊢v V : A ->
    ℓ ∣ Σ ∣ Γ ⊢c App M V : B
| T_TLamV Σ Γ M B :
    ℓ ∣ shiftV Σ ∣ shiftV Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢c TLamV M : TAllV B
| T_TAppV Σ Γ M B A :
    okV ℓ A -> ℓ ∣ Σ ∣ Γ ⊢c M : TAllV B ->
    ℓ ∣ Σ ∣ Γ ⊢c TAppV M A : vinst B A
| T_TLamC Σ Γ M B :
    ℓ ∣ shiftC Σ ∣ shiftC Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢c TLamC M : TAllC B
| T_TAppC Σ Γ M B B' :
    okC ℓ B' -> ℓ ∣ Σ ∣ Γ ⊢c M : TAllC B ->
    ℓ ∣ Σ ∣ Γ ⊢c TAppC M B' : cinst B B'
| T_RecB Σ Γ V M N B :
    ℓ ∣ Σ ∣ Γ ⊢v V : TBool -> ℓ ∣ Σ ∣ Γ ⊢c M : B -> ℓ ∣ Σ ∣ Γ ⊢c N : B ->
    ℓ ∣ Σ ∣ Γ ⊢c RecB V M N : B
| T_RecProd Σ Γ V M A A' B :
    ℓ ∣ Σ ∣ Γ ⊢v V : TProd A A' -> ℓ ∣ Σ ∣ A' :: A :: Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢c RecProd V M : B
| T_Halt Σ Γ V :
    ℓ ∣ Σ ∣ Γ ⊢v V : TBool ->
    ℓ ∣ Σ ∣ Γ ⊢c Halt V : TObs
| T_Err Σ Γ B :
    okC ℓ B ->
    ℓ ∣ Σ ∣ Γ ⊢c Err : B
| T_Fix Σ Γ B M :
    okC ℓ B -> ℓ ∣ Σ ∣ TU B :: Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢c Fix B M : B
| T_New Σ Γ A M B :
    ℓ = L_OSum -> ℓ ∣ Σ ∣ TCase A :: Γ ⊢c M : B ->
    ℓ ∣ Σ ∣ Γ ⊢c New A M : B
| T_RecOSum Σ Γ s V M N A B :
    ℓ = L_OSum -> ℓ ∣ Σ ∣ Γ ⊢v s : TCase A -> ℓ ∣ Σ ∣ Γ ⊢v V : TOSum ->
    ℓ ∣ Σ ∣ A :: Γ ⊢c M : B -> ℓ ∣ Σ ∣ Γ ⊢c N : B ->
    ℓ ∣ Σ ∣ Γ ⊢c RecOSum s V M N : B
| T_Unpack Σ Γ V M A B :
    okC ℓ B -> ℓ ∣ Σ ∣ Γ ⊢v V : TEx A ->
    ℓ ∣ shiftV Σ ∣ A :: shiftV Γ ⊢c M : ren_cty shift id B ->
    ℓ ∣ Σ ∣ Γ ⊢c Unpack A B V M : B
where "ℓ ∣ Σ ∣ Γ ⊢v V : A" := (vtyped ℓ Σ Γ V A)
  and "ℓ ∣ Σ ∣ Γ ⊢c M : B" := (ctyped ℓ Σ Γ M B).

Scheme vtyped_ind' := Induction for vtyped Sort Prop
  with ctyped_ind' := Induction for ctyped Sort Prop.
Combined Scheme typed_ind from vtyped_ind', ctyped_ind'.

(* ---------- Renaming preserves typing ---------- *)

Lemma okV_ren ℓ A ξv ξc : okV ℓ A -> okV ℓ (ren_vty ξv ξc A).
Proof. destruct ℓ; cbn; [rewrite (proj1 pl_ren) | ]; auto. Qed.

Lemma okC_ren ℓ B ξv ξc : okC ℓ B -> okC ℓ (ren_cty ξv ξc B).
Proof. destruct ℓ; cbn; [rewrite (proj2 pl_ren) | ]; auto. Qed.

Lemma ren_vinst ξv ξc B A :
  ren_cty ξv ξc (vinst B A) = vinst (ren_cty (up_ren ξv) ξc B) (ren_vty ξv ξc A).
Proof.
  unfold vinst. rewrite substRen_cty, renSubst_cty.
  apply ext_cty; intros [|x]; reflexivity.
Qed.

Lemma ren_cinst ξv ξc B B' :
  ren_cty ξv ξc (cinst B B') = cinst (ren_cty ξv (up_ren ξc) B) (ren_cty ξv ξc B').
Proof.
  unfold cinst. rewrite substRen_cty, renSubst_cty.
  apply ext_cty; intros [|x]; reflexivity.
Qed.

Lemma ren_einst ξv ξc A A' :
  ren_vty ξv ξc (einst A A') = einst (ren_vty (up_ren ξv) ξc A) (ren_vty ξv ξc A').
Proof.
  unfold einst. rewrite substRen_vty, renSubst_vty.
  apply ext_vty; intros [|x]; reflexivity.
Qed.

Lemma ren_shiftC_up ξv ξc B :
  ren_cty (up_ren ξv) ξc (ren_cty shift id B) = ren_cty shift id (ren_cty ξv ξc B).
Proof. rewrite !renRen_cty. apply extRen_cty; reflexivity. Qed.

Lemma map_ren_shiftV ξv ξc Γ :
  map (ren_vty (up_ren ξv) ξc) (shiftV Γ) = shiftV (map (ren_vty ξv ξc) Γ).
Proof.
  unfold shiftV. rewrite !map_map. apply map_ext. intros A.
  rewrite !renRen_vty. apply extRen_vty; reflexivity.
Qed.

Lemma map_ren_shiftC ξv ξc Γ :
  map (ren_vty ξv (up_ren ξc)) (shiftC Γ) = shiftC (map (ren_vty ξv ξc) Γ).
Proof.
  unfold shiftC. rewrite !map_map. apply map_ext. intros A.
  rewrite !renRen_vty. apply extRen_vty; reflexivity.
Qed.

Ltac unfold_ups :=
  unfold upRen_vty_vty, upRen_vty_cty, upRen_cty_vty, upRen_cty_cty,
         upRen_vty_vl, upRen_cty_vl, upRen_vl_vty, upRen_vl_cty, upRen_vl_vl.

(* rename type variables by ξv, ξc and term variables by ξx;
   Δ must give ξx x the renamed type of x *)
Definition ren_ok (ξv ξc ξx : nat -> nat) (Γ Δ : list vty) : Prop :=
  forall x, nth_error Δ (ξx x) = option_map (ren_vty ξv ξc) (nth_error Γ x).

Lemma ren_ok_cons ξv ξc ξx Γ Δ A :
  ren_ok ξv ξc ξx Γ Δ -> ren_ok ξv ξc (up_ren ξx) (A :: Γ) (ren_vty ξv ξc A :: Δ).
Proof. intros H [|x]; [reflexivity | apply H]. Qed.

Lemma ren_ok_shiftV ξv ξc ξx Γ Δ :
  ren_ok ξv ξc ξx Γ Δ -> ren_ok (up_ren ξv) ξc ξx (shiftV Γ) (shiftV Δ).
Proof.
  intros H x. unfold shiftV. rewrite !nth_error_map, H.
  destruct (nth_error Γ x); [cbn | reflexivity].
  f_equal. rewrite !renRen_vty. apply extRen_vty; reflexivity.
Qed.

Lemma ren_ok_shiftC ξv ξc ξx Γ Δ :
  ren_ok ξv ξc ξx Γ Δ -> ren_ok ξv (up_ren ξc) ξx (shiftC Γ) (shiftC Δ).
Proof.
  intros H x. unfold shiftC. rewrite !nth_error_map, H.
  destruct (nth_error Γ x); [cbn | reflexivity].
  f_equal. rewrite !renRen_vty. apply extRen_vty; reflexivity.
Qed.

Lemma typed_ren ℓ :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> forall ξv ξc ξx Δ, ren_ok ξv ξc ξx Γ Δ ->
     ℓ ∣ map (ren_vty ξv ξc) Σ ∣ Δ ⊢v ren_vl ξv ξc ξx V : ren_vty ξv ξc A) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> forall ξv ξc ξx Δ, ren_ok ξv ξc ξx Γ Δ ->
     ℓ ∣ map (ren_vty ξv ξc) Σ ∣ Δ ⊢c ren_cm ξv ξc ξx M : ren_cty ξv ξc B).
Proof.
  apply typed_ind; intros; cbn; unfold_ups.
  - constructor. rewrite H, e. reflexivity.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - constructor; [assumption |]. rewrite nth_error_map, e0. reflexivity.
  - apply T_Pack; [apply okV_ren; assumption |]. pose proof (H _ _ _ _ H0) as HV.
    rewrite ren_einst in HV. exact HV.
  - constructor. exact (H _ _ _ _ H0).
  - constructor; [apply okV_ren; assumption |]. apply H, ren_ok_cons, H0.
  - econstructor; eauto.
  - constructor. rewrite <- map_ren_shiftV. apply H, ren_ok_shiftV, H0.
  - rewrite ren_vinst. constructor; [apply okV_ren; assumption |]. exact (H _ _ _ _ H0).
  - constructor. rewrite <- map_ren_shiftC. apply H, ren_ok_shiftC, H0.
  - rewrite ren_cinst. constructor; [apply okC_ren; assumption |]. exact (H _ _ _ _ H0).
  - constructor; auto.
  - econstructor; [exact (H _ _ _ _ H1) |]. apply H0, ren_ok_cons, ren_ok_cons, H1.
  - constructor. exact (H _ _ _ _ H0).
  - constructor. apply okC_ren; assumption.
  - constructor; [apply okC_ren; assumption |]. apply (H _ _ _ _ (ren_ok_cons _ _ _ _ _ (TU B) H0)).
  - constructor; [assumption |]. apply (H _ _ _ _ (ren_ok_cons _ _ _ _ _ (TCase A) H0)).
  - econstructor; [assumption | eauto | eauto | | eauto]. apply H1, ren_ok_cons; assumption.
  - apply T_Unpack with (A := ren_vty (up_ren ξv) ξc A); [apply okC_ren; assumption | exact (H _ _ _ _ H1) |].
    rewrite <- ren_shiftC_up, <- map_ren_shiftV.
    apply H0, ren_ok_cons, ren_ok_shiftV, H1.
Qed.

(* ---------- The two languages ---------- *)

(* L: no case names are ever allocated *)
Notation "Γ ⊢L_v V : A" := (vtyped L [] Γ V A) (at level 70, V at next level).
Notation "Γ ⊢L_c M : B" := (ctyped L [] Γ M B) (at level 70, M at next level).
(* L_OSum, with the allocated names Σ *)
Notation "Σ ∣ Γ ⊢L_OSum_v V : A" := (vtyped L_OSum Σ Γ V A) (at level 70, Γ at next level, V at next level).
Notation "Σ ∣ Γ ⊢L_OSum_c M : B" := (ctyped L_OSum Σ Γ M B) (at level 70, Γ at next level, M at next level).
