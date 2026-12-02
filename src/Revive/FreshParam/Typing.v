(* Typing for L_PL and L_FPL: one judgment indexed by the language.
     L ∣ Σ ∣ Γ ⊢v V : A        L ∣ Σ ∣ Γ ⊢c M : B̲
   Γ lists term-variable types, innermost first; type variables are implicit.
   Σ lists the types of allocated case names: name n has type Case (Σ n).
   The rules for Case, OSum and new, and case names, exist only at L = FPL;
   at L = PL every type annotation must be a PL type. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.FreshParam Require Export Syntax.
Import ListNotations.

Inductive lang := PL | FPL.

Definition okV (L : lang) (A : vty) : Prop := match L with PL => plV A = true | FPL => True end.
Definition okC (L : lang) (B : cty) : Prop := match L with PL => plC B = true | FPL => True end.

Reserved Notation "L ∣ Σ ∣ Γ ⊢v V : A" (at level 70, Σ at next level, Γ at next level, V at next level).
Reserved Notation "L ∣ Σ ∣ Γ ⊢c M : B" (at level 70, Σ at next level, Γ at next level, M at next level).

Inductive vtyped (L : lang) : list vty -> list vty -> vl -> vty -> Prop :=
| T_Var Σ Γ n A :
    nth_error Γ n = Some A ->
    L ∣ Σ ∣ Γ ⊢v var_vl n : A
| T_True Σ Γ :  L ∣ Σ ∣ Γ ⊢v VTru : TBool
| T_False Σ Γ : L ∣ Σ ∣ Γ ⊢v VFls : TBool
| T_Pair Σ Γ V W A A' :
    L ∣ Σ ∣ Γ ⊢v V : A -> L ∣ Σ ∣ Γ ⊢v W : A' ->
    L ∣ Σ ∣ Γ ⊢v VPair V W : TProd A A'
| T_Thunk Σ Γ M B :
    L ∣ Σ ∣ Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢v VThunk M : TU B
| T_Inj Σ Γ s V A :
    L = FPL -> L ∣ Σ ∣ Γ ⊢v s : TCase A -> L ∣ Σ ∣ Γ ⊢v V : A ->
    L ∣ Σ ∣ Γ ⊢v VInj s V : TOSum
| T_Name Σ Γ n A :
    L = FPL -> nth_error Σ n = Some A ->
    L ∣ Σ ∣ Γ ⊢v VName n : TCase A
with ctyped (L : lang) : list vty -> list vty -> cm -> cty -> Prop :=
| T_Force Σ Γ V B :
    L ∣ Σ ∣ Γ ⊢v V : TU B ->
    L ∣ Σ ∣ Γ ⊢c Force V : B
| T_Lam Σ Γ A M B :
    okV L A -> L ∣ Σ ∣ A :: Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢c Lam A M : TArr A B
| T_App Σ Γ M V A B :
    L ∣ Σ ∣ Γ ⊢c M : TArr A B -> L ∣ Σ ∣ Γ ⊢v V : A ->
    L ∣ Σ ∣ Γ ⊢c App M V : B
| T_TLamV Σ Γ M B :
    L ∣ shiftV Σ ∣ shiftV Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢c TLamV M : TAllV B
| T_TAppV Σ Γ M B A :
    okV L A -> L ∣ Σ ∣ Γ ⊢c M : TAllV B ->
    L ∣ Σ ∣ Γ ⊢c TAppV M A : vinst B A
| T_TLamC Σ Γ M B :
    L ∣ shiftC Σ ∣ shiftC Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢c TLamC M : TAllC B
| T_TAppC Σ Γ M B B' :
    okC L B' -> L ∣ Σ ∣ Γ ⊢c M : TAllC B ->
    L ∣ Σ ∣ Γ ⊢c TAppC M B' : cinst B B'
| T_RecB Σ Γ V M N B :
    L ∣ Σ ∣ Γ ⊢v V : TBool -> L ∣ Σ ∣ Γ ⊢c M : B -> L ∣ Σ ∣ Γ ⊢c N : B ->
    L ∣ Σ ∣ Γ ⊢c RecB V M N : B
| T_RecProd Σ Γ V M A A' B :
    L ∣ Σ ∣ Γ ⊢v V : TProd A A' -> L ∣ Σ ∣ A' :: A :: Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢c RecProd V M : B
| T_Halt Σ Γ V :
    L ∣ Σ ∣ Γ ⊢v V : TBool ->
    L ∣ Σ ∣ Γ ⊢c Halt V : TObs
| T_Err Σ Γ B :
    okC L B ->
    L ∣ Σ ∣ Γ ⊢c Err : B
| T_Fix Σ Γ B M :
    okC L B -> L ∣ Σ ∣ TU B :: Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢c Fix B M : B
| T_New Σ Γ A M B :
    L = FPL -> L ∣ Σ ∣ TCase A :: Γ ⊢c M : B ->
    L ∣ Σ ∣ Γ ⊢c New A M : B
| T_RecOSum Σ Γ s V M N A B :
    L = FPL -> L ∣ Σ ∣ Γ ⊢v s : TCase A -> L ∣ Σ ∣ Γ ⊢v V : TOSum ->
    L ∣ Σ ∣ A :: Γ ⊢c M : B -> L ∣ Σ ∣ Γ ⊢c N : B ->
    L ∣ Σ ∣ Γ ⊢c RecOSum s V M N : B
where "L ∣ Σ ∣ Γ ⊢v V : A" := (vtyped L Σ Γ V A)
  and "L ∣ Σ ∣ Γ ⊢c M : B" := (ctyped L Σ Γ M B).

Scheme vtyped_ind' := Induction for vtyped Sort Prop
  with ctyped_ind' := Induction for ctyped Sort Prop.
Combined Scheme typed_ind from vtyped_ind', ctyped_ind'.

(* ---------- Renaming preserves typing ---------- *)

Lemma okV_ren L A ξv ξc : okV L A -> okV L (ren_vty ξv ξc A).
Proof. destruct L; cbn; [rewrite (proj1 pl_ren) | ]; auto. Qed.

Lemma okC_ren L B ξv ξc : okC L B -> okC L (ren_cty ξv ξc B).
Proof. destruct L; cbn; [rewrite (proj2 pl_ren) | ]; auto. Qed.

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

Lemma typed_ren L :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> forall ξv ξc ξx Δ, ren_ok ξv ξc ξx Γ Δ ->
     L ∣ map (ren_vty ξv ξc) Σ ∣ Δ ⊢v ren_vl ξv ξc ξx V : ren_vty ξv ξc A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> forall ξv ξc ξx Δ, ren_ok ξv ξc ξx Γ Δ ->
     L ∣ map (ren_vty ξv ξc) Σ ∣ Δ ⊢c ren_cm ξv ξc ξx M : ren_cty ξv ξc B).
Proof.
  apply typed_ind; intros; cbn; unfold_ups.
  - constructor. rewrite H, e. reflexivity.
  - constructor.
  - constructor.
  - constructor; auto.
  - constructor; auto.
  - econstructor; eauto.
  - constructor; [assumption |]. rewrite nth_error_map, e0. reflexivity.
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
Qed.

(* ---------- The two languages ---------- *)

(* L_PL: no case names are ever allocated *)
Notation "Γ ⊢PLv V : A" := (vtyped PL [] Γ V A) (at level 70, V at next level).
Notation "Γ ⊢PLc M : B" := (ctyped PL [] Γ M B) (at level 70, M at next level).
(* L_FPL, with the allocated names Σ *)
Notation "Σ ∣ Γ ⊢FPLv V : A" := (vtyped FPL Σ Γ V A) (at level 70, Γ at next level, V at next level).
Notation "Σ ∣ Γ ⊢FPLc M : B" := (ctyped FPL Σ Γ M B) (at level 70, Γ at next level, M at next level).
