(* Formation of the relational interpretation (Logic/Derivations.v): relV A ρ and relC B̲ ρ
   are relations of the logic, given relations for the type variables.
     ρ well formed at Γ ⨾ Δ  ⟹  Γ ⨾ Δ ⊢ₗ relV A ρ : Rel (A[ρL]) (A[ρR])
                                Γ ⨾ Δ ⊢ₗ relC B̲ ρ : CRel (B̲[ρL]) (B̲[ρR])
   when the two sides of each type former in A (in B̲) are types of L. The derivations are
   built by recursion on the type, so their meaning computes (Model/LogicIdExt.v). Any
   derivation of relV A ρ gives the side conditions back (okRV_typed). *)

From Stdlib Require Import List Bool Lia.
Require Import core unscoped.
From Revive.FreshParam.Logic Require Export Derivations TypingSubst.
Import ListNotations.
Local Open Scope L_scope.

(* ---------- Well-formed environments of relations ---------- *)

Definition renv_typed (Γ : list vty) (Δ : list lty) (ρ : renv) : Type :=
  ((forall X, Γ ⨾ Δ ⊢ₗ vRel ρ X : Rel (vL ρ X) (vR ρ X)) *
   (forall X, Γ ⨾ Δ ⊢ₗ cRel ρ X : CRel (cL ρ X) (cR ρ X)))%type.

Lemma ren_ok_app Γ0 Γ : ren_ok id id (fun n => length Γ0 + n) Γ (Γ0 ++ Γ).
Proof.
  intros x. rewrite nth_error_app2 by lia. replace (length Γ0 + x - length Γ0) with x by lia.
  destruct (nth_error Γ x); cbn; [rewrite rinstId'_vty |]; reflexivity.
Qed.

Lemma ren_ok_sh2V Γ : ren_ok sh2 id id Γ (shiftV (shiftV Γ)).
Proof.
  intros x. change (id x) with x. unfold shiftV. rewrite !nth_error_map. destruct (nth_error Γ x); cbn; [| reflexivity].
  rewrite renRen_vty. reflexivity.
Qed.

Lemma ren_ok_sh2C Γ : ren_ok id sh2 id Γ (shiftC (shiftC Γ)).
Proof.
  intros x. change (id x) with x. unfold shiftC. rewrite !nth_error_map. destruct (nth_error Γ x); cbn; [| reflexivity].
  rewrite renRen_vty. reflexivity.
Qed.

Lemma lren_ok_sh2V Δ τ : lren_ok sh2 id shift Δ (τ :: shiftLV (shiftLV Δ)).
Proof. intros n σ Hn. cbn. unfold shiftLV. rewrite !nth_error_map, Hn. cbn. rewrite renRen_lty. reflexivity. Qed.

Lemma lren_ok_sh2C Δ τ : lren_ok id sh2 shift Δ (τ :: shiftLC (shiftLC Δ)).
Proof. intros n σ Hn. cbn. unfold shiftLC. rewrite !nth_error_map, Hn. cbn. rewrite renRen_lty. reflexivity. Qed.

(* the identity environment: equality at each type variable *)
Definition eqEnv_typed Γ Δ : renv_typed Γ Δ eqEnv :=
  (fun X => L_LamV _ _ (#ᵛ X) _ _ eq_refl (L_LamV _ _ (#ᵛ X) _ _ eq_refl
              (L_Eq _ _ _ _ _ (T_Var L [] (#ᵛ X :: #ᵛ X :: Γ) 1 _ eq_refl) (T_Var L [] (#ᵛ X :: #ᵛ X :: Γ) 0 _ eq_refl))),
   fun X => L_LamV _ _ (U (#ᶜ X)) _ _ eq_refl (L_LamV _ _ (U (#ᶜ X)) _ _ eq_refl
              (L_Eq _ _ _ _ _ (T_Var L [] (U (#ᶜ X) :: U (#ᶜ X) :: Γ) 1 _ eq_refl)
                              (T_Var L [] (U (#ᶜ X) :: U (#ᶜ X) :: Γ) 0 _ eq_refl)))).

(* under k new value binders *)
Definition renv_typed_envV Γ0 Γ Δ ρ : renv_typed Γ Δ ρ -> renv_typed (Γ0 ++ Γ) Δ (envV (length Γ0) ρ).
Proof.
  intros T. split; intros X; cbn.
  - pose proof (ltyped_ren _ _ _ _ (fst T X) id id (fun n => length Γ0 + n) id (Γ0 ++ Γ) Δ (ren_ok_app Γ0 Γ) (lren_ok_id Δ)) as H.
    cbn in H. rewrite !rinstId'_vty in H. exact H.
  - pose proof (ltyped_ren _ _ _ _ (snd T X) id id (fun n => length Γ0 + n) id (Γ0 ++ Γ) Δ (ren_ok_app Γ0 Γ) (lren_ok_id Δ)) as H.
    cbn in H. rewrite !rinstId'_cty in H. exact H.
Defined.

(* under ∀Y. ∀Z. ∀R : Rel Y Z *)
Definition renv_typed_extV Γ Δ ρ :
  renv_typed Γ Δ ρ -> renv_typed (shiftV (shiftV Γ)) (Rel (#ᵛ 1) (#ᵛ 0) :: shiftLV (shiftLV Δ)) (extV ρ).
Proof.
  intros T. split; [intros [|X] | intros X]; cbn.
  - apply L_Var. reflexivity.
  - exact (ltyped_ren _ _ _ _ (fst T X) sh2 id id shift _ _ (ren_ok_sh2V Γ) (lren_ok_sh2V Δ _)).
  - exact (ltyped_ren _ _ _ _ (snd T X) sh2 id id shift _ _ (ren_ok_sh2V Γ) (lren_ok_sh2V Δ _)).
Defined.

(* under ∀Y̲. ∀Z̲. ∀R : CRel Y̲ Z̲ *)
Definition renv_typed_extC Γ Δ ρ :
  renv_typed Γ Δ ρ -> renv_typed (shiftC (shiftC Γ)) (CRel (#ᶜ 1) (#ᶜ 0) :: shiftLC (shiftLC Δ)) (extC ρ).
Proof.
  intros T. split; [intros X | intros [|X]]; cbn.
  - exact (ltyped_ren _ _ _ _ (fst T X) id sh2 id shift _ _ (ren_ok_sh2C Γ) (lren_ok_sh2C Δ _)).
  - apply L_Var. reflexivity.
  - exact (ltyped_ren _ _ _ _ (snd T X) id sh2 id shift _ _ (ren_ok_sh2C Γ) (lren_ok_sh2C Δ _)).
Defined.

(* ---------- Instantiating a shifted ∀ ---------- *)

Ltac ren_subst_eq :=
  rewrite renRen_cty, substRen_cty, substSubst_cty; apply ext_cty; intros [|n]; cbn; try reflexivity;
  unfold funcomp, up_vty_vty, up_vty_cty, up_cty_vty, up_cty_cty, funcomp; cbn;
  rewrite ?renRen_vty, ?renRen_cty, ?renSubst_vty, ?renSubst_cty, ?substRen_vty, ?substRen_cty,
    ?rinstInst'_vty, ?rinstInst'_cty;
  first [reflexivity | apply ext_vty; reflexivity | apply ext_cty; reflexivity | idtac];
  try (apply ext_vty; intros; reflexivity); try (apply ext_cty; intros; reflexivity).

(* f : ∀X. B̲[σ], seen under two more value type variables, applied to the variable k *)
Lemma inst_extV (σv : nat -> vty) (σc : nat -> cty) B k :
  vinst (ren_cty (upRen_vty_vty shift) id (ren_cty (upRen_vty_vty shift) id (subst_cty (up_vty_vty σv) (up_vty_cty σc) B)))
    (var_vty k)
  = subst_cty (scons (var_vty k) (fun n => ren_vty sh2 id (σv n))) (fun n => ren_cty sh2 id (σc n)) B.
Proof. unfold vinst. ren_subst_eq. Qed.

Lemma inst_extC (σv : nat -> vty) (σc : nat -> cty) B k :
  cinst (ren_cty id (upRen_cty_cty shift) (ren_cty id (upRen_cty_cty shift) (subst_cty (up_cty_vty σv) (up_cty_cty σc) B)))
    (var_cty k)
  = subst_cty (fun n => ren_vty id sh2 (σv n)) (scons (var_cty k) (fun n => ren_cty id sh2 (σc n))) B.
Proof. unfold cinst. ren_subst_eq. Qed.

Lemma ok_inst_extV σv σc B k :
  (TAllV (subst_cty (up_vty_vty σv) (up_vty_cty σc) B)) ∈ᶜ L ->
  subst_cty (scons (var_vty k) (fun n => ren_vty sh2 id (σv n))) (fun n => ren_cty sh2 id (σc n)) B ∈ᶜ L.
Proof.
  intros H. rewrite <- inst_extV. unfold vinst. apply (proj2 pl_subst); [split; intros [|n]; reflexivity |].
  cbn. rewrite !(proj2 pl_ren). exact H.
Qed.

Lemma ok_inst_extC σv σc B k :
  (TAllC (subst_cty (up_cty_vty σv) (up_cty_cty σc) B)) ∈ᶜ L ->
  subst_cty (fun n => ren_vty id sh2 (σv n)) (scons (var_cty k) (fun n => ren_cty id sh2 (σc n))) B ∈ᶜ L.
Proof.
  intros H. rewrite <- inst_extC. unfold cinst. apply (proj2 pl_subst); [split; intros [|n]; reflexivity |].
  cbn. rewrite !(proj2 pl_ren). exact H.
Qed.

(* thunk (f[X_k]) for f the value variable n of type U(∀X. B̲[σ]), under two type variables *)
Lemma tappV_typed Γ n σv σc B k :
  nth_error Γ n = Some (ren_vty shift id (ren_vty shift id (TU (TAllV (subst_cty (up_vty_vty σv) (up_vty_cty σc) B))))) ->
  Γ ⊢L_v thunk (force (var_vl n) ·ᵛ (var_vty k)) :
    TU (subst_cty (scons (var_vty k) (fun n => ren_vty sh2 id (σv n))) (fun n => ren_cty sh2 id (σc n)) B).
Proof.
  intros Hn. apply T_Thunk. rewrite <- inst_extV. apply T_TAppV; [reflexivity |]. apply T_Force, T_Var, Hn.
Qed.

Lemma tappC_typed Γ n σv σc B k :
  nth_error Γ n = Some (ren_vty id shift (ren_vty id shift (TU (TAllC (subst_cty (up_cty_vty σv) (up_cty_cty σc) B))))) ->
  Γ ⊢L_v thunk (force (var_vl n) ·ᶜ (var_cty k)) :
    TU (subst_cty (fun n => ren_vty id sh2 (σv n)) (scons (var_cty k) (fun n => ren_cty id sh2 (σc n))) B).
Proof.
  intros Hn. apply T_Thunk. rewrite <- inst_extC. apply T_TAppC; [reflexivity |]. apply T_Force, T_Var, Hn.
Qed.

(* ---------- Side conditions ---------- *)

(* the two sides of the outermost type former are types of L; a variable needs nothing *)
Definition okRC (B : cty) (ρ : renv) : Prop :=
  match B with var_cty _ => True | _ => tLC ρ B ∈ᶜ L /\ tRC ρ B ∈ᶜ L end.

Definition okRV (A : vty) (ρ : renv) : Prop :=
  match A with var_vty _ => True | TU B => okRC B ρ | _ => tLV ρ A ∈ᵛ L /\ tRV ρ A ∈ᵛ L end.

Lemma okRC_of B ρ : tLC ρ B ∈ᶜ L -> tRC ρ B ∈ᶜ L -> okRC B ρ.
Proof. destruct B; cbn; auto. Qed.

Lemma okRV_of A ρ : tLV ρ A ∈ᵛ L -> tRV ρ A ∈ᵛ L -> okRV A ρ.
Proof. destruct A; cbn; auto. apply okRC_of. Qed.

Lemma okRC_typed B ρ Γ Δ T : Γ ⨾ Δ ⊢ₗ relC B ρ : T -> okRC B ρ.
Proof.
  intros H. destruct B; try exact I; [split; reflexivity | | |];
    pose proof (inv_LamV_ok _ _ _ _ _ H) as ok1; destruct (inv_LamV _ _ _ _ _ H) as (σ & H1 & _);
    pose proof (inv_LamV_ok _ _ _ _ _ H1) as ok2; split; assumption.
Qed.

Lemma okRV_typed A ρ Γ Δ T : Γ ⨾ Δ ⊢ₗ relV A ρ : T -> okRV A ρ.
Proof.
  intros H. destruct A; try exact I; [split; reflexivity | | exact (okRC_typed _ _ _ _ _ H) | |];
    pose proof (inv_LamV_ok _ _ _ _ _ H) as ok1; destruct (inv_LamV _ _ _ _ _ H) as (σ & H1 & _);
    pose proof (inv_LamV_ok _ _ _ _ _ H1) as ok2; [split; assumption | discriminate ok1 | discriminate ok1].
Qed.

(* ---------- Formation of the encoded connectives ---------- *)

Local Lemma okProp : LProp ∈ˡ L.
Proof. reflexivity. Qed.

Definition and_der Γ Δ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) : Γ ⨾ Δ ⊢ₗ (φ ∧ ψ) : LProp :=
  L_AllL _ _ _ _ okProp (L_Imp _ _ _ _
    (L_Imp _ _ _ _ (ltyped_wkL _ _ _ _ _ Hφ) (L_Imp _ _ _ _ (ltyped_wkL _ _ _ _ _ Hψ) (L_Var _ (LProp :: Δ) 0 LProp eq_refl)))
    (L_Var _ (LProp :: Δ) 0 LProp eq_refl)).

Definition exV_der Γ Δ A φ (ok : A ∈ᵛ L) (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) : Γ ⨾ Δ ⊢ₗ (∃ᵥ A, φ) : LProp :=
  L_AllL _ _ _ _ okProp (L_Imp _ _ _ _
    (L_AllV _ _ _ _ ok (L_Imp _ _ _ _ (ltyped_wkL _ _ _ _ _ Hφ) (L_Var _ (LProp :: Δ) 0 LProp eq_refl)))
    (L_Var _ (LProp :: Δ) 0 LProp eq_refl)).

Definition app2_der Γ Δ R V W A A' (HR : Γ ⨾ Δ ⊢ₗ R : Rel A A') (HV : Γ ⊢L_v V : A) (HW : Γ ⊢L_v W : A') :
  Γ ⨾ Δ ⊢ₗ app2 R V W : LProp := L_AppV _ _ _ _ _ _ (L_AppV _ _ _ _ _ _ HR HV) HW.

Definition eqR_der Γ Δ A (ok : A ∈ᵛ L) : Γ ⨾ Δ ⊢ₗ eqR A : Rel A A :=
  L_LamV _ _ _ _ _ ok (L_LamV _ _ _ _ _ ok (L_Eq _ _ _ _ _ (T_Var L [] (A :: A :: Γ) 1 A eq_refl) (T_Var L [] (A :: A :: Γ) 0 A eq_refl))).

Definition compRel_der Γ Δ B B' R (ok : B ∈ᶜ L) (ok' : B' ∈ᶜ L) (HR : Γ ⨾ Δ ⊢ₗ R : CRel B B') :
  Γ ⨾ Δ ⊢ₗ CompRel B B' R : LProp :=
  and_der _ _ _ _ (app2_der _ _ _ _ _ _ _ HR (T_Thunk _ _ _ _ _ (T_Err _ _ _ _ ok)) (T_Thunk _ _ _ _ _ (T_Err _ _ _ _ ok')))
    (L_Adm _ _ _ _ _ ok ok' HR).

(* ---------- Formation of relV and relC ---------- *)

(* used for side conditions only: they are propositions, so the derivations below still compute *)
Local Lemma andb_l a b : a && b = true -> a = true.
Proof. destruct a; [reflexivity | discriminate]. Qed.
Local Lemma andb_r a b : a && b = true -> b = true.
Proof. destruct a; [exact (fun H => H) | discriminate]. Qed.

Local Lemma tvar Γ n A : nth_error Γ n = Some A -> Γ ⊢L_v var_vl n : A.
Proof. apply T_Var. Qed.

Fixpoint relV_der (A : vty) : forall ρ Γ Δ, renv_typed Γ Δ ρ -> okRV A ρ ->
  Γ ⨾ Δ ⊢ₗ relV A ρ : Rel (tLV ρ A) (tRV ρ A)
with relC_der (B : cty) : forall ρ Γ Δ, renv_typed Γ Δ ρ -> okRC B ρ ->
  Γ ⨾ Δ ⊢ₗ relC B ρ : CRel (tLC ρ B) (tRC ρ B).
Proof.
  - destruct A as [X | | A1 A2 | B | A1 | ]; intros ρ Γ Δ T ok.
    + exact (fst T X).
    + exact (eqR_der _ _ TBool eq_refl).
    + (* × *)
      pose proof (proj1 ok) as okL. pose proof (proj2 ok) as okR.
      pose proof (andb_l (plV (tLV ρ A1)) (plV (tLV ρ A2)) okL) as okL1.
      pose proof (andb_r (plV (tLV ρ A1)) (plV (tLV ρ A2)) okL) as okL2.
      pose proof (andb_l (plV (tRV ρ A1)) (plV (tRV ρ A2)) okR) as okR1.
      pose proof (andb_r (plV (tRV ρ A1)) (plV (tRV ρ A2)) okR) as okR2.
      set (Γ6 := [tRV ρ A2; tRV ρ A1; tLV ρ A2; tLV ρ A1; tRV ρ (A1 × A2); tLV ρ (A1 × A2)]).
      pose proof (renv_typed_envV Γ6 Γ Δ ρ T) as T6.
      pose proof (relV_der A1 _ _ _ T6 (okRV_of A1 _ okL1 okR1)) as H1.
      pose proof (relV_der A2 _ _ _ T6 (okRV_of A2 _ okL2 okR2)) as H2.
      refine (L_LamV _ _ _ _ _ okL (L_LamV _ _ _ _ _ okR
        (exV_der _ _ _ _ okL1 (exV_der _ _ _ _ okL2 (exV_der _ _ _ _ okR1 (exV_der _ _ _ _ okR2
          (and_der _ _ _ _ (L_Eq _ _ _ _ _ (tvar (Γ6 ++ Γ) 5 _ eq_refl) (T_Pair _ _ _ _ _ _ _ (tvar (Γ6 ++ Γ) 3 _ eq_refl) (tvar (Γ6 ++ Γ) 2 _ eq_refl)))
          (and_der _ _ _ _ (L_Eq _ _ _ _ _ (tvar (Γ6 ++ Γ) 4 _ eq_refl) (T_Pair _ _ _ _ _ _ _ (tvar (Γ6 ++ Γ) 1 _ eq_refl) (tvar (Γ6 ++ Γ) 0 _ eq_refl)))
          (and_der _ _ _ _ (app2_der _ _ _ _ _ _ _ H1 (tvar (Γ6 ++ Γ) 3 _ eq_refl) (tvar (Γ6 ++ Γ) 1 _ eq_refl))
                           (app2_der _ _ _ _ _ _ _ H2 (tvar (Γ6 ++ Γ) 2 _ eq_refl) (tvar (Γ6 ++ Γ) 0 _ eq_refl))))))))))).
    + exact (relC_der B ρ Γ Δ T ok).
    + exfalso. destruct ok as [ok _]. discriminate ok.
    + exfalso. destruct ok as [ok _]. discriminate ok.
  - destruct B as [X | | A B1 | B1 | B1]; intros ρ Γ Δ T ok.
    + exact (snd T X).
    + exact (eqR_der _ _ (TU TObs) eq_refl).
    + (* → *)
      pose proof (proj1 ok) as okL. pose proof (proj2 ok) as okR.
      pose proof (andb_l (plV (tLV ρ A)) (plC (tLC ρ B1)) okL) as okL1.
      pose proof (andb_r (plV (tLV ρ A)) (plC (tLC ρ B1)) okL) as okL2.
      pose proof (andb_l (plV (tRV ρ A)) (plC (tRC ρ B1)) okR) as okR1.
      pose proof (andb_r (plV (tRV ρ A)) (plC (tRC ρ B1)) okR) as okR2.
      set (Γ4 := [tRV ρ A; tLV ρ A; TU (tRC ρ (A → B1)); TU (tLC ρ (A → B1))]).
      pose proof (renv_typed_envV Γ4 Γ Δ ρ T) as T4.
      pose proof (relV_der A _ _ _ T4 (okRV_of A _ okL1 okR1)) as HA.
      pose proof (relC_der B1 _ _ _ T4 (okRC_of B1 _ okL2 okR2)) as HB.
      refine (L_LamV _ _ (TU (tLC ρ (A → B1))) _ _ okL (L_LamV _ _ (TU (tRC ρ (A → B1))) _ _ okR (L_AllV _ _ _ _ okL1 (L_AllV _ _ _ _ okR1
        (L_Imp _ _ _ _ (app2_der _ _ _ _ _ _ _ HA (tvar (Γ4 ++ Γ) 1 _ eq_refl) (tvar (Γ4 ++ Γ) 0 _ eq_refl))
          (app2_der _ _ _ _ _ _ _ HB
            (T_Thunk _ _ _ _ _ (T_App _ _ _ _ _ _ _ (T_Force _ _ _ _ _ (tvar (Γ4 ++ Γ) 3 _ eq_refl)) (tvar (Γ4 ++ Γ) 1 _ eq_refl)))
            (T_Thunk _ _ _ _ _ (T_App _ _ _ _ _ _ _ (T_Force _ _ _ _ _ (tvar (Γ4 ++ Γ) 2 _ eq_refl)) (tvar (Γ4 ++ Γ) 0 _ eq_refl))))))))).
    + (* ∀X *)
      pose proof (proj1 ok) as okL. pose proof (proj2 ok) as okR.
      set (Γ2 := [TU (tRC ρ (∀ᵛ B1)); TU (tLC ρ (∀ᵛ B1))]).
      pose proof (renv_typed_extV _ _ _ (renv_typed_envV Γ2 Γ Δ ρ T)) as T2.
      pose proof (relC_der B1 _ _ _ T2 (okRC_of B1 (extV (envV (length Γ2) ρ)) (ok_inst_extV _ _ _ 1 okL) (ok_inst_extV _ _ _ 0 okR))) as HB.
      refine (L_LamV _ _ (TU (tLC ρ (∀ᵛ B1))) _ _ okL (L_LamV _ _ (TU (tRC ρ (∀ᵛ B1))) _ _ okR (L_AllTV _ _ _ (L_AllTV _ _ _
        (L_AllL _ _ (Rel (#ᵛ 1) (#ᵛ 0)) _ eq_refl (app2_der _ _ _ _ _ _ _ HB (tappV_typed (shiftV (shiftV (Γ2 ++ Γ))) 1 (vL ρ) (cL ρ) B1 1 eq_refl) (tappV_typed (shiftV (shiftV (Γ2 ++ Γ))) 0 (vR ρ) (cR ρ) B1 0 eq_refl))))))).
    + (* ∀X̲ *)
      pose proof (proj1 ok) as okL. pose proof (proj2 ok) as okR.
      set (Γ2 := [TU (tRC ρ (∀ᶜ B1)); TU (tLC ρ (∀ᶜ B1))]).
      pose proof (renv_typed_extC _ _ _ (renv_typed_envV Γ2 Γ Δ ρ T)) as T2.
      pose proof (relC_der B1 _ _ _ T2 (okRC_of B1 (extC (envV (length Γ2) ρ)) (ok_inst_extC _ _ _ 1 okL) (ok_inst_extC _ _ _ 0 okR))) as HB.
      refine (L_LamV _ _ (TU (tLC ρ (∀ᶜ B1))) _ _ okL (L_LamV _ _ (TU (tRC ρ (∀ᶜ B1))) _ _ okR (L_AllTC _ _ _ (L_AllTC _ _ _
        (L_AllL _ _ (CRel (#ᶜ 1) (#ᶜ 0)) _ eq_refl (L_Imp _ _ _ _ (compRel_der _ _ (#ᶜ 1) (#ᶜ 0) _ eq_refl eq_refl (L_Var _ (CRel (#ᶜ 1) (#ᶜ 0) :: _) 0 (CRel (#ᶜ 1) (#ᶜ 0)) eq_refl))
          (app2_der _ _ _ _ _ _ _ HB (tappC_typed (shiftC (shiftC (Γ2 ++ Γ))) 1 (vL ρ) (cL ρ) B1 1 eq_refl) (tappC_typed (shiftC (shiftC (Γ2 ++ Γ))) 0 (vR ρ) (cR ρ) B1 0 eq_refl)))))))).
Defined.
