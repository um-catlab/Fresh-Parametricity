(* The derived returner type and its terms.
     F A := ∀X̲. U(A → X̲) → X̲
     ret V := ΛX̲. λk. (force k) V
     x ← M; N := M[B̲] (thunk (λx:A. N)) *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.FreshParam Require Export Typing.
Import ListNotations.

Definition FTy (A : vty) : cty :=
  TAllC (TArr (TU (TArr (ren_vty id shift A) (var_cty 0))) (var_cty 0)).

Definition ret (A : vty) (V : vl) : cm :=
  TLamC (Lam (TU (TArr (ren_vty id shift A) (var_cty 0)))
             (App (Force (var_vl 0)) (ren_vl id shift shift V))).

Definition bind (A : vty) (B : cty) (M N : cm) : cm := App (TAppC M B) (VThunk (Lam A N)).

Lemma okV_k ℓ A : okV ℓ A -> okV ℓ (TU (TArr (ren_vty id shift A) (var_cty 0))).
Proof. destruct ℓ; cbn; [rewrite (proj1 pl_ren); intros ->|]; auto. Qed.

Lemma ren_ok_shiftC_cons Γ K : ren_ok id shift shift Γ (K :: shiftC Γ).
Proof. intros x. cbn. unfold shiftC. rewrite nth_error_map. reflexivity. Qed.

(* F A instantiated at B̲ *)
Lemma FTy_inst A B : cinst (TArr (TU (TArr (ren_vty id shift A) (var_cty 0))) (var_cty 0)) B
                     = TArr (TU (TArr A B)) B.
Proof.
  cbn. f_equal. f_equal. f_equal. rewrite renSubst_vty. apply idSubst_vty; reflexivity.
Qed.

Lemma T_Ret ℓ Σ Γ A V :
  okV ℓ A -> ℓ ∣ Σ ∣ Γ ⊢v V : A -> ℓ ∣ Σ ∣ Γ ⊢c ret A V : FTy A.
Proof.
  intros HA HV. constructor. constructor; [apply okV_k, HA |].
  econstructor.
  - constructor. constructor. reflexivity.
  - exact (proj1 (typed_ren ℓ) _ _ _ _ HV _ _ _ _ (ren_ok_shiftC_cons Γ _)).
Qed.

Lemma T_Bind ℓ Σ Γ A B M N :
  okV ℓ A -> okC ℓ B -> ℓ ∣ Σ ∣ Γ ⊢c M : FTy A -> ℓ ∣ Σ ∣ A :: Γ ⊢c N : B ->
  ℓ ∣ Σ ∣ Γ ⊢c bind A B M N : B.
Proof.
  intros HA HB HM HN. apply (T_App _ _ _ _ _ (TU (TArr A B))).
  - rewrite <- (FTy_inst A B). apply T_TAppC; assumption.
  - constructor. constructor; assumption.
Qed.
