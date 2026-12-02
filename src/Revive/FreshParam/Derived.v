(* Derived constructs, with their typing rules as lemmas.
     F A := ∀X̲. U(A → X̲) → X̲             ret V := ΛX̲. λk. (force k) V
     x ← M; N := M[B̲] (thunk (λx:A. N))    let x = V; M := (λx:A. M) V
     if V then M else N := rec_𝔹 V {M | N}  new_A := ΛX̲. λk. new_A σ. (force k) σ  : F(Case A) *)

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

Definition letv (A : vty) (V : vl) (M : cm) : cm := App (Lam A M) V.

Definition ite (V : vl) (M N : cm) : cm := RecB V M N.

Definition newF (A : vty) : cm :=
  TLamC (Lam (TU (TArr (TCase (ren_vty id shift A)) (var_cty 0)))
             (New (ren_vty id shift A) (App (Force (var_vl 1)) (var_vl 0)))).

(* ---------- Typing ---------- *)

Lemma okV_k L A : okV L A -> okV L (TU (TArr (ren_vty id shift A) (var_cty 0))).
Proof. destruct L; cbn; [rewrite (proj1 pl_ren); intros ->|]; auto. Qed.

Lemma ren_ok_shiftC_cons Γ K : ren_ok id shift shift Γ (K :: shiftC Γ).
Proof. intros x. cbn. unfold shiftC. rewrite nth_error_map. reflexivity. Qed.

(* F A instantiated at B̲ *)
Lemma FTy_inst A B : cinst (TArr (TU (TArr (ren_vty id shift A) (var_cty 0))) (var_cty 0)) B
                     = TArr (TU (TArr A B)) B.
Proof.
  cbn. f_equal. f_equal. f_equal. rewrite renSubst_vty. apply idSubst_vty; reflexivity.
Qed.

Lemma T_Ret L Σ Γ A V :
  okV L A -> L ∣ Σ ∣ Γ ⊢v V : A -> L ∣ Σ ∣ Γ ⊢c ret A V : FTy A.
Proof.
  intros HA HV. constructor. constructor; [apply okV_k, HA |].
  econstructor.
  - constructor. constructor. reflexivity.
  - exact (proj1 (typed_ren L) _ _ _ _ HV _ _ _ _ (ren_ok_shiftC_cons Γ _)).
Qed.

Lemma T_Bind L Σ Γ A B M N :
  okV L A -> okC L B -> L ∣ Σ ∣ Γ ⊢c M : FTy A -> L ∣ Σ ∣ A :: Γ ⊢c N : B ->
  L ∣ Σ ∣ Γ ⊢c bind A B M N : B.
Proof.
  intros HA HB HM HN. apply (T_App _ _ _ _ _ (TU (TArr A B))).
  - rewrite <- (FTy_inst A B). apply T_TAppC; assumption.
  - constructor. constructor; assumption.
Qed.

Lemma T_Let L Σ Γ A V M B :
  okV L A -> L ∣ Σ ∣ Γ ⊢v V : A -> L ∣ Σ ∣ A :: Γ ⊢c M : B ->
  L ∣ Σ ∣ Γ ⊢c letv A V M : B.
Proof. intros HA HV HM. econstructor; [constructor |]; eassumption. Qed.

Lemma T_If L Σ Γ V M N B :
  L ∣ Σ ∣ Γ ⊢v V : TBool -> L ∣ Σ ∣ Γ ⊢c M : B -> L ∣ Σ ∣ Γ ⊢c N : B ->
  L ∣ Σ ∣ Γ ⊢c ite V M N : B.
Proof. apply T_RecB. Qed.

Lemma T_NewF Σ Γ A : Σ ∣ Γ ⊢FPLc newF A : FTy (TCase A).
Proof.
  constructor. constructor; [exact I |]. constructor; [reflexivity |].
  apply (T_App _ _ _ _ _ (TCase (ren_vty id shift A))).
  - constructor. constructor. reflexivity.
  - constructor. reflexivity.
Qed.
