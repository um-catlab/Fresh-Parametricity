(* The translation ⟦−⟧ from L to L_OSum, and the wrapping W.
     ⟦∀X. B̲⟧ = ∀X. Case X → ⟦B̲⟧            (every other type former is mapped to itself)
     ⟦ΛX. M⟧ = ΛX. λσ:Case X. ⟦M⟧             (σ unused)
     ⟦M[A]⟧  = new_⟦A⟧ σ. ⟦M⟧[⟦A⟧] σ          (every type application gets a fresh case)
   W is indexed by L types and acts on L_OSum terms of the translated type. There are no
   complex values, so wrapping a value is written in continuation form:
     Wv A V K  =  K[W_A(V)/x]        Wc B̲ M  =  W_B̲(M)
     W_{A × A'}(V) = rec_× V {x, y. (W_A x, W_A' y)}     W_{U B̲}(V) = thunk (W_B̲ (force V))
     W_{A → B̲}(M) = λx. W_B̲ (M (W_A x))                 W_{∀X̲. B̲}(M) = ΛX̲. W_B̲ (M[X̲])
     W_{∀X. B̲}(M) = ΛX. λσ:Case X. W_B̲ (new_X σ'. M[X] σ')         (σ unused, σ' fresh)
   and W_{Γ ⊢ B̲}(M) wraps the result with W_B̲ and every free term variable with its type.
   This is the translation and wrapping of the prelim paper. The paper's context translation
   also adds σ_X : Case X for each value-type variable X in scope. Type variables are implicit
   here and no translated term refers to σ_X, so translated terms are typed in ⟦Γ⟧ alone; the
   paper's context is a weakening of it. *)

From Stdlib Require Import List PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export Safety.
Import ListNotations.

(* ---------- Types ---------- *)

Fixpoint trV (A : vty) : vty :=
  match A with
  | var_vty n => var_vty n
  | TBool => TBool
  | TProd A A' => TProd (trV A) (trV A')
  | TU B => TU (trC B)
  | TCase A => TCase (trV A)
  | TOSum => TOSum
  end
with trC (B : cty) : cty :=
  match B with
  | var_cty n => var_cty n
  | TObs => TObs
  | TArr A B => TArr (trV A) (trC B)
  | TAllV B => TAllV (TArr (TCase (var_vty 0)) (trC B))
  | TAllC B => TAllC (trC B)
  end.

Lemma tr_ren :
  (forall A ξv ξc, trV (ren_vty ξv ξc A) = ren_vty ξv ξc (trV A)) /\
  (forall B ξv ξc, trC (ren_cty ξv ξc B) = ren_cty ξv ξc (trC B)).
Proof. apply vty_cty_ind; intros; cbn; unfold_ups; cbn; f_equal; auto; f_equal; auto. Qed.

Lemma tr_subst :
  (forall A τv τc, trV (subst_vty τv τc A) = subst_vty (funcomp trV τv) (funcomp trC τc) (trV A)) /\
  (forall B τv τc, trC (subst_cty τv τc B) = subst_cty (funcomp trV τv) (funcomp trC τc) (trC B)).
Proof.
  apply vty_cty_ind; intros; cbn; f_equal; auto.
  - f_equal. rewrite H. apply ext_cty.
    + intros [|n]; unfold up_vty_vty, funcomp; cbn; [reflexivity | apply (proj1 tr_ren)].
    + intros n. unfold up_vty_cty, funcomp. apply (proj2 tr_ren).
  - rewrite H. apply ext_cty.
    + intros n. unfold up_cty_vty, funcomp. apply (proj1 tr_ren).
    + intros [|n]; unfold up_cty_cty, funcomp; cbn; [reflexivity | apply (proj2 tr_ren)].
Qed.

Lemma tr_vinst B A : trC (vinst B A) = vinst (trC B) (trV A).
Proof. unfold vinst. rewrite (proj2 tr_subst). apply ext_cty; [intros [|n] | intros n]; reflexivity. Qed.

Lemma tr_cinst B B' : trC (cinst B B') = cinst (trC B) (trC B').
Proof. unfold cinst. rewrite (proj2 tr_subst). apply ext_cty; [intros n | intros [|n]]; reflexivity. Qed.

Lemma map_tr_shiftV Γ : map trV (shiftV Γ) = shiftV (map trV Γ).
Proof. unfold shiftV. rewrite !map_map. apply map_ext. intros. apply (proj1 tr_ren). Qed.

Lemma map_tr_shiftC Γ : map trV (shiftC Γ) = shiftC (map trV Γ).
Proof. unfold shiftC. rewrite !map_map. apply map_ext. intros. apply (proj1 tr_ren). Qed.

(* ---------- Terms ---------- *)

Fixpoint trv (V : vl) : vl :=
  match V with
  | var_vl n => var_vl n
  | VTru => VTru
  | VFls => VFls
  | VPair V W => VPair (trv V) (trv W)
  | VThunk M => VThunk (trc M)
  | VInj s V => VInj (trv s) (trv V)
  | VCase n => VCase n
  end
with trc (M : cm) : cm :=
  match M with
  | Force V => Force (trv V)
  | Lam A M => Lam (trV A) (trc M)
  | App M V => App (trc M) (trv V)
  | TLamV M => TLamV (Lam (TCase (var_vty 0)) (ren_cm id id shift (trc M)))
  | TAppV M A => New (trV A) (App (TAppV (ren_cm id id shift (trc M)) (trV A)) (var_vl 0))
  | TLamC M => TLamC (trc M)
  | TAppC M B => TAppC (trc M) (trC B)
  | RecB V M N => RecB (trv V) (trc M) (trc N)
  | RecProd V M => RecProd (trv V) (trc M)
  | Halt V => Halt (trv V)
  | Err => Err
  | Fix B M => Fix (trC B) (trc M)
  | New A M => New (trV A) (trc M)
  | RecOSum s V M N => RecOSum (trv s) (trv V) (trc M) (trc N)
  end.

(* ---------- Typing helpers: term-variable renaming and substitution ---------- *)

Lemma typed_cren ℓ Σ Γ Δ ξ M B :
  (forall x, nth_error Δ (ξ x) = nth_error Γ x) ->
  ℓ ∣ Σ ∣ Γ ⊢c M : B -> ℓ ∣ Σ ∣ Δ ⊢c ren_cm id id ξ M : B.
Proof.
  intros Hξ HM. pose proof (proj2 (typed_ren ℓ) _ _ _ _ HM id id ξ Δ) as H.
  rewrite map_ren_id, rinstId'_cty in H. apply H. intros x. rewrite Hξ.
  destruct (nth_error Γ x); cbn; [rewrite rinstId'_vty |]; reflexivity.
Qed.

Lemma typed_csubst ℓ Σ Γ Δ σ M B :
  (forall x A, nth_error Γ x = Some A -> ℓ ∣ Σ ∣ Δ ⊢v σ x : A) ->
  ℓ ∣ Σ ∣ Γ ⊢c M : B -> ℓ ∣ Σ ∣ Δ ⊢c subst_cm var_vty var_cty σ M : B.
Proof.
  intros Hσ HM. pose proof (proj2 (typed_subst ℓ) _ _ _ _ HM var_vty var_cty σ Δ (okS_id ℓ)) as H.
  rewrite map_subst_id, subst_id_cty in H. apply H.
  intros x A Hx. rewrite subst_id_vty. exact (Hσ x A Hx).
Qed.

Lemma typed_cwk ℓ Σ Γ M B A0 : ℓ ∣ Σ ∣ Γ ⊢c M : B -> ℓ ∣ Σ ∣ A0 :: Γ ⊢c ren_cm id id shift M : B.
Proof. apply typed_cren. reflexivity. Qed.

(* ---------- ⟦−⟧ preserves typing ---------- *)

Theorem tr_typed :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> L_OSum ∣ map trV Σ ∣ map trV Γ ⊢v trv V : trV A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> L_OSum ∣ map trV Σ ∣ map trV Γ ⊢c trc M : trC B).
Proof.
  apply typed_ind; intros; cbn; try discriminate.
  - constructor. rewrite nth_error_map, e. reflexivity.
  - constructor.
  - constructor.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; assumption.
  - constructor; [exact I | assumption].
  - econstructor; eassumption.
  - constructor. constructor; [exact I |].
    rewrite <- map_tr_shiftV, <- map_tr_shiftV. apply typed_cwk. assumption.
  - rewrite tr_vinst. constructor; [reflexivity |].
    apply (T_App _ _ _ _ _ (TCase (trV A))); [| constructor; reflexivity].
    change (TArr (TCase (trV A)) (vinst (trC B) (trV A))) with (vinst (TArr (TCase (var_vty 0)) (trC B)) (trV A)).
    constructor; [exact I |]. apply typed_cwk. assumption.
  - constructor. rewrite <- map_tr_shiftC, <- map_tr_shiftC. assumption.
  - rewrite tr_cinst. constructor; [exact I | assumption].
  - constructor; assumption.
  - econstructor; eassumption.
  - constructor; assumption.
  - constructor. exact I.
  - constructor; [exact I | assumption].
Qed.

(* ---------- Wrapping ---------- *)

Fixpoint Wv (A : vty) (V : vl) (K : cm) : cm :=
  match A with
  | TProd A1 A2 =>
      RecProd V (Wv A1 (var_vl 1) (Wv A2 (var_vl 1)
        (subst_cm var_vty var_cty
           (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) K)))
  | TU B => vsubst1 K (VThunk (Wc B (Force V)))
  | _ => vsubst1 K V
  end
with Wc (B : cty) (M : cm) : cm :=
  match B with
  | TArr A B =>
      Lam (trV A) (Wv A (var_vl 0) (Wc B (App (ren_cm id id (fun n => S (S n)) M) (var_vl 0))))
  | TAllV B =>
      TLamV (Lam (TCase (var_vty 0))
        (Wc B (New (var_vty 0)
          (App (TAppV (ren_cm shift id (fun n => S (S n)) M) (var_vty 0)) (var_vl 0)))))
  | TAllC B => TLamC (Wc B (TAppC (ren_cm id shift id M) (var_cty 0)))
  | _ => M
  end.

(* wrap the free term variable k, of L type A, throughout M *)
Definition swap0 (k n : nat) : nat := if Nat.eqb n k then 0 else S n.
Definition Wvar (k : nat) (A : vty) (M : cm) : cm := Wv A (var_vl k) (ren_cm id id (swap0 k) M).

Fixpoint Wvars (k : nat) (Γ : list vty) (M : cm) : cm :=
  match Γ with
  | [] => M
  | A :: Γ => Wvars (S k) Γ (Wvar k A M)
  end.

(* W_{Γ ⊢ B̲}(M) *)
Definition WG (Γ : list vty) (B : cty) (M : cm) : cm := Wvars 0 Γ (Wc B M).

(* ---------- Wrapping preserves typing ---------- *)

Lemma vinst_ren_up C : vinst (ren_cty (up_ren shift) id C) (var_vty 0) = C.
Proof.
  unfold vinst. rewrite renSubst_cty. apply idSubst_cty; [intros [|n] | intros n]; reflexivity.
Qed.

Lemma cinst_ren_up C : cinst (ren_cty id (up_ren shift) C) (var_cty 0) = C.
Proof.
  unfold cinst. rewrite renSubst_cty. apply idSubst_cty; [intros n | intros [|n]]; reflexivity.
Qed.

Lemma W_typed :
  (forall A Σ Δ V K B, L_OSum ∣ Σ ∣ Δ ⊢v V : trV A -> L_OSum ∣ Σ ∣ trV A :: Δ ⊢c K : B ->
     L_OSum ∣ Σ ∣ Δ ⊢c Wv A V K : B) /\
  (forall B Σ Δ M, L_OSum ∣ Σ ∣ Δ ⊢c M : trC B -> L_OSum ∣ Σ ∣ Δ ⊢c Wc B M : trC B).
Proof.
  apply vty_cty_ind; intros; cbn; try (eapply typed_vsubst1; eassumption); try assumption.
  - (* A × A' *)
    econstructor; [eassumption |]. apply H; [constructor; reflexivity |].
    apply H0; [constructor; reflexivity |].
    eapply typed_csubst; [| eassumption].
    intros [|x] A0 Hx; cbn in Hx; [injection Hx as <-; constructor; constructor; reflexivity |].
    constructor. exact Hx.
  - (* U B̲ *)
    eapply typed_vsubst1; [eassumption |]. constructor. apply H. constructor. assumption.
  - (* A → B̲ *)
    constructor; [exact I |]. apply H; [constructor; reflexivity |].
    apply H0. econstructor; [| constructor; reflexivity].
    eapply typed_cren; [| eassumption]. reflexivity.
  - (* ∀X. B̲ *)
    constructor. constructor; [exact I |]. apply H. constructor; [reflexivity |].
    apply (T_App _ _ _ _ _ (TCase (var_vty 0))); [| constructor; reflexivity].
    rewrite <- (vinst_ren_up (trC c)).
    change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC c)) (var_vty 0)))
      with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC c))) (var_vty 0)).
    constructor; [exact I |].
    pose proof (proj2 (typed_ren L_OSum) _ _ _ _ H0 shift id (fun n => S (S n))
                  (TCase (var_vty 0) :: TCase (var_vty 0) :: shiftV Δ)) as HM.
    apply HM. intros x. cbn. unfold shiftV. rewrite nth_error_map. reflexivity.
  - (* ∀X̲. B̲ *)
    constructor. apply H. rewrite <- (cinst_ren_up (trC c)). constructor; [exact I |].
    pose proof (proj2 (typed_ren L_OSum) _ _ _ _ H0 id shift id (shiftC Δ)) as HM.
    apply HM. intros x. unfold shiftC. rewrite nth_error_map. reflexivity.
Qed.

Lemma Wvars_typed Σ Δ C : forall Γ k M,
  (forall i A, nth_error Γ i = Some A -> nth_error Δ (k + i) = Some (trV A)) ->
  L_OSum ∣ Σ ∣ Δ ⊢c M : C -> L_OSum ∣ Σ ∣ Δ ⊢c Wvars k Γ M : C.
Proof.
  induction Γ as [|A Γ IH]; intros k M HΓ HM; cbn; [exact HM |].
  apply IH; [intros i A' Hi; pose proof (HΓ (S i) A' Hi) as E; rewrite PeanoNat.Nat.add_succ_r in E; exact E |].
  unfold Wvar. apply (proj1 W_typed).
  - constructor. rewrite <- (PeanoNat.Nat.add_0_r k). exact (HΓ 0 A eq_refl).
  - eapply typed_cren; [| exact HM]. intros x. unfold swap0.
    destruct (Nat.eqb_spec x k) as [-> | Hne]; [| reflexivity].
    cbn. rewrite <- (PeanoNat.Nat.add_0_r k). rewrite (HΓ 0 A eq_refl). reflexivity.
Qed.

Theorem WG_typed Σ Γ B M :
  L_OSum ∣ Σ ∣ map trV Γ ⊢c M : trC B -> L_OSum ∣ Σ ∣ map trV Γ ⊢c WG Γ B M : trC B.
Proof.
  intros HM. apply Wvars_typed; [| apply (proj2 W_typed), HM].
  intros i A Hi. cbn. rewrite nth_error_map, Hi. reflexivity.
Qed.

(* the translated, wrapped L term is a well-typed L_OSum term *)
Corollary trW_typed Γ M B :
  Γ ⊢L_c M : B -> [] ∣ map trV Γ ⊢L_OSum_c WG Γ B (trc M) : trC B.
Proof. intros H. apply WG_typed. exact (proj2 tr_typed _ _ _ _ H). Qed.
