(* L_FPL as an Iris language: the basis of the model M.
   Expressions are computations; values are the terminal computations (λ, ΛX, ΛX̲, halt, ℧);
   evaluation contexts are built from [·] V, [·][A], [·][B̲]; the state is the list of
   allocated case names with their types. Iris's step relation agrees with OpSem.v. *)

From iris.program_logic Require Export language ectx_language ectxi_language.
From Revive.FreshParam Require Export OpSem.

Inductive tval :=
| TVLam (A : vty) (M : cm)
| TVTLamV (M : cm)
| TVTLamC (M : cm)
| TVHalt (V : vl)
| TVErr.

Definition of_tval (v : tval) : cm :=
  match v with
  | TVLam A M => Lam A M
  | TVTLamV M => TLamV M
  | TVTLamC M => TLamC M
  | TVHalt V => Halt V
  | TVErr => Err
  end.

Definition to_tval (M : cm) : option tval :=
  match M with
  | Lam A M => Some (TVLam A M)
  | TLamV M => Some (TVTLamV M)
  | TLamC M => Some (TVTLamC M)
  | Halt V => Some (TVHalt V)
  | Err => Some TVErr
  | _ => None
  end.

Inductive citem :=
| AppCtx (V : vl)
| TAppVCtx (A : vty)
| TAppCCtx (B : cty).

Definition fill_citem (K : citem) (M : cm) : cm :=
  match K with
  | AppCtx V => App M V
  | TAppVCtx A => TAppV M A
  | TAppCCtx B => TAppC M B
  end.

(* the redexes of OpSem.v, at the root *)
Inductive base_step : cm -> list vty -> list Empty_set -> cm -> list vty -> list cm -> Prop :=
| B_Force Σ M :         base_step (Force (VThunk M)) Σ [] M Σ []
| B_Beta Σ A M V :      base_step (App (Lam A M) V) Σ [] (vsubst1 M V) Σ []
| B_BetaV Σ M A :       base_step (TAppV (TLamV M) A) Σ [] (tsubstV M A) Σ []
| B_BetaC Σ M B :       base_step (TAppC (TLamC M) B) Σ [] (tsubstC M B) Σ []
| B_RecTrue Σ M N :     base_step (RecB VTru M N) Σ [] M Σ []
| B_RecFalse Σ M N :    base_step (RecB VFls M N) Σ [] N Σ []
| B_RecProd Σ V W M :   base_step (RecProd (VPair V W) M) Σ [] (vsubst2 M V W) Σ []
| B_Fix Σ B M :         base_step (Fix B M) Σ [] (vsubst1 M (VThunk (Fix B M))) Σ []
| B_New Σ A M :         base_step (New A M) Σ [] (vsubst1 M (VName (length Σ))) (Σ ++ [A]) []
| B_Match Σ n V M N :   base_step (RecOSum (VName n) (VInj (VName n) V) M N) Σ [] (vsubst1 M V) Σ []
| B_NoMatch Σ n m V M N :
    n <> m ->           base_step (RecOSum (VName n) (VInj (VName m) V) M N) Σ [] N Σ []
| B_ErrApp Σ V :        base_step (App Err V) Σ [] Err Σ []
| B_ErrAppV Σ A :       base_step (TAppV Err A) Σ [] Err Σ []
| B_ErrAppC Σ B :       base_step (TAppC Err B) Σ [] Err Σ [].

Lemma fpl_mixin : EctxiLanguageMixin of_tval to_tval fill_citem base_step.
Proof.
  split.
  - intros []; reflexivity.
  - intros M v. destruct M; cbn; try discriminate; intros H; injection H as <-; reflexivity.
  - intros e1 σ1 κ e2 σ2 efs H. inversion H; reflexivity.
  - intros [] e [v Hv]; cbn in Hv; discriminate.
  - intros [] e1 e2 H; injection H; auto.
  - intros [] [] e1 e2 H1 H2 H; cbn in H; try discriminate; injection H; intros; subst; reflexivity.
  - intros [] e σ1 κ e2 σ2 efs H; inversion H; subst; eexists; reflexivity.
Qed.

Canonical Structure fpl_ectxi_lang := EctxiLanguage fpl_mixin.
Canonical Structure fpl_ectx_lang := EctxLanguageOfEctxi fpl_ectxi_lang.
Canonical Structure fpl_lang := LanguageOfEctx fpl_ectx_lang.

(* ---------- Iris's steps are OpSem.v's steps ---------- *)

Lemma base_step_step M Σ κ M' Σ' efs : base_step M Σ κ M' Σ' efs -> ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩.
Proof. intros H. inversion H; subst; constructor; assumption. Qed.

Lemma fill_step K M Σ M' Σ' :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ ∣ ectx_language.fill (K : ectx fpl_ectx_lang) M⟩ ↦ ⟨Σ' ∣ ectx_language.fill K M'⟩.
Proof.
  revert M M'. induction K as [|Ki K IH]; intros M M' H; [exact H |].
  exact (IH (fill_citem Ki M) (fill_citem Ki M') ltac:(destruct Ki; cbn; constructor; exact H)).
Qed.

Theorem prim_step_step M Σ κ M' Σ' efs :
  @language.prim_step fpl_lang M Σ κ M' Σ' efs -> ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩.
Proof.
  intros [K e1 e2 -> -> Hb]. apply fill_step, (base_step_step _ _ _ _ _ _ Hb).
Qed.

Theorem step_prim_step M Σ M' Σ' :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> @language.prim_step fpl_lang M Σ [] M' Σ' [].
Proof.
  induction 1;
    try (apply (ectx_language.base_prim_step (Λ := fpl_ectx_lang)); constructor; assumption).
  - exact (ectx_language.fill_prim_step (Λ := fpl_ectx_lang) [AppCtx V] _ _ _ _ _ _ IHstep).
  - exact (ectx_language.fill_prim_step (Λ := fpl_ectx_lang) [TAppVCtx A] _ _ _ _ _ _ IHstep).
  - exact (ectx_language.fill_prim_step (Λ := fpl_ectx_lang) [TAppCCtx B] _ _ _ _ _ _ IHstep).
Qed.
