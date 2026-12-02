(* Tests for the obliviousness predicate, before defining it.
   The ∀X clause of Obl asks that M[T] σ ≅ new_T σ'. M[T] σ': M must not be able to tell
   the case σ it is given from a fresh one. Here: two terms that fail that clause, each
   refuted by one context that hands the same name to two case variables. *)

From Stdlib Require Import List PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export CtxEquiv.
Import ListNotations.

(* ---------- The semantics is deterministic ---------- *)

Lemma step_det Σ M Σ1 M1 :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ -> forall Σ2 M2, ⟨Σ ∣ M⟩ ↦ ⟨Σ2 ∣ M2⟩ -> Σ1 = Σ2 /\ M1 = M2.
Proof.
  induction 1; intros Σ2 M2 H2; inversion H2; subst; try (split; reflexivity);
    try contradiction;
    repeat match goal with H : ⟨_ ∣ Lam _ _⟩ ↦ ⟨_ ∣ _⟩ |- _ => inversion H
                         | H : ⟨_ ∣ TLamV _⟩ ↦ ⟨_ ∣ _⟩ |- _ => inversion H
                         | H : ⟨_ ∣ TLamC _⟩ ↦ ⟨_ ∣ _⟩ |- _ => inversion H
                         | H : ⟨_ ∣ Err⟩ ↦ ⟨_ ∣ _⟩ |- _ => inversion H end;
    try (match goal with H : ?n <> ?n |- _ => contradiction (H eq_refl) end);
    match goal with IH : forall _ _, ⟨_ ∣ _⟩ ↦ ⟨_ ∣ _⟩ -> _, H : ⟨_ ∣ _⟩ ↦ ⟨_ ∣ _⟩ |- _ =>
      destruct (IH _ _ H) as [-> ->]; split; reflexivity end.
Qed.

Lemma halt_no_step Σ V Σ' M' : ~ ⟨Σ ∣ Halt V⟩ ↦ ⟨Σ' ∣ M'⟩.
Proof. intros H. inversion H. Qed.

Lemma steps_halt_det Σ M Σ1 V1 :
  ⟨Σ ∣ M⟩ ↦* ⟨Σ1 ∣ Halt V1⟩ -> forall Σ2 V2, ⟨Σ ∣ M⟩ ↦* ⟨Σ2 ∣ Halt V2⟩ -> V1 = V2.
Proof.
  intros H. remember (Halt V1) as H1. induction H; intros Σ2 V2 H2; subst.
  - inversion H2; subst; [reflexivity | exfalso; eapply halt_no_step; eassumption].
  - inversion H2; subst; [exfalso; eapply halt_no_step; eassumption |].
    destruct (step_det _ _ _ _ H _ _ H1) as [-> ->]. eapply IHsteps; [reflexivity | eassumption].
Qed.

Lemma halts_det P V1 V2 : halts P V1 -> halts P V2 -> V1 = V2.
Proof. intros [Σ1 H1] [Σ2 H2]. exact (steps_halt_det _ _ _ _ H1 _ _ H2). Qed.

(* run a closed program by computing each step *)
Ltac run :=
  repeat (eapply St_step; [solve [repeat econstructor; try (intros ?; discriminate)] | cbn]);
  apply St_refl.

(* ---------- The aliasing context ---------- *)

(* (λf. new σ. (force f) σ σ) (thunk (λa. λb. [ ])): the hole sees b and a, both bound to
   the same fresh name *)
Definition KAB : vty := TU (TArr (TCase TBool) (TArr (TCase TBool) TObs)).

Definition alias2 : cctx :=
  CAppR (Lam KAB (New TBool (App (App (Force (var_vl 1)) (var_vl 0)) (var_vl 0))))
        (VCThunk (CLam (TCase TBool) (CLam (TCase TBool) CHole))).

Lemma alias2_typed : ctx_typed FPL alias2 [TCase TBool; TCase TBool] TObs.
Proof.
  unfold ctx_typed, alias2. apply (CT_AppR _ _ _ _ _ _ KAB).
  - constructor; [exact I |]. constructor; [reflexivity |].
    econstructor; [econstructor; [constructor; constructor; reflexivity | constructor; reflexivity] |].
    constructor; reflexivity.
  - constructor. constructor; [exact I |]. constructor; [exact I |]. constructor.
Qed.

(* ---------- eq_σ𝔹 ---------- *)

(* σ𝔹 : Case 𝔹 ⊢ ΛX. λσ:Case X. rec_OSum σ, (inj_σ𝔹 true) {x. halt true | halt false}
   : ∀X. Case X → Obs  (= ⟦∀X. Obs⟧) *)
Definition eqB : cm :=
  TLamV (Lam (TCase (var_vty 0)) (RecOSum (var_vl 0) (VInj (var_vl 1) VTru) (Halt VTru) (Halt VFls))).

Lemma eqB_typed : [] ∣ [TCase TBool] ⊢FPLc eqB : TAllV (TArr (TCase (var_vty 0)) TObs).
Proof.
  constructor. constructor; [exact I |]. econstructor; [reflexivity | constructor; reflexivity | | |].
  - econstructor; [reflexivity | constructor; reflexivity | constructor].
  - constructor. constructor.
  - constructor. constructor.
Qed.

(* the ∀X clause at T = 𝔹, in context σ : Case 𝔹, σ𝔹 : Case 𝔹 *)
Definition eqB_given : cm := App (TAppV (ren_cm id id shift eqB) TBool) (var_vl 0).
Definition eqB_fresh : cm :=
  New TBool (App (TAppV (ren_cm id id (fun n => S (S n)) eqB) TBool) (var_vl 0)).

Theorem eqB_not_oblivious :
  ~ ctx_equiv FPL [TCase TBool; TCase TBool] eqB_given eqB_fresh TObs.
Proof.
  intros [_ [_ H]]. destruct (H _ alias2_typed) as [Hh _].
  assert (Ht : halts (cplug alias2 eqB_given) VTru) by (eexists; run).
  assert (Hf : halts (cplug alias2 eqB_fresh) VFls) by (eexists; run).
  apply Hh in Ht. discriminate (halts_det _ _ _ Ht Hf).
Qed.

(* ---------- A type-equality test ---------- *)

(* ΛX. λσX. λx:X. ΛY. λσY. rec_OSum σY, (inj_σX x) {y. halt true | halt false}
   : ∀X. Case X → X → ∀Y. Case Y → Obs  (= ⟦∀X. X → ∀Y. Obs⟧); closed, but compares
   its two type arguments through their cases *)
Definition tyEq : cm :=
  TLamV (Lam (TCase (var_vty 0)) (Lam (var_vty 0)
    (TLamV (Lam (TCase (var_vty 0))
      (RecOSum (var_vl 0) (VInj (var_vl 2) (var_vl 1)) (Halt VTru) (Halt VFls)))))).

Lemma tyEq_typed :
  [] ∣ [] ⊢FPLc tyEq : TAllV (TArr (TCase (var_vty 0)) (TArr (var_vty 0)
                         (TAllV (TArr (TCase (var_vty 0)) TObs)))).
Proof.
  constructor. constructor; [exact I |]. constructor; [exact I |].
  constructor. constructor; [exact I |]. econstructor; [reflexivity | constructor; reflexivity | | |].
  - econstructor; [reflexivity | constructor; reflexivity | constructor; reflexivity].
  - constructor. constructor.
  - constructor. constructor.
Qed.

(* the inner ∀Y clause of tyEq[𝔹] σX true, at T = 𝔹, in context σY : Case 𝔹, σX : Case 𝔹 *)
Definition tyEq_given : cm :=
  App (TAppV (App (App (TAppV tyEq TBool) (var_vl 1)) VTru) TBool) (var_vl 0).
Definition tyEq_fresh : cm :=
  New TBool (App (TAppV (App (App (TAppV tyEq TBool) (var_vl 2)) VTru) TBool) (var_vl 0)).

Theorem tyEq_not_oblivious :
  ~ ctx_equiv FPL [TCase TBool; TCase TBool] tyEq_given tyEq_fresh TObs.
Proof.
  intros [_ [_ H]]. destruct (H _ alias2_typed) as [Hh _].
  assert (Ht : halts (cplug alias2 tyEq_given) VTru) by (eexists; run).
  assert (Hf : halts (cplug alias2 tyEq_fresh) VFls) by (eexists; run).
  apply Hh in Ht. discriminate (halts_det _ _ _ Ht Hf).
Qed.
