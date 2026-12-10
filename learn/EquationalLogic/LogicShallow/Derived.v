From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Typing.
From EqTheory Require Import EqTheory.
From LogicShallow Require Export Interface.
Import ListNotations.

(* Derived connectives and rules, proved once for every instance. The
   connectives are the impredicative encodings of the notes (§5), with
   ∀p:Prop as pAll over PROP. *)

Section Derived.
Context {L : ParamLogic}.

(* ---- Structural ------------------------------------------------- *)

Lemma l_hyp0 Φ φ : φ :: Φ ⊩ φ.
Proof. apply l_hyp. left. reflexivity. Qed.

Lemma l_weaken1 Φ φ ψ : Φ ⊩ φ -> ψ :: Φ ⊩ φ.
Proof. apply l_weaken. intros x Hx. right. exact Hx. Qed.

Lemma l_cut Φ φ ψ : Φ ⊩ φ -> φ :: Φ ⊩ ψ -> Φ ⊩ ψ.
Proof. intros H K. eapply l_imp_elim; [apply l_imp_intro, K | exact H]. Qed.

(* ---- Connectives ------------------------------------------------ *)

Definition pFalse : PROP := pAll (fun p : PROP => p).
Definition pTrue : PROP := pFalse ⇒ pFalse.
Definition pNot (φ : PROP) : PROP := φ ⇒ pFalse.
Definition pAnd (φ ψ : PROP) : PROP := pAll (fun p : PROP => (φ ⇒ ψ ⇒ p) ⇒ p).
Definition pOr (φ ψ : PROP) : PROP := pAll (fun p : PROP => (φ ⇒ p) ⇒ (ψ ⇒ p) ⇒ p).
Definition pIff (φ ψ : PROP) : PROP := pAnd (φ ⇒ ψ) (ψ ⇒ φ).
Definition pEx {T : Type} (P : T -> PROP) : PROP :=
  pAll (fun p : PROP => pAll (fun x => P x ⇒ p) ⇒ p).

Lemma l_false_elim Φ ψ : Φ ⊩ pFalse -> Φ ⊩ ψ.
Proof. intro H. exact (l_all_elim _ _ _ ψ H). Qed.

Lemma l_true_intro Φ : Φ ⊩ pTrue.
Proof. apply l_imp_intro, l_hyp0. Qed.

Lemma l_not_intro Φ φ : φ :: Φ ⊩ pFalse -> Φ ⊩ pNot φ.
Proof. apply l_imp_intro. Qed.

Lemma l_not_elim Φ φ : Φ ⊩ pNot φ -> Φ ⊩ φ -> Φ ⊩ pFalse.
Proof. apply l_imp_elim. Qed.

Lemma l_and_intro Φ φ ψ : Φ ⊩ φ -> Φ ⊩ ψ -> Φ ⊩ pAnd φ ψ.
Proof.
  intros H K. apply l_all_intro. intro p. apply l_imp_intro.
  eapply l_imp_elim; [eapply l_imp_elim; [apply l_hyp0 |] |];
    apply l_weaken1; assumption.
Qed.

Lemma l_and_elim1 Φ φ ψ : Φ ⊩ pAnd φ ψ -> Φ ⊩ φ.
Proof.
  intro H. eapply l_imp_elim; [exact (l_all_elim _ _ _ φ H) |].
  apply l_imp_intro, l_imp_intro. apply l_weaken1, l_hyp0.
Qed.

Lemma l_and_elim2 Φ φ ψ : Φ ⊩ pAnd φ ψ -> Φ ⊩ ψ.
Proof.
  intro H. eapply l_imp_elim; [exact (l_all_elim _ _ _ ψ H) |].
  apply l_imp_intro, l_imp_intro. apply l_hyp0.
Qed.

Lemma l_or_intro1 Φ φ ψ : Φ ⊩ φ -> Φ ⊩ pOr φ ψ.
Proof.
  intro H. apply l_all_intro. intro p. apply l_imp_intro, l_imp_intro.
  eapply l_imp_elim; [apply l_weaken1, l_hyp0 |]. do 2 apply l_weaken1. exact H.
Qed.

Lemma l_or_intro2 Φ φ ψ : Φ ⊩ ψ -> Φ ⊩ pOr φ ψ.
Proof.
  intro H. apply l_all_intro. intro p. apply l_imp_intro, l_imp_intro.
  eapply l_imp_elim; [apply l_hyp0 |]. do 2 apply l_weaken1. exact H.
Qed.

Lemma l_or_elim Φ φ ψ χ :
  Φ ⊩ pOr φ ψ -> φ :: Φ ⊩ χ -> ψ :: Φ ⊩ χ -> Φ ⊩ χ.
Proof.
  intros H K1 K2.
  eapply l_imp_elim; [eapply l_imp_elim; [exact (l_all_elim _ _ _ χ H) |] |];
    apply l_imp_intro; assumption.
Qed.

Lemma l_iff_intro Φ φ ψ : φ :: Φ ⊩ ψ -> ψ :: Φ ⊩ φ -> Φ ⊩ pIff φ ψ.
Proof. intros H K. apply l_and_intro; apply l_imp_intro; assumption. Qed.

Lemma l_iff_elim1 Φ φ ψ : Φ ⊩ pIff φ ψ -> Φ ⊩ φ -> Φ ⊩ ψ.
Proof. intro H. apply l_imp_elim. exact (l_and_elim1 _ _ _ H). Qed.

Lemma l_iff_elim2 Φ φ ψ : Φ ⊩ pIff φ ψ -> Φ ⊩ ψ -> Φ ⊩ φ.
Proof. intro H. apply l_imp_elim. exact (l_and_elim2 _ _ _ H). Qed.

Lemma l_ex_intro {T} Φ (P : T -> PROP) x : Φ ⊩ P x -> Φ ⊩ pEx P.
Proof.
  intro H. apply l_all_intro. intro p. apply l_imp_intro.
  eapply l_imp_elim; [exact (l_all_elim _ _ _ x (l_hyp0 _ _)) |].
  apply l_weaken1. exact H.
Qed.

Lemma l_ex_elim {T} Φ (P : T -> PROP) χ :
  Φ ⊩ pEx P -> (forall x, P x :: Φ ⊩ χ) -> Φ ⊩ χ.
Proof.
  intros H K. eapply l_imp_elim; [exact (l_all_elim _ _ _ χ H) |].
  apply l_all_intro. intro x. apply l_imp_intro, K.
Qed.

(* ---- Equality ---------------------------------------------------- *)

(* v is in the semantic type T. *)
Definition pIn (T : Ty) (v : Val) : PROP := pEq T v v.

(* A predicate on values respects equality at T. *)
Definition Resp (T : Ty) (P : Val -> PROP) : Prop :=
  forall Φ v w, Φ ⊩ pEq T v w -> Φ ⊩ P v -> Φ ⊩ P w.

(* Leibniz, for respectful predicates. *)
Lemma l_leibniz T (P : Val -> PROP) Φ v w :
  Resp T P -> Φ ⊩ pEq T v w -> Φ ⊩ P v -> Φ ⊩ P w.
Proof. intro HP. apply HP. Qed.

Lemma resp_const T φ : Resp T (fun _ => φ).
Proof. intros Φ v w _ H. exact H. Qed.

Lemma resp_imp T P Q : Resp T P -> Resp T Q -> Resp T (fun v => P v ⇒ Q v).
Proof.
  intros HP HQ Φ v w He H. apply l_imp_intro.
  apply (HQ _ v); [apply l_weaken1, He |].
  eapply l_imp_elim; [apply l_weaken1, H |].
  apply (HP _ w); [apply l_eq_sym, l_weaken1, He | apply l_hyp0].
Qed.

Lemma resp_all T {X} (P : X -> Val -> PROP) :
  (forall x, Resp T (P x)) -> Resp T (fun v => pAll (fun x => P x v)).
Proof.
  intros HP Φ v w He H. apply l_all_intro. intro x.
  apply (HP x _ v); [exact He | exact (l_all_elim _ _ _ x H)].
Qed.

Lemma resp_and T P Q : Resp T P -> Resp T Q -> Resp T (fun v => pAnd (P v) (Q v)).
Proof.
  intros HP HQ. unfold pAnd.
  apply (resp_all T (fun p v => (P v ⇒ Q v ⇒ p) ⇒ p)). intro p.
  repeat apply resp_imp; auto using resp_const.
Qed.

Lemma resp_or T P Q : Resp T P -> Resp T Q -> Resp T (fun v => pOr (P v) (Q v)).
Proof.
  intros HP HQ. unfold pOr.
  apply (resp_all T (fun p v => (P v ⇒ p) ⇒ (Q v ⇒ p) ⇒ p)). intro p.
  repeat apply resp_imp; auto using resp_const.
Qed.

Lemma resp_ex T {X} (P : X -> Val -> PROP) :
  (forall x, Resp T (P x)) -> Resp T (fun v => pEx (fun x => P x v)).
Proof.
  intros HP. unfold pEx.
  apply (resp_all T (fun p v => pAll (fun x => P x v ⇒ p) ⇒ p)). intro p.
  apply resp_imp; [| apply resp_const].
  apply (resp_all T (fun x v => P x v ⇒ p)). intro x.
  apply resp_imp; [apply HP | apply resp_const].
Qed.

(* Equations with a fixed side respect equality. *)
Lemma resp_eq_l T u : Resp T (fun v => pEq T v u).
Proof. intros Φ v w He H. eapply l_eq_trans; [apply l_eq_sym, He | exact H]. Qed.

Lemma resp_eq_r T u : Resp T (fun v => pEq T u v).
Proof. intros Φ v w He H. eapply l_eq_trans; [exact H | exact He]. Qed.

(* ---- The equational theory --------------------------------------- *)

Lemma ctx_rel_nil Φ η γ γ' : ctx_rel Φ [] η γ γ'.
Proof. intros [|i] B H; discriminate. Qed.

(* Computation equations, as equations of thunks. *)
Lemma l_eq_ax_c Φ Γ M N B η γ γ' :
  Γ ⊢c M ≡ N : B -> ctx_rel Φ Γ η γ γ' ->
  Φ ⊩ pEq (tyV η (TU B)) (vI η γ (VThunk M)) (vI η γ' (VThunk N)).
Proof.
  intros H Hγ. exact (l_eq_ax Φ Γ (VThunk M) (VThunk N) (TU B) η γ γ' (E_CongThunk _ _ _ _ H) Hγ).
Qed.

(* Closed equations need no related environments. *)
Lemma l_eq_ax_closed Φ V W A η γ : [] ⊢v V ≡ W : A -> Φ ⊩ pEq (tyV η A) (vI η γ V) (vI η γ W).
Proof. intro H. exact (l_eq_ax Φ [] V W A η γ γ H (ctx_rel_nil _ _ _ _)). Qed.

Lemma l_eq_ax_c_closed Φ M N B η γ :
  [] ⊢c M ≡ N : B -> Φ ⊩ pEq (tyV η (TU B)) (vI η γ (VThunk M)) (vI η γ (VThunk N)).
Proof. intro H. apply l_eq_ax_closed, E_CongThunk, H. Qed.

(* A closed typed value is in its type. *)
Lemma l_fund_closed Φ V A η γ : [] ⊢v V : A -> Φ ⊩ pIn (tyV η A) (vI η γ V).
Proof. intro H. exact (l_fund Φ [] V A η γ γ H (ctx_rel_nil _ _ _ _)). Qed.

End Derived.
