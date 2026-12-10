From Stdlib Require Import List.
Require Import core unscoped Syntax.
From Language Require Import Scoping Typing.
From Model Require Import PER Types Trackers SemSubst Fundamental.
From LogicDeep Require Import LogicTyping LogicDenotation.
Import ListNotations.

(* The logical fundamental lemma: the denotation of a well-typed logical
   term respects equality. Related value environments and related logical
   environments give related meanings (lper). This upgrades den from a
   plain function to a PER morphism, as fundamental does for 𝓛 terms. *)

(* ---- Related logical environments --------------------------------- *)

Fixpoint lenv_rel (ρ : tyenv) (Δ : list lty) : lenv Δ -> lenv Δ -> Prop :=
  match Δ return lenv Δ -> lenv Δ -> Prop with
  | [] => fun _ _ => True
  | τ :: Δ => fun δ δ' => lper τ ρ (fst δ) (fst δ') /\ lenv_rel ρ Δ (snd δ) (snd δ')
  end.

(* [[Δ]]ρ: a PER on logical environments, pointwise [[τ]]ρ. *)
Lemma lenv_rel_sym_trans ρ Δ :
  (forall δ δ', lenv_rel ρ Δ δ δ' -> lenv_rel ρ Δ δ' δ) /\
  (forall δ δ' δ'', lenv_rel ρ Δ δ δ' -> lenv_rel ρ Δ δ' δ'' -> lenv_rel ρ Δ δ δ'').
Proof.
  induction Δ as [| τ Δ IH]; cbn; [split; auto |].
  split.
  - intros δ δ' [Hx Hδ]. split; [exact (rsym (lPER τ ρ) Hx) | exact (proj1 IH _ _ Hδ)].
  - intros δ δ' δ'' [Hx Hδ] [Hy Hδ']. split;
      [exact (rtrans (lPER τ ρ) Hx Hy) | exact (proj2 IH _ _ _ Hδ Hδ')].
Qed.

Definition lenvPER (ρ : tyenv) (Δ : list lty) : PER (lenv Δ) :=
  Build_PER (lenv Δ) (lenv_rel ρ Δ)
    (proj1 (lenv_rel_sym_trans ρ Δ)) (proj2 (lenv_rel_sym_trans ρ Δ)).

Lemma lookup_rel ρ Δ δ δ' :
  lenv_rel ρ Δ δ δ' ->
  forall n τ (H : nth_error Δ n = Some τ),
    lper τ ρ (lookup Δ δ n τ H) (lookup Δ δ' n τ H).
Proof.
  induction Δ as [| τ0 Δ IH]; intros Hδ n τ H.
  - destruct (nth_error_nil_some n τ H).
  - destruct n as [| n]; cbn.
    + generalize (some_inj H). clear H. intro E. destruct E. exact (proj1 Hδ).
    + exact (IH _ _ (proj2 Hδ) n τ H).
Qed.

(* ---- Respect survives shifting types ------------------------------- *)

(* Under a type binder the environment gains a PER P, and Δ's types are
   shifted. The cast in lenv_shift carries related meanings to related
   meanings (lper_ren with ξ = S). *)
Lemma lper_shift τ ρ (P : VPER) x y :
  lper τ ρ x y ->
  lper (ren_lty S τ) (scons P ρ)
    (kcast (eq_sym (skof_ren S τ)) x) (kcast (eq_sym (skof_ren S τ)) y).
Proof.
  intro H. apply (proj2 (lper_ren τ S ρ (scons P ρ) (fun _ _ _ => iff_refl _) (skof_ren S τ) _ _)).
  rewrite !(kcast_comp _ _ eq_refl). exact H.
Qed.

Lemma lenv_shift_rel ρ (P : VPER) Δ δ δ' :
  lenv_rel ρ Δ δ δ' ->
  lenv_rel (scons P ρ) (map (ren_lty S) Δ) (lenv_shift Δ δ) (lenv_shift Δ δ').
Proof.
  induction Δ as [| τ Δ IH]; cbn; [trivial |].
  intros [Hx Hδ]. split; [exact (lper_shift τ ρ P _ _ Hx) | exact (IH _ _ Hδ)].
Qed.

(* ---- The semantic judgment ----------------------------------------- *)

(* Two denotations of Γ ; Δ ⊢l – : τ are related when related environments
   give related meanings. This is the logic's analogue of den_vj/den_cj.
   The fundamental lemma says den H is related to itself. *)
Definition lrel Γ Δ τ (F G : tyenv -> ClosingSub -> lenv Δ -> carrier τ) : Prop :=
  forall ρ γ γ' δ δ',
    den_Ctx' ρ Γ γ γ' -> lenv_rel ρ Δ δ δ' ->
    lper τ ρ (F ρ γ δ) (G ρ γ' δ').

(* lrel is a PER: [[Θ;Γ;Δ ⊢ τ]] := ⋂ρ. ([[Γ]]ρ × [[Δ]]ρ) ⇒ [[τ]]ρ.
   Symmetry and transitivity are the argument for Arr in PER.v, using that
   [[Γ]]ρ, [[Δ]]ρ and [[τ]]ρ are PERs. *)
Lemma lrel_sym_trans Γ Δ τ :
  (forall F G, lrel Γ Δ τ F G -> lrel Γ Δ τ G F) /\
  (forall F G K, lrel Γ Δ τ F G -> lrel Γ Δ τ G K -> lrel Γ Δ τ F K).
Proof.
  split.
  - intros F G H ρ γ γ' δ δ' Hγ Hδ.
    apply (rsym (lPER τ ρ)). apply H.
    + exact (rsym (den_Ctx ρ Γ) Hγ).
    + exact (rsym (lenvPER ρ Δ) Hδ).
  - intros F G K H1 H2 ρ γ γ' δ δ' Hγ Hδ.
    apply (rtrans (lPER τ ρ) (H1 ρ γ γ' δ δ' Hγ Hδ)). apply H2.
    + exact (rtrans (den_Ctx ρ Γ) (rsym (den_Ctx ρ Γ) Hγ) Hγ).
    + exact (rtrans (lenvPER ρ Δ) (rsym (lenvPER ρ Δ) Hδ) Hδ).
Qed.

Definition lrelPER Γ Δ τ : PER (tyenv -> ClosingSub -> lenv Δ -> carrier τ) :=
  Build_PER _ (lrel Γ Δ τ) (proj1 (lrel_sym_trans Γ Δ τ)) (proj2 (lrel_sym_trans Γ Δ τ)).

(* ---- Compatibility lemmas ------------------------------------------ *)

(* One per typing rule. Each relates the denotations of two terms with the
   same head, given related denotations of their parts, so they also serve
   the congruence rules of conversion. *)

Lemma lcompat_var Γ Δ n τ (Hn : nth_error Δ n = Some τ) :
  lrel Γ Δ τ (den (L_Var Γ Δ n τ Hn)) (den (L_Var Γ Δ n τ Hn)).
Proof.
  intros ρ γ γ' δ δ' _ Hδ. exact (lookup_rel ρ Δ δ δ' Hδ n τ Hn).
Qed.

Lemma lcompat_lamV Γ Δ A e e' τ
    (He : A :: Γ ; Δ ⊢l e : τ) (He' : A :: Γ ; Δ ⊢l e' : τ) :
  lrel (A :: Γ) Δ τ (den He) (den He') ->
  lrel Γ Δ (LArrV A τ) (den (L_LamV Γ Δ A e τ He)) (den (L_LamV Γ Δ A e' τ He')).
Proof.
  intros IH ρ γ γ' δ δ' Hγ Hδ. cbn [den lper]. intros v w Hvw.
  exact (IH ρ _ _ δ δ' (ctx_cons ρ Γ γ γ' A v w Hγ Hvw) Hδ).
Qed.

Lemma lcompat_appV Γ Δ e e' V V' A τ
    (He : Γ ; Δ ⊢l e : LArrV A τ) (He' : Γ ; Δ ⊢l e' : LArrV A τ)
    (HV : Γ ⊢v V : A) (HV' : Γ ⊢v V' : A) :
  lrel Γ Δ (LArrV A τ) (den He) (den He') ->
  den_vj Γ A (eraseCl_vl V) (eraseCl_vl V') ->
  lrel Γ Δ τ (den (L_AppV Γ Δ e V A τ He HV)) (den (L_AppV Γ Δ e' V' A τ He' HV')).
Proof.
  intros IH EV ρ γ γ' δ δ' Hγ Hδ. cbn [den].
  exact (IH ρ γ γ' δ δ' Hγ Hδ _ _ (EV ρ γ γ' Hγ)).
Qed.

Lemma lcompat_lamL Γ Δ τ e e' σ
    (He : Γ ; τ :: Δ ⊢l e : σ) (He' : Γ ; τ :: Δ ⊢l e' : σ) :
  lrel Γ (τ :: Δ) σ (den He) (den He') ->
  lrel Γ Δ (LArrL τ σ) (den (L_LamL Γ Δ τ e σ He)) (den (L_LamL Γ Δ τ e' σ He')).
Proof.
  intros IH ρ γ γ' δ δ' Hγ Hδ. cbn [den lper]. intros x y Hxy.
  exact (IH ρ γ γ' (x, δ) (y, δ') Hγ (conj Hxy Hδ)).
Qed.

Lemma lcompat_appL Γ Δ e1 e1' e2 e2' τ σ
    (H1 : Γ ; Δ ⊢l e1 : LArrL τ σ) (H1' : Γ ; Δ ⊢l e1' : LArrL τ σ)
    (H2 : Γ ; Δ ⊢l e2 : τ) (H2' : Γ ; Δ ⊢l e2' : τ) :
  lrel Γ Δ (LArrL τ σ) (den H1) (den H1') ->
  lrel Γ Δ τ (den H2) (den H2') ->
  lrel Γ Δ σ (den (L_AppL Γ Δ e1 e2 τ σ H1 H2)) (den (L_AppL Γ Δ e1' e2' τ σ H1' H2')).
Proof.
  intros IH1 IH2 ρ γ γ' δ δ' Hγ Hδ. cbn [den].
  exact (IH1 ρ γ γ' δ δ' Hγ Hδ _ _ (IH2 ρ γ γ' δ δ' Hγ Hδ)).
Qed.

Lemma lcompat_eq Γ Δ A V V' W W'
    (HV : Γ ⊢v V : A) (HV' : Γ ⊢v V' : A) (HW : Γ ⊢v W : A) (HW' : Γ ⊢v W' : A) :
  den_vj Γ A (eraseCl_vl V) (eraseCl_vl V') ->
  den_vj Γ A (eraseCl_vl W) (eraseCl_vl W') ->
  lrel Γ Δ LProp (den (L_Eq Γ Δ A V W HV HW)) (den (L_Eq Γ Δ A V' W' HV' HW')).
Proof.
  intros EV EW ρ γ γ' δ δ' Hγ _. cbn [den lper].
  pose proof (EV ρ γ γ' Hγ) as EV'. pose proof (EW ρ γ γ' Hγ) as EW'.
  split; intro E.
  - exact (rtrans _ (rtrans _ (rsym _ EV') E) EW').
  - exact (rtrans _ (rtrans _ EV' E) (rsym _ EW')).
Qed.

Lemma lcompat_imp Γ Δ φ φ' ψ ψ'
    (Hφ : Γ ; Δ ⊢l φ : LProp) (Hφ' : Γ ; Δ ⊢l φ' : LProp)
    (Hψ : Γ ; Δ ⊢l ψ : LProp) (Hψ' : Γ ; Δ ⊢l ψ' : LProp) :
  lrel Γ Δ LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den Hψ) (den Hψ') ->
  lrel Γ Δ LProp (den (L_Imp Γ Δ φ ψ Hφ Hψ)) (den (L_Imp Γ Δ φ' ψ' Hφ' Hψ')).
Proof.
  intros IHφ IHψ ρ γ γ' δ δ' Hγ Hδ. cbn [den lper].
  pose proof (IHφ ρ γ γ' δ δ' Hγ Hδ). pose proof (IHψ ρ γ γ' δ δ' Hγ Hδ).
  cbn in *. tauto.
Qed.

Lemma lcompat_allV Γ Δ A φ φ'
    (Hφ : A :: Γ ; Δ ⊢l φ : LProp) (Hφ' : A :: Γ ; Δ ⊢l φ' : LProp) :
  lrel (A :: Γ) Δ LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllV Γ Δ A φ Hφ)) (den (L_AllV Γ Δ A φ' Hφ')).
Proof.
  intros IH ρ γ γ' δ δ' Hγ Hδ. cbn [den lper].
  split; intros K v Hv;
    apply (IH ρ (scons v γ) (scons v γ') δ δ' (ctx_cons ρ Γ γ γ' A v v Hγ Hv) Hδ);
    exact (K v Hv).
Qed.

Lemma lcompat_allL Γ Δ τ φ φ'
    (Hφ : Γ ; τ :: Δ ⊢l φ : LProp) (Hφ' : Γ ; τ :: Δ ⊢l φ' : LProp) :
  lrel Γ (τ :: Δ) LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllL Γ Δ τ φ Hφ)) (den (L_AllL Γ Δ τ φ' Hφ')).
Proof.
  intros IH ρ γ γ' δ δ' Hγ Hδ. cbn [den lper].
  split; intros K x Hx;
    apply (IH ρ γ γ' (x, δ) (x, δ') Hγ (conj Hx Hδ));
    exact (K x Hx).
Qed.

Lemma lcompat_allT Γ Δ φ φ'
    (Hφ : map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l φ : LProp)
    (Hφ' : map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l φ' : LProp) :
  lrel (map (ren_vty S) Γ) (map (ren_lty S) Δ) LProp (den Hφ) (den Hφ') ->
  lrel Γ Δ LProp (den (L_AllT Γ Δ φ Hφ)) (den (L_AllT Γ Δ φ' Hφ')).
Proof.
  intros IH ρ γ γ' δ δ' Hγ Hδ. cbn [den lper].
  split; intros K P;
    apply (IH (scons P ρ) γ γ' (lenv_shift Δ δ) (lenv_shift Δ δ')
             (den_ctx_shift ρ Γ γ γ' P Hγ) (lenv_shift_rel ρ P Δ δ δ' Hδ));
    exact (K P).
Qed.

(* ---- The fundamental lemma ----------------------------------------- *)

Theorem lfundamental Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) : lrel Γ Δ τ (den H) (den H).
Proof.
  induction H.
  - apply lcompat_var.
  - apply lcompat_lamV; assumption.
  - apply lcompat_appV; [assumption | apply (proj1 fundamental); assumption].
  - apply lcompat_lamL; assumption.
  - apply lcompat_appL; assumption.
  - apply lcompat_eq; apply (proj1 fundamental); assumption.
  - apply lcompat_imp; assumption.
  - apply lcompat_allV; assumption.
  - apply lcompat_allL; assumption.
  - apply lcompat_allT; assumption.
Qed.
