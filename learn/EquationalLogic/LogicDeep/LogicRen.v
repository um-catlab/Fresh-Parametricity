From Stdlib Require Import List Eqdep_dec.
Require Import core unscoped Syntax.
From Language Require Import Scoping Typing TypingRen.
From Model Require Import PER Types Trackers SemSubst Fundamental.
From LogicDeep Require Import LogicTyping LogicDenotation LogicFundamental LogicCoherence.
Import ListNotations.

(* Renaming in logical terms: typing and denotation.

   ren_ltm ξt ξv ξl renames type, value and logical variables at once. A
   renamed term has the same meaning, read in renamed environments. *)

(* ---- Typing ------------------------------------------------------- *)

Definition lren_ok (ξt ξl : nat -> nat) (Δ Δ' : list lty) : Prop :=
  forall n τ, nth_error Δ n = Some τ -> nth_error Δ' (ξl n) = Some (ren_lty ξt τ).

Lemma lren_ok_cons ξt ξl Δ Δ' τ :
  lren_ok ξt ξl Δ Δ' -> lren_ok ξt (upRen_ltm_ltm ξl) (τ :: Δ) (ren_lty ξt τ :: Δ').
Proof. intros H [|n] σ Hn; cbn in *; [injection Hn as <-; reflexivity | exact (H n σ Hn)]. Qed.

Lemma ren_lty_up_shift ξ τ :
  ren_lty (upRen_vty_vty ξ) (ren_lty S τ) = ren_lty S (ren_lty ξ τ).
Proof. rewrite !renRen_lty. apply extRen_lty. intro; reflexivity. Qed.

Lemma lren_ok_tshift ξt ξl Δ Δ' :
  lren_ok ξt ξl Δ Δ' ->
  lren_ok (upRen_vty_vty ξt) ξl (map (ren_lty S) Δ) (map (ren_lty S) Δ').
Proof.
  intros H n σ Hn. apply nth_error_map_inv in Hn as (τ & Hn & ->).
  rewrite (nth_error_map_some _ _ _ _ (H n τ Hn)). f_equal. symmetry. apply ren_lty_up_shift.
Qed.

Lemma ltyped_ren Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) :
  forall ξt ξv ξl Γ' Δ', ren_ok ξt ξv Γ Γ' -> lren_ok ξt ξl Δ Δ' ->
    Γ' ; Δ' ⊢l ren_ltm ξt ξv ξl e : ren_lty ξt τ.
Proof.
  induction H as
    [ Γ Δ n τ Hn
    | Γ Δ A e τ He IH
    | Γ Δ e V A τ He IH HV
    | Γ Δ τ e σ He IH
    | Γ Δ e e' τ σ He IH He' IH'
    | Γ Δ A V W HV HW
    | Γ Δ φ ψ Hφ IHφ Hψ IHψ
    | Γ Δ A φ Hφ IH
    | Γ Δ τ φ Hφ IH
    | Γ Δ φ Hφ IH ];
    intros ξt ξv ξl Γ' Δ' Hg Hd; cbn.
  - constructor. exact (Hd n τ Hn).
  - constructor. apply IH; [apply ren_ok_cons |]; assumption.
  - eapply L_AppV; [exact (IH ξt ξv ξl Γ' Δ' Hg Hd) | exact (proj1 typing_ren _ _ _ HV ξt ξv Γ' Hg)].
  - constructor. apply IH; [| apply lren_ok_cons]; assumption.
  - eapply L_AppL; [exact (IH ξt ξv ξl Γ' Δ' Hg Hd) | exact (IH' ξt ξv ξl Γ' Δ' Hg Hd)].
  - constructor; [exact (proj1 typing_ren _ _ _ HV ξt ξv Γ' Hg) | exact (proj1 typing_ren _ _ _ HW ξt ξv Γ' Hg)].
  - constructor; [apply IHφ | apply IHψ]; assumption.
  - constructor. apply IH; [apply ren_ok_cons |]; assumption.
  - constructor. apply IH; [| apply lren_ok_cons]; assumption.
  - constructor. apply IH; [apply ren_ok_tshift | apply lren_ok_tshift]; assumption.
Qed.

(* ---- Inversion ---------------------------------------------------- *)

Lemma inv_Var Γ Δ n T : Γ ; Δ ⊢l var_ltm n : T -> nth_error Δ n = Some T.
Proof. intro H. inversion H; subst; assumption. Qed.

Lemma inv_LamV Γ Δ A e T :
  Γ ; Δ ⊢l LLamV A e : T -> { τ : lty & ((A :: Γ ; Δ ⊢l e : τ) * (T = LArrV A τ))%type }.
Proof. intro H. inversion H; subst. eexists. split; [eassumption | reflexivity]. Qed.

Lemma inv_AppV Γ Δ e V T :
  Γ ; Δ ⊢l LAppV e V : T -> { A : vty & ((Γ ; Δ ⊢l e : LArrV A T) * (Γ ⊢v V : A))%type }.
Proof. intro H. inversion H; subst. eexists. split; eassumption. Qed.

Lemma inv_LamL Γ Δ τ e T :
  Γ ; Δ ⊢l LLamL τ e : T -> { σ : lty & ((Γ ; τ :: Δ ⊢l e : σ) * (T = LArrL τ σ))%type }.
Proof. intro H. inversion H; subst. eexists. split; [eassumption | reflexivity]. Qed.

Lemma inv_AppL Γ Δ e e' T :
  Γ ; Δ ⊢l LAppL e e' : T -> { τ : lty & ((Γ ; Δ ⊢l e : LArrL τ T) * (Γ ; Δ ⊢l e' : τ))%type }.
Proof. intro H. inversion H; subst. eexists. split; eassumption. Qed.

Lemma inv_Eq Γ Δ A V W T :
  Γ ; Δ ⊢l PEq A V W : T -> Γ ⊢v V : A /\ Γ ⊢v W : A.
Proof. intro H. inversion H; subst. split; assumption. Qed.

Lemma inv_Imp Γ Δ φ ψ T :
  Γ ; Δ ⊢l PImp φ ψ : T -> ((Γ ; Δ ⊢l φ : LProp) * (Γ ; Δ ⊢l ψ : LProp))%type.
Proof. intro H. inversion H; subst. split; assumption. Qed.

Lemma inv_AllV Γ Δ A φ T : Γ ; Δ ⊢l PAllV A φ : T -> A :: Γ ; Δ ⊢l φ : LProp.
Proof. intro H. inversion H; subst. assumption. Qed.

Lemma inv_AllL Γ Δ τ φ T : Γ ; Δ ⊢l PAllL τ φ : T -> Γ ; τ :: Δ ⊢l φ : LProp.
Proof. intro H. inversion H; subst. assumption. Qed.

Lemma inv_AllT Γ Δ φ T :
  Γ ; Δ ⊢l PAllT φ : T -> map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l φ : LProp.
Proof. intro H. inversion H; subst. assumption. Qed.

(* ---- Environments ------------------------------------------------- *)

Lemma lookup_zero Δ τ (δ : lenv (τ :: Δ)) (Hn : nth_error (τ :: Δ) 0 = Some τ) :
  lookup (τ :: Δ) δ 0 τ Hn = fst δ.
Proof. cbn. rewrite (UIP_dec lty_eq_dec (some_inj Hn) eq_refl). reflexivity. Qed.

(* A lookup in a shifted environment is a cast of a lookup in the original. *)
Lemma lookup_shift Δ (δ : lenv Δ) n τ1 (Hn : nth_error (map (ren_lty S) Δ) n = Some τ1) :
  exists τ0 (H0 : nth_error Δ n = Some τ0) (E : skof τ0 = skof τ1),
    lookup _ (lenv_shift Δ δ) n τ1 Hn = kcast E (lookup Δ δ n τ0 H0).
Proof.
  revert δ n τ1 Hn. induction Δ as [| τ Δ IH]; intros δ n τ1 Hn.
  - destruct (nth_error_nil_some n τ1 Hn).
  - destruct n as [| n].
    + pose proof (some_inj Hn) as e. subst τ1.
      exists τ, eq_refl, (eq_sym (skof_ren S τ)).
      change (lookup (ren_lty S τ :: map (ren_lty S) Δ) (lenv_shift (τ :: Δ) δ) 0 (ren_lty S τ) Hn
              = kcast (eq_sym (skof_ren S τ)) (lookup (τ :: Δ) δ 0 τ eq_refl)).
      rewrite !lookup_zero. reflexivity.
    + exact (IH (snd δ) n τ1 Hn).
Qed.

(* γ i and γ' (ξv i) are related: γ is γ' renamed. *)
Definition vren_rel (ρ : tyenv) Γ (ξv : nat -> nat) (γ γ' : ClosingSub) : Prop :=
  den_Ctx' ρ Γ γ (fun i => γ' (ξv i)).

Lemma vren_rel_cons ρ Γ ξv γ γ' A v w :
  vren_rel ρ Γ ξv γ γ' -> den_vty ρ A v w ->
  vren_rel ρ (A :: Γ) (upRen_vl_vl ξv) (scons v γ) (scons w γ').
Proof.
  intros Hγ Hvw [| i] B Hi; cbn in Hi |- *; [injection Hi as <-; exact Hvw | exact (Hγ i B Hi)].
Qed.

(* δ n and δ' (ξl n) are related, whatever their types, up to a cast. *)
Definition lren_rel (ρ : tyenv) Δ Δ' (ξl : nat -> nat) (δ : lenv Δ) (δ' : lenv Δ') : Prop :=
  forall n τ (Hn : nth_error Δ n = Some τ) τ' (Hn' : nth_error Δ' (ξl n) = Some τ')
    (E : skof τ' = skof τ),
    lper τ ρ (lookup Δ δ n τ Hn) (kcast E (lookup Δ' δ' (ξl n) τ' Hn')).

Lemma lren_rel_cons ρ Δ Δ' ξl δ δ' τ τ' (x : carrier τ) (y : carrier τ') :
  lren_rel ρ Δ Δ' ξl δ δ' ->
  (forall E : skof τ' = skof τ, lper τ ρ x (kcast E y)) ->
  lren_rel ρ (τ :: Δ) (τ' :: Δ') (upRen_ltm_ltm ξl) (x, δ) (y, δ').
Proof.
  intros Hl Hxy [| n] τ1 Hn τ1' Hn' E.
  - pose proof (some_inj Hn) as e. subst τ1.
    pose proof (some_inj Hn') as e. subst τ1'.
    rewrite !lookup_zero. exact (Hxy E).
  - exact (Hl n τ1 Hn τ1' Hn' E).
Qed.

Lemma lren_rel_shift ρ (P : VPER) Δ Δ' ξl δ δ' :
  lren_rel ρ Δ Δ' ξl δ δ' ->
  lren_rel (scons P ρ) (map (ren_lty S) Δ) (map (ren_lty S) Δ') ξl
    (lenv_shift Δ δ) (lenv_shift Δ' δ').
Proof.
  intros Hl n τ1 Hn τ1' Hn' E1.
  destruct (lookup_shift Δ δ n τ1 Hn) as (τ0 & H0 & E0 & ->).
  destruct (lookup_shift Δ' δ' (ξl n) τ1' Hn') as (τ0' & H0' & E0' & ->).
  assert (τ1 = ren_lty S τ0) as e
    by (rewrite nth_error_map, H0 in Hn; cbn in Hn; congruence).
  subst τ1.
  apply (proj2 (lper_ren τ0 S ρ (scons P ρ) (fun _ _ _ => iff_refl _) (skof_ren S τ0) _ _)).
  rewrite (kcast_comp E0 (skof_ren S τ0) eq_refl), (kcast_comp E0' E1 (eq_trans E0' E1)),
    (kcast_comp (eq_trans E0' E1) (skof_ren S τ0) (eq_trans (eq_trans E0' E1) (skof_ren S τ0))).
  exact (Hl n τ0 H0 τ0' H0' _).
Qed.

(* ---- Switching derivations ---------------------------------------- *)

(* By coherence, any derivation of the renamed term will do. *)
Lemma lper_switch τ ξ (ρ ρ' : tyenv) Γ' Δ' e' (H' Hc : Γ' ; Δ' ⊢l e' : ren_lty ξ τ)
    γ' δ' (E : skof (ren_lty ξ τ) = skof τ) X :
  (forall i v w, ρ' (ξ i) v w <-> ρ i v w) ->
  den_Ctx' ρ' Γ' γ' γ' -> lenv_rel ρ' Δ' δ' δ' ->
  lper τ ρ X (kcast E (den Hc ρ' γ' δ')) ->
  lper τ ρ X (kcast E (den H' ρ' γ' δ')).
Proof.
  intros Hρ Hγ Hδ K. apply (rtrans (lPER τ ρ) K).
  apply (proj1 (lper_ren τ ξ ρ ρ' Hρ E _ _)).
  exact (lcoherence _ _ _ _ Hc H' ρ' γ' γ' δ' δ' Hγ Hδ).
Qed.

(* ---- The renaming lemma ------------------------------------------- *)

Theorem lren_sem Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) :
  forall ξt ξv ξl Γ' Δ' (H' : Γ' ; Δ' ⊢l ren_ltm ξt ξv ξl e : ren_lty ξt τ)
    (ρ ρ' : tyenv) γ γ' δ δ' (E : skof (ren_lty ξt τ) = skof τ),
    (forall i v w, ρ' (ξt i) v w <-> ρ i v w) ->
    ren_ok ξt ξv Γ Γ' -> lren_ok ξt ξl Δ Δ' ->
    vren_rel ρ Γ ξv γ γ' -> den_Ctx' ρ' Γ' γ' γ' ->
    lren_rel ρ Δ Δ' ξl δ δ' -> lenv_rel ρ' Δ' δ' δ' ->
    lper τ ρ (den H ρ γ δ) (kcast E (den H' ρ' γ' δ')).
Proof.
  induction H as
    [ Γ Δ n τ Hn
    | Γ Δ A e τ He IH
    | Γ Δ e V A τ He IH HV
    | Γ Δ τ e σ He IH
    | Γ Δ e e' τ σ He IH He2 IH2
    | Γ Δ A V W HV HW
    | Γ Δ φ ψ Hφ IHφ Hψ IHψ
    | Γ Δ A φ Hφ IH
    | Γ Δ τ φ Hφ IH
    | Γ Δ φ Hφ IH ];
    intros ξt ξv ξl Γ' Δ' H' ρ ρ' γ γ' δ δ' E Hρ Hg Hd Hγ Hγ' Hl Hδ'.
  - (* variable *)
    apply (lper_switch _ _ _ _ _ _ _ H' (L_Var Γ' Δ' (ξl n) _ (inv_Var _ _ _ _ H')) _ _ _ _ Hρ Hγ' Hδ').
    cbn [den]. apply Hl.
  - (* λx:A *)
    destruct (inv_LamV _ _ _ _ _ H') as [τ0 [He' Eτ]]. cbn in Eτ. injection Eτ as <-.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_LamV _ _ _ _ _ He') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. intros v w Hvw. rewrite (kcast_arrV E (skof_ren ξt τ)).
    assert (Hww : den_vty ρ' (ren_vty ξt A) w w).
    { apply (proj2 (proj1 den_type_ren A ξt ρ' ρ Hρ w w)). exact (rtrans _ (rsym _ Hvw) Hvw). }
    apply (IH ξt (upRen_vl_vl ξv) ξl _ _ He' ρ ρ' (scons v γ) (scons w γ') δ δ' _ Hρ
             (ren_ok_cons _ _ _ _ _ Hg) Hd).
    + exact (vren_rel_cons _ _ _ _ _ _ _ _ Hγ Hvw).
    + exact (ctx_cons _ _ _ _ _ _ _ Hγ' Hww).
    + exact Hl.
    + exact Hδ'.
  - (* e V *)
    destruct (inv_AppV _ _ _ _ _ H') as [A0 [He' HV']].
    pose proof (ltyped_unique _ _ _ _ (ltyped_ren _ _ _ _ He ξt ξv ξl Γ' Δ' Hg Hd) _ He') as U.
    cbn in U. injection U as ->.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_AppV _ _ _ _ _ _ He' HV') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den]. rewrite <- (kcast_arrV (skof_ren ξt (LArrV A τ)) E).
    apply (IH ξt ξv ξl Γ' Δ' He' ρ ρ' γ γ' δ δ' _ Hρ Hg Hd Hγ Hγ' Hl Hδ').
    rewrite (eraseCl_vl_ren V ξt ξv γ' (fun i => γ' (ξv i))) by (intro; reflexivity).
    exact (proj1 fundamental Γ V A HV ρ γ _ Hγ).
  - (* λp:τ *)
    destruct (inv_LamL _ _ _ _ _ H') as [σ0 [He' Eσ]]. cbn in Eσ. injection Eσ as <-.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_LamL _ _ _ _ _ He') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. intros x y Hxy.
    rewrite (kcast_arrL E (eq_sym (skof_ren ξt τ)) (skof_ren ξt σ)).
    apply (IH ξt ξv (upRen_ltm_ltm ξl) _ _ He' ρ ρ' γ γ' (x, δ) (kcast (eq_sym (skof_ren ξt τ)) y, δ')
             _ Hρ Hg (lren_ok_cons _ _ _ _ _ Hd) Hγ Hγ').
    + apply lren_rel_cons; [exact Hl |]. intro E1.
      rewrite (kcast_comp _ E1 eq_refl). exact Hxy.
    + split; [| exact Hδ']. cbn [fst].
      apply (proj2 (lper_ren τ ξt ρ ρ' Hρ (skof_ren ξt τ) _ _)).
      rewrite (kcast_comp _ _ eq_refl). cbn [kcast eq_rect].
      exact (rtrans (lPER τ ρ) (rsym (lPER τ ρ) Hxy) Hxy).
  - (* e e' *)
    destruct (inv_AppL _ _ _ _ _ H') as [τ0 [He' He2']].
    pose proof (ltyped_unique _ _ _ _ (ltyped_ren _ _ _ _ He ξt ξv ξl Γ' Δ' Hg Hd) _ He') as U.
    cbn in U. injection U as ->.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_AppL _ _ _ _ _ _ He' He2') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den].
    pose proof (IH ξt ξv ξl Γ' Δ' He' ρ ρ' γ γ' δ δ' (skof_ren ξt (LArrL τ σ)) Hρ Hg Hd Hγ Hγ' Hl Hδ') as K1.
    pose proof (IH2 ξt ξv ξl Γ' Δ' He2' ρ ρ' γ γ' δ δ' (skof_ren ξt τ) Hρ Hg Hd Hγ Hγ' Hl Hδ') as K2.
    pose proof (K1 _ _ K2) as K.
    rewrite (kcast_arrL _ (eq_sym (skof_ren ξt τ)) (skof_ren ξt σ)) in K.
    rewrite (kcast_comp _ _ eq_refl) in K. cbn [kcast eq_rect] in K.
    rewrite (kcast_irr E (skof_ren ξt σ)). exact K.
  - (* V =_A W *)
    destruct (inv_Eq _ _ _ _ _ _ H') as [HV' HW'].
    apply (lper_switch _ _ _ _ _ _ _ H' (L_Eq _ _ _ _ _ HV' HW') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. rewrite kcast_id.
    rewrite (eraseCl_vl_ren V ξt ξv γ' (fun i => γ' (ξv i))) by (intro; reflexivity).
    rewrite (eraseCl_vl_ren W ξt ξv γ' (fun i => γ' (ξv i))) by (intro; reflexivity).
    rewrite (proj1 den_type_ren A ξt ρ' ρ Hρ).
    pose proof (proj1 fundamental Γ V A HV ρ γ _ Hγ) as EV.
    pose proof (proj1 fundamental Γ W A HW ρ γ _ Hγ) as EW.
    split; intro K.
    + exact (rtrans _ (rtrans _ (rsym _ EV) K) EW).
    + exact (rtrans _ (rtrans _ EV K) (rsym _ EW)).
  - (* φ ⇒ ψ *)
    destruct (inv_Imp _ _ _ _ _ H') as [Hφ' Hψ'].
    apply (lper_switch _ _ _ _ _ _ _ H' (L_Imp _ _ _ _ Hφ' Hψ') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. rewrite kcast_id.
    pose proof (IHφ ξt ξv ξl Γ' Δ' Hφ' ρ ρ' γ γ' δ δ' eq_refl Hρ Hg Hd Hγ Hγ' Hl Hδ') as K1.
    pose proof (IHψ ξt ξv ξl Γ' Δ' Hψ' ρ ρ' γ γ' δ δ' eq_refl Hρ Hg Hd Hγ Hγ' Hl Hδ') as K2.
    cbn in K1, K2. tauto.
  - (* ∀x:A *)
    pose proof (inv_AllV _ _ _ _ _ H') as Hφ'.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_AllV _ _ _ _ Hφ') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. rewrite kcast_id.
    assert (K : forall v, den_vty ρ A v v ->
              (den Hφ ρ (scons v γ) δ <-> den Hφ' ρ' (scons v γ') δ')).
    { intros v Hv.
      assert (Hv' : den_vty ρ' (ren_vty ξt A) v v)
        by exact (proj2 (proj1 den_type_ren A ξt ρ' ρ Hρ v v) Hv).
      exact (IH ξt (upRen_vl_vl ξv) ξl _ _ Hφ' ρ ρ' (scons v γ) (scons v γ') δ δ' eq_refl Hρ
               (ren_ok_cons _ _ _ _ _ Hg) Hd (vren_rel_cons _ _ _ _ _ _ _ _ Hγ Hv)
               (ctx_cons _ _ _ _ _ _ _ Hγ' Hv') Hl Hδ'). }
    split; intros K' v Hv.
    + apply (K v (proj1 (proj1 den_type_ren A ξt ρ' ρ Hρ v v) Hv)).
      exact (K' v (proj1 (proj1 den_type_ren A ξt ρ' ρ Hρ v v) Hv)).
    + apply (K v Hv). exact (K' v (proj2 (proj1 den_type_ren A ξt ρ' ρ Hρ v v) Hv)).
  - (* ∀p:τ *)
    pose proof (inv_AllL _ _ _ _ _ H') as Hφ'.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_AllL _ _ _ _ Hφ') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. rewrite kcast_id.
    assert (K : forall (x : carrier τ) (y : carrier (ren_lty ξt τ)),
              lper τ ρ x x -> lper τ ρ x (kcast (skof_ren ξt τ) y) ->
              lper (ren_lty ξt τ) ρ' y y ->
              (den Hφ ρ γ (x, δ) <-> den Hφ' ρ' γ' (y, δ'))).
    { intros x y Hx Hxy Hy.
      exact (IH ξt ξv (upRen_ltm_ltm ξl) _ _ Hφ' ρ ρ' γ γ' (x, δ) (y, δ') eq_refl Hρ Hg
               (lren_ok_cons _ _ _ _ _ Hd) Hγ Hγ'
               (lren_rel_cons _ _ _ _ _ _ _ _ _ _ Hl
                  (fun E1 => eq_ind _ (fun z => lper τ ρ x z) Hxy _ (kcast_irr _ _ _)))
               (conj Hy Hδ')). }
    split; intros K' z Hz.
    + set (x := kcast (skof_ren ξt τ) z).
      assert (Hx : lper τ ρ x x) by exact (proj1 (lper_ren τ ξt ρ ρ' Hρ _ _ _) Hz).
      apply (proj1 (K x z Hx Hx Hz)). exact (K' x Hx).
    + set (y := kcast (eq_sym (skof_ren ξt τ)) z).
      assert (Hxy : lper τ ρ z (kcast (skof_ren ξt τ) y))
        by (unfold y; rewrite (kcast_comp _ _ eq_refl); exact Hz).
      assert (Hy : lper (ren_lty ξt τ) ρ' y y).
      { apply (proj2 (lper_ren τ ξt ρ ρ' Hρ (skof_ren ξt τ) _ _)).
        unfold y. rewrite (kcast_comp _ _ eq_refl). exact Hz. }
      apply (proj2 (K z y Hz Hxy Hy)). exact (K' y Hy).
  - (* ∀X *)
    pose proof (inv_AllT _ _ _ _ H') as Hφ'.
    apply (lper_switch _ _ _ _ _ _ _ H' (L_AllT _ _ _ Hφ') _ _ _ _ Hρ Hγ' Hδ').
    cbn [den lper]. rewrite kcast_id.
    assert (K : forall P : VPER,
              den Hφ (scons P ρ) γ (lenv_shift Δ δ) <->
              den Hφ' (scons P ρ') γ' (lenv_shift Δ' δ')).
    { intro P.
      exact (IH (upRen_vty_vty ξt) ξv ξl _ _ Hφ' (scons P ρ) (scons P ρ') γ γ'
               (lenv_shift Δ δ) (lenv_shift Δ' δ') eq_refl
               (fun i => match i with 0 => fun _ _ => iff_refl _ | S i => Hρ i end)
               (ren_ok_tshift _ _ _ _ Hg) (lren_ok_tshift _ _ _ _ Hd)
               (den_ctx_shift ρ Γ γ _ P Hγ) (den_ctx_shift ρ' Γ' γ' γ' P Hγ')
               (lren_rel_shift ρ P Δ Δ' ξl δ δ' Hl)
               (lenv_shift_rel ρ' P Δ' δ' δ' Hδ')). }
    split; intros K' P; apply (K P); exact (K' P).
Qed.
