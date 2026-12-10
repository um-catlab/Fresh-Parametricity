From Stdlib Require Import List Eqdep_dec.
Require Import core unscoped Syntax.
From Language Require Import Scoping Typing TypingRen.
From Model Require Import PER Types Trackers SemSubst Fundamental.
From LogicDeep Require Import LogicTyping LogicRules LogicDenotation LogicFundamental
  LogicCoherence LogicRen.
Import ListNotations.

(* Substitution of values and logical terms, and its denotation.

   lsub σv σl substitutes value and logical variables and leaves type
   variables alone. It agrees with autosubst's subst_ltm whose type part is
   the identity (subst_ltm_lsub), but has no type part to carry under
   binders, so the carrier of a term does not change. *)

(* ---- Syntax ------------------------------------------------------- *)

Fixpoint lsub (σv : nat -> vl) (σl : nat -> ltm) (e : ltm) : ltm :=
  match e with
  | var_ltm n => σl n
  | LLamV A e => LLamV A (lsub (up_vl_vl σv) (funcomp (ren_ltm id shift id) σl) e)
  | LAppV e V => LAppV (lsub σv σl e) (subst_vl var_vty σv V)
  | LLamL τ e => LLamL τ (lsub σv (up_ltm_ltm σl) e)
  | LAppL e e' => LAppL (lsub σv σl e) (lsub σv σl e')
  | PEq A V W => PEq A (subst_vl var_vty σv V) (subst_vl var_vty σv W)
  | PImp φ ψ => PImp (lsub σv σl φ) (lsub σv σl ψ)
  | PAllV A φ => PAllV A (lsub (up_vl_vl σv) (funcomp (ren_ltm id shift id) σl) φ)
  | PAllL τ φ => PAllL τ (lsub σv (up_ltm_ltm σl) φ)
  | PAllT φ => PAllT (lsub (funcomp (ren_vl shift id) σv) (funcomp (ren_ltm shift id id) σl) φ)
  end.

Lemma subst_ltm_lsub e : forall σt σv σl σv' σl',
  (forall i, σt i = var_vty i) -> (forall i, σv i = σv' i) -> (forall i, σl i = σl' i) ->
  subst_ltm σt σv σl e = lsub σv' σl' e.
Proof.
  induction e as [n | A e IH | e IH V | τ e IH | e1 IH1 e2 IH2 | A V W | φ IH1 ψ IH2
                 | A φ IH | τ φ IH | φ IH];
    intros σt σv σl σv' σl' Ht Hv Hl; cbn.
  - apply Hl.
  - f_equal; [exact (idSubst_vty σt Ht A) |]. apply IH.
    + intro i. unfold up_vl_vty, funcomp. rewrite Ht. reflexivity.
    + intros [| i]; cbn; [reflexivity | unfold funcomp; rewrite Hv; reflexivity].
    + intro i. unfold up_vl_ltm, funcomp. rewrite Hl. reflexivity.
  - f_equal; [exact (IH σt σv σl σv' σl' Ht Hv Hl) | exact (ext_vl _ _ _ _ Ht Hv V)].
  - f_equal; [exact (idSubst_lty σt Ht τ) |]. apply IH.
    + intro i. unfold up_ltm_vty, funcomp. rewrite Ht. reflexivity.
    + intro i. unfold up_ltm_vl, funcomp. rewrite Hv. apply rinstId'_vl.
    + intros [| i]; cbn; [reflexivity | unfold funcomp; rewrite Hl; reflexivity].
  - f_equal; [apply IH1 | apply IH2]; assumption.
  - f_equal; [exact (idSubst_vty σt Ht A) | exact (ext_vl _ _ _ _ Ht Hv V) | exact (ext_vl _ _ _ _ Ht Hv W)].
  - f_equal; [apply IH1 | apply IH2]; assumption.
  - f_equal; [exact (idSubst_vty σt Ht A) |]. apply IH.
    + intro i. unfold up_vl_vty, funcomp. rewrite Ht. reflexivity.
    + intros [| i]; cbn; [reflexivity | unfold funcomp; rewrite Hv; reflexivity].
    + intro i. unfold up_vl_ltm, funcomp. rewrite Hl. reflexivity.
  - f_equal; [exact (idSubst_lty σt Ht τ) |]. apply IH.
    + intro i. unfold up_ltm_vty, funcomp. rewrite Ht. reflexivity.
    + intro i. unfold up_ltm_vl, funcomp. rewrite Hv. apply rinstId'_vl.
    + intros [| i]; cbn; [reflexivity | unfold funcomp; rewrite Hl; reflexivity].
  - f_equal. apply IH.
    + exact (upId_vty_vty σt Ht).
    + intro i. unfold up_vty_vl, funcomp. rewrite Hv. reflexivity.
    + intro i. unfold up_vty_ltm, funcomp. rewrite Hl. reflexivity.
Qed.

Lemma linstV_lsub V φ : linstV V φ = lsub (scons V var_vl) var_ltm φ.
Proof. apply subst_ltm_lsub; intro; reflexivity. Qed.

Lemma linstL_lsub e φ : linstL e φ = lsub var_vl (scons e var_ltm) φ.
Proof. apply subst_ltm_lsub; intro; reflexivity. Qed.

(* ---- Inferring logical types ---------------------------------------- *)

(* The logical type of a term is determined by Δ alone; value typing plays
   no part. Used to identify the argument type in e V and e e'. *)
Fixpoint linfer (Δ : list lty) (e : ltm) : option lty :=
  match e with
  | var_ltm n => nth_error Δ n
  | LLamV A e => option_map (LArrV A) (linfer Δ e)
  | LAppV e _ => match linfer Δ e with Some (LArrV _ τ) => Some τ | _ => None end
  | LLamL τ e => option_map (LArrL τ) (linfer (τ :: Δ) e)
  | LAppL e _ => match linfer Δ e with Some (LArrL _ σ) => Some σ | _ => None end
  | _ => Some LProp
  end.

Lemma linfer_sound Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) : linfer Δ e = Some τ.
Proof.
  induction H; cbn; try reflexivity; try assumption;
    repeat match goal with IH : linfer _ _ = Some _ |- _ => rewrite IH; clear IH end;
    reflexivity.
Qed.

Lemma linfer_ren e : forall Δ Δ' ξt ξv ξl,
  (forall n, nth_error Δ' (ξl n) = option_map (ren_lty ξt) (nth_error Δ n)) ->
  linfer Δ' (ren_ltm ξt ξv ξl e) = option_map (ren_lty ξt) (linfer Δ e).
Proof.
  induction e as [n | A e IH | e IH V | τ e IH | e1 IH1 e2 IH2 | A V W | φ IH1 ψ IH2
                 | A φ IH | τ φ IH | φ IH];
    intros Δ Δ' ξt ξv ξl Hl; cbn; try reflexivity.
  - apply Hl.
  - rewrite (IH Δ Δ' (upRen_vl_vty ξt) (upRen_vl_vl ξv) (upRen_vl_ltm ξl) Hl).
    destruct (linfer Δ e); reflexivity.
  - rewrite (IH Δ Δ' ξt ξv ξl Hl). destruct (linfer Δ e) as [[| A τ | τ σ] |]; reflexivity.
  - rewrite (IH (τ :: Δ) (ren_lty ξt τ :: Δ') (upRen_ltm_vty ξt) (upRen_ltm_vl ξv) (upRen_ltm_ltm ξl)).
    + destruct (linfer (τ :: Δ) e); reflexivity.
    + intros [| n]; [reflexivity | apply Hl].
  - rewrite (IH1 Δ Δ' ξt ξv ξl Hl). destruct (linfer Δ e1) as [[| A τ | τ σ] |]; reflexivity.
Qed.

Lemma option_map_ren_lty_id o : option_map (ren_lty id) o = o.
Proof. destruct o; cbn; [rewrite rinstId'_lty |]; reflexivity. Qed.

Lemma linfer_ren_id u Δ Δ' ξv ξl :
  (forall n, nth_error Δ' (ξl n) = nth_error Δ n) ->
  linfer Δ' (ren_ltm id ξv ξl u) = linfer Δ u.
Proof.
  intro H. rewrite (linfer_ren u Δ Δ' id ξv ξl).
  - apply option_map_ren_lty_id.
  - intro n. rewrite H. symmetry. apply option_map_ren_lty_id.
Qed.

Lemma linfer_lsub Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) : forall σv σl Δ',
  (forall n τ1, nth_error Δ n = Some τ1 -> linfer Δ' (σl n) = Some τ1) ->
  linfer Δ' (lsub σv σl e) = Some τ.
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
    intros σv σl Δ' Hl; cbn; try reflexivity.
  - exact (Hl n τ Hn).
  - rewrite (IH (up_vl_vl σv) (funcomp (ren_ltm id shift id) σl) Δ'); [reflexivity |].
    intros n τ1 Hn1. unfold funcomp. rewrite (linfer_ren_id (σl n) Δ' Δ' shift id (fun _ => eq_refl)).
    exact (Hl n τ1 Hn1).
  - rewrite (IH σv σl Δ' Hl). reflexivity.
  - rewrite (IH σv (up_ltm_ltm σl) (τ :: Δ')); [reflexivity |].
    intros [| n] τ1 Hn1; [exact Hn1 |]. cbn. unfold funcomp.
    rewrite (linfer_ren_id (σl n) Δ' (τ :: Δ') id shift (fun _ => eq_refl)).
    exact (Hl n τ1 Hn1).
  - rewrite (IH σv σl Δ' Hl). reflexivity.
Qed.

(* ---- Environments for a substitution ------------------------------ *)

(* σl is well typed: each σl n has the type Δ gives n. *)
Definition lsub_ok Γ' Δ' (σl : nat -> ltm) (Δ : list lty) : Type :=
  forall n τ, nth_error Δ n = Some τ -> Γ' ; Δ' ⊢l σl n : τ.

(* γ i is related to the value σv i denotes under γ'. *)
Definition vsub_rel (ρ : tyenv) Γ (σv : nat -> vl) (γ γ' : ClosingSub) : Prop :=
  den_Ctx' ρ Γ γ (fun i => eraseCl_vl (σv i) γ').

(* δ n is related to what σl n denotes, under any of its typings. *)
Definition lsub_rel (ρ : tyenv) Δ Γ' Δ' (σl : nat -> ltm) (δ : lenv Δ) γ' (δ' : lenv Δ') : Prop :=
  forall n τ (Hn : nth_error Δ n = Some τ) (Hs : Γ' ; Δ' ⊢l σl n : τ),
    lper τ ρ (lookup Δ δ n τ Hn) (den Hs ρ γ' δ').

Lemma lper_switch0 τ ρ Γ' Δ' e' (H' Hc : Γ' ; Δ' ⊢l e' : τ) γ' δ' X :
  den_Ctx' ρ Γ' γ' γ' -> lenv_rel ρ Δ' δ' δ' ->
  lper τ ρ X (den Hc ρ γ' δ') -> lper τ ρ X (den H' ρ γ' δ').
Proof.
  intros Hγ Hδ K. apply (rtrans (lPER τ ρ) K).
  exact (lcoherence _ _ _ _ Hc H' ρ γ' γ' δ' δ' Hγ Hδ).
Qed.

Lemma den_transport Γ Δ e τ τ' (E : τ = τ') (H : Γ ; Δ ⊢l e : τ) ρ γ δ :
  den (eq_rect τ (ltyped Γ Δ e) H τ' E) ρ γ δ = kcast (f_equal skof E) (den H ρ γ δ).
Proof. destruct E. reflexivity. Qed.

Lemma den_transport_tm Γ Δ e e' τ (E : e = e') (H : Γ ; Δ ⊢l e : τ) ρ γ δ :
  den (eq_rect e (fun t => Γ ; Δ ⊢l t : τ) H e' E) ρ γ δ = den H ρ γ δ.
Proof. destruct E. reflexivity. Qed.

Lemma kcast_refl {k} (x : carrierK k) : kcast eq_refl x = x.
Proof. reflexivity. Qed.

(* Renaming context lemmas for the renamings used below. *)
Lemma ren_ok_weakV Γ A : ren_ok id shift Γ (A :: Γ).
Proof. intros i B Hi. cbn. rewrite rinstId'_vty. exact Hi. Qed.

Lemma ren_ok_idv Γ : ren_ok id id Γ Γ.
Proof. intros i B Hi. cbn. rewrite rinstId'_vty. exact Hi. Qed.

Lemma ren_ok_tS Γ : ren_ok shift id Γ (map (ren_vty S) Γ).
Proof. intros i B Hi. exact (nth_error_map_some _ _ _ _ Hi). Qed.

Lemma lren_ok_id Δ : lren_ok id id Δ Δ.
Proof. intros n τ Hn. cbn. rewrite rinstId'_lty. exact Hn. Qed.

Lemma lren_ok_weakL τ Δ : lren_ok id shift Δ (τ :: Δ).
Proof. intros n σ Hn. cbn. rewrite rinstId'_lty. exact Hn. Qed.

Lemma lren_ok_tS Δ : lren_ok shift id Δ (map (ren_lty S) Δ).
Proof. intros n τ Hn. exact (nth_error_map_some _ _ _ _ Hn). Qed.

Lemma lren_rel_id ρ Δ δ : lenv_rel ρ Δ δ δ -> lren_rel ρ Δ Δ id δ δ.
Proof.
  intros Hδ n τ Hn τ' Hn' E.
  change (nth_error Δ n = Some τ') in Hn'.
  assert (τ' = τ) by congruence. subst τ'.
  rewrite kcast_id. replace Hn' with Hn by apply (UIP_dec olty_eq_dec).
  exact (lookup_rel ρ Δ δ δ Hδ n τ Hn).
Qed.

Lemma lren_rel_weakL ρ Δ τ (y : carrier τ) δ :
  lenv_rel ρ Δ δ δ -> lren_rel ρ Δ (τ :: Δ) shift δ (y, δ).
Proof.
  intros Hδ n σ Hn σ' Hn' E. exact (lren_rel_id ρ Δ δ Hδ n σ Hn σ' Hn' E).
Qed.

Lemma lren_rel_tS ρ (P : VPER) Δ δ :
  lenv_rel ρ Δ δ δ -> lren_rel ρ Δ (map (ren_lty S) Δ) id δ (lenv_shift Δ δ).
Proof.
  intros Hδ n τ Hn τ' Hn' E.
  destruct (lookup_shift Δ δ (id n) τ' Hn') as (τ0 & H0 & E0 & ->).
  change (nth_error Δ n = Some τ0) in H0.
  assert (τ0 = τ) by congruence. subst τ0.
  replace H0 with Hn by apply (UIP_dec olty_eq_dec).
  rewrite (kcast_comp E0 E eq_refl), kcast_refl.
  exact (lookup_rel ρ Δ δ δ Hδ n τ Hn).
Qed.

(* Renaming with no change of types: the derivation of the renamed term
   has the same type, so the cast is the identity. *)
Lemma lren_sem0 Γ Δ u τ (Hs0 : Γ ; Δ ⊢l u : τ) ξv ξl Γ' Δ'
    (Hs : Γ' ; Δ' ⊢l ren_ltm id ξv ξl u : τ) ρ γ γ' δ δ' :
  ren_ok id ξv Γ Γ' -> lren_ok id ξl Δ Δ' ->
  vren_rel ρ Γ ξv γ γ' -> den_Ctx' ρ Γ' γ' γ' ->
  lren_rel ρ Δ Δ' ξl δ δ' -> lenv_rel ρ Δ' δ' δ' ->
  lper τ ρ (den Hs0 ρ γ δ) (den Hs ρ γ' δ').
Proof.
  intros Hg Hd Hγ Hγ' Hl Hδ'.
  pose proof (lren_sem _ _ _ _ Hs0 id ξv ξl Γ' Δ'
                (eq_rect τ (ltyped Γ' Δ' (ren_ltm id ξv ξl u)) Hs _ (eq_sym (rinstId'_lty τ)))
                ρ ρ γ γ' δ δ' (f_equal skof (rinstId'_lty τ)) (fun _ _ _ => iff_refl _)
                Hg Hd Hγ Hγ' Hl Hδ') as K.
  rewrite den_transport, (kcast_comp _ _ eq_refl), kcast_refl in K. exact K.
Qed.

(* ---- Extending a substitution under binders ----------------------- *)

Lemma lsub_ok_V Γ' Δ' σl Δ A :
  lsub_ok Γ' Δ' σl Δ -> lsub_ok (A :: Γ') Δ' (funcomp (ren_ltm id shift id) σl) Δ.
Proof.
  intros Ts n τ Hn.
  pose proof (ltyped_ren _ _ _ _ (Ts n τ Hn) id shift id (A :: Γ') Δ'
                (ren_ok_weakV Γ' A) (lren_ok_id Δ')) as D.
  rewrite rinstId'_lty in D. exact D.
Qed.

Lemma lsub_ok_L Γ' Δ' σl Δ τ :
  lsub_ok Γ' Δ' σl Δ -> lsub_ok Γ' (τ :: Δ') (up_ltm_ltm σl) (τ :: Δ).
Proof.
  intros Ts [| n] σ Hn.
  - exact (L_Var Γ' (τ :: Δ') 0 σ Hn).
  - pose proof (ltyped_ren _ _ _ _ (Ts n σ Hn) id id shift Γ' (τ :: Δ')
                  (ren_ok_idv Γ') (lren_ok_weakL τ Δ')) as D.
    rewrite rinstId'_lty in D. exact D.
Qed.

Lemma lsub_ok_T Γ' Δ' σl Δ :
  lsub_ok Γ' Δ' σl Δ ->
  lsub_ok (map (ren_vty S) Γ') (map (ren_lty S) Δ') (funcomp (ren_ltm shift id id) σl)
    (map (ren_lty S) Δ).
Proof.
  intros Ts n τ1 Hn. destruct (nth_error Δ n) as [τ0 |] eqn:H0.
  - assert (τ1 = ren_lty S τ0) by (rewrite nth_error_map, H0 in Hn; cbn in Hn; congruence).
    subst τ1.
    exact (ltyped_ren _ _ _ _ (Ts n τ0 H0) shift id id _ _ (ren_ok_tS Γ') (lren_ok_tS Δ')).
  - exfalso. rewrite nth_error_map, H0 in Hn. discriminate.
Qed.

Lemma vsub_rel_V ρ Γ σv γ γ' A v w :
  vsub_rel ρ Γ σv γ γ' -> den_vty ρ A v w ->
  vsub_rel ρ (A :: Γ) (up_vl_vl σv) (scons v γ) (scons w γ').
Proof.
  intros Hγ Hvw [| i] B Hi; cbn in Hi.
  - injection Hi as <-. cbn. rewrite eraseCl_vl_var. exact Hvw.
  - cbn. unfold funcomp.
    rewrite (eraseCl_vl_ren (σv i) id shift (scons w γ') γ') by (intro; reflexivity).
    exact (Hγ i B Hi).
Qed.

Lemma vsub_rel_T ρ (P : VPER) Γ σv γ γ' :
  vsub_rel ρ Γ σv γ γ' ->
  vsub_rel (scons P ρ) (map (ren_vty S) Γ) (funcomp (ren_vl shift id) σv) γ γ'.
Proof.
  intros Hγ i B Hi. apply nth_error_map_inv in Hi as (A & Hi & ->). unfold funcomp.
  rewrite (eraseCl_vl_ren (σv i) shift id γ' γ') by (intro; reflexivity).
  apply (proj2 (den_vty_weaken ρ P A _ _)). exact (Hγ i A Hi).
Qed.

Lemma lsub_rel_V ρ Δ Γ' Δ' σl δ γ' δ' A w (Ts : lsub_ok Γ' Δ' σl Δ) :
  den_Ctx' ρ Γ' γ' γ' -> den_vty ρ A w w -> lenv_rel ρ Δ' δ' δ' ->
  lsub_rel ρ Δ Γ' Δ' σl δ γ' δ' ->
  lsub_rel ρ Δ (A :: Γ') Δ' (funcomp (ren_ltm id shift id) σl) δ (scons w γ') δ'.
Proof.
  intros Hγ' Hw Hδ' Hl n τ Hn Hs.
  apply (rtrans (lPER τ ρ) (Hl n τ Hn (Ts n τ Hn))).
  exact (lren_sem0 _ _ _ _ (Ts n τ Hn) shift id (A :: Γ') Δ' Hs ρ γ' (scons w γ') δ' δ'
           (ren_ok_weakV Γ' A) (lren_ok_id Δ') Hγ' (ctx_cons _ _ _ _ _ _ _ Hγ' Hw)
           (lren_rel_id ρ Δ' δ' Hδ') Hδ').
Qed.

Lemma lsub_rel_L ρ Δ Γ' Δ' σl δ γ' δ' τ (x y : carrier τ) (Ts : lsub_ok Γ' Δ' σl Δ) :
  den_Ctx' ρ Γ' γ' γ' -> lper τ ρ x y -> lenv_rel ρ Δ' δ' δ' ->
  lsub_rel ρ Δ Γ' Δ' σl δ γ' δ' ->
  lsub_rel ρ (τ :: Δ) Γ' (τ :: Δ') (up_ltm_ltm σl) (x, δ) γ' (y, δ').
Proof.
  intros Hγ' Hxy Hδ' Hl [| n] σ Hn Hs.
  - pose proof (some_inj Hn) as e. subst σ.
    assert (Hyy : lper τ ρ y y) by exact (rtrans (lPER τ ρ) (rsym (lPER τ ρ) Hxy) Hxy).
    rewrite lookup_zero. cbn [fst].
    apply (lper_switch0 _ _ _ _ _ Hs (L_Var Γ' (τ :: Δ') 0 τ eq_refl) γ' (y, δ') _ Hγ' (conj Hyy Hδ')).
    cbn [den]. rewrite lookup_zero. exact Hxy.
  - assert (Hyy : lper τ ρ y y) by exact (rtrans (lPER τ ρ) (rsym (lPER τ ρ) Hxy) Hxy).
    apply (rtrans (lPER σ ρ) (Hl n σ Hn (Ts n σ Hn))).
    exact (lren_sem0 _ _ _ _ (Ts n σ Hn) id shift Γ' (τ :: Δ') Hs ρ γ' γ' δ' (y, δ')
             (ren_ok_idv Γ') (lren_ok_weakL τ Δ') Hγ' Hγ'
             (lren_rel_weakL ρ Δ' τ y δ' Hδ') (conj Hyy Hδ')).
Qed.

Lemma lsub_rel_T ρ (P : VPER) Δ Γ' Δ' σl δ γ' δ' (Ts : lsub_ok Γ' Δ' σl Δ) :
  den_Ctx' ρ Γ' γ' γ' -> lenv_rel ρ Δ' δ' δ' ->
  lsub_rel ρ Δ Γ' Δ' σl δ γ' δ' ->
  lsub_rel (scons P ρ) (map (ren_lty S) Δ) (map (ren_vty S) Γ') (map (ren_lty S) Δ')
    (funcomp (ren_ltm shift id id) σl) (lenv_shift Δ δ) γ' (lenv_shift Δ' δ').
Proof.
  intros Hγ' Hδ' Hl n τ1 Hn Hs.
  destruct (lookup_shift Δ δ n τ1 Hn) as (τ0 & H0 & E0 & ->).
  assert (τ1 = ren_lty S τ0) by (rewrite nth_error_map, H0 in Hn; cbn in Hn; congruence).
  subst τ1.
  apply (proj2 (lper_ren τ0 S ρ (scons P ρ) (fun _ _ _ => iff_refl _) (skof_ren S τ0) _ _)).
  rewrite (kcast_comp E0 (skof_ren S τ0) eq_refl), kcast_refl.
  apply (rtrans (lPER τ0 ρ) (Hl n τ0 H0 (Ts n τ0 H0))).
  exact (lren_sem _ _ _ _ (Ts n τ0 H0) shift id id _ _ Hs ρ (scons P ρ) γ' γ' δ'
           (lenv_shift Δ' δ') (skof_ren S τ0) (fun _ _ _ => iff_refl _)
           (ren_ok_tS Γ') (lren_ok_tS Δ') Hγ' (den_ctx_shift ρ Γ' γ' γ' P Hγ')
           (lren_rel_tS ρ P Δ' δ' Hδ') (lenv_shift_rel ρ P Δ' δ' δ' Hδ')).
Qed.

(* ---- The substitution lemma ---------------------------------------- *)

Theorem lsub_sem Γ Δ e τ (H : Γ ; Δ ⊢l e : τ) :
  forall σv σl Γ' Δ' (H' : Γ' ; Δ' ⊢l lsub σv σl e : τ) ρ γ γ' δ δ',
    lsub_ok Γ' Δ' σl Δ ->
    vsub_rel ρ Γ σv γ γ' -> den_Ctx' ρ Γ' γ' γ' ->
    lsub_rel ρ Δ Γ' Δ' σl δ γ' δ' -> lenv_rel ρ Δ' δ' δ' ->
    lper τ ρ (den H ρ γ δ) (den H' ρ γ' δ').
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
    intros σv σl Γ' Δ' H' ρ γ γ' δ δ' Ts Hγ Hγ' Hl Hδ'.
  - (* variable *) exact (Hl n τ Hn H').
  - (* λx:A *)
    destruct (inv_LamV _ _ _ _ _ H') as [τ0 [He' Eτ]]. injection Eτ as <-.
    apply (lper_switch0 _ _ _ _ _ H' (L_LamV _ _ _ _ _ He') _ _ _ Hγ' Hδ').
    cbn [den lper]. intros v w Hvw.
    assert (Hww : den_vty ρ A w w) by exact (rtrans _ (rsym _ Hvw) Hvw).
    exact (IH _ _ _ _ He' ρ (scons v γ) (scons w γ') δ δ' (lsub_ok_V _ _ _ _ A Ts)
             (vsub_rel_V _ _ _ _ _ _ _ _ Hγ Hvw) (ctx_cons _ _ _ _ _ _ _ Hγ' Hww)
             (lsub_rel_V _ _ _ _ _ _ _ _ _ _ Ts Hγ' Hww Hδ' Hl) Hδ').
  - (* e V *)
    destruct (inv_AppV _ _ _ _ _ H') as [A0 [He' HV']].
    assert (A0 = A) as ->.
    { pose proof (eq_trans (eq_sym (linfer_sound _ _ _ _ He'))
                    (linfer_lsub _ _ _ _ He σv σl Δ'
                       (fun n τ1 Hn1 => linfer_sound _ _ _ _ (Ts n τ1 Hn1)))) as K.
      congruence. }
    apply (lper_switch0 _ _ _ _ _ H' (L_AppV _ _ _ _ _ _ He' HV') _ _ _ Hγ' Hδ').
    cbn [den]. apply (IH σv σl Γ' Δ' He' ρ γ γ' δ δ' Ts Hγ Hγ' Hl Hδ').
    rewrite (eraseCl_vl_subst V var_vty σv γ' (fun i => eraseCl_vl (σv i) γ'))
      by (intro; reflexivity).
    exact (proj1 fundamental Γ V A HV ρ γ _ Hγ).
  - (* λp:τ *)
    destruct (inv_LamL _ _ _ _ _ H') as [σ0 [He' Eσ]]. injection Eσ as <-.
    apply (lper_switch0 _ _ _ _ _ H' (L_LamL _ _ _ _ _ He') _ _ _ Hγ' Hδ').
    cbn [den lper]. intros x y Hxy.
    assert (Hyy : lper τ ρ y y) by exact (rtrans (lPER τ ρ) (rsym (lPER τ ρ) Hxy) Hxy).
    exact (IH _ _ _ _ He' ρ γ γ' (x, δ) (y, δ') (lsub_ok_L _ _ _ _ τ Ts) Hγ Hγ'
             (lsub_rel_L _ _ _ _ _ _ _ _ _ _ _ Ts Hγ' Hxy Hδ' Hl) (conj Hyy Hδ')).
  - (* e e' *)
    destruct (inv_AppL _ _ _ _ _ H') as [τ0 [He' He2']].
    assert (τ0 = τ) as ->.
    { pose proof (eq_trans (eq_sym (linfer_sound _ _ _ _ He'))
                    (linfer_lsub _ _ _ _ He σv σl Δ'
                       (fun n τ1 Hn1 => linfer_sound _ _ _ _ (Ts n τ1 Hn1)))) as K.
      congruence. }
    apply (lper_switch0 _ _ _ _ _ H' (L_AppL _ _ _ _ _ _ He' He2') _ _ _ Hγ' Hδ').
    cbn [den].
    exact (IH σv σl Γ' Δ' He' ρ γ γ' δ δ' Ts Hγ Hγ' Hl Hδ' _ _
             (IH2 σv σl Γ' Δ' He2' ρ γ γ' δ δ' Ts Hγ Hγ' Hl Hδ')).
  - (* V =_A W *)
    destruct (inv_Eq _ _ _ _ _ _ H') as [HV' HW'].
    apply (lper_switch0 _ _ _ _ _ H' (L_Eq _ _ _ _ _ HV' HW') _ _ _ Hγ' Hδ').
    cbn [den lper].
    rewrite (eraseCl_vl_subst V var_vty σv γ' (fun i => eraseCl_vl (σv i) γ')) by (intro; reflexivity).
    rewrite (eraseCl_vl_subst W var_vty σv γ' (fun i => eraseCl_vl (σv i) γ')) by (intro; reflexivity).
    pose proof (proj1 fundamental Γ V A HV ρ γ _ Hγ) as EV.
    pose proof (proj1 fundamental Γ W A HW ρ γ _ Hγ) as EW.
    split; intro K.
    + exact (rtrans _ (rtrans _ (rsym _ EV) K) EW).
    + exact (rtrans _ (rtrans _ EV K) (rsym _ EW)).
  - (* φ ⇒ ψ *)
    destruct (inv_Imp _ _ _ _ _ H') as [Hφ' Hψ'].
    apply (lper_switch0 _ _ _ _ _ H' (L_Imp _ _ _ _ Hφ' Hψ') _ _ _ Hγ' Hδ').
    cbn [den lper].
    pose proof (IHφ σv σl Γ' Δ' Hφ' ρ γ γ' δ δ' Ts Hγ Hγ' Hl Hδ') as K1.
    pose proof (IHψ σv σl Γ' Δ' Hψ' ρ γ γ' δ δ' Ts Hγ Hγ' Hl Hδ') as K2.
    cbn in K1, K2. tauto.
  - (* ∀x:A *)
    pose proof (inv_AllV _ _ _ _ _ H') as Hφ'.
    apply (lper_switch0 _ _ _ _ _ H' (L_AllV _ _ _ _ Hφ') _ _ _ Hγ' Hδ').
    cbn [den lper].
    assert (K : forall v, den_vty ρ A v v ->
              (den Hφ ρ (scons v γ) δ <-> den Hφ' ρ (scons v γ') δ')).
    { intros v Hv.
      exact (IH _ _ _ _ Hφ' ρ (scons v γ) (scons v γ') δ δ' (lsub_ok_V _ _ _ _ A Ts)
               (vsub_rel_V _ _ _ _ _ _ _ _ Hγ Hv) (ctx_cons _ _ _ _ _ _ _ Hγ' Hv)
               (lsub_rel_V _ _ _ _ _ _ _ _ _ _ Ts Hγ' Hv Hδ' Hl) Hδ'). }
    split; intros K' v Hv; apply (K v Hv); exact (K' v Hv).
  - (* ∀p:τ *)
    pose proof (inv_AllL _ _ _ _ _ H') as Hφ'.
    apply (lper_switch0 _ _ _ _ _ H' (L_AllL _ _ _ _ Hφ') _ _ _ Hγ' Hδ').
    cbn [den lper].
    assert (K : forall x : carrier τ, lper τ ρ x x ->
              (den Hφ ρ γ (x, δ) <-> den Hφ' ρ γ' (x, δ'))).
    { intros x Hx.
      exact (IH _ _ _ _ Hφ' ρ γ γ' (x, δ) (x, δ') (lsub_ok_L _ _ _ _ τ Ts) Hγ Hγ'
               (lsub_rel_L _ _ _ _ _ _ _ _ _ _ _ Ts Hγ' Hx Hδ' Hl) (conj Hx Hδ')). }
    split; intros K' x Hx; apply (K x Hx); exact (K' x Hx).
  - (* ∀X *)
    pose proof (inv_AllT _ _ _ _ H') as Hφ'.
    apply (lper_switch0 _ _ _ _ _ H' (L_AllT _ _ _ Hφ') _ _ _ Hγ' Hδ').
    cbn [den lper].
    assert (K : forall P : VPER,
              den Hφ (scons P ρ) γ (lenv_shift Δ δ) <->
              den Hφ' (scons P ρ) γ' (lenv_shift Δ' δ')).
    { intro P.
      exact (IH _ _ _ _ Hφ' (scons P ρ) γ γ' (lenv_shift Δ δ) (lenv_shift Δ' δ')
               (lsub_ok_T _ _ _ _ Ts) (vsub_rel_T ρ P Γ σv γ γ' Hγ)
               (den_ctx_shift ρ Γ' γ' γ' P Hγ')
               (lsub_rel_T ρ P Δ Γ' Δ' σl δ γ' δ' Ts Hγ' Hδ' Hl)
               (lenv_shift_rel ρ P Δ' δ' δ' Hδ')). }
    split; intros K' P; apply (K P); exact (K' P).
Qed.

(* ---- Instances ----------------------------------------------------- *)

(* φ[V/x] means φ with x := the value V denotes. *)
Theorem den_linstV Γ Δ A V φ τ (H : A :: Γ ; Δ ⊢l φ : τ) (H' : Γ ; Δ ⊢l linstV V φ : τ)
    (HV : Γ ⊢v V : A) ρ γ δ :
  den_Ctx' ρ Γ γ γ -> lenv_rel ρ Δ δ δ ->
  lper τ ρ (den H ρ (scons (eraseCl_vl V γ) γ) δ) (den H' ρ γ δ).
Proof.
  intros Hγ Hδ.
  rewrite <- (den_transport_tm _ _ _ _ _ (linstV_lsub V φ) H').
  apply (lsub_sem _ _ _ _ H).
  - intros n σ Hn. exact (L_Var Γ Δ n σ Hn).
  - intros [| i] B Hi; cbn in Hi |- *.
    + injection Hi as <-. exact (proj1 fundamental Γ V A HV ρ γ γ Hγ).
    + rewrite eraseCl_vl_var. exact (Hγ i B Hi).
  - exact Hγ.
  - intros n σ Hn Hs.
    apply (lper_switch0 _ _ _ _ _ Hs (L_Var Γ Δ n σ Hn) _ _ _ Hγ Hδ).
    exact (lookup_rel ρ Δ δ δ Hδ n σ Hn).
  - exact Hδ.
Qed.

(* φ[e/p] means φ with p := the meaning of e. *)
Theorem den_linstL Γ Δ τ1 e φ τ (H : Γ ; τ1 :: Δ ⊢l φ : τ) (H' : Γ ; Δ ⊢l linstL e φ : τ)
    (He : Γ ; Δ ⊢l e : τ1) ρ γ δ :
  den_Ctx' ρ Γ γ γ -> lenv_rel ρ Δ δ δ ->
  lper τ ρ (den H ρ γ (den He ρ γ δ, δ)) (den H' ρ γ δ).
Proof.
  intros Hγ Hδ.
  rewrite <- (den_transport_tm _ _ _ _ _ (linstL_lsub e φ) H').
  apply (lsub_sem _ _ _ _ H).
  - intros [| n] σ Hn.
    + pose proof (some_inj Hn) as E. subst σ. exact He.
    + exact (L_Var Γ Δ n σ Hn).
  - intros i B Hi. cbn. rewrite eraseCl_vl_var. exact (Hγ i B Hi).
  - exact Hγ.
  - intros [| n] σ Hn Hs.
    + pose proof (some_inj Hn) as E. subst σ. rewrite lookup_zero. cbn [fst].
      exact (lcoherence _ _ _ _ He Hs ρ γ γ δ δ Hγ Hδ).
    + apply (lper_switch0 _ _ _ _ _ Hs (L_Var Γ Δ n σ Hn) _ _ _ Hγ Hδ).
      exact (lookup_rel ρ Δ δ δ Hδ n σ Hn).
  - exact Hδ.
Qed.

(* Weakening: a weakened term means the same in the extended context. *)
Theorem den_lwkV Γ Δ A ψ τ (H : Γ ; Δ ⊢l ψ : τ) (H' : A :: Γ ; Δ ⊢l lwkV ψ : τ) ρ γ v δ :
  den_Ctx' ρ Γ γ γ -> den_vty ρ A v v -> lenv_rel ρ Δ δ δ ->
  lper τ ρ (den H ρ γ δ) (den H' ρ (scons v γ) δ).
Proof.
  intros Hγ Hv Hδ.
  exact (lren_sem0 _ _ _ _ H shift id (A :: Γ) Δ H' ρ γ (scons v γ) δ δ
           (ren_ok_weakV Γ A) (lren_ok_id Δ) Hγ (ctx_cons _ _ _ _ _ _ _ Hγ Hv)
           (lren_rel_id ρ Δ δ Hδ) Hδ).
Qed.

Theorem den_lwkL Γ Δ τ1 ψ τ (H : Γ ; Δ ⊢l ψ : τ) (H' : Γ ; τ1 :: Δ ⊢l lwkL ψ : τ) ρ γ x δ :
  den_Ctx' ρ Γ γ γ -> lper τ1 ρ x x -> lenv_rel ρ Δ δ δ ->
  lper τ ρ (den H ρ γ δ) (den H' ρ γ (x, δ)).
Proof.
  intros Hγ Hx Hδ.
  exact (lren_sem0 _ _ _ _ H id shift Γ (τ1 :: Δ) H' ρ γ γ δ (x, δ)
           (ren_ok_idv Γ) (lren_ok_weakL τ1 Δ) Hγ Hγ (lren_rel_weakL ρ Δ τ1 x δ Hδ) (conj Hx Hδ)).
Qed.

Theorem den_lwkT Γ Δ ψ τ (H : Γ ; Δ ⊢l ψ : τ)
    (H' : map (ren_vty S) Γ ; map (ren_lty S) Δ ⊢l lwkT ψ : ren_lty S τ) ρ (P : VPER) γ δ :
  den_Ctx' ρ Γ γ γ -> lenv_rel ρ Δ δ δ ->
  lper τ ρ (den H ρ γ δ) (kcast (skof_ren S τ) (den H' (scons P ρ) γ (lenv_shift Δ δ))).
Proof.
  intros Hγ Hδ.
  exact (lren_sem _ _ _ _ H shift id id _ _ H' ρ (scons P ρ) γ γ δ (lenv_shift Δ δ)
           (skof_ren S τ) (fun _ _ _ => iff_refl _) (ren_ok_tS Γ) (lren_ok_tS Δ) Hγ
           (den_ctx_shift ρ Γ γ γ P Hγ) (lren_rel_tS ρ P Δ δ Hδ) (lenv_shift_rel ρ P Δ δ δ Hδ)).
Qed.
