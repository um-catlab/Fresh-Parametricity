(* Formation is stable under renaming and substitution, Γ ⨾ Δ ⊢ₗ e : τ ⟹ Γ' ⨾ Δ' ⊢ₗ e[σ] : τ[σ],
   for all four sorts of variable at once; the instances used by the rules (φ.[V/𝑥]ˡ, φ.[e/𝑝]ˡ,
   φ.[A/𝑋]ˡ, φ.[B̲/𝑋̲]ˡ and the weakenings); inversion of formation; and uniqueness of logical
   types. Formation lives in Type, so these are definitions of derivations. *)

From Stdlib Require Import List Bool.
Require Import core unscoped.
From Revive.FreshParam.Logic Require Export Typing.
From Revive.FreshParam.Language Require Export Safety.
Import ListNotations.

(* ---------- Logical types of L ---------- *)

Lemma plL_ren τ ξv ξc : plL (ren_lty ξv ξc τ) = plL τ.
Proof. induction τ; cbn; rewrite ?(proj1 pl_ren); congruence. Qed.

Lemma plL_subst τ τv τc : plS τv τc -> plL τ = true -> plL (subst_lty τv τc τ) = true.
Proof.
  intros HS. induction τ; cbn; intros H; [reflexivity | |];
    apply andb_true_iff in H as [H1 H2]; apply andb_true_iff; split; auto.
  apply (proj1 pl_subst); assumption.
Qed.

Lemma okL_ren τ ξv ξc : τ ∈ˡ L -> (ren_lty ξv ξc τ) ∈ˡ L.
Proof. cbn. rewrite plL_ren. auto. Qed.

Lemma okL_subst τ τv τc : plS τv τc -> τ ∈ˡ L -> (subst_lty τv τc τ) ∈ˡ L.
Proof. apply plL_subst. Qed.

(* ---------- Renaming ---------- *)

(* the logical variable n of Δ is ξl n of Δ', at the renamed type *)
Definition lren_ok (ξv ξc ξl : nat -> nat) (Δ Δ' : list lty) : Prop :=
  forall n τ, nth_error Δ n = Some τ -> nth_error Δ' (ξl n) = Some (ren_lty ξv ξc τ).

Lemma lren_ok_cons ξv ξc ξl Δ Δ' τ :
  lren_ok ξv ξc ξl Δ Δ' -> lren_ok ξv ξc (up_ren ξl) (τ :: Δ) (ren_lty ξv ξc τ :: Δ').
Proof. intros H [|n] σ Hn; cbn in *; [injection Hn as <-; reflexivity | exact (H n σ Hn)]. Qed.

Lemma ren_lty_shiftV ξv ξc τ :
  ren_lty (up_ren ξv) ξc (ren_lty shift id τ) = ren_lty shift id (ren_lty ξv ξc τ).
Proof. rewrite !renRen_lty. apply extRen_lty; reflexivity. Qed.

Lemma ren_lty_shiftC ξv ξc τ :
  ren_lty ξv (up_ren ξc) (ren_lty id shift τ) = ren_lty id shift (ren_lty ξv ξc τ).
Proof. rewrite !renRen_lty. apply extRen_lty; reflexivity. Qed.

Lemma nth_error_map_inv {X Y} (f : X -> Y) l n y :
  nth_error (map f l) n = Some y -> { x | nth_error l n = Some x /\ y = f x }.
Proof.
  rewrite nth_error_map. destruct (nth_error l n) as [x|]; cbn; intros H; [| discriminate].
  exists x. injection H as <-. auto.
Qed.

Lemma lren_ok_shiftV ξv ξc ξl Δ Δ' :
  lren_ok ξv ξc ξl Δ Δ' -> lren_ok (up_ren ξv) ξc ξl (shiftLV Δ) (shiftLV Δ').
Proof.
  intros H n σ Hn. unfold shiftLV in *. apply nth_error_map_inv in Hn as (τ & Hn & ->).
  rewrite nth_error_map, (H n τ Hn). cbn. f_equal. symmetry. apply ren_lty_shiftV.
Qed.

Lemma lren_ok_shiftC ξv ξc ξl Δ Δ' :
  lren_ok ξv ξc ξl Δ Δ' -> lren_ok ξv (up_ren ξc) ξl (shiftLC Δ) (shiftLC Δ').
Proof.
  intros H n σ Hn. unfold shiftLC in *. apply nth_error_map_inv in Hn as (τ & Hn & ->).
  rewrite nth_error_map, (H n τ Hn). cbn. f_equal. symmetry. apply ren_lty_shiftC.
Qed.

Definition ltyped_ren Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  forall ξv ξc ξx ξl Γ' Δ', ren_ok ξv ξc ξx Γ Γ' -> lren_ok ξv ξc ξl Δ Δ' ->
    Γ' ⨾ Δ' ⊢ₗ ren_ltm ξv ξc ξx ξl e : ren_lty ξv ξc τ.
Proof.
  induction H; intros ξv ξc ξx ξl Γ' Δ' Hg Hd; cbn.
  - constructor. apply Hd, e.
  - constructor; [apply okV_ren, o |]. apply IHltyped; [apply ren_ok_cons |]; assumption.
  - eapply L_AppV; [apply IHltyped; eassumption |]. exact (proj1 (typed_ren L) _ _ _ _ v _ _ _ _ Hg).
  - constructor; [apply okL_ren, o |]. apply IHltyped; [| apply lren_ok_cons]; assumption.
  - eapply L_AppL; [apply IHltyped1 | apply IHltyped2]; eassumption.
  - constructor; [exact (proj1 (typed_ren L) _ _ _ _ v _ _ _ _ Hg) | exact (proj1 (typed_ren L) _ _ _ _ v0 _ _ _ _ Hg)].
  - constructor; [apply IHltyped1 | apply IHltyped2]; assumption.
  - constructor; [apply okV_ren, o |]. apply IHltyped; [apply ren_ok_cons |]; assumption.
  - constructor; [apply okL_ren, o |]. apply IHltyped; [| apply lren_ok_cons]; assumption.
  - constructor. apply IHltyped; [apply ren_ok_shiftV | apply lren_ok_shiftV]; assumption.
  - constructor. apply IHltyped; [apply ren_ok_shiftC | apply lren_ok_shiftC]; assumption.
  - constructor; [apply okC_ren, o | apply okC_ren, o0 |]. exact (IHltyped _ _ _ _ _ _ Hg Hd).
Defined.

(* ---------- Substitution ---------- *)

(* σl n has the substituted type of the logical variable n *)
Definition lsub_ok (τv : nat -> vty) (τc : nat -> cty) (σl : nat -> ltm) (Γ' : list vty) (Δ Δ' : list lty) : Type :=
  forall n τ, nth_error Δ n = Some τ -> Γ' ⨾ Δ' ⊢ₗ σl n : subst_lty τv τc τ.

(* under a value or logical binder the type substitutions are unchanged *)
Lemma subst_ltm_upvl τv τc σ σl e :
  subst_ltm (up_vl_vty τv) (up_vl_cty τc) σ σl e = subst_ltm τv τc σ σl e.
Proof.
  apply ext_ltm; intros; unfold up_vl_vty, up_vl_cty, funcomp;
    rewrite ?rinstId'_vty, ?rinstId'_cty; reflexivity.
Qed.

Lemma subst_ltm_upltm τv τc σ σl e :
  subst_ltm (up_ltm_vty τv) (up_ltm_cty τc) (up_ltm_vl σ) σl e = subst_ltm τv τc σ σl e.
Proof.
  apply ext_ltm; intros; unfold up_ltm_vty, up_ltm_cty, up_ltm_vl, funcomp;
    rewrite ?rinstId'_vty, ?rinstId'_cty, ?rinstId'_vl; reflexivity.
Qed.

Lemma subst_lty_shiftV τv τc τ :
  subst_lty (up_vty_vty τv) (up_vty_cty τc) (ren_lty shift id τ) = ren_lty shift id (subst_lty τv τc τ).
Proof. rewrite renSubst_lty, substRen_lty. apply ext_lty; reflexivity. Qed.

Lemma subst_lty_shiftC τv τc τ :
  subst_lty (up_cty_vty τv) (up_cty_cty τc) (ren_lty id shift τ) = ren_lty id shift (subst_lty τv τc τ).
Proof. rewrite renSubst_lty, substRen_lty. apply ext_lty; reflexivity. Qed.

Lemma ren_ok_wkV Γ A : ren_ok id id shift Γ (A :: Γ).
Proof. intros x. cbn. destruct (nth_error Γ x); cbn; [rewrite rinstId'_vty |]; reflexivity. Qed.

Lemma ren_ok_idV Γ : ren_ok id id id Γ Γ.
Proof. intros x. change (id x) with x. destruct (nth_error Γ x); cbn; [rewrite rinstId'_vty |]; reflexivity. Qed.

Lemma ren_ok_tshiftV Γ : ren_ok shift id id Γ (shiftV Γ).
Proof. intros x. unfold shiftV. rewrite nth_error_map. reflexivity. Qed.

Lemma ren_ok_tshiftC Γ : ren_ok id shift id Γ (shiftC Γ).
Proof. intros x. unfold shiftC. rewrite nth_error_map. reflexivity. Qed.

Lemma lren_ok_id Δ : lren_ok id id id Δ Δ.
Proof. intros n τ Hn. rewrite rinstId'_lty. exact Hn. Qed.

Lemma lren_ok_wkL Δ τ : lren_ok id id shift Δ (τ :: Δ).
Proof. intros n σ Hn. cbn. rewrite rinstId'_lty. exact Hn. Qed.

Lemma lren_ok_tshiftV Δ : lren_ok shift id id Δ (shiftLV Δ).
Proof. intros n τ Hn. change (id n) with n. unfold shiftLV. rewrite nth_error_map, Hn. reflexivity. Qed.

Lemma lren_ok_tshiftC Δ : lren_ok id shift id Δ (shiftLC Δ).
Proof. intros n τ Hn. change (id n) with n. unfold shiftLC. rewrite nth_error_map, Hn. reflexivity. Qed.

(* the weakenings of formation that the rules use, at the same type *)
Definition ltyped_wkV Γ Δ e τ A (H : Γ ⨾ Δ ⊢ₗ e : τ) : A :: Γ ⨾ Δ ⊢ₗ e.[↑𝑥]ˡ : τ.
Proof.
  pose proof (ltyped_ren _ _ _ _ H id id shift id (A :: Γ) Δ (ren_ok_wkV Γ A) (lren_ok_id Δ)) as H'.
  rewrite rinstId'_lty in H'. exact H'.
Defined.

Definition ltyped_wkL Γ Δ e τ σ (H : Γ ⨾ Δ ⊢ₗ e : τ) : Γ ⨾ σ :: Δ ⊢ₗ e.[↑𝑝]ˡ : τ.
Proof.
  pose proof (ltyped_ren _ _ _ _ H id id id shift Γ (σ :: Δ) (ren_ok_idV Γ) (lren_ok_wkL Δ σ)) as H'.
  rewrite rinstId'_lty in H'. exact H'.
Defined.

Definition ltyped_wkTV Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  shiftV Γ ⨾ shiftLV Δ ⊢ₗ e.[↑𝑋]ˡ : ren_lty shift id τ :=
  ltyped_ren _ _ _ _ H shift id id id _ _ (ren_ok_tshiftV Γ) (lren_ok_tshiftV Δ).

Definition ltyped_wkTC Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  shiftC Γ ⨾ shiftLC Δ ⊢ₗ e.[↑𝑋̲]ˡ : ren_lty id shift τ :=
  ltyped_ren _ _ _ _ H id shift id id _ _ (ren_ok_tshiftC Γ) (lren_ok_tshiftC Δ).

Lemma lsub_ok_upvl τv τc σl Γ' Δ Δ' B :
  lsub_ok τv τc σl Γ' Δ Δ' -> lsub_ok τv τc (up_vl_ltm σl) (B :: Γ') Δ Δ'.
Proof. intros Ts n τ Hn. exact (ltyped_wkV _ _ _ _ B (Ts n τ Hn)). Defined.

Lemma lsub_ok_upltm τv τc σl Γ' Δ Δ' τ :
  lsub_ok τv τc σl Γ' Δ Δ' -> lsub_ok τv τc (up_ltm_ltm σl) Γ' (τ :: Δ) (subst_lty τv τc τ :: Δ').
Proof.
  intros Ts [|n] σ Hn; cbn in Hn.
  - injection Hn as <-. constructor. reflexivity.
  - exact (ltyped_wkL _ _ _ _ _ (Ts n σ Hn)).
Defined.

Lemma lsub_ok_upvty τv τc σl Γ' Δ Δ' :
  lsub_ok τv τc σl Γ' Δ Δ' ->
  lsub_ok (up_vty_vty τv) (up_vty_cty τc) (up_vty_ltm σl) (shiftV Γ') (shiftLV Δ) (shiftLV Δ').
Proof.
  intros Ts n τ1 Hn. unfold shiftLV in Hn. apply nth_error_map_inv in Hn as (τ & Hn & E).
  rewrite E, subst_lty_shiftV. exact (ltyped_wkTV _ _ _ _ (Ts n τ Hn)).
Defined.

Lemma lsub_ok_upcty τv τc σl Γ' Δ Δ' :
  lsub_ok τv τc σl Γ' Δ Δ' ->
  lsub_ok (up_cty_vty τv) (up_cty_cty τc) (up_cty_ltm σl) (shiftC Γ') (shiftLC Δ) (shiftLC Δ').
Proof.
  intros Ts n τ1 Hn. unfold shiftLC in Hn. apply nth_error_map_inv in Hn as (τ & Hn & E).
  rewrite E, subst_lty_shiftC. exact (ltyped_wkTC _ _ _ _ (Ts n τ Hn)).
Defined.

Lemma map_shiftLV τv τc Δ :
  map (subst_lty (up_vty_vty τv) (up_vty_cty τc)) (shiftLV Δ) = shiftLV (map (subst_lty τv τc) Δ).
Proof. unfold shiftLV. rewrite !map_map. apply map_ext, subst_lty_shiftV. Qed.

Definition ltyped_subst Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  forall τv τc σv σl Γ' Δ', plS τv τc -> subst_ok L τv τc σv [] Γ Γ' -> lsub_ok τv τc σl Γ' Δ Δ' ->
    Γ' ⨾ Δ' ⊢ₗ subst_ltm τv τc σv σl e : subst_lty τv τc τ.
Proof.
  induction H; intros τv τc σv σl Γ' Δ' HS Hg Ts; cbn.
  - exact (Ts _ _ e).
  - rewrite subst_ltm_upvl. constructor; [apply (okV_subst L); assumption |].
    apply IHltyped; [assumption | apply subst_ok_cons, Hg | apply lsub_ok_upvl, Ts].
  - eapply L_AppV; [apply IHltyped; eassumption |].
    exact (proj1 (typed_subst L) _ _ _ _ v _ _ _ _ HS Hg).
  - rewrite subst_ltm_upltm. constructor; [apply okL_subst; assumption |].
    apply IHltyped; [assumption | assumption | apply lsub_ok_upltm, Ts].
  - eapply L_AppL; [apply IHltyped1 | apply IHltyped2]; eassumption.
  - constructor; [exact (proj1 (typed_subst L) _ _ _ _ v _ _ _ _ HS Hg) | exact (proj1 (typed_subst L) _ _ _ _ v0 _ _ _ _ HS Hg)].
  - constructor; [apply IHltyped1 | apply IHltyped2]; assumption.
  - rewrite subst_ltm_upvl. constructor; [apply (okV_subst L); assumption |].
    apply IHltyped; [assumption | apply subst_ok_cons, Hg | apply lsub_ok_upvl, Ts].
  - rewrite subst_ltm_upltm. constructor; [apply okL_subst; assumption |].
    apply IHltyped; [assumption | assumption | apply lsub_ok_upltm, Ts].
  - constructor. apply IHltyped; [apply plS_upV, HS | apply (subst_ok_shiftV L _ _ _ []), Hg |
      apply lsub_ok_upvty, Ts].
  - constructor. apply IHltyped; [apply plS_upC, HS | apply (subst_ok_shiftC L _ _ _ []), Hg |
      apply lsub_ok_upcty, Ts].
  - constructor; [apply (okC_subst L); assumption | apply (okC_subst L); assumption |].
    exact (IHltyped _ _ _ _ _ _ HS Hg Ts).
Defined.

(* ---------- The instances the rules use ---------- *)

Lemma lsub_ok_id Γ Δ : lsub_ok var_vty var_cty var_ltm Γ Δ Δ.
Proof. intros n τ Hn. rewrite instId'_lty. constructor. exact Hn. Defined.

Lemma subst_ok_id Γ : subst_ok L var_vty var_cty var_vl [] Γ Γ.
Proof. intros x A Hx. rewrite subst_id_vty. constructor. exact Hx. Qed.

Definition ltyped_instV Γ Δ A φ τ V (H : A :: Γ ⨾ Δ ⊢ₗ φ : τ) (HV : Γ ⊢L_v V : A) :
  Γ ⨾ Δ ⊢ₗ φ.[V/𝑥]ˡ : τ.
Proof.
  pose proof (ltyped_subst _ _ _ _ H var_vty var_cty (scons V var_vl) var_ltm Γ Δ (okS_id L)) as H'.
  rewrite instId'_lty in H'. apply H'; [| apply lsub_ok_id].
  intros [|x] B Hx; cbn in Hx; rewrite subst_id_vty; [injection Hx as <-; exact HV | constructor; exact Hx].
Defined.

Definition ltyped_instL Γ Δ τ1 φ τ e (H : Γ ⨾ τ1 :: Δ ⊢ₗ φ : τ) (He : Γ ⨾ Δ ⊢ₗ e : τ1) :
  Γ ⨾ Δ ⊢ₗ φ.[e/𝑝]ˡ : τ.
Proof.
  pose proof (ltyped_subst _ _ _ _ H var_vty var_cty var_vl (scons e var_ltm) Γ Δ (okS_id L) (subst_ok_id Γ)) as H'.
  rewrite instId'_lty in H'. apply H'.
  intros [|n] σ Hn; cbn in Hn; rewrite instId'_lty; [injection Hn as <-; exact He | constructor; exact Hn].
Defined.

Lemma subst_instV_shift A τ : subst_lty (scons A var_vty) var_cty (ren_lty shift id τ) = τ.
Proof. rewrite renSubst_lty. apply idSubst_lty; reflexivity. Qed.

Lemma subst_instC_shift B τ : subst_lty var_vty (scons B var_cty) (ren_lty id shift τ) = τ.
Proof. rewrite renSubst_lty. apply idSubst_lty; reflexivity. Qed.

Lemma subst_instV_shift_vty A C : subst_vty (scons A var_vty) var_cty (ren_vty shift id C) = C.
Proof. rewrite renSubst_vty. apply idSubst_vty; reflexivity. Qed.

Lemma subst_instC_shift_vty B C : subst_vty var_vty (scons B var_cty) (ren_vty id shift C) = C.
Proof. rewrite renSubst_vty. apply idSubst_vty; reflexivity. Qed.

Definition ltyped_instTV Γ Δ φ A (H : shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp) (HA : A ∈ᵛ L) :
  Γ ⨾ Δ ⊢ₗ φ.[A/𝑋]ˡ : LProp.
Proof.
  apply (ltyped_subst _ _ _ _ H (scons A var_vty) var_cty var_vl var_ltm Γ Δ (okS_instV L A HA)).
  - intros x C Hx. unfold shiftV in Hx. apply nth_error_map_inv in Hx as (C0 & Hx & ->).
    rewrite subst_instV_shift_vty. constructor. exact Hx.
  - intros n τ Hn. unfold shiftLV in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & ->).
    rewrite subst_instV_shift. constructor. exact Hn.
Defined.

Definition ltyped_instTC Γ Δ φ B (H : shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp) (HB : B ∈ᶜ L) :
  Γ ⨾ Δ ⊢ₗ φ.[B/𝑋̲]ˡ : LProp.
Proof.
  apply (ltyped_subst _ _ _ _ H var_vty (scons B var_cty) var_vl var_ltm Γ Δ (okS_instC L B HB)).
  - intros x C Hx. unfold shiftC in Hx. apply nth_error_map_inv in Hx as (C0 & Hx & ->).
    rewrite subst_instC_shift_vty. constructor. exact Hx.
  - intros n τ Hn. unfold shiftLC in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & ->).
    rewrite subst_instC_shift. constructor. exact Hn.
Defined.

(* a list of propositions, each well formed *)
Inductive ltypedL (Γ : list vty) (Δ : list lty) : list ltm -> Type :=
| LT_nil : ltypedL Γ Δ []
| LT_cons φ Φ : Γ ⨾ Δ ⊢ₗ φ : LProp -> ltypedL Γ Δ Φ -> ltypedL Γ Δ (φ :: Φ).

Fixpoint ltypedL_map Γ Δ Γ' Δ' (f : ltm -> ltm) (F : forall φ, Γ ⨾ Δ ⊢ₗ φ : LProp -> Γ' ⨾ Δ' ⊢ₗ f φ : LProp)
  Φ (HΦ : ltypedL Γ Δ Φ) : ltypedL Γ' Δ' (map f Φ) :=
  match HΦ with
  | LT_nil _ _ => LT_nil _ _
  | LT_cons _ _ φ Φ Hφ HΦ => LT_cons _ _ _ _ (F φ Hφ) (ltypedL_map Γ Δ Γ' Δ' f F Φ HΦ)
  end.

(* ---------- Inversion ---------- *)

Lemma inv_LamV Γ Δ A e T :
  Γ ⨾ Δ ⊢ₗ LLamV A e : T -> { τ : lty & ((A :: Γ ⨾ Δ ⊢ₗ e : τ) * (T = LArrV A τ))%type }.
Proof. intros H. inversion H; subst. eexists. split; [eassumption | reflexivity]. Defined.

Lemma inv_AppV Γ Δ e V T :
  Γ ⨾ Δ ⊢ₗ LAppV e V : T -> { A : vty & ((Γ ⨾ Δ ⊢ₗ e : LArrV A T) * (Γ ⊢L_v V : A))%type }.
Proof. intros H. inversion H; subst. eexists. split; eassumption. Defined.

Lemma inv_LamL Γ Δ τ e T :
  Γ ⨾ Δ ⊢ₗ LLamL τ e : T -> { σ : lty & ((Γ ⨾ τ :: Δ ⊢ₗ e : σ) * (T = LArrL τ σ))%type }.
Proof. intros H. inversion H; subst. eexists. split; [eassumption | reflexivity]. Defined.

Lemma inv_AppL Γ Δ e e' T :
  Γ ⨾ Δ ⊢ₗ LAppL e e' : T -> { τ : lty & ((Γ ⨾ Δ ⊢ₗ e : LArrL τ T) * (Γ ⨾ Δ ⊢ₗ e' : τ))%type }.
Proof. intros H. inversion H; subst. eexists. split; eassumption. Defined.

Lemma inv_Eq Γ Δ A V W T : Γ ⨾ Δ ⊢ₗ PEq A V W : T -> Γ ⊢L_v V : A /\ Γ ⊢L_v W : A /\ T = LProp.
Proof. intros H. inversion H; subst. auto. Qed.

Lemma inv_Imp Γ Δ φ ψ T :
  Γ ⨾ Δ ⊢ₗ PImp φ ψ : T -> ((Γ ⨾ Δ ⊢ₗ φ : LProp) * (Γ ⨾ Δ ⊢ₗ ψ : LProp))%type.
Proof. intros H. inversion H; subst. split; assumption. Defined.

Lemma inv_AllV Γ Δ A φ T : Γ ⨾ Δ ⊢ₗ PAllV A φ : T -> A :: Γ ⨾ Δ ⊢ₗ φ : LProp.
Proof. intros H. inversion H; subst. assumption. Defined.

Lemma inv_AllL Γ Δ τ φ T : Γ ⨾ Δ ⊢ₗ PAllL τ φ : T -> Γ ⨾ τ :: Δ ⊢ₗ φ : LProp.
Proof. intros H. inversion H; subst. assumption. Defined.

Lemma inv_AllTV Γ Δ φ T : Γ ⨾ Δ ⊢ₗ PAllTV φ : T -> shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp.
Proof. intros H. inversion H; subst. assumption. Defined.

Lemma inv_AllTC Γ Δ φ T : Γ ⨾ Δ ⊢ₗ PAllTC φ : T -> shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp.
Proof. intros H. inversion H; subst. assumption. Defined.

Lemma inv_Adm Γ Δ B B' R T : Γ ⨾ Δ ⊢ₗ PAdm B B' R : T -> Γ ⨾ Δ ⊢ₗ R : CRel B B'.
Proof. intros H. inversion H; subst. assumption. Defined.

Lemma inv_Adm_ok Γ Δ B B' R T : Γ ⨾ Δ ⊢ₗ PAdm B B' R : T -> B ∈ᶜ L /\ B' ∈ᶜ L.
Proof. intros H. inversion H; subst. auto. Qed.

Lemma inv_AllV_ok Γ Δ A φ T : Γ ⨾ Δ ⊢ₗ PAllV A φ : T -> A ∈ᵛ L.
Proof. intros H. inversion H; subst. auto. Qed.

Lemma inv_LamV_ok Γ Δ A e T : Γ ⨾ Δ ⊢ₗ LLamV A e : T -> A ∈ᵛ L.
Proof. intros H. inversion H; subst. auto. Qed.

(* ---------- Uniqueness of logical types ---------- *)

Lemma ltyped_unique Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) : forall τ', Γ ⨾ Δ ⊢ₗ e : τ' -> τ' = τ.
Proof.
  induction H; intros τ' H'; inversion H'; subst; try reflexivity.
  - congruence.
  - f_equal. eauto.
  - match goal with K : _ ⨾ _ ⊢ₗ e : LArrV _ τ' |- _ => specialize (IHltyped _ K); congruence end.
  - f_equal. eauto.
  - match goal with K : _ ⨾ _ ⊢ₗ e : LArrL _ τ' |- _ => specialize (IHltyped1 _ K); congruence end.
Qed.
