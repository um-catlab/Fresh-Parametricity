(* Semantic substitution: the meaning of a substituted logical term is the meaning of the
   term in the environments the substitution denotes.
     ⟦e[τv, τc, σv, σl]⟧ η' γ' δ'  ~  ⟦e⟧ η γ δ   when   η  ≈ X ↦ ⟦τv X⟧η' (and so for X̲),
                                                         γ x ~ ⟦σv x⟧γ',  δ n ~ ⟦σl n⟧ η' γ' δ'
   ("~": related by the PER of the type, or by respect). The proof is one induction over the
   formation of e, with one lemma per formation rule. Under a binder the logical
   substitution σl is shifted, and the meaning of a shifted term is the meaning of the
   term (weakening), which is itself an instance of the lemma for renamings. So the
   induction is stated for a class 𝒦 of logical substitutions closed under the shifts
   (record lifts), and run twice: first for renamings (where shifting a variable is a
   variable), then for all substitutions (where shifting uses the first run).

   The substituted term may have any formation derivation, not only the one built by
   Logic/TypingSubst.v; its meaning is compared through a cast of carriers, since τ and
   τ[τv, τc] have the same sort. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export LogicCoherence.
Import ListNotations.

(* ---------- Environments of PERs ---------- *)

Lemma peq_sym η η' : peq η η' -> peq η' η.
Proof. intros [E1 E2]. split; intros n x y; symmetry; [apply E1 | apply E2]. Qed.

Lemma peq_trans η η' η'' : peq η η' -> peq η' η'' -> peq η η''.
Proof.
  intros [E1 E2] [K1 K2]. split; intros n x y; etransitivity; [apply E1 | apply K1 | apply E2 | apply K2].
Qed.

Lemma extPerV_peq P η η' : peq η η' -> peq (extPerV P η) (extPerV P η').
Proof. intros [E1 E2]. split; [intros [|n] x y; cbn; [reflexivity | apply E1] | apply E2]. Qed.

Lemma extPerC_peq P η η' : peq η η' -> peq (extPerC P η) (extPerC P η').
Proof. intros [E1 E2]. split; [apply E1 | intros [|n] x y; cbn; [reflexivity | apply E2]]. Qed.

(* the environment a substitution denotes, under a new type variable *)
Lemma subst_PEnv_upV τv τc P η :
  peq (subst_PEnv (up_vty_vty τv) (up_vty_cty τc) (extPerV P η)) (extPerV P (subst_PEnv τv τc η)).
Proof.
  unfold up_vty_vty, up_vty_cty, funcomp. split.
  - intros [|n] x y; cbn; [reflexivity | apply shiftV_P].
  - intros n x y; cbn. apply shiftV_PC.
Qed.

Lemma subst_PEnv_upC τv τc P η :
  peq (subst_PEnv (up_cty_vty τv) (up_cty_cty τc) (extPerC P η)) (extPerC P (subst_PEnv τv τc η)).
Proof.
  unfold up_cty_vty, up_cty_cty, funcomp. split.
  - intros n x y; cbn. apply shiftC_P.
  - intros [|n] x y; cbn; [reflexivity | apply shiftC_PC].
Qed.

Lemma perV_subst_peq A τv τc η η' :
  peq η (subst_PEnv τv τc η') -> vrel_iff (⟦ subst_vty τv τc A ⟧ᵛᵖ η') (⟦ A ⟧ᵛᵖ η).
Proof. intros E x y. rewrite (den_subst_perV A τv τc η' x y). apply perV_resp, peq_sym, E. Qed.

Lemma perC_subst_peq B τv τc η η' :
  peq η (subst_PEnv τv τc η') -> crel_iff (⟦ subst_cty τv τc B ⟧ᶜᵖ η') (⟦ B ⟧ᶜᵖ η).
Proof. intros E x y. rewrite (den_subst_perC B τv τc η' x y). apply perC_resp, peq_sym, E. Qed.

(* ---------- Respect across a substitution of types ---------- *)

Lemma lper_subst τ τv τc η η' (Eη : peq η (subst_PEnv τv τc η')) (E : skof (subst_lty τv τc τ) = skof τ) x y :
  lper (subst_lty τv τc τ) η' x y <-> lper τ η (kcast E x) (kcast E y).
Proof. unfold lper. rewrite lperK_kcast, lperK_subst. apply lperK_peq, peq_sym, Eη. Qed.

Lemma lper_ren τ ξv ξc η η' (Eη : peq η (ren_PEnv ξv ξc η')) (E : skof (ren_lty ξv ξc τ) = skof τ) x y :
  lper (ren_lty ξv ξc τ) η' x y <-> lper τ η (kcast E x) (kcast E y).
Proof. unfold lper. rewrite lperK_kcast, lperK_ren. apply lperK_peq, peq_sym, Eη. Qed.

(* x ~ y at τ, then y ~ z at τ[τv, τc] in the environment η' that η is read from *)
Lemma lper_trans_subst τ τv τc η η' (Eη : peq η (subst_PEnv τv τc η')) x y z
    (E : skof (subst_lty τv τc τ) = skof τ) (E' : skof (subst_lty τv τc τ) = skof τ) :
  lper τ η x (kcast E y) -> lper (subst_lty τv τc τ) η' y z -> lper τ η x (kcast E' z).
Proof.
  intros H K. rewrite (kcast_irr E' E). apply (lper_trans _ _ _ _ _ H). apply (lper_subst _ _ _ _ _ Eη E), K.
Qed.

(* reading a logical variable at two sorts that agree *)
Lemma lper_lookup_shift τ τ' η η' a b (Es : skof τ = skof τ') :
  (forall k x y, lperK τ' η' k x y <-> lperK τ η k x y) ->
  lper τ η (lookupK a (skof τ)) (lookupK b (skof τ)) -> lper τ' η' (lookupK a (skof τ')) (lookupK b (skof τ')).
Proof.
  intros Hf H. unfold lper. rewrite (lookupK_cast a _ _ Es), (lookupK_cast b _ _ Es). apply lperK_kcast, Hf, H.
Qed.

(* ---------- Realizers of substituted values ---------- *)

Lemma evl_subst γ' τv τc σv V : evl γ' (subst_vl τv τc σv V) = evl (fun x => evl γ' (σv x)) V.
Proof. unfold evl. rewrite (proj1 erase_subst), substSubst_uv. reflexivity. Qed.

Lemma evl_ren_shift γ w ξv ξc V : evl (scons w γ) (ren_vl ξv ξc shift V) = evl γ V.
Proof. unfold evl. rewrite (proj1 erase_ren), renSubst_uv. reflexivity. Qed.

Lemma evl_ren_ty γ ξv ξc V : evl γ (ren_vl ξv ξc id V) = evl γ V.
Proof. unfold evl. rewrite (proj1 erase_ren), rinstId'_uv. reflexivity. Qed.

Lemma ctxRel_ext Γ ρ γ γ1 γ2 : (forall x, γ1 x = γ2 x) -> ⟦ Γ ⟧ ρ γ γ1 -> ⟦ Γ ⟧ ρ γ γ2.
Proof. intros E H x A Hx. rewrite <- (E x). apply H, Hx. Qed.

(* ---------- Logical terms that are variables ---------- *)

Lemma den_var_gen Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) m η γ δ :
  e = var_ltm m -> den H η γ δ = lookupK (δ m) (skof τ).
Proof. destruct H; intros Ee; try discriminate Ee. injection Ee as ->. reflexivity. Qed.

(* ---------- Types of substituted terms ---------- *)

(* a substitution that types each σl n at τ[τv, τc] fixes the type of the substituted term *)
Lemma lsub_type Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) :
  forall τv τc σv σl Γ' Δ' τ', lsub_ok τv τc σl Γ' Δ Δ' ->
    Γ' ⨾ Δ' ⊢ₗ subst_ltm τv τc σv σl e : τ' -> τ' = subst_lty τv τc τ.
Proof.
  induction H as
    [ Γ Δ n τ Hn
    | Γ Δ A e τ ok He IH
    | Γ Δ A e V τ He IH HV
    | Γ Δ τ e σ ok He IH
    | Γ Δ τ σ e e' He IH He' IH'
    | | | | | | | ];
    intros τv τc σv σl Γ' Δ' τ' Ts H'; cbn in H'; try (inversion H'; reflexivity).
  - exact (ltyped_unique _ _ _ _ (Ts _ _ Hn) _ H').
  - destruct (inv_LamV _ _ _ _ _ H') as (τ1 & He' & ->). rewrite subst_ltm_upvl in He'.
    cbn. f_equal. exact (IH _ _ _ _ _ _ _ (lsub_ok_upvl _ _ _ _ _ _ _ Ts) He').
  - destruct (inv_AppV _ _ _ _ _ H') as (A1 & He' & _).
    pose proof (IH _ _ _ _ _ _ _ Ts He') as E. cbn in E. congruence.
  - destruct (inv_LamL _ _ _ _ _ H') as (σ1 & He' & ->). rewrite subst_ltm_upltm in He'.
    cbn. f_equal. exact (IH _ _ _ _ _ _ _ (lsub_ok_upltm _ _ _ _ _ _ _ Ts) He').
  - destruct (inv_AppL _ _ _ _ _ H') as (τ1 & He1 & _).
    pose proof (IH _ _ _ _ _ _ _ Ts He1) as E. cbn in E. congruence.
Qed.

(* ---------- Related substitutions ---------- *)

(* γ is related to the values σv read in γ' *)
Definition vsub_rel (Γ : list vty) (η : PEnv) (γ : nat -> uv) (σv : nat -> vl) (γ' : nat -> uv) : Prop :=
  ⟦ Γ ⟧ (diag η) γ (fun x => evl γ' (σv x)).

(* δ n is related to the meaning of σl n, whatever derivation gives σl n its type *)
Definition lsub_rel τv τc (σl : nat -> ltm) (Γ' : list vty) (Δ Δ' : list lty) (η η' : PEnv)
    (γ' : nat -> uv) (δ δ' : lenv) : Prop :=
  forall n τ0, nth_error Δ n = Some τ0 ->
  forall τ1 (Hs : Γ' ⨾ Δ' ⊢ₗ σl n : τ1) (E : skof τ1 = skof τ0), τ1 = subst_lty τv τc τ0 ->
    lper τ0 η (lookupK (δ n) (skof τ0)) (kcast E (den Hs η' γ' δ')).

(* the environments of e (η γ δ) are those of the substitution read in the target (η' γ' δ'),
   and the target environments are related to themselves *)
Definition subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' : Prop :=
  peq η (subst_PEnv τv τc η') /\ vsub_rel Γ η γ σv γ' /\ lsub_rel τv τc σl Γ' Δ Δ' η η' γ' δ δ' /\
  ⟦ Γ' ⟧ (diag η') γ' γ' /\ lenv_rel η' Δ' δ' δ'.

Lemma vsub_val Γ V A η γ σv γ' τv τc :
  vsub_rel Γ η γ σv γ' -> Γ ⊢L_v V : A -> ⟦ A ⟧ᵛᵖ η (evl γ V) (evl γ' (subst_vl τv τc σv V)).
Proof. intros S HV. rewrite evl_subst. exact (evl_rel _ _ _ _ _ _ HV S). Qed.

Lemma vsub_rel_cons Γ η γ σv γ' A v w :
  vsub_rel Γ η γ σv γ' -> ⟦ A ⟧ᵛᵖ η v w -> vsub_rel (A :: Γ) η (scons v γ) (up_vl_vl σv) (scons w γ').
Proof.
  intros S Hvw. unfold vsub_rel. apply (ctxRel_ext _ _ _ (scons w (fun x => evl γ' (σv x)))).
  - intros [|x]; [reflexivity |]. unfold up_vl_vl, funcomp. cbn [scons]. rewrite evl_ren_shift. reflexivity.
  - apply ctxRel_diag_cons; assumption.
Qed.

Lemma vsub_rel_shiftV Γ η γ σv γ' P :
  vsub_rel Γ η γ σv γ' -> vsub_rel (shiftV Γ) (extPerV P η) γ (up_vty_vl σv) γ'.
Proof.
  intros S. unfold vsub_rel. apply (ctxRel_ext _ _ _ (fun x => evl γ' (σv x))).
  - intros x. unfold up_vty_vl, funcomp. rewrite evl_ren_ty. reflexivity.
  - apply ctxRel_diag_shiftV, S.
Qed.

Lemma vsub_rel_shiftC Γ η γ σv γ' P :
  vsub_rel Γ η γ σv γ' -> vsub_rel (shiftC Γ) (extPerC P η) γ (up_cty_vl σv) γ'.
Proof.
  intros S. unfold vsub_rel. apply (ctxRel_ext _ _ _ (fun x => evl γ' (σv x))).
  - intros x. unfold up_cty_vl, funcomp. rewrite evl_ren_ty. reflexivity.
  - apply ctxRel_diag_shiftC, S.
Qed.

(* the new logical variable of a logical binder *)
Lemma lsub_rel_zero τv τc σl Γ' Δ Δ' η η' γ' δ δ' τ (x : carrier τ) (y : carrier (subst_lty τv τc τ))
    (E : skof (subst_lty τv τc τ) = skof τ) :
  lper τ η x (kcast E y) ->
  lsub_rel τv τc (funcomp (ren_ltm id id id shift) σl) Γ' Δ (subst_lty τv τc τ :: Δ') η η' γ' δ (lext y δ') ->
  lsub_rel τv τc (up_ltm_ltm σl) Γ' (τ :: Δ) (subst_lty τv τc τ :: Δ') η η' γ' (lext x δ) (lext y δ').
Proof.
  intros Hxy R [|n] τ0 Hn τ1 Hs E1 Eτ; cbn in Hn.
  - injection Hn as <-. subst τ1. rewrite (den_var_gen _ _ _ _ Hs 0 η' γ' _ eq_refl), lookup_lext0, lookup_lext0.
    rewrite (kcast_irr E1 E). exact Hxy.
  - exact (R n τ0 Hn τ1 Hs E1 Eτ).
Qed.

(* ---------- Classes of substitutions closed under the shifts ---------- *)

(* 𝒦 is closed under the shifts, and so is lsub_rel for substitutions in 𝒦 *)
Record lifts (𝒦 : (nat -> ltm) -> Prop) : Prop := {
  lifts_K_vl : forall σl, 𝒦 σl -> 𝒦 (up_vl_ltm σl);
  lifts_K_ltm : forall σl, 𝒦 σl -> 𝒦 (up_ltm_ltm σl);
  lifts_K_vty : forall σl, 𝒦 σl -> 𝒦 (up_vty_ltm σl);
  lifts_K_cty : forall σl, 𝒦 σl -> 𝒦 (up_cty_ltm σl);
  lifts_vl : forall τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' B w,
    𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' -> ⟦ B ⟧ᵛᵖ η' w w ->
    lsub_rel τv τc (up_vl_ltm σl) (B :: Γ') Δ Δ' η η' (scons w γ') δ δ';
  lifts_ltm : forall τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' σ (y : carrier σ),
    𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' -> lper σ η' y y ->
    lsub_rel τv τc (funcomp (ren_ltm id id id shift) σl) Γ' Δ (σ :: Δ') η η' γ' δ (lext y δ');
  lifts_vty : forall τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P,
    𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' ->
    lsub_rel (up_vty_vty τv) (up_vty_cty τc) (up_vty_ltm σl) (shiftV Γ') (shiftLV Δ) (shiftLV Δ')
      (extPerV P η) (extPerV P η') γ' δ δ';
  lifts_cty : forall τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P,
    𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' ->
    lsub_rel (up_cty_vty τv) (up_cty_cty τc) (up_cty_ltm σl) (shiftC Γ') (shiftLC Δ) (shiftLC Δ')
      (extPerC P η) (extPerC P η') γ' δ δ' }.

Section Binders.
Variable 𝒦 : (nat -> ltm) -> Prop.
Hypothesis HL : lifts 𝒦.

Lemma subenv_vl τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' A v w :
  𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' -> ⟦ A ⟧ᵛᵖ η v w ->
  subenv τv τc (up_vl_vl σv) (up_vl_ltm σl) (A :: Γ) Δ (subst_vty τv τc A :: Γ') Δ' η η'
    (scons v γ) (scons w γ') δ δ'.
Proof.
  intros K Ts S Hvw. pose proof S as (Eη & Sv & Sl & Hγ' & Hδ').
  assert (Hw : ⟦ subst_vty τv τc A ⟧ᵛᵖ η' w w) by (apply (perV_subst_peq A τv τc η η' Eη), (vdom_r _ _ _ Hvw)).
  split; [exact Eη | split; [apply vsub_rel_cons; assumption | split; [| split]]].
  - exact (lifts_vl _ HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Ts S Hw).
  - apply ctxRel_diag_cons; assumption.
  - exact Hδ'.
Qed.

Lemma subenv_ltm τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' τ (x : carrier τ) (y : carrier (subst_lty τv τc τ))
    (E : skof (subst_lty τv τc τ) = skof τ) :
  𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' -> lper τ η x (kcast E y) ->
  subenv τv τc σv (up_ltm_ltm σl) Γ (τ :: Δ) Γ' (subst_lty τv τc τ :: Δ') η η' γ γ' (lext x δ) (lext y δ').
Proof.
  intros K Ts S Hxy. pose proof S as (Eη & Sv & Sl & Hγ' & Hδ').
  assert (Hy : lper (subst_lty τv τc τ) η' y y)
    by (apply (lper_subst _ _ _ _ _ Eη E), (lper_refl_r _ _ _ _ Hxy)).
  split; [exact Eη | split; [exact Sv | split; [| split; [exact Hγ' |]]]].
  - apply lsub_rel_zero with (E := E); [exact Hxy |]. exact (lifts_ltm _ HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Ts S Hy).
  - apply lenv_rel_cons; assumption.
Qed.

Lemma subenv_vty τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P :
  𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' ->
  subenv (up_vty_vty τv) (up_vty_cty τc) (up_vty_vl σv) (up_vty_ltm σl) (shiftV Γ) (shiftLV Δ)
    (shiftV Γ') (shiftLV Δ') (extPerV P η) (extPerV P η') γ γ' δ δ'.
Proof.
  intros K Ts S. pose proof S as (Eη & Sv & Sl & Hγ' & Hδ').
  split; [| split; [apply vsub_rel_shiftV, Sv | split; [| split]]].
  - apply (peq_trans _ _ _ (extPerV_peq P _ _ Eη)), peq_sym, subst_PEnv_upV.
  - exact (lifts_vty _ HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ P K Ts S).
  - apply ctxRel_diag_shiftV, Hγ'.
  - apply lenv_rel_shiftV, Hδ'.
Qed.

Lemma subenv_cty τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P :
  𝒦 σl -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' ->
  subenv (up_cty_vty τv) (up_cty_cty τc) (up_cty_vl σv) (up_cty_ltm σl) (shiftC Γ) (shiftLC Δ)
    (shiftC Γ') (shiftLC Δ') (extPerC P η) (extPerC P η') γ γ' δ δ'.
Proof.
  intros K Ts S. pose proof S as (Eη & Sv & Sl & Hγ' & Hδ').
  split; [| split; [apply vsub_rel_shiftC, Sv | split; [| split]]].
  - apply (peq_trans _ _ _ (extPerC_peq P _ _ Eη)), peq_sym, subst_PEnv_upC.
  - exact (lifts_cty _ HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ P K Ts S).
  - apply ctxRel_diag_shiftC, Hγ'.
  - apply lenv_rel_shiftC, Hδ'.
Qed.

End Binders.

(* ---------- The statement, one lemma per formation rule ---------- *)

(* the meaning of e, against the meaning of e[τv, τc, σv, σl] by any derivation *)
Definition SubSem (𝒦 : (nat -> ltm) -> Prop) Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) : Prop :=
  forall τv τc σv σl Γ' Δ' e' τ' (H' : Γ' ⨾ Δ' ⊢ₗ e' : τ'),
  e' = subst_ltm τv τc σv σl e -> τ' = subst_lty τv τc τ -> forall (E : skof τ' = skof τ),
  lsub_ok τv τc σl Γ' Δ Δ' -> 𝒦 σl ->
  forall η η' γ γ' δ δ', subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' ->
  lper τ η (den H η γ δ) (kcast E (den H' η' γ' δ')).

Section Cases.
Variable 𝒦 : (nat -> ltm) -> Prop.
Hypothesis HL : lifts 𝒦.

Lemma sub_var Γ Δ n τ Hn : SubSem 𝒦 _ _ _ _ (L_Var Γ Δ n τ Hn).
Proof.
  intros τv τc σv σl Γ' Δ' e' τ' H' Ee Eτ E Ts K η η' γ γ' δ δ' (_ & _ & Sl & _). cbn in Ee. subst e'.
  exact (Sl n τ Hn τ' H' E Eτ).
Qed.

Lemma sub_lamV Γ Δ A e τ ok (He : A :: Γ ⨾ Δ ⊢ₗ e : τ) :
  SubSem 𝒦 _ _ _ _ He -> SubSem 𝒦 _ _ _ _ (L_LamV Γ Δ A e τ ok He).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| Γ0 Δ0 A0 e0 τ0 ok0 He0 | | | | | | | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. cbn in Eτ. injection Eτ as Eτ.
  unfold lper. cbn [den skof lperK]. intros v w Hvw. rewrite (kcast_arrV E (KArrV_inj E)).
  apply (IH τv τc (up_vl_vl σv) (up_vl_ltm σl) _ _ _ _ He0); [apply subst_ltm_upvl | exact Eτ | | |].
  - apply lsub_ok_upvl, Ts.
  - apply (lifts_K_vl _ HL), K.
  - apply (subenv_vl 𝒦 HL); assumption.
Qed.

Lemma sub_appV Γ Δ A e V τ (He : Γ ⨾ Δ ⊢ₗ e : LArrV A τ) HV :
  SubSem 𝒦 _ _ _ _ He -> SubSem 𝒦 _ _ _ _ (L_AppV Γ Δ A e V τ He HV).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | Γ0 Δ0 A0 e0 V0 τ0 He0 HV0 | | | | | | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. cbn [den].
  pose proof (lsub_type _ _ _ _ He _ _ _ _ _ _ _ Ts He0) as EA. cbn in EA.
  pose proof (IH τv τc σv σl _ _ _ _ He0 eq_refl EA (f_equal KArrV E) Ts K η η' γ γ' δ δ' S) as K1.
  unfold lper in K1. cbn [skof lperK] in K1. destruct S as (_ & Sv & _).
  specialize (K1 _ _ (vsub_val _ _ _ _ _ _ _ τv τc Sv HV)).
  rewrite (kcast_arrV _ E) in K1. exact K1.
Qed.

Lemma sub_lamL Γ Δ τ e σ ok (He : Γ ⨾ τ :: Δ ⊢ₗ e : σ) :
  SubSem 𝒦 _ _ _ _ He -> SubSem 𝒦 _ _ _ _ (L_LamL Γ Δ τ e σ ok He).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | Γ0 Δ0 τ0 e0 σ0 ok0 He0 | | | | | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. cbn in Eτ. injection Eτ as Eσ.
  assert (Ea : skof τ = skof (subst_lty τv τc τ)) by (symmetry; apply skof_subst).
  assert (Eb : skof σ0 = skof σ) by (rewrite Eσ; apply skof_subst).
  unfold lper. cbn [den skof lperK]. intros x y Hxy. rewrite (kcast_arrL E Ea Eb).
  apply (IH τv τc σv (up_ltm_ltm σl) _ _ _ _ He0); [apply subst_ltm_upltm | exact Eσ | | |].
  - apply lsub_ok_upltm, Ts.
  - apply (lifts_K_ltm _ HL), K.
  - apply (subenv_ltm 𝒦 HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x (kcast Ea y) (eq_sym Ea)); [assumption | assumption | assumption |].
    rewrite (kcast_comp Ea (eq_sym Ea) eq_refl), kcast_id. exact Hxy.
Qed.

Lemma sub_appL Γ Δ τ σ e e2 (He : Γ ⨾ Δ ⊢ₗ e : LArrL τ σ) (He2 : Γ ⨾ Δ ⊢ₗ e2 : τ) :
  SubSem 𝒦 _ _ _ _ He -> SubSem 𝒦 _ _ _ _ He2 -> SubSem 𝒦 _ _ _ _ (L_AppL Γ Δ τ σ e e2 He He2).
Proof.
  intros IH IH2 τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | Γ0 Δ0 τ0 σ0 e0 e0' He0 He0' | | | | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. cbn [den].
  pose proof (lsub_type _ _ _ _ He2 _ _ _ _ _ _ _ Ts He0') as Eτ0.
  assert (Ea : skof τ0 = skof τ) by (rewrite Eτ0; apply skof_subst).
  pose proof (IH τv τc σv σl _ _ _ _ He0 eq_refl ltac:(cbn; congruence) (f_equal2 KArrL Ea E) Ts K η η' γ γ' δ δ' S) as K1.
  pose proof (IH2 τv τc σv σl _ _ _ _ He0' eq_refl Eτ0 Ea Ts K η η' γ γ' δ δ' S) as K2.
  unfold lper in K1. cbn [skof lperK] in K1. specialize (K1 _ _ K2).
  rewrite (kcast_arrL (f_equal2 KArrL Ea E) (eq_sym Ea) E) in K1.
  rewrite (kcast_comp Ea (eq_sym Ea) eq_refl), kcast_id in K1. exact K1.
Qed.

Lemma sub_eq Γ Δ A V W HV HW : SubSem 𝒦 _ _ _ _ (L_Eq Γ Δ A V W HV HW).
Proof.
  intros τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | Γ0 Δ0 A0 V0 W0 HV0 HW0 | | | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> -> ->. intros Eτ E Ts K η η' γ γ' δ δ' (Eη & Sv & _).
  rewrite kcast_prop. cbn [den]. unfold lper; cbn [skof lperK].
  pose proof (vsub_val _ _ _ _ _ _ _ τv τc Sv HV) as E1. pose proof (vsub_val _ _ _ _ _ _ _ τv τc Sv HW) as E2.
  split; intros H.
  - apply (perV_subst_peq A τv τc η η' Eη).
    exact (vper_trans _ _ _ _ (vper_trans _ _ _ _ (vper_sym _ _ _ E1) H) E2).
  - apply (perV_subst_peq A τv τc η η' Eη) in H.
    exact (vper_trans _ _ _ _ (vper_trans _ _ _ _ E1 H) (vper_sym _ _ _ E2)).
Qed.

Lemma sub_imp Γ Δ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) :
  SubSem 𝒦 _ _ _ _ Hφ -> SubSem 𝒦 _ _ _ _ Hψ -> SubSem 𝒦 _ _ _ _ (L_Imp Γ Δ φ ψ Hφ Hψ).
Proof.
  intros IH1 IH2 τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | | Γ0 Δ0 φ0 ψ0 Hφ0 Hψ0 | | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S.
  pose proof (IH1 τv τc σv σl _ _ _ _ Hφ0 eq_refl eq_refl eq_refl Ts K η η' γ γ' δ δ' S) as K1.
  pose proof (IH2 τv τc σv σl _ _ _ _ Hψ0 eq_refl eq_refl eq_refl Ts K η η' γ γ' δ δ' S) as K2.
  rewrite kcast_prop in *. unfold lper in *. cbn [den skof lperK] in *. tauto.
Qed.

Lemma sub_allV Γ Δ A φ ok (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) :
  SubSem 𝒦 _ _ _ _ Hφ -> SubSem 𝒦 _ _ _ _ (L_AllV Γ Δ A φ ok Hφ).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | | | Γ0 Δ0 A0 φ0 ok0 Hφ0 | | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. pose proof S as (Eη & _).
  assert (IHv : forall v w, ⟦ A ⟧ᵛᵖ η v w -> den Hφ η (scons v γ) δ <-> den Hφ0 η' (scons w γ') δ').
  { intros v w Hvw. pose proof (IH τv τc (up_vl_vl σv) (up_vl_ltm σl) _ _ _ _ Hφ0 (subst_ltm_upvl _ _ _ _ _)
      eq_refl eq_refl (lsub_ok_upvl _ _ _ _ _ _ _ Ts) (lifts_K_vl _ HL _ K) η η' _ _ δ δ'
      (subenv_vl 𝒦 HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K Ts S Hvw)) as R.
    rewrite kcast_prop in R. exact R. }
  rewrite kcast_prop. unfold lper. cbn [den skof lperK]. split.
  - intros Hs w Hw. apply (perV_subst_peq A τv τc η η' Eη) in Hw. apply (IHv w w Hw), Hs, Hw.
  - intros Ht v Hv. apply (IHv v v Hv), Ht, (perV_subst_peq A τv τc η η' Eη), Hv.
Qed.

Lemma sub_allL Γ Δ τ φ ok (Hφ : Γ ⨾ τ :: Δ ⊢ₗ φ : LProp) :
  SubSem 𝒦 _ _ _ _ Hφ -> SubSem 𝒦 _ _ _ _ (L_AllL Γ Δ τ φ ok Hφ).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | | | | Γ0 Δ0 τ0 φ0 ok0 Hφ0 | | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. pose proof S as (Eη & _).
  assert (Es : skof (subst_lty τv τc τ) = skof τ) by apply skof_subst.
  assert (IHx : forall x y, lper τ η x (kcast Es y) -> den Hφ η γ (lext x δ) <-> den Hφ0 η' γ' (lext y δ')).
  { intros x y Hxy. pose proof (IH τv τc σv (up_ltm_ltm σl) _ _ _ _ Hφ0 (subst_ltm_upltm _ _ _ _ _)
      eq_refl eq_refl (lsub_ok_upltm _ _ _ _ _ _ τ Ts) (lifts_K_ltm _ HL _ K) η η' γ γ' _ _
      (subenv_ltm 𝒦 HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y Es K Ts S Hxy)) as R.
    rewrite kcast_prop in R. exact R. }
  rewrite kcast_prop. unfold lper. cbn [den skof lperK]. split.
  - intros Hs y Hy. apply (lper_subst _ _ _ _ _ Eη Es) in Hy. apply (IHx _ y Hy), Hs, Hy.
  - intros Ht x Hx. set (y := kcast (eq_sym Es) x).
    assert (Hxy : lper τ η x (kcast Es y)) by (unfold y; rewrite (kcast_comp _ Es eq_refl), kcast_id; exact Hx).
    apply (IHx x y Hxy), Ht. apply (lper_subst _ _ _ _ _ Eη Es). exact (lper_refl_r _ _ _ _ Hxy).
Qed.

Lemma sub_allTV Γ Δ φ (Hφ : shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp) :
  SubSem 𝒦 _ _ _ _ Hφ -> SubSem 𝒦 _ _ _ _ (L_AllTV Γ Δ φ Hφ).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | | | | | Γ0 Δ0 φ0 Hφ0 | |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as ->. intros Eτ E Ts K η η' γ γ' δ δ' S.
  assert (IHP : forall P, den Hφ (extPerV P η) γ δ <-> den Hφ0 (extPerV P η') γ' δ').
  { intros P. pose proof (IH _ _ _ _ _ _ _ _ Hφ0 eq_refl eq_refl eq_refl (lsub_ok_upvty _ _ _ _ _ _ Ts)
      (lifts_K_vty _ HL _ K) _ _ γ γ' δ δ' (subenv_vty 𝒦 HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ P K Ts S)) as R.
    rewrite kcast_prop in R. exact R. }
  rewrite kcast_prop. unfold lper. cbn [den skof lperK]. split; intros Hs P; apply IHP, Hs.
Qed.

Lemma sub_allTC Γ Δ φ (Hφ : shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp) :
  SubSem 𝒦 _ _ _ _ Hφ -> SubSem 𝒦 _ _ _ _ (L_AllTC Γ Δ φ Hφ).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | | | | | | Γ0 Δ0 φ0 Hφ0 |];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as ->. intros Eτ E Ts K η η' γ γ' δ δ' S.
  assert (IHP : forall P, den Hφ (extPerC P η) γ δ <-> den Hφ0 (extPerC P η') γ' δ').
  { intros P. pose proof (IH _ _ _ _ _ _ _ _ Hφ0 eq_refl eq_refl eq_refl (lsub_ok_upcty _ _ _ _ _ _ Ts)
      (lifts_K_cty _ HL _ K) _ _ γ γ' δ δ' (subenv_cty 𝒦 HL _ _ _ _ _ _ _ _ _ _ _ _ _ _ P K Ts S)) as R.
    rewrite kcast_prop in R. exact R. }
  rewrite kcast_prop. unfold lper. cbn [den skof lperK]. split; intros Hs P; apply IHP, Hs.
Qed.

Lemma sub_adm Γ Δ B B' R ok1 ok2 (HR : Γ ⨾ Δ ⊢ₗ R : CRel B B') :
  SubSem 𝒦 _ _ _ _ HR -> SubSem 𝒦 _ _ _ _ (L_Adm Γ Δ B B' R ok1 ok2 HR).
Proof.
  intros IH τv τc σv σl Γ' Δ' e' τ' H'.
  destruct H' as [| | | | | | | | | | | Γ0 Δ0 B0 B0' R0 ok10 ok20 HR0];
    intros Ee; cbn [subst_ltm] in Ee; try discriminate Ee.
  injection Ee as -> -> ->. intros Eτ E Ts K η η' γ γ' δ δ' S. pose proof S as (Eη & _).
  pose proof (IH τv τc σv σl _ _ _ _ HR0 eq_refl eq_refl eq_refl Ts K η η' γ γ' δ δ' S) as K1.
  rewrite kcast_id in K1. rewrite kcast_prop. unfold lper. cbn [den skof lperK].
  rewrite (adm_resp B B' η _ _ K1).
  split; apply adm_env; intros c d;
    first [apply (perC_subst_peq _ τv τc η η' Eη) | symmetry; apply (perC_subst_peq _ τv τc η η' Eη)].
Qed.

End Cases.

Theorem sub_sem 𝒦 (HL : lifts 𝒦) Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) : SubSem 𝒦 Γ Δ e τ H.
Proof.
  induction H.
  - apply sub_var.
  - apply sub_lamV; assumption.
  - apply sub_appV; assumption.
  - apply sub_lamL; assumption.
  - apply sub_appL; assumption.
  - apply sub_eq.
  - apply sub_imp; assumption.
  - apply sub_allV; assumption.
  - apply sub_allL; assumption.
  - apply sub_allTV; assumption.
  - apply sub_allTC; assumption.
  - apply sub_adm; assumption.
Qed.

(* ---------- Renamings ---------- *)

(* a logical substitution that sends every variable to a variable *)
Definition is_ren (σl : nat -> ltm) : Prop := forall n, exists m, σl n = var_ltm m.

(* for a renaming, lsub_rel compares the logical environments variable by variable *)
Definition ren_rel (σl : nat -> ltm) (Δ : list lty) (η : PEnv) (δ δ' : lenv) : Prop :=
  forall n τ0 m, nth_error Δ n = Some τ0 -> σl n = var_ltm m ->
    lper τ0 η (lookupK (δ n) (skof τ0)) (lookupK (δ' m) (skof τ0)).

Lemma lsub_rel_of_ren τv τc σl Γ' Δ Δ' η η' γ' δ δ' :
  is_ren σl -> ren_rel σl Δ η δ δ' -> lsub_rel τv τc σl Γ' Δ Δ' η η' γ' δ δ'.
Proof.
  intros K R n τ0 Hn τ1 Hs E Eτ. destruct (K n) as [m Em].
  rewrite (den_var_gen _ _ _ _ Hs m η' γ' δ' Em), <- (lookupK_cast (δ' m) _ _ E). exact (R n τ0 m Hn Em).
Qed.

Lemma ren_of_lsub_rel τv τc σl Γ' Δ Δ' η η' γ' δ δ' :
  lsub_ok τv τc σl Γ' Δ Δ' -> lsub_rel τv τc σl Γ' Δ Δ' η η' γ' δ δ' -> ren_rel σl Δ η δ δ'.
Proof.
  intros Ts R n τ0 m Hn Em. pose proof (R n τ0 Hn _ (Ts n τ0 Hn) (skof_subst τv τc τ0) eq_refl) as K.
  rewrite (den_var_gen _ _ _ _ _ m η' γ' δ' Em), <- lookupK_cast in K. exact K.
Qed.

(* the identity on logical variables, for substitutions of values and types *)
Lemma is_ren_var : is_ren var_ltm.
Proof. intros n. exists n. reflexivity. Qed.

Lemma ren_rel_var Δ η δ δ' : lenv_rel η Δ δ δ' -> ren_rel var_ltm Δ η δ δ'.
Proof. intros H n τ0 m Hn Em. injection Em as <-. exact (H n τ0 Hn). Qed.

Lemma lsub_rel_var τv τc Γ' Δ Δ' η η' γ' δ δ' :
  lenv_rel η Δ δ δ' -> lsub_rel τv τc var_ltm Γ' Δ Δ' η η' γ' δ δ'.
Proof. intros H. apply lsub_rel_of_ren; [apply is_ren_var | apply ren_rel_var, H]. Qed.

(* a shifted variable is the variable it came from, shifted *)
Lemma is_ren_shift (f : ltm -> ltm) (g : nat -> nat) σl n m :
  (forall k, f (var_ltm k) = var_ltm (g k)) -> is_ren σl -> f (σl n) = var_ltm m ->
  exists k, σl n = var_ltm k /\ m = g k.
Proof.
  intros Hf K Em. destruct (K n) as [k Ek]. exists k. split; [exact Ek |].
  rewrite Ek, Hf in Em. injection Em as ->. reflexivity.
Qed.

Lemma lifts_ren : lifts is_ren.
Proof.
  split.
  - intros σl K n. destruct (K n) as [m Em]. exists m. unfold up_vl_ltm, funcomp. rewrite Em. reflexivity.
  - intros σl K [|n]; [exists 0; reflexivity |]. destruct (K n) as [m Em]. exists (S m).
    cbn. unfold funcomp. rewrite Em. reflexivity.
  - intros σl K n. destruct (K n) as [m Em]. exists m. unfold up_vty_ltm, funcomp. rewrite Em. reflexivity.
  - intros σl K n. destruct (K n) as [m Em]. exists m. unfold up_cty_ltm, funcomp. rewrite Em. reflexivity.
  - (* value binder: the logical environments do not change *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' B w K Ts (_ & _ & Sl & _) _.
    apply lsub_rel_of_ren.
    + intros n. destruct (K n) as [m Em]. exists m. unfold up_vl_ltm, funcomp. rewrite Em. reflexivity.
    + intros n τ0 m Hn Em. destruct (is_ren_shift (ren_ltm id id shift id) id σl n m ltac:(reflexivity) K Em)
        as (k & Ek & ->). exact (ren_of_lsub_rel _ _ _ _ _ _ _ _ _ _ _ Ts Sl n τ0 k Hn Ek).
  - (* logical binder: variable m of the target is now m + 1 *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' σ y K Ts (_ & _ & Sl & _) _.
    apply lsub_rel_of_ren.
    + intros n. destruct (K n) as [m Em]. exists (S m). unfold funcomp. rewrite Em. reflexivity.
    + intros n τ0 m Hn Em. destruct (is_ren_shift (ren_ltm id id id shift) shift σl n m ltac:(reflexivity) K Em)
        as (k & Ek & ->). exact (ren_of_lsub_rel _ _ _ _ _ _ _ _ _ _ _ Ts Sl n τ0 k Hn Ek).
  - (* value type binder: types are shifted past the new type variable *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P K Ts (_ & _ & Sl & _).
    apply lsub_rel_of_ren.
    + intros n. destruct (K n) as [m Em]. exists m. unfold up_vty_ltm, funcomp. rewrite Em. reflexivity.
    + intros n τ1 m Hn Em. unfold shiftLV in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & ->).
      destruct (is_ren_shift (ren_ltm shift id id id) id σl n m ltac:(reflexivity) K Em) as (k & Ek & ->).
      apply (lper_lookup_shift τ0 _ η _ _ _ (eq_sym (skof_ren _ _ τ0))); [intros; apply lperK_shiftV |].
      exact (ren_of_lsub_rel _ _ _ _ _ _ _ _ _ _ _ Ts Sl n τ0 k Hn Ek).
  - intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P K Ts (_ & _ & Sl & _).
    apply lsub_rel_of_ren.
    + intros n. destruct (K n) as [m Em]. exists m. unfold up_cty_ltm, funcomp. rewrite Em. reflexivity.
    + intros n τ1 m Hn Em. unfold shiftLC in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & ->).
      destruct (is_ren_shift (ren_ltm id shift id id) id σl n m ltac:(reflexivity) K Em) as (k & Ek & ->).
      apply (lper_lookup_shift τ0 _ η _ _ _ (eq_sym (skof_ren _ _ τ0))); [intros; apply lperK_shiftC |].
      exact (ren_of_lsub_rel _ _ _ _ _ _ _ _ _ _ _ Ts Sl n τ0 k Hn Ek).
Qed.

Definition lsub_ok_ren ξv ξc ξl Γ' Δ Δ' :
  lren_ok ξv ξc ξl Δ Δ' -> lsub_ok (funcomp var_vty ξv) (funcomp var_cty ξc) (funcomp var_ltm ξl) Γ' Δ Δ'.
Proof. intros Hr n τ Hn. rewrite <- rinstInst'_lty. exact (L_Var _ _ _ _ (Hr n τ Hn)). Defined.

(* Weakening and renaming: the meaning of e⟨ξ⟩ in environments that, read through ξ,
   are those of e *)
Theorem lren_sem Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) ξv ξc ξx ξl Γ' Δ' τ' (H' : Γ' ⨾ Δ' ⊢ₗ ren_ltm ξv ξc ξx ξl e : τ')
    (E : skof τ' = skof τ) η η' γ γ' δ δ' :
  τ' = ren_lty ξv ξc τ -> lren_ok ξv ξc ξl Δ Δ' -> peq η (ren_PEnv ξv ξc η') ->
  ⟦ Γ ⟧ (diag η) γ (funcomp γ' ξx) ->
  (forall n τ0, nth_error Δ n = Some τ0 -> lper τ0 η (lookupK (δ n) (skof τ0)) (lookupK (δ' (ξl n)) (skof τ0))) ->
  ⟦ Γ' ⟧ (diag η') γ' γ' -> lenv_rel η' Δ' δ' δ' ->
  lper τ η (den H η γ δ) (kcast E (den H' η' γ' δ')).
Proof.
  intros Eτ Hr Eη Hγ Hδ Hγ' Hδ'.
  apply (sub_sem is_ren lifts_ren Γ Δ e τ H (funcomp var_vty ξv) (funcomp var_cty ξc) (funcomp var_vl ξx)
    (funcomp var_ltm ξl) Γ' Δ' _ τ' H').
  - apply rinstInst'_ltm.
  - rewrite Eτ. apply rinstInst'_lty.
  - apply lsub_ok_ren, Hr.
  - intros n. exists (ξl n). reflexivity.
  - split; [exact Eη | split; [exact Hγ | split; [| split; assumption]]].
    apply lsub_rel_of_ren; [intros n; exists (ξl n); reflexivity |].
    intros n τ0 m Hn Em. injection Em as <-. exact (Hδ n τ0 Hn).
Qed.

(* ---------- All substitutions ---------- *)

Lemma lifts_all : lifts (fun _ => True).
Proof.
  split; try (intros; exact I).
  - (* value binder *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' B w _ Ts (Eη & _ & Sl & Hγ' & Hδ') Hw n τ0 Hn τ1 Hs E Eτ.
    subst τ1. apply (lper_trans_subst _ _ _ _ _ Eη _ _ _ (skof_subst _ _ _) E (Sl n τ0 Hn _ (Ts n τ0 Hn) _ eq_refl)).
    pose proof (lren_sem _ _ _ _ (Ts n τ0 Hn) id id shift id _ _ _ Hs eq_refl η' η' γ' (scons w γ') δ' δ'
      (eq_sym (rinstId'_lty _)) (lren_ok_id Δ') ltac:(split; intros n0 x0 y0; reflexivity) Hγ'
      (fun n τ Hn => Hδ' n τ Hn) (ctxRel_diag_cons _ _ _ _ _ _ _ Hγ' Hw) Hδ') as R.
    rewrite kcast_id in R. exact R.
  - (* logical binder *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' σ y _ Ts (Eη & _ & Sl & Hγ' & Hδ') Hy n τ0 Hn τ1 Hs E Eτ.
    subst τ1. apply (lper_trans_subst _ _ _ _ _ Eη _ _ _ (skof_subst _ _ _) E (Sl n τ0 Hn _ (Ts n τ0 Hn) _ eq_refl)).
    pose proof (lren_sem _ _ _ _ (Ts n τ0 Hn) id id id shift _ _ _ Hs eq_refl η' η' γ' γ' δ' (lext y δ')
      (eq_sym (rinstId'_lty _)) (lren_ok_wkL Δ' σ) ltac:(split; intros n0 x0 y0; reflexivity) Hγ'
      (fun n τ Hn => Hδ' n τ Hn) Hγ' (lenv_rel_cons _ _ _ _ _ _ _ Hδ' Hy)) as R.
    rewrite kcast_id in R. exact R.
  - (* value type binder *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P _ Ts (Eη & _ & Sl & Hγ' & Hδ') n τ1 Hn τ2 Hs E Eτ.
    unfold shiftLV in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & ->).
    rewrite subst_lty_shiftV in Eτ. subst τ2.
    assert (Es : skof (ren_lty shift id τ0) = skof τ0) by apply skof_ren.
    assert (E2 : skof (ren_lty shift id (subst_lty τv τc τ0)) = skof (subst_lty τv τc τ0)) by apply skof_ren.
    pose proof (lren_sem _ _ _ _ (Ts n τ0 Hn) shift id id id _ _ _ Hs E2 η' (extPerV P η') γ' γ' δ' δ'
      eq_refl (lren_ok_tshiftV Δ') (peq_sym _ _ (ren_PEnv_shiftV P η')) Hγ' (fun n τ Hn => Hδ' n τ Hn)
      (ctxRel_diag_shiftV _ _ _ _ _ Hγ') (lenv_rel_shiftV _ _ _ _ _ Hδ')) as R2.
    pose proof (lper_trans_subst _ _ _ _ _ Eη _ _ _ (skof_subst _ _ _) (skof_subst _ _ _)
      (Sl n τ0 Hn _ (Ts n τ0 Hn) _ eq_refl) R2) as R.
    rewrite (kcast_comp E2 (skof_subst τv τc τ0) (eq_trans E Es)) in R.
    apply (lper_ren τ0 shift id η (extPerV P η) (peq_sym _ _ (ren_PEnv_shiftV P η)) Es).
    rewrite <- (lookupK_cast _ _ _ Es), (kcast_comp E Es (eq_trans E Es)). exact R.
  - (* computation type binder *)
    intros τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' P _ Ts (Eη & _ & Sl & Hγ' & Hδ') n τ1 Hn τ2 Hs E Eτ.
    unfold shiftLC in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & ->).
    rewrite subst_lty_shiftC in Eτ. subst τ2.
    assert (Es : skof (ren_lty id shift τ0) = skof τ0) by apply skof_ren.
    assert (E2 : skof (ren_lty id shift (subst_lty τv τc τ0)) = skof (subst_lty τv τc τ0)) by apply skof_ren.
    pose proof (lren_sem _ _ _ _ (Ts n τ0 Hn) id shift id id _ _ _ Hs E2 η' (extPerC P η') γ' γ' δ' δ'
      eq_refl (lren_ok_tshiftC Δ') (peq_sym _ _ (ren_PEnv_shiftC P η')) Hγ' (fun n τ Hn => Hδ' n τ Hn)
      (ctxRel_diag_shiftC _ _ _ _ _ Hγ') (lenv_rel_shiftC _ _ _ _ _ Hδ')) as R2.
    pose proof (lper_trans_subst _ _ _ _ _ Eη _ _ _ (skof_subst _ _ _) (skof_subst _ _ _)
      (Sl n τ0 Hn _ (Ts n τ0 Hn) _ eq_refl) R2) as R.
    rewrite (kcast_comp E2 (skof_subst τv τc τ0) (eq_trans E Es)) in R.
    apply (lper_ren τ0 id shift η (extPerC P η) (peq_sym _ _ (ren_PEnv_shiftC P η)) Es).
    rewrite <- (lookupK_cast _ _ _ Es), (kcast_comp E Es (eq_trans E Es)). exact R.
Qed.

(* Substitution: the meaning of e[τv, τc, σv, σl] in environments related to the ones the
   substitution denotes *)
Theorem lsub_sem Γ Δ e τ (H : Γ ⨾ Δ ⊢ₗ e : τ) τv τc σv σl Γ' Δ' τ' (H' : Γ' ⨾ Δ' ⊢ₗ subst_ltm τv τc σv σl e : τ')
    (E : skof τ' = skof τ) η η' γ γ' δ δ' :
  τ' = subst_lty τv τc τ -> lsub_ok τv τc σl Γ' Δ Δ' -> subenv τv τc σv σl Γ Δ Γ' Δ' η η' γ γ' δ δ' ->
  lper τ η (den H η γ δ) (kcast E (den H' η' γ' δ')).
Proof. intros Eτ Ts S. exact (sub_sem _ lifts_all Γ Δ e τ H _ _ _ _ _ _ _ _ H' eq_refl Eτ E Ts I _ _ _ _ _ _ S). Qed.

(* ---------- The instances the rules use ---------- *)

Definition lsub_ok_instL Γ Δ τ1 e :
  Γ ⨾ Δ ⊢ₗ e : τ1 -> lsub_ok var_vty var_cty (scons e var_ltm) Γ (τ1 :: Δ) Δ.
Proof.
  intros He [|n] τ Hn; cbn in Hn; rewrite instId'_lty; [injection Hn as <-; exact He | exact (L_Var _ _ _ _ Hn)].
Defined.

Definition lsub_ok_instTV Γ Δ A : lsub_ok (scons A var_vty) var_cty var_ltm Γ (shiftLV Δ) Δ.
Proof.
  intros n τ1 Hn. unfold shiftLV in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & E).
  rewrite E, subst_instV_shift. exact (L_Var _ _ _ _ Hn).
Defined.

Definition lsub_ok_instTC Γ Δ B : lsub_ok var_vty (scons B var_cty) var_ltm Γ (shiftLC Δ) Δ.
Proof.
  intros n τ1 Hn. unfold shiftLC in Hn. apply nth_error_map_inv in Hn as (τ0 & Hn & E).
  rewrite E, subst_instC_shift. exact (L_Var _ _ _ _ Hn).
Defined.

(* φ[V/x] means φ with x ↦ the realizer of V *)
Corollary den_instV Γ Δ A φ τ V (H : A :: Γ ⨾ Δ ⊢ₗ φ : τ) (HV : Γ ⊢L_v V : A) (H' : Γ ⨾ Δ ⊢ₗ φ.[V/𝑥]ˡ : τ)
    η γ γ' δ δ' :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> lper τ η (den H η (scons (evl γ V) γ) δ) (den H' η γ' δ').
Proof.
  intros Hγ Hδ.
  pose proof (lsub_sem _ _ _ _ H var_vty var_cty (scons V var_vl) var_ltm Γ Δ τ H' eq_refl η η (scons (evl γ V) γ) γ' δ δ'
    (eq_sym (instId'_lty τ)) (lsub_ok_id Γ Δ)) as R. rewrite kcast_id in R. apply R.
  split; [split; intros n x y; reflexivity | split; [| split; [apply lsub_rel_var, Hδ | split]]].
  - apply (ctxRel_ext _ _ _ (scons (evl γ' V) γ')); [intros [|x]; reflexivity |].
    apply ctxRel_diag_cons; [exact Hγ | exact (evl_rel _ _ _ _ _ _ HV Hγ)].
  - exact (ctxRel_diag_r _ _ _ _ Hγ).
  - exact (lenv_rel_r _ _ _ _ Hδ).
Qed.

(* φ[e/p] means φ with p ↦ the meaning of e *)
Corollary den_instL Γ Δ τ1 φ τ e (H : Γ ⨾ τ1 :: Δ ⊢ₗ φ : τ) (He : Γ ⨾ Δ ⊢ₗ e : τ1) (H' : Γ ⨾ Δ ⊢ₗ φ.[e/𝑝]ˡ : τ)
    η γ γ' δ δ' :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> lper τ η (den H η γ (lext (den He η γ δ) δ)) (den H' η γ' δ').
Proof.
  intros Hγ Hδ.
  pose proof (lsub_sem _ _ _ _ H var_vty var_cty var_vl (scons e var_ltm) Γ Δ τ H' eq_refl η η γ γ' (lext (den He η γ δ) δ) δ'
    (eq_sym (instId'_lty τ)) (lsub_ok_instL _ _ _ _ He)) as R. rewrite kcast_id in R. apply R.
  split; [split; intros n x y; reflexivity | split; [exact Hγ | split; [| split]]].
  - intros [|n] τ0 Hn τ2 Hs E Eτ; cbn in Hn.
    + injection Hn as <-. rewrite lookup_lext0. exact (lcoherence_cast _ _ _ _ _ He Hs E η γ γ' δ δ' Hγ Hδ).
    + rewrite (den_var_gen _ _ _ _ Hs n η γ' δ' eq_refl), <- (lookupK_cast (δ' n) _ _ E). exact (Hδ n τ0 Hn).
  - exact (ctxRel_diag_r _ _ _ _ Hγ).
  - exact (lenv_rel_r _ _ _ _ Hδ).
Qed.

(* φ[A/X] means φ with X ↦ the PER of A *)
Corollary den_instTV Γ Δ φ A (H : shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ : LProp) (H' : Γ ⨾ Δ ⊢ₗ φ.[A/𝑋]ˡ : LProp) η γ γ' δ δ' :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> den H (extPerV (⟦ A ⟧ᵛᵖ η) η) γ δ <-> den H' η γ' δ'.
Proof.
  intros Hγ Hδ.
  pose proof (lsub_sem _ _ _ _ H (scons A var_vty) var_cty var_vl var_ltm Γ Δ LProp H' eq_refl
    (extPerV (⟦ A ⟧ᵛᵖ η) η) η γ γ' δ δ' eq_refl (lsub_ok_instTV Γ Δ A)) as R. rewrite kcast_id in R. apply R.
  split; [split; [intros [|n] x y | intros n x y]; reflexivity | split; [| split; [| split]]].
  - apply ctxRel_diag_shiftV, Hγ.
  - apply lsub_rel_var, lenv_rel_shiftV, Hδ.
  - exact (ctxRel_diag_r _ _ _ _ Hγ).
  - exact (lenv_rel_r _ _ _ _ Hδ).
Qed.

(* φ[B̲/X̲] means φ with X̲ ↦ the PER of B̲ *)
Corollary den_instTC Γ Δ φ B (H : shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ : LProp) (H' : Γ ⨾ Δ ⊢ₗ φ.[B/𝑋̲]ˡ : LProp) η γ γ' δ δ' :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> den H (extPerC (⟦ B ⟧ᶜᵖ η) η) γ δ <-> den H' η γ' δ'.
Proof.
  intros Hγ Hδ.
  pose proof (lsub_sem _ _ _ _ H var_vty (scons B var_cty) var_vl var_ltm Γ Δ LProp H' eq_refl
    (extPerC (⟦ B ⟧ᶜᵖ η) η) η γ γ' δ δ' eq_refl (lsub_ok_instTC Γ Δ B)) as R. rewrite kcast_id in R. apply R.
  split; [split; [intros n x y | intros [|n] x y]; reflexivity | split; [| split; [| split]]].
  - apply ctxRel_diag_shiftC, Hγ.
  - apply lsub_rel_var, lenv_rel_shiftC, Hδ.
  - exact (ctxRel_diag_r _ _ _ _ Hγ).
  - exact (lenv_rel_r _ _ _ _ Hδ).
Qed.

(* ---------- The weakenings the rules use ---------- *)

(* e.[↑x] ignores the new value variable *)
Corollary den_wkV Γ Δ e τ A (H : Γ ⨾ Δ ⊢ₗ e : τ) (H' : A :: Γ ⨾ Δ ⊢ₗ e.[↑𝑥]ˡ : τ) η γ γ' δ δ' v :
  ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ A ⟧ᵛᵖ η v v -> lenv_rel η Δ δ δ' ->
  lper τ η (den H η γ δ) (den H' η (scons v γ') δ').
Proof.
  intros Hγ Hv Hδ.
  pose proof (lren_sem _ _ _ _ H id id shift id _ _ _ H' eq_refl η η γ (scons v γ') δ δ'
    (eq_sym (rinstId'_lty τ)) (lren_ok_id Δ) ltac:(split; intros n x y; reflexivity) Hγ
    (fun n τ Hn => Hδ n τ Hn) (ctxRel_diag_cons _ _ _ _ _ _ _ (ctxRel_diag_r _ _ _ _ Hγ) Hv)
    (lenv_rel_r _ _ _ _ Hδ)) as R.
  rewrite kcast_id in R. exact R.
Qed.

(* e.[↑p] ignores the new logical variable *)
Corollary den_wkL Γ Δ e τ σ (H : Γ ⨾ Δ ⊢ₗ e : τ) (H' : Γ ⨾ σ :: Δ ⊢ₗ e.[↑𝑝]ˡ : τ) η γ γ' δ δ' (y : carrier σ) :
  ⟦ Γ ⟧ (diag η) γ γ' -> lper σ η y y -> lenv_rel η Δ δ δ' ->
  lper τ η (den H η γ δ) (den H' η γ' (lext y δ')).
Proof.
  intros Hγ Hy Hδ.
  pose proof (lren_sem _ _ _ _ H id id id shift _ _ _ H' eq_refl η η γ γ' δ (lext y δ')
    (eq_sym (rinstId'_lty τ)) (lren_ok_wkL Δ σ) ltac:(split; intros n x z; reflexivity) Hγ
    (fun n τ Hn => Hδ n τ Hn) (ctxRel_diag_r _ _ _ _ Hγ) (lenv_rel_cons _ _ _ _ _ _ _ (lenv_rel_r _ _ _ _ Hδ) Hy)) as R.
  rewrite kcast_id in R. exact R.
Qed.

(* φ.[↑X] ignores the new value type variable *)
Corollary den_wkTV Γ Δ φ (H : Γ ⨾ Δ ⊢ₗ φ : LProp) (H' : shiftV Γ ⨾ shiftLV Δ ⊢ₗ φ.[↑𝑋]ˡ : LProp) η γ γ' δ δ' P :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> den H η γ δ <-> den H' (extPerV P η) γ' δ'.
Proof.
  intros Hγ Hδ.
  pose proof (lren_sem _ _ _ _ H shift id id id _ _ _ H' eq_refl η (extPerV P η) γ γ' δ δ'
    eq_refl (lren_ok_tshiftV Δ) (peq_sym _ _ (ren_PEnv_shiftV P η)) Hγ (fun n τ Hn => Hδ n τ Hn)
    (ctxRel_diag_shiftV _ _ _ _ _ (ctxRel_diag_r _ _ _ _ Hγ)) (lenv_rel_shiftV _ _ _ _ _ (lenv_rel_r _ _ _ _ Hδ))) as R.
  rewrite kcast_id in R. exact R.
Qed.

(* φ.[↑X̲] ignores the new computation type variable *)
Corollary den_wkTC Γ Δ φ (H : Γ ⨾ Δ ⊢ₗ φ : LProp) (H' : shiftC Γ ⨾ shiftLC Δ ⊢ₗ φ.[↑𝑋̲]ˡ : LProp) η γ γ' δ δ' P :
  ⟦ Γ ⟧ (diag η) γ γ' -> lenv_rel η Δ δ δ' -> den H η γ δ <-> den H' (extPerC P η) γ' δ'.
Proof.
  intros Hγ Hδ.
  pose proof (lren_sem _ _ _ _ H id shift id id _ _ _ H' eq_refl η (extPerC P η) γ γ' δ δ'
    eq_refl (lren_ok_tshiftC Δ) (peq_sym _ _ (ren_PEnv_shiftC P η)) Hγ (fun n τ Hn => Hδ n τ Hn)
    (ctxRel_diag_shiftC _ _ _ _ _ (ctxRel_diag_r _ _ _ _ Hγ)) (lenv_rel_shiftC _ _ _ _ _ (lenv_rel_r _ _ _ _ Hδ))) as R.
  rewrite kcast_id in R. exact R.
Qed.
