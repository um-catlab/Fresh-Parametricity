(* The meaning of the logic in the PER model.
   A logical type denotes a Rocq type, its carrier, and a well-formed logical term denotes
   an element of it, given three environments:
     η : PEnv          a VPER for each value type variable, a CPER for each computation one
     γ : nat → uv      a realizer value for each value variable
     δ : lenv          a meaning for each logical variable
   A proposition denotes a Rocq Prop:
     V =_A W        ⟦A⟧ᵖη (γV) (γW): the erasures, closed by γ, are related by the PER
     ∀x:A. φ        over the domain of ⟦A⟧ᵖη;   ∀p:τ. φ  over meanings of τ that respect it
     ∀X. φ          over every VPER;            ∀X̲. φ    over every CPER
     Adm_{B̲,B̲'}(R)  R, read on thunks from the domains of ⟦B̲⟧ᵖη and ⟦B̲'⟧ᵖη, is closed
                    relative to them (closedR, TT.v)
   The meaning is defined by recursion on the formation derivation (D6 of the learning notes);
   that it does not depend on the derivation is LogicCoherence.v.

   Carriers. Realizers are untyped, so a value type does not change a carrier: a predicate on
   A is a function on realizer values, whatever A is. A carrier depends only on the sort of
   τ, its shape with value types erased (lsk). Renaming or substituting types changes no
   sort, so the carriers of τ and τ[σ] differ by a cast along an equation of sorts, and any
   two such casts agree (UIP on the decidable type of sorts, no axiom).
   Respect. lper τ η x y says x and y are equal meanings of τ: equivalent propositions, or
   functions taking related arguments (by ⟦A⟧ᵖη or lper) to related results. It is a PER.
   It is defined on a carrier of any sort k (lperK), so that it can be compared across types
   with different carriers but the same sort, without casts. *)

From Stdlib Require Import List Eqdep_dec.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export Domains Fundamental.
From Revive.FreshParam.Logic Require Export Derivations TypingSubst.
Import ListNotations.

(* ---------- Sorts and carriers ---------- *)

Inductive lsk : Type :=
| KProp : lsk
| KArrV : lsk -> lsk
| KArrL : lsk -> lsk -> lsk.

Fixpoint skof (τ : lty) : lsk :=
  match τ with
  | LProp => KProp
  | LArrV _ τ => KArrV (skof τ)
  | LArrL τ σ => KArrL (skof τ) (skof σ)
  end.

Fixpoint carrierK (k : lsk) : Type :=
  match k with
  | KProp => Prop
  | KArrV k => uv -> carrierK k
  | KArrL k k' => carrierK k -> carrierK k'
  end.

Definition carrier (τ : lty) : Type := carrierK (skof τ).

Definition lsk_eq_dec (k k' : lsk) : {k = k'} + {k <> k'}.
Proof. decide equality. Defined.

Definition kcast {k k'} (E : k = k') (x : carrierK k) : carrierK k' := eq_rect k carrierK x k' E.

Lemma kcast_irr {k k'} (E1 E2 : k = k') x : kcast E1 x = kcast E2 x.
Proof. rewrite (UIP_dec lsk_eq_dec E1 E2). reflexivity. Qed.

Lemma kcast_id {k} (E : k = k) x : kcast E x = x.
Proof. rewrite (UIP_dec lsk_eq_dec E eq_refl). reflexivity. Qed.

Lemma kcast_comp {k1 k2 k3} (E1 : k1 = k2) (E2 : k2 = k3) (E3 : k1 = k3) x :
  kcast E2 (kcast E1 x) = kcast E3 x.
Proof. destruct E1, E2. rewrite (kcast_id E3). reflexivity. Qed.

Lemma kcast_arrV {k1 k2} (E : KArrV k1 = KArrV k2) (E' : k1 = k2) f v :
  kcast E f v = kcast E' (f v).
Proof. destruct E'. rewrite !kcast_id. reflexivity. Qed.

Lemma kcast_arrL {a1 b1 a2 b2} (E : KArrL a1 b1 = KArrL a2 b2) (Ea : a2 = a1) (Eb : b1 = b2) f x :
  kcast E f x = kcast Eb (f (kcast Ea x)).
Proof. destruct Ea, Eb. rewrite !kcast_id. reflexivity. Qed.

Lemma kcast_prop (E : KProp = KProp) (P : Prop) : kcast E P = P.
Proof. apply kcast_id. Qed.

Lemma skof_ren ξv ξc τ : skof (ren_lty ξv ξc τ) = skof τ.
Proof. induction τ; cbn; congruence. Qed.

Lemma skof_subst τv τc τ : skof (subst_lty τv τc τ) = skof τ.
Proof. induction τ; cbn; congruence. Qed.

Lemma KArrV_inj {k k'} : KArrV k = KArrV k' -> k = k'.
Proof. intros H. congruence. Qed.
Lemma KArrL_inj1 {a b a' b'} : KArrL a b = KArrL a' b' -> a = a'.
Proof. intros H. congruence. Qed.
Lemma KArrL_inj2 {a b a' b'} : KArrL a b = KArrL a' b' -> b = b'.
Proof. intros H. congruence. Qed.

(* a meaning of each sort, used where a logical variable holds one of another sort *)
Fixpoint dflt (k : lsk) : carrierK k :=
  match k with
  | KProp => True
  | KArrV k => fun _ => dflt k
  | KArrL _ k => fun _ => dflt k
  end.

(* ---------- Logical environments ---------- *)

(* a meaning of some sort for each logical variable; read at a sort with lookupK *)
Definition dyn : Type := { k : lsk & carrierK k }.
Definition lenv : Type := nat -> dyn.

Definition lookupK (d : dyn) (k : lsk) : carrierK k :=
  match lsk_eq_dec (projT1 d) k with
  | left E => kcast E (projT2 d)
  | right _ => dflt k
  end.

Lemma lookupK_cast d k k' (E : k = k') : lookupK d k' = kcast E (lookupK d k).
Proof. destruct E. reflexivity. Qed.

Lemma lookupK_same k x : lookupK (existT carrierK k x) k = x.
Proof.
  unfold lookupK. destruct (lsk_eq_dec (projT1 (existT carrierK k x)) k) as [E | N];
    [exact (kcast_id E x) | contradiction (N eq_refl)].
Qed.

Definition lext {τ} (x : carrier τ) (δ : lenv) : lenv := scons (existT carrierK (skof τ) x) δ.

Lemma lookup_lext0 τ (x : carrier τ) δ : lookupK (lext x δ 0) (skof τ) = x.
Proof. apply lookupK_same. Qed.

(* ---------- Respect ---------- *)

Fixpoint lperK (τ : lty) (η : PEnv) (k : lsk) {struct τ} : carrierK k -> carrierK k -> Prop :=
  match τ, k as k0 return carrierK k0 -> carrierK k0 -> Prop with
  | LProp, KProp => fun P Q => P <-> Q
  | LArrV A τ, KArrV k => fun f g => forall v w, ⟦ A ⟧ᵛᵖ η v w -> lperK τ η k (f v) (g w)
  | LArrL τ σ, KArrL k1 k2 => fun f g => forall x y, lperK τ η k1 x y -> lperK σ η k2 (f x) (g y)
  | _, _ => fun _ _ => False
  end.

Definition lper (τ : lty) (η : PEnv) : carrier τ -> carrier τ -> Prop := lperK τ η (skof τ).

Lemma lperK_sym_trans τ η : forall k,
  (forall x y, lperK τ η k x y -> lperK τ η k y x) /\
  (forall x y z, lperK τ η k x y -> lperK τ η k y z -> lperK τ η k x z).
Proof.
  induction τ as [| A τ IH | τ IHτ σ IHσ]; intros [| k | k1 k2]; cbn; try (split; intros; contradiction).
  - split; [intros P Q H; symmetry; exact H | intros P Q R H K; etransitivity; eassumption].
  - destruct (IH k) as [Hs Ht]. split.
    + intros f g H v w Hvw. apply Hs, H, vper_sym, Hvw.
    + intros f g h H K v w Hvw. apply (Ht _ (g w)); [apply H, Hvw |]. apply K. exact (vdom_r _ _ _ Hvw).
  - destruct (IHτ k1) as [Hs1 Ht1], (IHσ k2) as [Hs2 Ht2]. split.
    + intros f g H x y Hxy. apply Hs2, H, Hs1, Hxy.
    + intros f g h H K x y Hxy. apply (Ht2 _ (g y)); [apply H, Hxy |]. apply K. exact (Ht1 _ _ _ (Hs1 _ _ Hxy) Hxy).
Qed.

Lemma lper_sym τ η x y : lper τ η x y -> lper τ η y x.
Proof. apply (lperK_sym_trans τ η (skof τ)). Qed.
Lemma lper_trans τ η x y z : lper τ η x y -> lper τ η y z -> lper τ η x z.
Proof. apply (lperK_sym_trans τ η (skof τ)). Qed.
Lemma lper_refl_l τ η x y : lper τ η x y -> lper τ η x x.
Proof. intros H. exact (lper_trans _ _ _ _ _ H (lper_sym _ _ _ _ H)). Qed.
Lemma lper_refl_r τ η x y : lper τ η x y -> lper τ η y y.
Proof. intros H. exact (lper_trans _ _ _ _ _ (lper_sym _ _ _ _ H) H). Qed.

Lemma lperK_kcast τ η k k' (E : k = k') x y : lperK τ η k' (kcast E x) (kcast E y) <-> lperK τ η k x y.
Proof. destruct E. reflexivity. Qed.

(* respect depends on η only through the PERs of the value types in τ *)
Lemma lperK_env τ η η' :
  (forall A, vrel_iff (⟦ A ⟧ᵛᵖ η) (⟦ A ⟧ᵛᵖ η')) -> forall k x y, lperK τ η k x y <-> lperK τ η' k x y.
Proof.
  intros E. induction τ as [| A τ IH | τ IHτ σ IHσ]; intros [| k | k1 k2] x y; cbn; try reflexivity.
  - split; intros H v w Hvw; apply IH, H, E, Hvw.
  - split; intros H a b Hab; apply IHσ, H, IHτ, Hab.
Qed.

Lemma lperK_peq τ η η' : peq η η' -> forall k x y, lperK τ η k x y <-> lperK τ η' k x y.
Proof. intros E. apply lperK_env. intros A. apply perV_resp, E. Qed.

(* the PER of a substituted value type *)
Lemma den_subst_perV A τv τc η : vrel_iff (⟦ subst_vty τv τc A ⟧ᵛᵖ η) (⟦ A ⟧ᵛᵖ (subst_PEnv τv τc η)).
Proof.
  apply perV_via. intros x y. rewrite (proj1 den_subst A τv τc _ x y).
  apply (relV_resp _ _ _ (subst_REnv_diag _ _ _)).
Qed.

Lemma den_subst_perC B τv τc η : crel_iff (⟦ subst_cty τv τc B ⟧ᶜᵖ η) (⟦ B ⟧ᶜᵖ (subst_PEnv τv τc η)).
Proof.
  apply perC_via. intros x y. rewrite (proj2 den_subst B τv τc _ x y).
  apply (relC_resp _ _ _ (subst_REnv_diag _ _ _)).
Qed.

Lemma lperK_subst τ τv τc η : forall k x y,
  lperK (subst_lty τv τc τ) η k x y <-> lperK τ (subst_PEnv τv τc η) k x y.
Proof.
  induction τ as [| A τ IH | τ IHτ σ IHσ]; intros [| k | k1 k2] x y; cbn; try reflexivity.
  - split; intros H v w Hvw; apply IH, H, (den_subst_perV A τv τc η), Hvw.
  - split; intros H a b Hab; apply IHσ, H, IHτ, Hab.
Qed.

Lemma lperK_ren τ ξv ξc η : forall k x y,
  lperK (ren_lty ξv ξc τ) η k x y <-> lperK τ (ren_PEnv ξv ξc η) k x y.
Proof.
  induction τ as [| A τ IH | τ IHτ σ IHσ]; intros [| k | k1 k2] x y; cbn; try reflexivity.
  - split; intros H v w Hvw; apply IH, H, (den_ren_perV A ξv ξc η), Hvw.
  - split; intros H a b Hab; apply IHσ, H, IHτ, Hab.
Qed.

(* types shifted past a new type variable ignore it *)
Lemma lperK_shiftV τ P η k x y : lperK (ren_lty shift id τ) (extPerV P η) k x y <-> lperK τ η k x y.
Proof. rewrite lperK_ren. apply lperK_peq, ren_PEnv_shiftV. Qed.

Lemma lperK_shiftC τ P η k x y : lperK (ren_lty id shift τ) (extPerC P η) k x y <-> lperK τ η k x y.
Proof. rewrite lperK_ren. apply lperK_peq, ren_PEnv_shiftC. Qed.

(* related logical environments: each variable holds related meanings of its type *)
Definition lenv_rel (η : PEnv) (Δ : list lty) (δ δ' : lenv) : Prop :=
  forall n τ, nth_error Δ n = Some τ -> lper τ η (lookupK (δ n) (skof τ)) (lookupK (δ' n) (skof τ)).

Lemma lenv_rel_sym η Δ δ δ' : lenv_rel η Δ δ δ' -> lenv_rel η Δ δ' δ.
Proof. intros H n τ Hn. apply lper_sym, H, Hn. Qed.
Lemma lenv_rel_trans η Δ δ δ' δ'' : lenv_rel η Δ δ δ' -> lenv_rel η Δ δ' δ'' -> lenv_rel η Δ δ δ''.
Proof. intros H K n τ Hn. exact (lper_trans _ _ _ _ _ (H n τ Hn) (K n τ Hn)). Qed.
Lemma lenv_rel_l η Δ δ δ' : lenv_rel η Δ δ δ' -> lenv_rel η Δ δ δ.
Proof. intros H. exact (lenv_rel_trans _ _ _ _ _ H (lenv_rel_sym _ _ _ _ H)). Qed.
Lemma lenv_rel_r η Δ δ δ' : lenv_rel η Δ δ δ' -> lenv_rel η Δ δ' δ'.
Proof. intros H. exact (lenv_rel_trans _ _ _ _ _ (lenv_rel_sym _ _ _ _ H) H). Qed.

Lemma lenv_rel_cons η Δ δ δ' τ (x y : carrier τ) :
  lenv_rel η Δ δ δ' -> lper τ η x y -> lenv_rel η (τ :: Δ) (lext x δ) (lext y δ').
Proof.
  intros H Hxy [|n] σ Hn; cbn in Hn; [injection Hn as <-; rewrite !lookup_lext0; exact Hxy | apply H, Hn].
Qed.

Lemma lenv_rel_shift_gen η η' (f : lty -> lty) Δ δ δ' :
  (forall τ k x y, lperK (f τ) η' k x y <-> lperK τ η k x y) -> (forall τ, skof (f τ) = skof τ) ->
  lenv_rel η Δ δ δ' -> lenv_rel η' (map f Δ) δ δ'.
Proof.
  intros Hf Hs H n τ1 Hn. apply nth_error_map_inv in Hn as (τ & Hn & ->). unfold lper.
  rewrite (lookupK_cast (δ n) _ _ (eq_sym (Hs τ))), (lookupK_cast (δ' n) _ _ (eq_sym (Hs τ))).
  apply lperK_kcast, Hf, H, Hn.
Qed.

Lemma lenv_rel_shiftV η P Δ δ δ' : lenv_rel η Δ δ δ' -> lenv_rel (extPerV P η) (shiftLV Δ) δ δ'.
Proof. apply lenv_rel_shift_gen; [intros; apply lperK_shiftV | intros; apply skof_ren]. Qed.

Lemma lenv_rel_shiftC η P Δ δ δ' : lenv_rel η Δ δ δ' -> lenv_rel (extPerC P η) (shiftLC Δ) δ δ'.
Proof. apply lenv_rel_shift_gen; [intros; apply lperK_shiftC | intros; apply skof_ren]. Qed.

(* ---------- The meaning ---------- *)

(* the realizer of a value under γ *)
Definition evl (γ : nat -> uv) (V : vl) : uv := subst_uv γ (erv V).

(* a relation on thunks, read on their bodies *)
Definition thunkR (r : vrel) : crel := fun c d => r (UThunk c) (UThunk d).

(* Adm_{B̲,B̲'}(R): R read on thunks, restricted to the domains, is closed relative to the PERs *)
Definition adm (P Q : CPER) (r : vrel) : Prop := closedR P Q (crestr P Q (thunkR r)).

Fixpoint den {Γ Δ e τ} (H : Γ ⨾ Δ ⊢ₗ e : τ) : PEnv -> (nat -> uv) -> lenv -> carrier τ :=
  match H in ltyped _ _ _ τ return PEnv -> (nat -> uv) -> lenv -> carrier τ with
  | L_Var _ _ n τ _ => fun η γ δ => lookupK (δ n) (skof τ)
  | L_LamV _ _ _ _ _ _ He => fun η γ δ v => den He η (scons v γ) δ
  | L_AppV _ _ _ _ V _ He _ => fun η γ δ => den He η γ δ (evl γ V)
  | L_LamL _ _ τ _ _ _ He => fun η γ δ (x : carrier τ) => den He η γ (lext x δ)
  | L_AppL _ _ _ _ _ _ He He' => fun η γ δ => den He η γ δ (den He' η γ δ)
  | L_Eq _ _ A V W _ _ => fun η γ δ => ⟦ A ⟧ᵛᵖ η (evl γ V) (evl γ W)
  | L_Imp _ _ _ _ Hφ Hψ => fun η γ δ => den Hφ η γ δ -> den Hψ η γ δ
  | L_AllV _ _ A _ _ Hφ => fun η γ δ => forall v, ⟦ A ⟧ᵛᵖ η v v -> den Hφ η (scons v γ) δ
  | L_AllL _ _ τ _ _ Hφ => fun η γ δ => forall x : carrier τ, lper τ η x x -> den Hφ η γ (lext x δ)
  | L_AllTV _ _ _ Hφ => fun η γ δ => forall P : VPER, den Hφ (extPerV P η) γ δ
  | L_AllTC _ _ _ Hφ => fun η γ δ => forall P : CPER, den Hφ (extPerC P η) γ δ
  | L_Adm _ _ B B' _ _ _ HR => fun η γ δ => adm (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) (den HR η γ δ)
  end.

(* ---------- Related environments for values ---------- *)

(* ⟦Γ⟧ (diag η) γ γ' (Fundamental.v): each γ x related to γ' x by the PER of its type *)

Lemma ctxRel_req Γ ρ σ γ γ' : req ρ σ -> ⟦ Γ ⟧ ρ γ γ' -> ⟦ Γ ⟧ σ γ γ'.
Proof.
  intros E H x A Hx. destruct (H x A Hx) as (H1 & H2 & H3). pose proof E as (EL & ER & _).
  split; [apply (relV_resp _ _ _ E), H1 | split; [apply (perV_resp _ _ _ EL), H2 | apply (perV_resp _ _ _ ER), H3]].
Qed.

Lemma ctxRel_diag_shiftV Γ η P γ γ' : ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ shiftV Γ ⟧ (diag (extPerV P η)) γ γ'.
Proof. intros H. apply (ctxRel_req _ _ _ _ _ (extV_diag P η)), ctxRel_shiftV, H. Qed.

Lemma ctxRel_diag_shiftC Γ η P γ γ' : ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ shiftC Γ ⟧ (diag (extPerC P η)) γ γ'.
Proof. intros H. apply (ctxRel_req _ _ _ _ _ (extC_diag P η)), ctxRel_shiftC, H. Qed.

Lemma ctxRel_diag_cons Γ η γ γ' A v w :
  ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ A ⟧ᵛᵖ η v w -> ⟦ A :: Γ ⟧ (diag η) (scons v γ) (scons w γ').
Proof.
  intros H Hvw. apply ctxRel_cons; [exact H | apply (relV_diag (denV A)), Hvw | exact (vdom_l _ _ _ Hvw) | exact (vdom_r _ _ _ Hvw)].
Qed.

Lemma ctxRel_diag_l Γ η γ γ' : ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ Γ ⟧ (diag η) γ γ.
Proof. apply ctxRel_diagL. Qed.
Lemma ctxRel_diag_r Γ η γ γ' : ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ Γ ⟧ (diag η) γ' γ'.
Proof. apply ctxRel_diagR. Qed.

(* a value of L, closed by related substitutions, gives related realizers *)
Lemma evl_rel Γ V A η γ γ' : Γ ⊢L_v V : A -> ⟦ Γ ⟧ (diag η) γ γ' -> ⟦ A ⟧ᵛᵖ η (evl γ V) (evl γ' V).
Proof. intros HV HG. apply (relV_diag (denV A)). exact (proj1 fundamental _ _ _ _ HV _ _ _ (wf_diag η) HG). Qed.

Lemma evl_dom Γ V A η γ : Γ ⊢L_v V : A -> ⟦ Γ ⟧ (diag η) γ γ -> ⟦ A ⟧ᵛᵖ η (evl γ V) (evl γ V).
Proof. intros HV HG. exact (evl_rel _ _ _ _ _ _ HV HG). Qed.

Lemma evl_var γ n : evl γ (var_vl n) = γ n.
Proof. reflexivity. Qed.

(* ---------- Admissibility respects its relation ---------- *)

Lemma closedR_iff (P Q S S' : crel) : crel_iff S S' -> closedR P Q S -> closedR P Q S'.
Proof.
  intros E H c d Hc Hd HT. apply E, H; [exact Hc | exact Hd |].
  revert HT. apply TTr_mono. intros c' d' K. apply E, K.
Qed.

Lemma adm_resp B B' η r r' :
  lper (CRel B B') η r r' -> adm (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) r <-> adm (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) r'.
Proof.
  intros H.
  assert (E : crel_iff (crestr (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) (thunkR r)) (crestr (⟦ B ⟧ᶜᵖ η) (⟦ B' ⟧ᶜᵖ η) (thunkR r'))).
  { intros c d. unfold crestr, thunkR. split; intros (Hc & Hd & K); (split; [exact Hc | split; [exact Hd |]]);
      [apply (H (UThunk c) (UThunk c) (per_thunk _ _ _ Hc) (UThunk d) (UThunk d) (per_thunk _ _ _ Hd)), K
      | apply (H (UThunk c) (UThunk c) (per_thunk _ _ _ Hc) (UThunk d) (UThunk d) (per_thunk _ _ _ Hd)), K]. }
  split; apply closedR_iff; [exact E | intros c d; symmetry; apply E].
Qed.

Lemma adm_env (P Q P' Q' : CPER) r : crel_iff P P' -> crel_iff Q Q' -> adm P Q r -> adm P' Q' r.
Proof.
  intros E1 E2 H c d Hc Hd HT.
  assert (ES : crel_iff (crestr P Q (thunkR r)) (crestr P' Q' (thunkR r))).
  { intros c' d'. unfold crestr. rewrite (E1 c' c'), (E2 d' d'). reflexivity. }
  apply ES. apply H; [apply E1, Hc | apply E2, Hd |].
  apply (TTr_iff P P' Q Q' _ _ E1 E2 ES). exact HT.
Qed.
