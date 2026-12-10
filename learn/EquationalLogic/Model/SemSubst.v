From Stdlib Require Import List Morphisms_Prop.
Require Import core unscoped Syntax.
From Model Require Import Types.

(* Type substitution in the semantics: renaming and substituting types
   commute with their denotations. *)

Scheme vty_mut := Induction for vty Sort Prop
with   cty_mut := Induction for cty Sort Prop.
Combined Scheme type_mut from vty_mut, cty_mut.

(* Renaming preserves the interpretation when corresponding variables
   denote the same relation. Under ∀, both environments gain the same R. *)
Lemma den_type_ren :
  (forall A ξ (ρ η : tyenv), (forall i v w, ρ (ξ i) v w <-> η i v w) ->
     forall v w, den_vty ρ (ren_vty ξ A) v w <-> den_vty η A v w) /\
  (forall B ξ (ρ η : tyenv), (forall i v w, ρ (ξ i) v w <-> η i v w) ->
     forall m n, den_cty ρ (ren_cty ξ B) m n <-> den_cty η B m n).
Proof.
  apply type_mut.
  - intros i ξ ρ η H. apply H.
  - reflexivity.
  - intros A IHA A' IHA' ξ ρ η H v w. cbn. unfold den_TProd'.
    setoid_rewrite (IHA ξ ρ η H). setoid_rewrite (IHA' ξ ρ η H). reflexivity.
  - intros B IH ξ ρ η H v w. apply (IH ξ ρ η H).
  - intros A IHA A' IHA' ξ ρ η H v w. cbn. unfold den_TSum'.
    setoid_rewrite (IHA ξ ρ η H). setoid_rewrite (IHA' ξ ρ η H). reflexivity.
  - intros A IHA B IHB ξ ρ η H m n. cbn. unfold den_TAarr'.
    setoid_rewrite (IHA ξ ρ η H). setoid_rewrite (IHB ξ ρ η H). reflexivity.
  - intros B IH ξ ρ η H m n. apply all_iff_morphism. intro R. apply IH.
    intros [|i] v w; [reflexivity | apply H].
  - intros A IH ξ ρ η H m n. cbn. unfold den_TF'.
    setoid_rewrite (IH ξ ρ η H). reflexivity.
Qed.

Lemma den_vty_weaken ρ R A v w :
  den_vty (scons R ρ) (ren_vty S A) v w <-> den_vty ρ A v w.
Proof.
  apply (proj1 den_type_ren A S (scons R ρ) ρ). intros; reflexivity.
Qed.

Local Lemma den_type_subst_mut :
  (forall A θ (ρ η : tyenv), (forall i v w, den_vty ρ (θ i) v w <-> η i v w) ->
     forall v w, den_vty ρ (subst_vty θ A) v w <-> den_vty η A v w) /\
  (forall B θ (ρ η : tyenv), (forall i v w, den_vty ρ (θ i) v w <-> η i v w) ->
     forall m n, den_cty ρ (subst_cty θ B) m n <-> den_cty η B m n).
Proof.
  apply type_mut.
  - intros i θ ρ η H. apply H.
  - reflexivity.
  - intros A IHA A' IHA' θ ρ η H v w. cbn. unfold den_TProd'.
    setoid_rewrite (IHA θ ρ η H). setoid_rewrite (IHA' θ ρ η H). reflexivity.
  - intros B IH θ ρ η H v w. apply (IH θ ρ η H).
  - intros A IHA A' IHA' θ ρ η H v w. cbn. unfold den_TSum'.
    setoid_rewrite (IHA θ ρ η H). setoid_rewrite (IHA' θ ρ η H). reflexivity.
  - intros A IHA B IHB θ ρ η H m n. cbn. unfold den_TAarr'.
    setoid_rewrite (IHA θ ρ η H). setoid_rewrite (IHB θ ρ η H). reflexivity.
  - intros B IH θ ρ η H m n. apply all_iff_morphism. intro R. apply IH.
    (* The lifted substitution sends 0 to the new variable and S i to ↑(θ i). *)
    intros [|i] v w.
    + reflexivity.
    + transitivity (den_vty ρ (θ i) v w); [apply den_vty_weaken | apply H].
  - intros A IH θ ρ η H m n. cbn. unfold den_TF'.
    setoid_rewrite (IH θ ρ η H). reflexivity.
Qed.

(* Taking a type substitution inside the type is equivalent to giving
   its variables their substituted interpretations in the environment. *)
Lemma den_type_subst (ρ η : tyenv) (θ : nat -> vty) :
  (forall i v w, den_vty ρ (θ i) v w <-> η i v w) ->
  (forall A v w, den_vty ρ (subst_vty θ A) v w <-> den_vty η A v w) /\
  (forall B m n, den_cty ρ (subst_cty θ B) m n <-> den_cty η B m n).
Proof.
  intro H. destruct den_type_subst_mut as [Hv Hc].
  split; intro T; [exact (Hv T θ ρ η H) | exact (Hc T θ ρ η H)].
Qed.

Lemma den_ctx_shift ρ Γ σ τ (R : VPER) :
  den_Ctx' ρ Γ σ τ ->
  den_Ctx' (scons R ρ) (map (ren_vty S) Γ) σ τ.
Proof.
  intros H i A Hi. rewrite nth_error_map in Hi.
  destruct (nth_error Γ i) as [A'|] eqn:HA; cbn in Hi; inversion Hi; subst A.
  apply den_vty_weaken. exact (H _ _ HA).
Qed.

Lemma den_cty_inst ρ A B m n :
  den_cty (scons (den_vty ρ A) ρ) B m n ->
  den_cty ρ (subst_cty (scons A var_vty) B) m n.
Proof.
  intros H.
  assert (E : forall i v w, den_vty ρ (scons A var_vty i) v w <->
                             scons (den_vty ρ A) ρ i v w).
  { intros [|i] v w; reflexivity. }
  apply (proj2 (den_type_subst _ _ _ E)). exact H.
Qed.
