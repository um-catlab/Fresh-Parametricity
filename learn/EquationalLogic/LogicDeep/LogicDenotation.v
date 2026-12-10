From Stdlib Require Import List Eqdep_dec.
Require Import core unscoped Syntax.
From Language Require Import Scoping.
From Model Require Import PER Types Trackers SemSubst.
From LogicDeep Require Import LogicTyping.
Import ListNotations.

(* The denotation of the logic in the PER model.

   A logical type denotes a Rocq type, and a well-typed logical term
   denotes an element of it, given three environments:

     ρ : tyenv        a PER for each type variable
     γ : ClosingSub   a closed value for each value variable
     δ : lenv Δ       a meaning for each logical variable

   A proposition denotes a Rocq Prop. Equality V =_A W means that the
   erasures of V and W, closed by γ, are related by the PER [[A]]ρ.

   The denotation is defined by recursion on the typing derivation
   (Decisions.md D6, option 1). *)

(* ---- Carriers ------------------------------------------------------ *)

(* Value types do not matter: a predicate on A is a function on closed
   values, whatever A is. So a carrier depends only on the sort of τ, its
   shape with value types erased. Renaming or substituting types in τ does
   not change its sort, so carriers of τ and of τ[σ] are related by a cast
   along an equation between sorts. Sorts have decidable equality, so any
   two casts between the same sorts agree (UIP), with no axioms. *)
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
  | KArrV k => ClosedVal -> carrierK k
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

Lemma kcast_arrL {a1 b1 a2 b2} (E : KArrL a1 b1 = KArrL a2 b2)
    (Ea : a2 = a1) (Eb : b1 = b2) f x :
  kcast E f x = kcast Eb (f (kcast Ea x)).
Proof. destruct Ea, Eb. rewrite !kcast_id. reflexivity. Qed.

Lemma skof_ren ξ τ : skof (ren_lty ξ τ) = skof τ.
Proof. induction τ; cbn; congruence. Qed.

Lemma skof_subst σ τ : skof (subst_lty σ τ) = skof τ.
Proof. induction τ; cbn; congruence. Qed.

(* Respect: two meanings of τ are equal. A proposition respects equality
   up to ↔; a function sends related arguments to related results. *)
Fixpoint lper (τ : lty) (ρ : tyenv) : carrier τ -> carrier τ -> Prop :=
  match τ return carrier τ -> carrier τ -> Prop with
  | LProp => fun P Q => P <-> Q
  | LArrV A τ => fun f g => forall v w, den_vty ρ A v w -> lper τ ρ (f v) (g w)
  | LArrL τ σ => fun f g => forall x y, lper τ ρ x y -> lper σ ρ (f x) (g y)
  end.

(* lper is a PER: symmetric and transitive, by induction on τ. The arrow
   cases are the argument for Arr in PER.v. Reflexivity fails in general:
   lper τ ρ x x says x respects equality. *)
Lemma lper_sym_trans τ ρ :
  (forall x y, lper τ ρ x y -> lper τ ρ y x) /\
  (forall x y z, lper τ ρ x y -> lper τ ρ y z -> lper τ ρ x z).
Proof.
  induction τ as [| A τ IH | τ IHτ σ IHσ]; cbn [lper].
  - split.
    + intros P Q H. symmetry. exact H.
    + intros P Q R H K. etransitivity; [exact H | exact K].
  - split.
    + intros f g H v w Hvw. apply (proj1 IH). exact (H w v (rsym _ Hvw)).
    + intros f g h H K v w Hvw. apply (proj2 IH (f v) (g w) (h w)).
      * exact (H v w Hvw).
      * exact (K w w (rtrans _ (rsym _ Hvw) Hvw)).
  - split.
    + intros f g H x y Hxy. apply (proj1 IHσ). exact (H y x (proj1 IHτ x y Hxy)).
    + intros f g h H K x y Hxy. apply (proj2 IHσ (f x) (g y) (h y)).
      * exact (H x y Hxy).
      * exact (K y y (proj2 IHτ y x y (proj1 IHτ x y Hxy) Hxy)).
Qed.

Definition lPER (τ : lty) (ρ : tyenv) : PER (carrier τ) :=
  Build_PER (carrier τ) (lper τ ρ) (proj1 (lper_sym_trans τ ρ)) (proj2 (lper_sym_trans τ ρ)).

(* ---- Respect under renaming of types ------------------------------ *)

(* Renaming the types in τ by ξ, with ρ' (ξ i) and ρ i the same PER,
   changes neither the carrier (up to a cast) nor respect. *)
Lemma lper_ren τ ξ (ρ ρ' : tyenv) :
  (forall i v w, ρ' (ξ i) v w <-> ρ i v w) ->
  forall (E : skof (ren_lty ξ τ) = skof τ) x y,
    lper (ren_lty ξ τ) ρ' x y <-> lper τ ρ (kcast E x) (kcast E y).
Proof.
  intro Hρ. induction τ as [| A τ IH | τ IHτ σ IHσ]; intros E x y.
  - cbn in *. rewrite !kcast_id. reflexivity.
  - cbn [ren_lty lper]. split; intros H v w Hvw.
    + rewrite !(kcast_arrV E (skof_ren ξ τ)). apply (proj1 (IH _ _ _)). apply H.
      apply (proj2 (proj1 den_type_ren A ξ ρ' ρ Hρ v w)). exact Hvw.
    + apply (proj2 (IH (skof_ren ξ τ) _ _)). rewrite <- !(kcast_arrV E (skof_ren ξ τ)).
      apply H. apply (proj1 (proj1 den_type_ren A ξ ρ' ρ Hρ v w)). exact Hvw.
  - cbn [ren_lty lper]. split; intros H a b Hab.
    + rewrite !(kcast_arrL E (eq_sym (skof_ren ξ τ)) (skof_ren ξ σ)).
      apply (proj1 (IHσ _ _ _)). apply H. apply (proj2 (IHτ (skof_ren ξ τ) _ _)).
      rewrite !(kcast_comp _ _ eq_refl). exact Hab.
    + pose proof (H (kcast (skof_ren ξ τ) a) (kcast (skof_ren ξ τ) b)) as K.
      rewrite !(kcast_arrL E (eq_sym (skof_ren ξ τ)) (skof_ren ξ σ)) in K.
      rewrite !(kcast_comp _ _ eq_refl) in K. cbn in K.
      apply (proj2 (IHσ (skof_ren ξ σ) _ _)). apply K.
      apply (proj1 (IHτ _ _ _)). exact Hab.
Qed.

(* ---- Logical environments ----------------------------------------- *)

(* A meaning for each logical variable in Δ, innermost first. *)
Fixpoint lenv (Δ : list lty) : Type :=
  match Δ with
  | [] => unit
  | τ :: Δ => (carrier τ * lenv Δ)%type
  end.

Lemma nth_error_nil_some (n : nat) (τ : lty) : nth_error (@nil lty) n = Some τ -> False.
Proof. rewrite nth_error_nil. discriminate. Qed.

Lemma some_inj {A} {x y : A} : Some x = Some y -> x = y.
Proof. intro H. injection H. exact (fun e => e). Qed.

Fixpoint lookup (Δ : list lty) : lenv Δ -> forall n τ, nth_error Δ n = Some τ -> carrier τ :=
  match Δ return lenv Δ -> forall n τ, nth_error Δ n = Some τ -> carrier τ with
  | [] => fun _ n τ H => False_rect _ (nth_error_nil_some n τ H)
  | τ0 :: Δ => fun δ n =>
      match n return forall τ, nth_error (τ0 :: Δ) n = Some τ -> carrier τ with
      | 0 => fun τ H => eq_rect τ0 carrier (fst δ) τ (some_inj H)
      | S n => fun τ H => lookup Δ (snd δ) n τ H
      end
  end.

(* Under a type binder, Δ is shifted (L_AllT). *)
Fixpoint lenv_shift (Δ : list lty) : lenv Δ -> lenv (map (ren_lty S) Δ) :=
  match Δ return lenv Δ -> lenv (map (ren_lty S) Δ) with
  | [] => fun u => u
  | τ :: Δ => fun δ => (kcast (eq_sym (skof_ren S τ)) (fst δ), lenv_shift Δ (snd δ))
  end.

(* ---- The denotation ----------------------------------------------- *)

Fixpoint den {Γ Δ e τ} (H : Γ ; Δ ⊢l e : τ) : tyenv -> ClosingSub -> lenv Δ -> carrier τ :=
  match H in (ltyped _ Δ _ τ) return tyenv -> ClosingSub -> lenv Δ -> carrier τ with
  | L_Var _ Δ n τ Hn => fun ρ γ δ => lookup Δ δ n τ Hn
  | L_LamV _ _ _ _ _ He => fun ρ γ δ v => den He ρ (scons v γ) δ
  | L_AppV _ _ _ V _ _ He _ => fun ρ γ δ => den He ρ γ δ (eraseCl_vl V γ)
  | L_LamL _ _ _ _ _ He => fun ρ γ δ x => den He ρ γ (x, δ)
  | L_AppL _ _ _ _ _ _ He He' => fun ρ γ δ => den He ρ γ δ (den He' ρ γ δ)
  | L_Eq _ _ A V W _ _ => fun ρ γ δ => den_vty ρ A (eraseCl_vl V γ) (eraseCl_vl W γ)
  | L_Imp _ _ _ _ Hφ Hψ => fun ρ γ δ => den Hφ ρ γ δ -> den Hψ ρ γ δ
  | L_AllV _ _ A _ Hφ => fun ρ γ δ =>
      forall v, den_vty ρ A v v -> den Hφ ρ (scons v γ) δ
  | L_AllL _ _ τ _ Hφ => fun ρ γ δ =>
      forall x : carrier τ, lper τ ρ x x -> den Hφ ρ γ (x, δ)
  | L_AllT _ Δ _ Hφ => fun ρ γ δ =>
      forall P : VPER, den Hφ (scons P ρ) γ (lenv_shift Δ δ)
  end.

(* ---- Example ------------------------------------------------------- *)

(* ∀x:A. x =_A x denotes: every value in the PER [[A]]ρ is related to
   itself. *)
Lemma den_all_refl Γ Δ A (HV : A :: Γ ⊢v var_vl 0 : A) ρ γ δ :
  den (L_AllV Γ Δ A _ (L_Eq (A :: Γ) Δ A _ _ HV HV)) ρ γ δ
  <-> (forall v, den_vty ρ A v v -> den_vty ρ A v v).
Proof.
  cbn [den]. setoid_rewrite eraseCl_vl_var. reflexivity.
Qed.
