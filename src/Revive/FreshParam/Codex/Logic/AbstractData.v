(* An abstract-data interface ∀X. D[X] → Obs, where D is a product
   of Booleans and X. Different closed inhabitants may occupy the opaque
   leaves on either side. Only Boolean leaves carry observable information. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate FPLSubst.
From Revive.FreshParam.Codex.Logic Require Import Marked FirstOrder Opaque.
Import ListNotations.

Inductive field := Hidden | Bit | Both (d e : field).
Fixpoint field_ty d A :=
  match d with Hidden => A | Bit => TBool | Both d e => TProd (field_ty d A) (field_ty e A) end.
Definition abstract_sig d := TAllV (TArr (field_ty d (var_vty 0)) TObs).
Definition public_sig d :=
  TAllV (TArr (TCase (var_vty 0)) (TArr (field_ty d (var_vty 0)) TObs)).
Definition inspector d :=
  TLamV (Lam (TCase (var_vty 0)) (Lam (field_ty d (var_vty 0)) (Halt VTru))).

Lemma field_sub d tv tc A : subst_vty tv tc (field_ty d A) = field_ty d (subst_vty tv tc A).
Proof. induction d; cbn; congruence. Qed.
Lemma field_ren d u w A : ren_vty u w (field_ty d A) = field_ty d (ren_vty u w A).
Proof. induction d; cbn; congruence. Qed.
Lemma field_tr d A : trV (field_ty d A) = field_ty d (trV A).
Proof. induction d; cbn; congruence. Qed.
Lemma abstract_tr d : trC (abstract_sig d) = public_sig d.
Proof. unfold abstract_sig, public_sig. cbn. now rewrite field_tr. Qed.
Lemma abstract_ren d u w : ren_cty u w (abstract_sig d) = abstract_sig d.
Proof. unfold abstract_sig. cbn. now rewrite field_ren. Qed.
Lemma inspector_sub d tv tc gm : subst_cm tv tc gm (inspector d) = inspector d.
Proof. unfold inspector. cbn. now rewrite field_sub. Qed.
Lemma inspector_typed Γ S d : FPL ∣ S ∣ Γ ⊢c inspector d : public_sig d.
Proof. repeat constructor. Qed.
Lemma inspector_unique Γ S d B : FPL ∣ S ∣ Γ ⊢c inspector d : B -> B = public_sig d.
Proof.
  unfold inspector, public_sig. intro H; repeat match goal with
  | H : _ ∣ _ ∣ _ ⊢c _ : _ |- _ => inversion H; clear H; subst end. reflexivity.
Qed.

(* A pattern records all inspectable information in a value. Its opaque
   leaves are distinct variables, even when two actual values coincide. *)
Inductive pattern := Wild | Yes | No | Join (p q : pattern).
Fixpoint shape p := match p with Wild => Hidden | Yes | No => Bit | Join p q => Both (shape p) (shape q) end.
Inductive fits : pattern -> vl -> Prop :=
| fits_wild v : fits Wild v
| fits_yes : fits Yes VTru
| fits_no : fits No VFls
| fits_join p q v w : fits p v -> fits q w -> fits (Join p q) (VPair v w).

Lemma field_pattern K P Q S d A x y z :
  FPL ∣ S ∣ [] ⊢v x : field_ty d A -> markV K P Q x y z ->
  exists p, d = shape p /\ fits p y /\ fits p z.
Proof.
  revert x y z. induction d; intros x y z Ht Hr.
  - exists Wild. repeat split; constructor.
  - destruct (canon_bool _ _ _ Ht) as [->| ->]; inversion Hr; subst;
      [exists Yes | exists No]; repeat split; constructor.
  - destruct (canon_prod _ _ _ _ _ Ht) as (u & v & ->).
    inversion Ht; subst. inversion Hr; subst.
    match goal with
    | Hx : markV _ _ _ u _ _, Hy : markV _ _ _ v _ _,
      X : FPL ∣ _ ∣ [] ⊢v u : _, Y : FPL ∣ _ ∣ [] ⊢v v : _ |- _ =>
      destruct (IHd1 _ _ _ X Hx) as (p & -> & Hp & Hp');
      destruct (IHd2 _ _ _ Y Hy) as (q & -> & Hq & Hq');
      exists (Join p q); repeat split; constructor; assumption end.
Qed.

(* Type-directed description of the stages at which a marked computation
   may be demanded. The last stage is the only one whose type is Obs. *)
Inductive demand (d : field) (L R : cm) : cty -> cm -> cm -> Prop :=
| ask_here : demand d L R (public_sig d) L R
| ask_type A : demand d L R (TArr (TCase A) (TArr (field_ty d A) TObs)) (TAppV L A) (TAppV R A)
| ask_case A s t : demand d L R (TArr (field_ty d A) TObs) (App (TAppV L A) s) (App (TAppV R A) t)
| ask_data A s t x y p : d = shape p -> fits p x -> fits p y ->
  demand d L R TObs (App (App (TAppV L A) s) x) (App (App (TAppV R A) t) y).

Lemma inspect_active d P Q m a b :
  active (inspector d) P Q m a b -> forall S B, FPL ∣ S ∣ [] ⊢c m : B ->
  exists tv tc g tv' tc' g', demand d (subst_cm tv tc g P) (subst_cm tv' tc' g' Q) B a b.
Proof.
  induction 1; intros S T Ht.
  - rewrite inspector_sub in Ht. rewrite (inspector_unique _ _ _ _ Ht). repeat eexists. constructor.
  - inversion Ht; subst. match goal with Hm : FPL ∣ _ ∣ [] ⊢c m : _ |- _ =>
      destruct (IHactive _ _ Hm) as (tv & tc & g & tv' & tc' & g' & Hstage) end.
    exists tv, tc, g, tv', tc', g'. inversion Hstage; subst.
    + constructor.
    + match goal with X : FPL ∣ _ ∣ [] ⊢v x : _ |- _ =>
        destruct (field_pattern _ _ _ _ _ _ _ _ _ X H0) as (p & E & Hx & Hy) end.
      eapply ask_data; eassumption.
  - inversion Ht; subst. match goal with Hm : FPL ∣ _ ∣ [] ⊢c m : _ |- _ =>
      destruct (IHactive _ _ Hm) as (tv & tc & g & tv' & tc' & g' & Hstage) end.
    exists tv, tc, g, tv', tc', g'. inversion Hstage; subst.
    unfold vinst; cbn. rewrite field_sub. constructor.
  - inversion Ht; subst. match goal with Hm : FPL ∣ _ ∣ [] ⊢c m : _ |- _ =>
      destruct (IHactive _ _ Hm) as (tv & tc & g & tv' & tc' & g' & Hstage) end.
    inversion Hstage.
Qed.

Theorem abstract_context Γ d P Q :
  FPL ∣ [] ∣ Γ ⊢c P : public_sig d -> FPL ∣ [] ∣ Γ ⊢c Q : public_sig d ->
  (forall tv tc g tv' tc' g' A s t x y p, d = shape p -> fits p x -> fits p y ->
    forall S o,
      ground_outcome S (App (App (TAppV (subst_cm tv tc g P) A) s) x) o <->
      ground_outcome S (App (App (TAppV (subst_cm tv' tc' g' Q) A) t) y) o) ->
  Γ ⊢FPL P ≅ Q : public_sig d.
Proof.
  intros HP HQ H. split; [exact HP | split; [exact HQ |]]. intros C HC.
  assert (Ho : forall o, ground_outcome [] (cplug C P) o <-> ground_outcome [] (cplug C Q) o).
  { intro o. split.
    all: eapply (context_match (inspector d)); [ | apply inspector_typed | exact HC];
      intros S m a b obs Ha Ht Hat;
      destruct (inspect_active _ _ _ _ _ _ Ha _ _ Ht) as (tv & tc & g & tv' & tc' & g' & Hd);
      inversion Hd; subst.
    - eapply (proj1 (H tv tc g tv' tc' g' A s t x y p eq_refl H1 H2 S obs)); exact Hat.
    - eapply (proj2 (H tv' tc' g' tv tc g A t s y x p eq_refl H2 H1 S obs)); exact Hat. }
  split; [intro v; apply (Ho (Some v)) | apply (Ho None)].
Qed.

Print Assumptions abstract_context.
