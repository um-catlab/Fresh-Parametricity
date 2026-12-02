(* Domain-relative biorthogonality on unbounded FPL observations. Each test
   runs at a concrete heap. The left reflexive test and the mixed test share
   a complete middle configuration, so saturation uses ordinary transitivity
   of observation equality. Type application frames include the allocation in
   the actual PL translation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
Import ListNotations.

Inductive frame :=
| argument (v : vl)
| value_instance (A : vty)
| comp_instance (B : cty)
| fresh_instance (A : vty).

Definition perform k M :=
  match k with
  | argument v => App M v
  | value_instance A => TAppV M A
  | comp_instance B => TAppC M B
  | fresh_instance A => New A (App (TAppV (ren_cm id id shift M) A) (var_vl 0))
  end.
Definition stack := list frame.
Fixpoint execute (s : stack) M :=
  match s with [] => M | k :: t => execute t (perform k M) end.
Definition fixes (L : list vty) (f : nat -> nat) := forall i, i < length L -> f i = i.
Definition supported_v L v := forall f, fixes L f -> atomsV f v = v.
Definition supported_c L m := forall f, fixes L f -> atomsC f m = m.
Definition supported_frame L k := match k with argument v => supported_v L v | _ => True end.
Definition supported_stack L := Forall (supported_frame L).
Definition relation (X : Type) := X -> X -> Prop.
Definition equivalent {X} (P Q : relation X) := forall x y, P x y <-> Q x y.
Definition rev {X} (P : relation X) : relation X := fun x y => P y x.
Definition symmetric {X} (P : relation X) := forall x y, P x y -> P y x.
Definition transitive {X} (P : relation X) := forall x y z, P x y -> P y z -> P x z.
Definition saturated {X} (P Q R : relation X) :=
  (forall x y z, P x y -> R y z -> R x z) /\ (forall x y z, R x y -> Q y z -> R x z).

Definition observe L K M N := agree_observations L M K N.
Lemma obs_refl L M : observe L L M M.
Proof. intro o; reflexivity. Qed.
Lemma obs_sym L K M N : observe L K M N -> observe K L N M.
Proof. intros H o; symmetry; apply H. Qed.
Lemma obs_trans L K J M N P : observe L K M N -> observe K J N P -> observe L J M P.
Proof. intros H F o. rewrite (H o). apply F. Qed.

Definition dual {X Y} (judges : X -> Y -> observed -> Prop) (judges' : X -> Y -> observed -> Prop)
  (R : relation X) : relation Y :=
  fun s t => forall m n, R m n -> forall o, judges m s o <-> judges' n t o.
Definition probe L (m : cm) (s : stack) o := reaches L (execute s m) o.
Definition perp L K := dual (probe L) (probe K).
Definition TT L K (R : relation cm) : relation cm :=
  fun m n => forall s t, supported_stack L s -> supported_stack K t -> perp L K R s t ->
                 observe L K (execute s m) (execute t n).
Definition stable L K (P Q R : relation cm) (s t : stack) :=
  perp L L P s s /\ perp K K Q t t /\ perp L K R s t.
Definition relative L K (P Q R : relation cm) : relation cm :=
  fun m n => forall s t, supported_stack L s -> supported_stack K t -> stable L K P Q R s t ->
                 observe L K (execute s m) (execute t n).
Definition closed L K P Q R := forall m n,
  P m m -> Q n n -> relative L K P Q R m n -> R m n.

Lemma double_incl L K R m n : R m n -> TT L K R m n.
Proof. intros H s t Ls Kt Hst. exact (Hst m n H). Qed.
Lemma relative_incl L K P Q R m n : R m n -> relative L K P Q R m n.
Proof. intros H s t Ls Kt [_ [_ Hst]]. exact (Hst m n H). Qed.
Lemma double_idempotent L K R m n : TT L K (TT L K R) m n -> TT L K R m n.
Proof. intros H s t Ls Kt Hst. apply H; try assumption. intros x y Hxy. apply Hxy; assumption. Qed.
Lemma relative_idempotent L K P Q R m n :
  relative L K P Q (relative L K P Q R) m n -> relative L K P Q R m n.
Proof.
  intros H s t Ls Kt [Hsl [Htr Hst]]. apply H; try assumption. split; [exact Hsl | split; [exact Htr |]].
  intros x y Hxy. apply Hxy; try assumption. exact (conj Hsl (conj Htr Hst)).
Qed.
Lemma relative_saturation L K P Q R : saturated P Q (relative L K P Q R).
Proof.
  split; intros p q r Hp Hq s t Ls Kt Hst o; destruct Hst as [Hl [Hr Hst]].
  - transitivity (probe L q s o); [apply Hl,Hp|]. apply Hq; try assumption. exact (conj Hl (conj Hr Hst)).
  - transitivity (probe K q t o); [apply Hp; try assumption | apply Hr,Hq].
    exact (conj Hl (conj Hr Hst)).
Qed.
Lemma double_sym L S : symmetric S -> symmetric (TT L L S).
Proof.
  intros Hsym m n Hmn s t Ls Kt Hst o. symmetry; apply Hmn; try assumption.
  intros x y Hxy p. symmetry. apply Hst,Hsym,Hxy.
Qed.
Lemma double_trans L S : symmetric S -> transitive S -> transitive (TT L L S).
Proof.
  intros Hsym Htr m n p Hmn Hnp s t Ls Kt Hst o.
  transitivity (probe L n t o); [apply Hmn; assumption|]. apply Hnp; try assumption.
  intros x y Hxy b. transitivity (probe L y s b); [symmetry; apply Hst,Hsym,Hxy|].
  apply Hst. eapply Htr; [apply Hsym,Hxy | apply Hxy].
Qed.

(* A skeleton is a single strict elimination with possibly different values,
   types or fresh names on the two sides. *)
Lemma prepend_closed L K P Q R a b :
  supported_frame L a -> supported_frame K b -> closed L K P Q R ->
  closed L K (fun m n => P (perform a m) (perform a n))
             (fun m n => Q (perform b m) (perform b n))
             (fun m n => R (perform a m) (perform b n)).
Proof.
  intros Ha Hb H m n Hm Hn HM. apply H; try assumption.
  intros s t Ls Kt [Hsl [Htr Hst]]. apply (HM (a :: s) (b :: t)); [constructor; assumption|constructor; assumption|]. split; [|split]; intros f g Hfg; cbn;
      first [apply Hsl,Hfg | apply Htr,Hfg | apply Hst,Hfg].
Qed.

(* A locus fixes the unary worlds in which equality is tested on either
   side. The binary world may carry further invariants assigned to names. *)
Record geometry := Geometry {
  unary : Type;
  binary : Type;
  origin : binary -> unary;
  destination : binary -> unary;
  identity : unary -> binary;
  reverse : binary -> binary;
  heap : unary -> list vty;
  id_src : forall u, origin (identity u) = u;
  id_dst : forall u, destination (identity u) = u;
  rev_src : forall w, origin (reverse w) = destination w;
  rev_dst : forall w, destination (reverse w) = origin w;
  rev_id : forall u, reverse (identity u) = identity u;
  rev_rev : forall w, reverse (reverse w) = w
}.

Definition pairs_of_heaps : geometry.
Proof.
  refine (Geometry (list vty) (list vty * list vty) fst snd
     (fun l => (l,l)) (fun w => (snd w, fst w)) id _ _ _ _ _ _); intros; try reflexivity.
  destruct w; reflexivity.
Defined.

Print Assumptions relative_saturation.

Lemma relative_reversed L K P Q R m n :
  relative K L Q P (rev R) n m -> relative L K P Q R m n.
Proof.
  intros H s t Ls Kt [HP [HQ HR]] o. symmetry; apply H; try assumption. split; [exact HQ | split; [exact HP |]].
  intros a b Hab p. symmetry; apply HR,Hab.
Qed.
Lemma close_converse L K P Q R : closed L K P Q R -> closed K L Q P (rev R).
Proof.
  intros H n m HQ HP HR. apply H; try assumption. apply relative_reversed, HR.
Qed.
Lemma stable_perp_left L P s t : symmetric P -> transitive P ->
  perp L L P s t -> perp L L P s s.
Proof.
  intros Hs Htr H x y Hxy o. transitivity (probe L y t o); [apply H,Hxy|symmetry; apply H].
  eapply Htr; [apply Hs,Hxy|exact Hxy].
Qed.
Lemma relative_identity L P : symmetric P -> transitive P ->
  forall m n, relative L L P P P m n -> TT L L P m n.
Proof.
  intros Hs Ht m n HR s t Ls Kt Hst. apply HR; try assumption. split; [eapply stable_perp_left; eassumption |].
  split; [|exact Hst]. eapply (stable_perp_left _ _ _ s); [exact Hs | exact Ht |].
  intros a b Hab o; symmetry; apply Hst,Hs,Hab.
Qed.

Lemma double_frame L K P Q a b :
  supported_frame L a -> supported_frame K b ->
  (forall m n, P m n -> Q (perform a m) (perform b n)) ->
  forall m n, TT L K P m n -> TT L K Q (perform a m) (perform b n).
Proof.
  intros Ha Hb Hf m n Hm s t Hs Ht Hst. apply (Hm (a::s) (b::t)).
  - constructor; assumption.
  - constructor; assumption.
  - intros x y Hxy. exact (Hst _ _ (Hf _ _ Hxy)).
Qed.
Lemma relative_frame L K P Q R P' Q' R' a b :
  supported_frame L a -> supported_frame K b ->
  (forall m n, P m n -> P' (perform a m) (perform a n)) ->
  (forall m n, Q m n -> Q' (perform b m) (perform b n)) ->
  (forall m n, R m n -> R' (perform a m) (perform b n)) ->
  forall m n, relative L K P Q R m n -> relative L K P' Q' R' (perform a m) (perform b n).
Proof.
  intros Ha Hb Hl Hr Hf m n Hm s t Hs Ht [Hsl [Htr Hst]]. apply (Hm (a::s) (b::t)).
  - constructor; assumption.
  - constructor; assumption.
  - split; [|split]; intros x y Hxy;
      first [exact (Hsl _ _ (Hl _ _ Hxy)) | exact (Htr _ _ (Hr _ _ Hxy)) | exact (Hst _ _ (Hf _ _ Hxy))].
Qed.
Lemma double_relative L K R m n : TT L K R m n -> forall P Q, relative L K P Q R m n.
Proof. intros HM P Q s t Hs Ht [_ [_ Hst]]. apply HM; assumption. Qed.
