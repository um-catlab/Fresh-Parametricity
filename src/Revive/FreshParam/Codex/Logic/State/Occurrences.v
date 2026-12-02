(* Enumerate the individual occurrences of names, including occurrences in
   thunks and under binders. Repeated uses of a concrete key get different
   positions. An atom map out of the enumerated term therefore assigns a
   possibly different representative to every occurrence. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Pull Require Import Traces.
Import ListNotations.

Fixpoint labelsV v : list nat :=
  match v with
  | var_vl _ | VTru | VFls => []
  | VPair x y | VInj x y => labelsV x ++ labelsV y
  | VThunk m => labelsC m
  | VName p => [p]
  end
with labelsC m : list nat :=
  match m with
  | Force v | Halt v => labelsV v
  | Lam _ m | TLamV m | TAppV m _ | TLamC m | TAppC m _
  | Fix _ m | New _ m => labelsC m
  | App m v => labelsC m ++ labelsV v
  | RecB v m n => labelsV v ++ labelsC m ++ labelsC n
  | RecProd v m => labelsV v ++ labelsC m
  | Err => []
  | RecOSum s v m n => labelsV s ++ labelsV v ++ labelsC m ++ labelsC n
  end.

Fixpoint numberV (i:nat) v : vl :=
  match v with
  | var_vl x => var_vl x | VTru => VTru | VFls => VFls
  | VPair x y => VPair (numberV i x) (numberV (i+length (labelsV x)) y)
  | VInj x y => VInj (numberV i x) (numberV (i+length (labelsV x)) y)
  | VThunk m => VThunk (numberC i m)
  | VName _ => VName i
  end
with numberC (i:nat) m : cm :=
  match m with
  | Force v => Force (numberV i v)
  | Lam A m => Lam A (numberC i m)
  | App m v => App (numberC i m) (numberV (i+length (labelsC m)) v)
  | TLamV m => TLamV (numberC i m)
  | TAppV m A => TAppV (numberC i m) A
  | TLamC m => TLamC (numberC i m)
  | TAppC m B => TAppC (numberC i m) B
  | RecB v m n =>
    let j := i+length (labelsV v) in
    RecB (numberV i v) (numberC j m) (numberC (j+length (labelsC m)) n)
  | RecProd v m => RecProd (numberV i v) (numberC (i+length (labelsV v)) m)
  | Halt v => Halt (numberV i v)
  | Err => Err
  | Fix B m => Fix B (numberC i m)
  | New A m => New A (numberC i m)
  | RecOSum s v m n =>
    let j := i+length (labelsV s) in
    let k := j+length (labelsV v) in
    RecOSum (numberV i s) (numberV j v) (numberC k m) (numberC (k+length (labelsC m)) n)
  end.

Definition enumerate m := numberC 0 m.
Definition enumerateV v := numberV 0 v.
Definition owner m i := nth i (labelsC m) 0.
Definition ownerV v i := nth i (labelsV v) 0.

Lemma labels_map f :
  (forall v, labelsV (atomsV f v)=map f (labelsV v)) /\
  (forall m, labelsC (atomsC f m)=map f (labelsC m)).
Proof. apply atom_ind; cbn; intros; rewrite ?map_app;congruence. Qed.

Lemma number_map f :
  (forall v i, numberV i (atomsV f v)=numberV i v) /\
  (forall m i, numberC i (atomsC f m)=numberC i m).
Proof.
 apply atom_ind;cbn;intros; rewrite ?(proj1 (labels_map f)),?(proj2 (labels_map f)),?map_length;
  f_equal; auto.
Qed.

Lemma labels_number :
  (forall v i, labelsV (numberV i v)=seq i (length (labelsV v))) /\
  (forall m i, labelsC (numberC i m)=seq i (length (labelsC m))).
Proof.
 apply atom_ind;cbn;intros; rewrite ?length_app,?seq_app,?Nat.add_assoc;
  repeat match goal with H:forall i, _=_ |- _ => rewrite H; clear H end; reflexivity.
Qed.

(* The relation records the restriction of a total map to one list interval. *)
Definition agrees (f:nat->nat) i (xs:list nat) :=
  forall j p, nth_error xs j=Some p -> f (i+j)=p.
Lemma agrees_left f i x y : agrees f i (x++y) -> agrees f i x.
Proof.
 intros H j p E;apply H;rewrite nth_error_app1;[exact E|apply nth_error_Some;congruence].
Qed.
Lemma agrees_right f i x y : agrees f i (x++y) -> agrees f (i+length x) y.
Proof.
 intros H j p E. rewrite <-Nat.add_assoc. apply H. rewrite nth_error_app2 by lia.
 replace (length x+j-length x) with j by lia;exact E.
Qed.

Lemma recover f :
 (forall v i, agrees f i (labelsV v) -> atomsV f (numberV i v)=v) /\
 (forall m i, agrees f i (labelsC m) -> atomsC f (numberC i m)=m).
Proof.
 apply atom_ind;cbn;intros;f_equal;eauto 7 using agrees_left, agrees_right.
 match goal with H: agrees f ?i [_] |- _ => specialize (H 0 _ eq_refl);now rewrite Nat.add_0_r in H end.
Qed.
Lemma own xs : agrees (fun i=>nth i xs 0) 0 xs.
Proof. intros j p E. eapply nth_error_nth; eassumption. Qed.
Corollary recoverC m : atomsC (owner m) (enumerate m)=m.
Proof. apply (proj2 (recover _)),own. Qed.
Corollary recoverV v : atomsV (ownerV v) (enumerateV v)=v.
Proof. apply (proj1 (recover _)),own. Qed.

Definition paintC m f := atomsC f (enumerate m).
Definition paintV v f := atomsV f (enumerateV v).

Lemma paintC_owner m : paintC m (owner m)=m.
Proof. apply recoverC. Qed.
Lemma paintV_owner v : paintV v (ownerV v)=v.
Proof. apply recoverV. Qed.
Lemma paintC_map m f g : atomsC g (paintC m f)=paintC m (fun i=>g (f i)).
Proof. apply (proj2 (atoms_compose _ _)). Qed.
Lemma paintV_map v f g : atomsV g (paintV v f)=paintV v (fun i=>g (f i)).
Proof. apply (proj1 (atoms_compose _ _)). Qed.
Lemma labels_paintC m f : labelsC (paintC m f)=map f (seq 0 (length (labelsC m))).
Proof. unfold paintC,enumerate;rewrite (proj2 (labels_map _)),(proj2 labels_number);reflexivity. Qed.
Lemma labels_paintV v f : labelsV (paintV v f)=map f (seq 0 (length (labelsV v))).
Proof. unfold paintV,enumerateV;rewrite (proj1 (labels_map _)),(proj1 labels_number);reflexivity. Qed.
Lemma paintC_length m f : length (labelsC (paintC m f))=length (labelsC m).
Proof. rewrite labels_paintC,map_length,seq_length;reflexivity. Qed.
Lemma paintV_length v f : length (labelsV (paintV v f))=length (labelsV v).
Proof. rewrite labels_paintV,map_length,seq_length;reflexivity. Qed.
Lemma recolorC f m g : paintC (atomsC f m) g=paintC m g.
Proof. unfold paintC,enumerate;rewrite (proj2 (number_map _));reflexivity. Qed.
Lemma recolorV f v g : paintV (atomsV f v) g=paintV v g.
Proof. unfold paintV,enumerateV;rewrite (proj1 (number_map _));reflexivity. Qed.
Lemma recover_shapeC f p m : atomsC f p=m -> paintC m (owner p)=p.
Proof. intros <-; rewrite recolorC;apply paintC_owner. Qed.
Lemma recover_shapeV f v x : atomsV f x=v -> paintV v (ownerV x)=x.
Proof. intros <-;rewrite recolorV;apply paintV_owner. Qed.

Definition same_on (f g:nat->nat) (xs:list nat) := forall i, In i xs -> f i=g i.
Lemma same_on_left {f g x y} : same_on f g (x++y) -> same_on f g x.
Proof. intros H i I;apply H,in_or_app;auto. Qed.
Lemma same_on_right {f g x y} : same_on f g (x++y) -> same_on f g y.
Proof. intros H i I;apply H,in_or_app;auto. Qed.
Lemma atoms_on f g :
 (forall v, same_on f g (labelsV v) -> atomsV f v=atomsV g v) /\
 (forall m, same_on f g (labelsC m) -> atomsC f m=atomsC g m).
Proof.
 apply atom_ind;cbn;intros;f_equal;eauto 7 using same_on_left, same_on_right.
 apply H;cbn;auto.
Qed.
Lemma paintC_ext m f g : (forall j, j<length (labelsC m) -> f j=g j) -> paintC m f=paintC m g.
Proof.
 intro H;apply (proj2 (atoms_on _ _));unfold enumerate;rewrite (proj2 labels_number).
 intros j I;apply H;apply in_seq in I;lia.
Qed.
Lemma paintV_ext v f g : (forall j, j<length (labelsV v) -> f j=g j) -> paintV v f=paintV v g.
Proof.
 intro H;apply (proj1 (atoms_on _ _));unfold enumerateV;rewrite (proj1 labels_number).
 intros j I;apply H;apply in_seq in I;lia.
Qed.
Lemma index_paintC m f j : j<length (labelsC m) -> owner (paintC m f) j=f j.
Proof.
 intro H. unfold owner;rewrite labels_paintC. replace (nth j (map f (seq 0 (length (labelsC m)))) 0)
   with (nth j (map f (seq 0 (length (labelsC m)))) (f 0))
   by (apply nth_indep;rewrite map_length,seq_length;assumption).
 now rewrite map_nth,seq_nth.
Qed.
Lemma index_paintV v f j : j<length (labelsV v) -> ownerV (paintV v f) j=f j.
Proof.
 intro H;unfold ownerV;rewrite labels_paintV. replace (nth j (map f (seq 0 (length (labelsV v)))) 0)
   with (nth j (map f (seq 0 (length (labelsV v)))) (f 0))
   by (apply nth_indep;rewrite map_length,seq_length;assumption).
 now rewrite map_nth,seq_nth.
Qed.
