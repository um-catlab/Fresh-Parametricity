
(* Just a symmetric transitive relation *)
Record PER (D : Type) : Type := {
  related : D -> D -> Prop;
  related_sym : forall x y, related x y -> related y x;
  related_trans : forall x y z, related x y -> related y z -> related x z
}.

Arguments related {D} _ _ _.
Arguments related_sym {D} _ {x y} _.
Arguments related_trans {D} _ {x y z} _ _.
Coercion related : PER >-> Funclass.

Definition rsym {D} (R : PER D) {x y} : R x y -> R y x :=
  related_sym R.

Definition rtrans {D} (R : PER D) {x y z} : R x y -> R y z -> R x z :=
  related_trans R.

(* ---- Constructions on PERs -------------------------------------- *)

(* Exponential: related inputs go to related outputs.
   f ~ f says f is a morphism G → R; f ~ g says two morphisms are equal. *)
Definition Arr {D E} (G : PER D) (R : PER E) : PER (D -> E).
Proof.
  refine {| related := fun f g => forall x y, G x y -> R (f x) (g y) |}.
  - intros f g H x y Hxy. apply (rsym R). exact (H y x (rsym G Hxy)).
  - intros f g h Hfg Hgh x y Hxy.
    exact (rtrans R (Hfg x y Hxy) (Hgh y y (rtrans G (rsym G Hxy) Hxy))).
Defined.

(* Intersection of a family of PERs. *)
Definition All {I X} (P : I -> PER X) : PER X.
Proof.
  refine {| related := fun x y => forall i, P i x y |}.
  - intros x y H i. exact (rsym (P i) (H i)).
  - intros x y z H K i. exact (rtrans (P i) (H i) (K i)).
Defined.

(* Inverse image: x ~ y when their images are related. *)
Definition Pull {X Y} (f : X -> Y) (P : PER Y) : PER X.
Proof.
  refine {| related := fun x y => P (f x) (f y) |}.
  - intros x y H. exact (rsym P H).
  - intros x y z H K. exact (rtrans P H K).
Defined.

(* The domain of a PER: its self-related elements. *)
Definition Dom {X} (P : PER X) : Type := { x : X | P x x }.
