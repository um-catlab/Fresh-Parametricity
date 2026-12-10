Require Import core unscoped Syntax Untyped.

Fixpoint erase_vl (V : vl) : uvl :=
  match V with
  | var_vl x => var_uvl x
  | VUnit => UUnit
  | VPair V W => UPair (erase_vl V) (erase_vl W)
  | VThunk M => UThunk (erase_cm M)
  | VInl V => UInl (erase_vl V)
  | VInr V => UInr (erase_vl V)
  end
with erase_cm (M : cm) : ucm :=
  match M with
  | Force V => UForce (erase_vl V)
  | Lam _ N => ULam (erase_cm N)
  | App N V => UApp (erase_cm N) (erase_vl V)
  | TLamV N => erase_cm N
  | TAppV N _ => erase_cm N
  | Ret V => URet (erase_vl V)
  | Bind N K => UBind (erase_cm N) (erase_cm K)
  | RecProd V N => URecProd (erase_vl V) (erase_cm N)
  | Case V M N => UCase (erase_vl V) (erase_cm M) (erase_cm N)
  end.

(* ---- Erasure commutes with renaming and substitution ------------- *)

Scheme vl_mut := Induction for vl Sort Prop
with   cm_mut := Induction for cm Sort Prop.
Combined Scheme tm_mut from vl_mut, cm_mut.

(* Type renamings disappear; value renamings pass through. *)
Lemma erase_ren :
  (forall V ξt ξv, erase_vl (ren_vl ξt ξv V) = ren_uvl ξv (erase_vl V)) /\
  (forall M ξt ξv, erase_cm (ren_cm ξt ξv M) = ren_ucm ξv (erase_cm M)).
Proof.
  apply tm_mut; intros; cbn;
    repeat match goal with H : forall _ _, _ = _ |- _ => rewrite H end;
    reflexivity.
Qed.

(* Lifting under a value binder commutes with erasure. *)
Lemma erase_up_vl (τ : nat -> vl) (σ : nat -> uvl) :
  (forall i, erase_vl (τ i) = σ i) ->
  forall i, erase_vl (up_vl_vl τ i) = up_uvl_uvl σ i.
Proof.
  intros H [|i]; unfold up_vl_vl, up_uvl_uvl, funcomp; cbn.
  - reflexivity.
  - rewrite (proj1 erase_ren), H. reflexivity.
Qed.

(* Lifting under a type binder leaves the erased values unchanged. *)
Lemma erase_up_vty (τ : nat -> vl) (σ : nat -> uvl) :
  (forall i, erase_vl (τ i) = σ i) ->
  forall i, erase_vl (up_vty_vl τ i) = σ i.
Proof.
  intros H i; unfold up_vty_vl, funcomp.
  rewrite (proj1 erase_ren), H. apply rinstId'_uvl.
Qed.

(* Type substitutions disappear; value substitutions pass through. *)
Lemma erase_subst :
  (forall V θ τ σ, (forall i, erase_vl (τ i) = σ i) ->
     erase_vl (subst_vl θ τ V) = subst_uvl σ (erase_vl V)) /\
  (forall M θ τ σ, (forall i, erase_vl (τ i) = σ i) ->
     erase_cm (subst_cm θ τ M) = subst_ucm σ (erase_cm M)).
Proof.
  apply tm_mut; intros; cbn; try (f_equal; eauto using erase_up_vl, erase_up_vty).
Qed.
