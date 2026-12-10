From Stdlib Require Import Morphisms.
Require Import core unscoped UCBPV.

Definition sub1 (v : uvl) := subst_ucm (scons v var_uvl).
Definition sub2 (v w : uvl) := subst_ucm (scons w (scons v var_uvl)).

(* A parallel step can contract beta redexes both at the root and inside
   their arguments. The congruence rules let a step leave the root alone. *)
Inductive par_v : uvl -> uvl -> Prop :=
| pv_var i : par_v (var_uvl i) (var_uvl i)
| pv_unit : par_v UUnit UUnit
| pv_pair a a' b b' :
    par_v a a' -> par_v b b' -> par_v (UPair a b) (UPair a' b')
| pv_thunk m n :
    par_c m n -> par_v (UThunk m) (UThunk n)
| pv_inl a a' :
    par_v a a' -> par_v (UInl a) (UInl a')
| pv_inr a a' :
    par_v a a' -> par_v (UInr a) (UInr a')
with par_c : ucm -> ucm -> Prop :=
| pc_force v w :
    par_v v w -> par_c (UForce v) (UForce w)
| pc_lam m n :
    par_c m n -> par_c (ULam m) (ULam n)
| pc_app m m' v v' :
    par_c m m' -> par_v v v' -> par_c (UApp m v) (UApp m' v')
| pc_ret v w :
    par_v v w -> par_c (URet v) (URet w)
| pc_bind m m' n n' :
    par_c m m' -> par_c n n' -> par_c (UBind m n) (UBind m' n')
| pc_split v v' m m' :
    par_v v v' -> par_c m m' -> par_c (URecProd v m) (URecProd v' m')
| pc_case v v' m m' n n' :
    par_v v v' -> par_c m m' -> par_c n n' -> par_c (UCase v m n) (UCase v' m' n')
| pc_beta_force m n :
    par_c m n -> par_c (UForce (UThunk m)) n
| pc_beta_app m n v w :
    par_c m n -> par_v v w -> par_c (UApp (ULam m) v) (sub1 w n)
| pc_beta_bind m n v w :
    par_v v w -> par_c m n -> par_c (UBind (URet v) m) (sub1 w n)
| pc_beta_split v v' w w' m n :
    par_v v v' -> par_v w w' -> par_c m n ->
    par_c (URecProd (UPair v w) m) (sub2 v' w' n)
| pc_beta_inl v w m m' n :
    par_v v w -> par_c m m' -> par_c (UCase (UInl v) m n) (sub1 w m')
| pc_beta_inr v w m n n' :
    par_v v w -> par_c n n' -> par_c (UCase (UInr v) m n) (sub1 w n').

(* Conversion is a finite chain of equations, with each parallel step
   available in both directions. *)
Inductive conv {X} (R : X -> X -> Prop) : X -> X -> Prop :=
| cv_step x y : R x y -> conv R x y
| cv_refl x : conv R x x
| cv_sym x y : conv R x y -> conv R y x
| cv_trans x y z : conv R x y -> conv R y z -> conv R x z.

Arguments cv_step {X R x y} _.
Arguments cv_refl {X R x}.
Arguments cv_sym {X R x y} _.
Arguments cv_trans {X R x y z} _ _.

Definition value_eq := conv par_v.
Definition comp_eq := conv par_c.

Scheme pv_ind' := Induction for par_v Sort Prop
  with pc_ind' := Induction for par_c Sort Prop.
Combined Scheme par_ind from pv_ind', pc_ind'.

Scheme uv_ind' := Induction for uvl Sort Prop
  with uc_ind' := Induction for ucm Sort Prop.
Combined Scheme term_ind from uv_ind', uc_ind'.

Lemma par_refl :
  (forall v, par_v v v) /\ (forall m, par_c m m).
Proof. apply term_ind; intros; constructor; auto. Qed.

(* Reducing a body and its arguments in parallel commutes with
   instantiation. Splitting a pair substitutes its second component at 0. *)
Lemma ren_sub1 r v m :
  ren_ucm r (sub1 v m) = sub1 (ren_uvl r v) (ren_ucm (upRen_uvl_uvl r) m).
Proof.
  unfold sub1. rewrite substRen_ucm, renSubst_ucm.
  apply ext_ucm. intros [|i]; reflexivity.
Qed.

Lemma ren_sub2 r v w m :
  ren_ucm r (sub2 v w m) =
  sub2 (ren_uvl r v) (ren_uvl r w) (ren_ucm (upRen_uvl_uvl (upRen_uvl_uvl r)) m).
Proof.
  unfold sub2. rewrite substRen_ucm, renSubst_ucm.
  apply ext_ucm. intros [|[|i]]; reflexivity.
Qed.

Lemma par_ren :
  (forall v w, par_v v w -> forall r, par_v (ren_uvl r v) (ren_uvl r w)) /\
  (forall m n, par_c m n -> forall r, par_c (ren_ucm r m) (ren_ucm r n)).
Proof.
  apply par_ind; cbn; intros; rewrite ?ren_sub1, ?ren_sub2; constructor; auto.
Qed.

Lemma sub_sub1 s v m :
  subst_ucm s (sub1 v m) = sub1 (subst_uvl s v) (subst_ucm (up_uvl_uvl s) m).
Proof.
  unfold sub1. rewrite !substSubst_ucm. apply ext_ucm.
  intros [|i]; unfold funcomp, up_uvl_uvl; cbn.
  - reflexivity.
  - unfold funcomp. rewrite renSubst_uvl. symmetry. apply idSubst_uvl. reflexivity.
Qed.

Lemma sub_sub2 s v w m :
  subst_ucm s (sub2 v w m) =
  sub2 (subst_uvl s v) (subst_uvl s w) (subst_ucm (up_uvl_uvl (up_uvl_uvl s)) m).
Proof.
  unfold sub2. rewrite !substSubst_ucm. apply ext_ucm.
  intros [|[|i]]; unfold funcomp, up_uvl_uvl; cbn.
  - reflexivity.
  - reflexivity.
  - unfold funcomp. rewrite !renSubst_uvl. symmetry. apply idSubst_uvl. reflexivity.
Qed.

Lemma par_up s t :
  (forall i, par_v (s i) (t i)) ->
  forall i, par_v (up_uvl_uvl s i) (up_uvl_uvl t i).
Proof.
  intros Hst [|i]; cbn.
  - constructor.
  - apply (proj1 par_ren), Hst.
Qed.

Lemma par_subst :
  (forall v w, par_v v w -> forall s t, (forall i, par_v (s i) (t i)) ->
     par_v (subst_uvl s v) (subst_uvl t w)) /\
  (forall m n, par_c m n -> forall s t, (forall i, par_v (s i) (t i)) ->
     par_c (subst_ucm s m) (subst_ucm t n)).
Proof.
  apply par_ind; cbn; intros; rewrite ?sub_sub1, ?sub_sub2;
    try constructor; auto using par_up.
Qed.

Lemma par_sub1 v w m n :
  par_v v w -> par_c m n -> par_c (sub1 v m) (sub1 w n).
Proof.
  intros Hvw Hmn. apply (proj2 par_subst).
  - exact Hmn.
  - intros [|i]; [exact Hvw | constructor].
Qed.

Lemma par_sub2 v v' w w' m n :
  par_v v v' -> par_v w w' -> par_c m n -> par_c (sub2 v w m) (sub2 v' w' n).
Proof.
  intros Hv Hw Hmn. apply (proj2 par_subst).
  - exact Hmn.
  - intros [|[|i]]; [exact Hw | exact Hv | constructor].
Qed.

(* The complete development contracts every redex present in the input.
   Every parallel reduct takes one further parallel step to this same term. *)
Fixpoint dv (v : uvl) : uvl :=
  match v with
  | var_uvl i => var_uvl i
  | UUnit => UUnit
  | UPair a b => UPair (dv a) (dv b)
  | UThunk m => UThunk (dc m)
  | UInl a => UInl (dv a)
  | UInr a => UInr (dv a)
  end
with dc (m : ucm) : ucm :=
  match m with
  | UForce v =>
      match v with
      | UThunk n => dc n
      | _ => UForce (dv v)
      end
  | ULam n => ULam (dc n)
  | UApp n v =>
      match n with
      | ULam body => sub1 (dv v) (dc body)
      | _ => UApp (dc n) (dv v)
      end
  | URet v => URet (dv v)
  | UBind n body =>
      match n with
      | URet v => sub1 (dv v) (dc body)
      | _ => UBind (dc n) (dc body)
      end
  | URecProd v body =>
      match v with
      | UPair a b => sub2 (dv a) (dv b) (dc body)
      | _ => URecProd (dv v) (dc body)
      end
  | UCase v m n =>
      match v with
      | UInl a => sub1 (dv a) (dc m)
      | UInr a => sub1 (dv a) (dc n)
      | _ => UCase (dv v) (dc m) (dc n)
      end
  end.

Lemma triangle :
  (forall v w, par_v v w -> par_v w (dv v)) /\
  (forall m n, par_c m n -> par_c n (dc m)).
Proof.
  apply par_ind; cbn; intros; try solve [constructor; assumption || constructor].
  - destruct v; try solve [apply pc_force; assumption].
    inversion p; subst. inversion H; subst. apply pc_beta_force; assumption.
  - destruct m; try solve [apply pc_app; assumption].
    inversion p; subst. inversion H; subst. apply pc_beta_app; assumption.
  - destruct m; try solve [apply pc_bind; assumption].
    inversion p; subst. inversion H; subst. apply pc_beta_bind; assumption.
  - destruct v; try solve [apply pc_split; assumption].
    inversion p; subst. inversion H; subst. apply pc_beta_split; assumption.
  - destruct v; try solve [apply pc_case; assumption].
    + inversion p; subst. inversion H; subst. apply pc_beta_inl; assumption.
    + inversion p; subst. inversion H; subst. apply pc_beta_inr; assumption.
  - assumption.
  - apply par_sub1; assumption.
  - apply par_sub1; assumption.
  - apply par_sub2; assumption.
  - apply par_sub1; assumption.
  - apply par_sub1; assumption.
Qed.

(* Confluence turns a zigzag between two terms into two forward paths
   to a common reduct. *)
Inductive star {X} (R : X -> X -> Prop) (x : X) : X -> Prop :=
| star_id : star R x x
| star_cons y z : R x y -> star R y z -> star R x z.

Arguments star_id {X R x}.
Arguments star_cons {X R x y z} _ _.

Definition join {X} (R : X -> X -> Prop) (x y : X) :=
  exists z, star R x z /\ star R y z.

Section ChurchRosser.
  Context {X} (R : X -> X -> Prop).
  Hypothesis diamond :
    forall x y z, R x y -> R x z -> exists w, R y w /\ R z w.

  Lemma strip x y z :
    star R x y -> R x z -> exists w, R y w /\ star R z w.
  Proof.
    intros Hxy. revert z. induction Hxy as [x|x y z Hxy Hyz IH]; intros t Hxt.
    - exists t. split; [exact Hxt | constructor].
    - destruct (diamond _ _ _ Hxy Hxt) as (u & Hyu & Htu).
      destruct (IH _ Hyu) as (w & Hzw & Huw).
      exists w. split; [exact Hzw | exact (star_cons Htu Huw)].
  Qed.

  Lemma confluent x y z :
    star R x y -> star R x z -> join R y z.
  Proof.
    intros Hxy. revert z. induction Hxy as [x|x y z Hxy Hyz IH]; intros t Hxt.
    - exists t. split; [exact Hxt | constructor].
    - destruct (strip _ _ _ Hxt Hxy) as (u & Htu & Hyu).
      destruct (IH _ Hyu) as (w & Hzw & Huw).
      exists w. split; [exact Hzw | exact (star_cons Htu Huw)].
  Qed.
End ChurchRosser.

Lemma star_trans {X} (R : X -> X -> Prop) x y z :
  star R x y -> star R y z -> star R x z.
Proof. induction 1; eauto using star_cons. Qed.

Lemma join_trans {X} (R : X -> X -> Prop)
    (cr : forall x y z, star R x y -> star R x z -> join R y z) x y z :
  join R x y -> join R y z -> join R x z.
Proof.
  intros (a & Hxa & Hya) (b & Hyb & Hzb).
  destruct (cr _ _ _ Hya Hyb) as (c & Hac & Hbc).
  exists c. split; eapply star_trans; eassumption.
Qed.

Lemma conv_join {X} (R : X -> X -> Prop)
    (cr : forall x y z, star R x y -> star R x z -> join R y z) x y :
  conv R x y -> join R x y.
Proof.
  induction 1.
  - exists y. split; [exact (star_cons H star_id) | exact star_id].
  - exists x. split; constructor.
  - destruct IHconv as (w & Hxw & Hyw). exists w. exact (conj Hyw Hxw).
  - eapply join_trans; eassumption.
Qed.

Lemma star_conv {X} (R : X -> X -> Prop) x y :
  star R x y -> conv R x y.
Proof. induction 1; eauto using cv_refl, cv_step, cv_trans. Qed.

Lemma join_conv {X} (R : X -> X -> Prop) x y :
  join R x y -> conv R x y.
Proof.
  intros (w & Hxw & Hyw). eapply cv_trans.
  - apply star_conv. exact Hxw.
  - apply cv_sym, star_conv. exact Hyw.
Qed.

Lemma confluence_c x y z :
  star par_c x y -> star par_c x z -> join par_c y z.
Proof.
  apply confluent. intros a b c Hab Hac.
  exists (dc a). split; apply (proj2 triangle); assumption.
Qed.

(* Every forward step out of a return reduces its value. Hence a common
   reduct of two returns contains a common reduct of their values. *)
Lemma star_ret_inv v m :
  star par_c (URet v) m -> exists w, m = URet w /\ star par_v v w.
Proof.
  intros H. remember (URet v) as retv eqn:E. revert v E.
  induction H as [x|x y z Hxy Hyz IH]; intros v E; subst.
  - exists v. split; [reflexivity | constructor].
  - inversion Hxy; subst. destruct (IH _ eq_refl) as (u & -> & Hu).
    exists u. split; [reflexivity | econstructor; eassumption].
Qed.

Lemma ret_reflect v w :
  join par_c (URet v) (URet w) -> join par_v v w.
Proof.
  intros (m & Hvm & Hwm).
  destruct (star_ret_inv _ _ Hvm) as (v' & -> & Hv).
  destruct (star_ret_inv _ _ Hwm) as (w' & E & Hw).
  injection E as ->. exists w'. exact (conj Hv Hw).
Qed.

Lemma ret_injective v w :
  comp_eq (URet v) (URet w) -> value_eq v w.
Proof.
  intros E. apply join_conv, ret_reflect.
  exact (conv_join _ confluence_c _ _ E).
Qed.

#[export] Instance conv_equivalence {A} (R : A -> A -> Prop) :
  Equivalence (conv R).
Proof.
  constructor.
  - intro x. apply cv_refl.
  - intros x y. apply cv_sym.
  - intros x y z. apply cv_trans.
Qed.

Local Lemma conv_map {A B} {R : A -> A -> Prop} {S : B -> B -> Prop} (f : A -> B) :
  Proper (R ==> S) f -> Proper (conv R ==> conv S) f.
Proof.
  intros H x y E. induction E; eauto using cv_step, cv_refl, cv_sym, cv_trans.
Qed.

Local Lemma conv_map2 {A B C} {R : A -> A -> Prop} {S : B -> B -> Prop}
    {T : C -> C -> Prop} (f : A -> B -> C) :
  (forall x, R x x) -> (forall y, S y y) ->
  Proper (R ==> S ==> T) f -> Proper (conv R ==> conv S ==> conv T) f.
Proof.
  intros RR SS H x x' Ex y y' Ey. apply (cv_trans (y := f x' y)).
  - eapply (conv_map (fun t => f t y)); [|exact Ex].
    intros a b E. apply H; auto.
  - eapply (conv_map (f x')); [|exact Ey].
    apply H, RR.
Qed.

#[export] Instance UPair_proper : Proper (value_eq ==> value_eq ==> value_eq) UPair.
Proof.
  apply conv_map2; try apply par_refl.
  intros a b E c d F. apply pv_pair; assumption.
Qed.

#[export] Instance UThunk_proper : Proper (comp_eq ==> value_eq) UThunk.
Proof. apply conv_map. exact pv_thunk. Qed.

#[export] Instance UInl_proper : Proper (value_eq ==> value_eq) UInl.
Proof. apply conv_map. exact pv_inl. Qed.

#[export] Instance UInr_proper : Proper (value_eq ==> value_eq) UInr.
Proof. apply conv_map. exact pv_inr. Qed.

#[export] Instance UForce_proper : Proper (value_eq ==> comp_eq) UForce.
Proof. apply conv_map. exact pc_force. Qed.

#[export] Instance ULam_proper : Proper (comp_eq ==> comp_eq) ULam.
Proof. apply conv_map. exact pc_lam. Qed.

#[export] Instance UApp_proper : Proper (comp_eq ==> value_eq ==> comp_eq) UApp.
Proof.
  apply conv_map2; try apply par_refl.
  intros a b E c d F. apply pc_app; assumption.
Qed.

#[export] Instance URet_proper : Proper (value_eq ==> comp_eq) URet.
Proof. apply conv_map. exact pc_ret. Qed.

#[export] Instance UBind_proper : Proper (comp_eq ==> comp_eq ==> comp_eq) UBind.
Proof.
  apply conv_map2; try apply par_refl.
  intros a b E c d F. apply pc_bind; assumption.
Qed.

#[export] Instance URecProd_proper : Proper (value_eq ==> comp_eq ==> comp_eq) URecProd.
Proof.
  apply conv_map2; try apply par_refl.
  intros a b E c d F. apply pc_split; assumption.
Qed.
