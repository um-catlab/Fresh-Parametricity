(* Abstract an uninterpreted ground type into an ordinary PL type variable.
   The source of this pass uses FPL syntax as a carrier but has no target-only
   instructions. The value and computation universals keep all three classes
   of variables correctly scoped. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate PLRules.
From Revive.FreshParam.Codex.Bridge Require Import Algebra.
Import ListNotations.

Record tyenv := TyEnv { dyn : vty; varsV : nat -> vty; varsC : nat -> cty }.
Definition liftV e := TyEnv (ren_vty shift id (dyn e)) (up_vty_vty (varsV e)) (up_vty_cty (varsC e)).
Definition liftC e := TyEnv (ren_vty id shift (dyn e)) (up_cty_vty (varsV e)) (up_cty_cty (varsC e)).
Fixpoint typeV e A := match A with
 | var_vty i => varsV e i | TBool => TBool | TProd A B => TProd (typeV e A) (typeV e B)
 | TU B => TU (typeC e B) | TOSum => dyn e | TCase _ => TBool
 end
with typeC e B := match B with
 | var_cty i => varsC e i | TObs => TObs | TArr X C => TArr (typeV e X) (typeC e C)
 | TAllV C => TAllV (typeC (liftV e) C) | TAllC C => TAllC (typeC (liftC e) C)
 end.

Definition out e f v c := subst_vty v c (dyn e) = dyn f /\
  (forall i, subst_vty v c (varsV e i) = varsV f i) /\
  (forall i, subst_cty v c (varsC e i) = varsC f i).
Lemma shift_subV v c A :
 subst_vty (up_vty_vty v) (up_vty_cty c) (ren_vty shift id A) = ren_vty shift id (subst_vty v c A).
Proof. rewrite renSubst_vty,substRen_vty. apply ext_vty; reflexivity. Qed.
Lemma shift_subCC v c C :
 subst_cty (up_cty_vty v) (up_cty_cty c) (ren_cty id shift C) = ren_cty id shift (subst_cty v c C).
Proof. rewrite renSubst_cty,substRen_cty. apply ext_cty; reflexivity. Qed.
Lemma shift_subC v c A :
 subst_vty (up_cty_vty v) (up_cty_cty c) (ren_vty id shift A) = ren_vty id shift (subst_vty v c A).
Proof. rewrite renSubst_vty,substRen_vty. apply ext_vty; reflexivity. Qed.
Lemma shift_subVC v c C :
 subst_cty (up_vty_vty v) (up_vty_cty c) (ren_cty shift id C) = ren_cty shift id (subst_cty v c C).
Proof. rewrite renSubst_cty,substRen_cty. apply ext_cty; reflexivity. Qed.
Lemma out_V e f v c : out e f v c -> out (liftV e) (liftV f) (up_vty_vty v) (up_vty_cty c).
Proof.
  intros (HD & HV & HC). unfold out; cbn. split; [now rewrite shift_subV, HD|]. split.
  - intros [|i]; [reflexivity|]. change (subst_vty (up_vty_vty v) (up_vty_cty c) (ren_vty shift id (varsV e i)) = ren_vty shift id (varsV f i)).
    now rewrite shift_subV,HV.
  - intro i. change (subst_cty (up_vty_vty v) (up_vty_cty c) (ren_cty shift id (varsC e i)) = ren_cty shift id (varsC f i)). now rewrite shift_subVC, HC.
Qed.
Lemma out_C e f v c : out e f v c -> out (liftC e) (liftC f) (up_cty_vty v) (up_cty_cty c).
Proof.
  intros (HD & HV & HC). unfold out; cbn. split; [now rewrite shift_subC, HD|]. split.
  - intro i. change (subst_vty (up_cty_vty v) (up_cty_cty c) (ren_vty id shift (varsV e i)) = ren_vty id shift (varsV f i)). now rewrite shift_subC, HV.
  - intros [|i]; [reflexivity|]. change (subst_cty (up_cty_vty v) (up_cty_cty c) (ren_cty id shift (varsC e i)) = ren_cty id shift (varsC f i)).
    now rewrite shift_subCC,HC.
Qed.
Lemma output_sub :
 (forall A e f v c, out e f v c -> subst_vty v c (typeV e A) = typeV f A) /\
 (forall B e f v c, out e f v c -> subst_cty v c (typeC e B) = typeC f B).
Proof.
  apply vty_cty_ind; cbn; intros; try reflexivity; try solve [f_equal;eauto using out_V,out_C].
  all: match goal with H : out _ _ _ _ |- _ => destruct H as (HD & HV & HC); auto end.
Qed.

Definition inren e f v c := dyn e = dyn f /\
  (forall i, varsV e (v i) = varsV f i) /\ (forall i, varsC e (c i) = varsC f i).
Lemma inrenV e f v c : inren e f v c -> inren (liftV e) (liftV f) (up_ren v) c.
Proof. intros (HD & HV & HC). unfold inren; cbn. split; [congruence|]. split.
 - intros [|i]; [reflexivity|]. unfold up_ren,up_vty_vty,funcomp; cbn. now rewrite HV.
 - intro i. unfold up_vty_cty,funcomp. now rewrite HC.
Qed.
Lemma inrenC e f v c : inren e f v c -> inren (liftC e) (liftC f) v (up_ren c).
Proof. intros (HD & HV & HC). unfold inren; cbn. split; [congruence|]. split.
 - intro i. unfold up_cty_vty,funcomp. now rewrite HV.
 - intros [|i]; [reflexivity|]. unfold up_ren,up_cty_cty,funcomp; cbn. now rewrite HC.
Qed.
Lemma input_ren :
 (forall A e f v c, inren e f v c -> typeV e (ren_vty v c A) = typeV f A) /\
 (forall B e f v c, inren e f v c -> typeC e (ren_cty v c B) = typeC f B).
Proof.
 apply vty_cty_ind; cbn; intros; try reflexivity; try solve [f_equal;eauto using inrenV,inrenC].
 all: match goal with H : inren _ _ _ _ |- _ => destruct H as (HD & HV & HC); auto end.
Qed.
Definition weaken e a b := TyEnv (ren_vty a b (dyn e)) (fun i => ren_vty a b (varsV e i)) (fun i => ren_cty a b (varsC e i)).
Lemma output_renV A e a b : ren_vty a b (typeV e A) = typeV (weaken e a b) A.
Proof. rewrite rinstInst'_vty. eapply (proj1 output_sub). unfold out,weaken; cbn. rewrite <- rinstInst'_vty. split; [reflexivity|].
 split; intro i; rewrite <- ?rinstInst'_vty, <- ?rinstInst'_cty; reflexivity. Qed.
Lemma output_renC B e a b : ren_cty a b (typeC e B) = typeC (weaken e a b) B.
Proof. rewrite rinstInst'_cty. eapply (proj2 output_sub). unfold out,weaken; cbn. rewrite <- rinstInst'_vty. split; [reflexivity|].
 split; intro i; rewrite <- ?rinstInst'_vty, <- ?rinstInst'_cty; reflexivity. Qed.

Lemma shifts e :
 inren (liftV e) (weaken e shift id) shift id /\ inren (liftC e) (weaken e id shift) id shift.
Proof. split; repeat split; reflexivity. Qed.
Lemma weakenVv e A : typeV (liftV e) (ren_vty shift id A) = ren_vty shift id (typeV e A).
Proof. rewrite output_renV. apply (proj1 input_ren),shifts. Qed.
Lemma weakenVc e C : typeC (liftV e) (ren_cty shift id C) = ren_cty shift id (typeC e C).
Proof. rewrite output_renC. apply (proj2 input_ren),shifts. Qed.
Lemma weakenCv e A : typeV (liftC e) (ren_vty id shift A) = ren_vty id shift (typeV e A).
Proof. rewrite output_renV. apply (proj1 input_ren),shifts. Qed.
Lemma weakenCc e C : typeC (liftC e) (ren_cty id shift C) = ren_cty id shift (typeC e C).
Proof. rewrite output_renC. apply (proj2 input_ren),shifts. Qed.

Definition insub e f v c := dyn e = dyn f /\
  (forall i, typeV e (v i) = varsV f i) /\ (forall i, typeC e (c i) = varsC f i).
Lemma insubV e f v c : insub e f v c -> insub (liftV e) (liftV f) (up_vty_vty v) (up_vty_cty c).
Proof.
  intros (HD & HV & HC). unfold insub; cbn. split; [congruence|]. split.
  - intros [|i]; [reflexivity|]. change (typeV (liftV e) (ren_vty shift id (v i)) = ren_vty shift id (varsV f i)).
    now rewrite weakenVv,HV.
  - intro i. change (typeC (liftV e) (ren_cty shift id (c i)) = ren_cty shift id (varsC f i)).
    now rewrite weakenVc, HC.
Qed.
Lemma insubC e f v c : insub e f v c -> insub (liftC e) (liftC f) (up_cty_vty v) (up_cty_cty c).
Proof.
  intros (HD & HV & HC). unfold insub; cbn. split; [congruence|]. split.
  - intro i. change (typeV (liftC e) (ren_vty id shift (v i)) = ren_vty id shift (varsV f i)).
    now rewrite weakenCv,HV.
  - intros [|i]; [reflexivity|]. change (typeC (liftC e) (ren_cty id shift (c i)) = ren_cty id shift (varsC f i)).
    now rewrite weakenCc,HC.
Qed.
Lemma input_sub :
 (forall A e f v c, insub e f v c -> typeV e (subst_vty v c A) = typeV f A) /\
 (forall B e f v c, insub e f v c -> typeC e (subst_cty v c B) = typeC f B).
Proof.
 apply vty_cty_ind; cbn; intros; try reflexivity; try solve [f_equal;eauto using insubV,insubC].
 all: match goal with H : insub _ _ _ _ |- _ => destruct H as (HD & HV & HC); auto end.
Qed.
Definition extendV e A := TyEnv (dyn e) (scons A (varsV e)) (varsC e).
Definition extendC e B := TyEnv (dyn e) (varsV e) (scons B (varsC e)).
Lemma dropV A x : subst_vty (scons x var_vty) var_cty (ren_vty shift id A) = A.
Proof. rewrite renSubst_vty. apply idSubst_vty; reflexivity. Qed.
Lemma dropVC C x : subst_cty (scons x var_vty) var_cty (ren_cty shift id C) = C.
Proof. rewrite renSubst_cty. apply idSubst_cty; reflexivity. Qed.
Lemma dropC A x : subst_vty var_vty (scons x var_cty) (ren_vty id shift A) = A.
Proof. rewrite renSubst_vty. apply idSubst_vty; reflexivity. Qed.
Lemma dropCC C x : subst_cty var_vty (scons x var_cty) (ren_cty id shift C) = C.
Proof. rewrite renSubst_cty. apply idSubst_cty; reflexivity. Qed.
Lemma abs_vinst e C A : typeC e (vinst C A) = vinst (typeC (liftV e) C) (typeV e A).
Proof.
  unfold vinst. transitivity (typeC (extendV e (typeV e A)) C).
  - apply (proj2 input_sub). repeat split; intros [|i]; reflexivity.
  - symmetry. apply (proj2 output_sub). split; [apply dropV|]. split.
    + intros [|i]; [reflexivity|apply dropV].
    + intro i. apply dropVC.
Qed.
Lemma abs_cinst e C B : typeC e (cinst C B) = cinst (typeC (liftC e) C) (typeC e B).
Proof.
  unfold cinst. transitivity (typeC (extendC e (typeC e B)) C).
  - apply (proj2 input_sub). repeat split; intros [|i]; reflexivity.
  - symmetry. apply (proj2 output_sub). split; [apply dropC|]. split.
    + intro i. apply dropC.
    + intros [|i]; [reflexivity|apply dropCC].
Qed.
Definition plenv e := plV (dyn e) = true /\ (forall i, plV (varsV e i) = true) /\ (forall i, plC (varsC e i) = true).
Lemma plenvV e : plenv e -> plenv (liftV e).
Proof.
  intros (HD & HV & HC). split; cbn; [now rewrite (proj1 pl_ren)|]. split.
  - intros [|i]; [reflexivity|]. change (plV (ren_vty shift id (varsV e i)) = true). now rewrite (proj1 pl_ren).
  - intro i. change (plC (ren_cty shift id (varsC e i)) = true). now rewrite (proj2 pl_ren).
Qed.
Lemma plenvC e : plenv e -> plenv (liftC e).
Proof.
  intros (HD & HV & HC). split; cbn; [now rewrite (proj1 pl_ren)|]. split.
  - intro i. change (plV (ren_vty id shift (varsV e i)) = true). now rewrite (proj1 pl_ren).
  - intros [|i]; [reflexivity|]. change (plC (ren_cty id shift (varsC e i)) = true). now rewrite (proj2 pl_ren).
Qed.
Lemma pure_type :
 (forall A e, plenv e -> plV (typeV e A) = true) /\
 (forall B e, plenv e -> plC (typeC e B) = true).
Proof. apply vty_cty_ind; cbn; intros; try reflexivity; eauto using plenvV,plenvC; try solve [apply Bool.andb_true_iff; auto].
 all: match goal with H : plenv _ |- _ => destruct H as (HD & HV & HC); auto end. Qed.

Fixpoint value e x := match x with
 | var_vl i => var_vl i | VTru => VTru | VFls => VFls | VPair v w => VPair (value e v) (value e w)
 | VThunk m => VThunk (comp e m) | VInj _ _ | VName _ => VTru
 end
with comp e m := match m with
 | Force v => Force (value e v) | Lam A m => Lam (typeV e A) (comp e m)
 | App m v => App (comp e m) (value e v) | TLamV m => TLamV (comp (liftV e) m)
 | TAppV m A => TAppV (comp e m) (typeV e A) | TLamC m => TLamC (comp (liftC e) m)
 | TAppC m B => TAppC (comp e m) (typeC e B) | RecB x m n => RecB (value e x) (comp e m) (comp e n)
 | RecProd x m => RecProd (value e x) (comp e m) | Halt x => Halt (value e x) | Err => Err
 | Fix B m => Fix (typeC e B) (comp e m) | New _ _ | RecOSum _ _ _ _ => Err
 end.
Fixpoint ordinaryV x := match x with
 | VPair v w => ordinaryV v /\ ordinaryV w | VThunk m => ordinaryC m | VInj _ _ | VName _ => False | _ => True
 end
with ordinaryC m := match m with
 | Force v | Halt v => ordinaryV v | Lam _ m | TLamV m | TLamC m | TAppV m _ | TAppC m _ | Fix _ m => ordinaryC m
 | App m v => ordinaryC m /\ ordinaryV v | RecB x m n => ordinaryV x /\ ordinaryC m /\ ordinaryC n
 | RecProd x m => ordinaryV x /\ ordinaryC m | Err => True | New _ _ | RecOSum _ _ _ _ => False
 end.
Lemma map_wkV e Γ : map (typeV (liftV e)) (shiftV Γ) = shiftV (map (typeV e) Γ).
Proof. unfold shiftV; rewrite !map_map. apply map_ext. apply weakenVv. Qed.
Lemma map_wkC e Γ : map (typeV (liftC e)) (shiftC Γ) = shiftC (map (typeV e) Γ).
Proof. unfold shiftC; rewrite !map_map. apply map_ext. apply weakenCv. Qed.

Definition goodV := proj1 pure_type.
Definition goodC := proj2 pure_type.
Theorem abstract_typed :
 (forall S Γ v A, FPL ∣ S ∣ Γ ⊢v v : A -> ordinaryV v -> forall e, plenv e ->
     map (typeV e) Γ ⊢PLv value e v : typeV e A) /\
 (forall S Γ m B, FPL ∣ S ∣ Γ ⊢c m : B -> ordinaryC m -> forall e, plenv e ->
     map (typeV e) Γ ⊢PLc comp e m : typeC e B).
Proof.
  apply typed_ind; cbn; intros; try contradiction; repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try solve [apply T_Var; rewrite nth_error_map,e; reflexivity];
    try solve [econstructor; cbn [okV okC]; eauto using goodV,goodC].
  - apply T_TLamV. rewrite <-map_wkV. eauto using plenvV.
  - rewrite abs_vinst. apply T_TAppV; cbn [okV]; eauto using goodV.
  - apply T_TLamC. rewrite <-map_wkC. eauto using plenvC.
  - rewrite abs_cinst. apply T_TAppC; cbn [okC]; eauto using goodC.
Qed.

Scheme ord_v_ind := Induction for vl Sort Prop with ord_c_ind := Induction for cm Sort Prop.
Combined Scheme ord_ind from ord_v_ind,ord_c_ind.
Lemma ordinary_ren :
 (forall v a b c, ordinaryV v -> ordinaryV (ren_vl a b c v)) /\
 (forall m a b c, ordinaryC m -> ordinaryC (ren_cm a b c m)).
Proof. apply ord_ind; cbn; intros; tauto || firstorder. Qed.
Definition ordinary_env e := ordinaryV (allocator e) /\ forall i, ordinaryV (token e i).
Lemma ordinary_renenv e a b c : ordinary_env e -> ordinary_env (rename_env e a b c).
Proof. intros [Hg Ht]. split; [apply (proj1 ordinary_ren),Hg|intros i;apply (proj1 ordinary_ren),Ht]. Qed.
Lemma ordinary_pack s x : ordinaryV s -> ordinaryV x -> ordinaryV (pack s x).
Proof. cbn; intros; repeat split; auto. apply (proj1 ordinary_ren);assumption. Qed.
Lemma ordinary_dispatch A B s v m n : ordinaryV s -> ordinaryV v -> ordinaryC m -> ordinaryC n ->
  ordinaryC (dispatch A B s v m n).
Proof. cbn;intros;repeat split;auto; [apply (proj1 ordinary_ren)|apply (proj2 ordinary_ren)..]; assumption. Qed.
Scheme lower_v_ind := Induction for lowerV Sort Prop with lower_c_ind := Induction for lowerC Sort Prop.
Combined Scheme lowering_ind from lower_v_ind,lower_c_ind.
Lemma lowered_ordinary e :
 (forall x y, lowerV e x y -> ordinary_env e -> ordinaryV y) /\
 (forall m n, lowerC e m n -> ordinary_env e -> ordinaryC n).
Proof.
  apply (lowering_ind (fun e x y _ => ordinary_env e -> ordinaryV y) (fun e m n _ => ordinary_env e -> ordinaryC n)); cbn; intros; try apply ordinary_pack; unfold wk,polyV,polyC in *;
    try solve [apply H | apply H0 | apply H1 | apply H2 | repeat split; auto 8 using ordinary_renenv];
    try solve [apply H0 | apply H1].
  - split; [apply H0|apply H,ordinary_renenv,H0].
  - change (ordinaryC (dispatch X B t w m n)). apply ordinary_dispatch; eauto using ordinary_renenv.
Qed.

Definition schematic := TyEnv (var_vty 0) (fun i => var_vty (S i)) var_cty.
Definition compiler_env Γ := Env (var_vl (length (Γ : list vty))) (fun i => var_vl (length Γ + S i)).
Definition backend Γ := map convertV Γ ++ [generator].
Definition compiled_type A := typeV schematic (convertV A).
Definition compiled_result B := typeC schematic (convertC B).
Definition abstract_generator := typeV schematic generator.
Lemma backend_scope Γ : scope Γ (backend Γ).
Proof.
  intros i A E. unfold backend. rewrite nth_error_app1, nth_error_map,E; [reflexivity|].
  rewrite length_map. apply nth_error_Some. congruence.
Qed.
Lemma backend_ok Γ : env_typed [] [] (backend Γ) (compiler_env Γ).
Proof.
  split; [apply T_Var|intros [|i] A E;discriminate]. unfold backend,compiler_env; cbn.
  rewrite nth_error_app2,length_map; [now rewrite PeanoNat.Nat.sub_diag|now rewrite length_map].
Qed.
Lemma basic_ordinary Γ : ordinary_env (compiler_env Γ).
Proof. split; cbn;auto. Qed.
Lemma basic_pl : plenv schematic.
Proof. repeat split;reflexivity. Qed.

Theorem abstract_program Γ M B : FPL ∣ [] ∣ Γ ⊢c M : B ->
 exists P, lowerC (compiler_env Γ) M P /\ ordinaryC P /\
  map compiled_type Γ ++ [abstract_generator] ⊢PLc comp schematic P : compiled_result B.
Proof.
  intro HM. destruct (proj2 lower_typed _ _ _ _ HM _ _ _ (backend_scope Γ) (backend_ok Γ)) as (P & HP & HT).
  assert (Ho := proj2 (lowered_ordinary _) _ _ HP (basic_ordinary Γ)). exists P. split; [exact HP|split; [exact Ho|]].
  pose proof (proj2 abstract_typed _ _ _ _ HT Ho _ basic_pl) as H.
  unfold backend in H. rewrite map_app,map_map in H. exact H.
Qed.
Print Assumptions abstract_program.
