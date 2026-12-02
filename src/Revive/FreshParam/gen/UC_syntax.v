Require Import Revive.gen.core Revive.gen.unscoped.

Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive uv : Type :=
  | var_uv : nat -> uv
  | UTru : uv
  | UFls : uv
  | UPair : uv -> uv -> uv
  | UThunk : uc -> uv
with uc : Type :=
  | UForce : uv -> uc
  | ULam : uc -> uc
  | UApp : uc -> uv -> uc
  | URecB : uv -> uc -> uc -> uc
  | URecProd : uv -> uc -> uc
  | UHalt : uv -> uc
  | UErr : uc
  | UFix : uc -> uc
  | UFixN : nat -> uc -> uc.

Lemma congr_UTru : UTru = UTru.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UFls : UFls = UFls.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UPair {s0 : uv} {s1 : uv} {t0 : uv} {t1 : uv} (H0 : s0 = t0)
  (H1 : s1 = t1) : UPair s0 s1 = UPair t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => UPair x s1) H0))
         (ap (fun x => UPair t0 x) H1)).
Qed.

Lemma congr_UThunk {s0 : uc} {t0 : uc} (H0 : s0 = t0) : UThunk s0 = UThunk t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => UThunk x) H0)).
Qed.

Lemma congr_UForce {s0 : uv} {t0 : uv} (H0 : s0 = t0) : UForce s0 = UForce t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => UForce x) H0)).
Qed.

Lemma congr_ULam {s0 : uc} {t0 : uc} (H0 : s0 = t0) : ULam s0 = ULam t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => ULam x) H0)).
Qed.

Lemma congr_UApp {s0 : uc} {s1 : uv} {t0 : uc} {t1 : uv} (H0 : s0 = t0)
  (H1 : s1 = t1) : UApp s0 s1 = UApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => UApp x s1) H0))
         (ap (fun x => UApp t0 x) H1)).
Qed.

Lemma congr_URecB {s0 : uv} {s1 : uc} {s2 : uc} {t0 : uv} {t1 : uc} {t2 : uc}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  URecB s0 s1 s2 = URecB t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => URecB x s1 s2) H0))
            (ap (fun x => URecB t0 x s2) H1))
         (ap (fun x => URecB t0 t1 x) H2)).
Qed.

Lemma congr_URecProd {s0 : uv} {s1 : uc} {t0 : uv} {t1 : uc} (H0 : s0 = t0)
  (H1 : s1 = t1) : URecProd s0 s1 = URecProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => URecProd x s1) H0))
         (ap (fun x => URecProd t0 x) H1)).
Qed.

Lemma congr_UHalt {s0 : uv} {t0 : uv} (H0 : s0 = t0) : UHalt s0 = UHalt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => UHalt x) H0)).
Qed.

Lemma congr_UErr : UErr = UErr.
Proof.
exact (eq_refl).
Qed.

Lemma congr_UFix {s0 : uc} {t0 : uc} (H0 : s0 = t0) : UFix s0 = UFix t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => UFix x) H0)).
Qed.

Lemma congr_UFixN {s0 : nat} {s1 : uc} {t0 : nat} {t1 : uc} (H0 : s0 = t0)
  (H1 : s1 = t1) : UFixN s0 s1 = UFixN t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => UFixN x s1) H0))
         (ap (fun x => UFixN t0 x) H1)).
Qed.

Lemma upRen_uv_uv (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_uv (xi_uv : nat -> nat) (s : uv) {struct s} : uv :=
  match s with
  | var_uv s0 => var_uv (xi_uv s0)
  | UTru => UTru
  | UFls => UFls
  | UPair s0 s1 => UPair (ren_uv xi_uv s0) (ren_uv xi_uv s1)
  | UThunk s0 => UThunk (ren_uc xi_uv s0)
  end
with ren_uc (xi_uv : nat -> nat) (s : uc) {struct s} : uc :=
  match s with
  | UForce s0 => UForce (ren_uv xi_uv s0)
  | ULam s0 => ULam (ren_uc (upRen_uv_uv xi_uv) s0)
  | UApp s0 s1 => UApp (ren_uc xi_uv s0) (ren_uv xi_uv s1)
  | URecB s0 s1 s2 =>
      URecB (ren_uv xi_uv s0) (ren_uc xi_uv s1) (ren_uc xi_uv s2)
  | URecProd s0 s1 =>
      URecProd (ren_uv xi_uv s0)
        (ren_uc (upRen_uv_uv (upRen_uv_uv xi_uv)) s1)
  | UHalt s0 => UHalt (ren_uv xi_uv s0)
  | UErr => UErr
  | UFix s0 => UFix (ren_uc (upRen_uv_uv xi_uv) s0)
  | UFixN s0 s1 => UFixN s0 (ren_uc (upRen_uv_uv xi_uv) s1)
  end.

Lemma up_uv_uv (sigma : nat -> uv) : nat -> uv.
Proof.
exact (scons (var_uv var_zero) (funcomp (ren_uv shift) sigma)).
Defined.

Fixpoint subst_uv (sigma_uv : nat -> uv) (s : uv) {struct s} : uv :=
  match s with
  | var_uv s0 => sigma_uv s0
  | UTru => UTru
  | UFls => UFls
  | UPair s0 s1 => UPair (subst_uv sigma_uv s0) (subst_uv sigma_uv s1)
  | UThunk s0 => UThunk (subst_uc sigma_uv s0)
  end
with subst_uc (sigma_uv : nat -> uv) (s : uc) {struct s} : uc :=
  match s with
  | UForce s0 => UForce (subst_uv sigma_uv s0)
  | ULam s0 => ULam (subst_uc (up_uv_uv sigma_uv) s0)
  | UApp s0 s1 => UApp (subst_uc sigma_uv s0) (subst_uv sigma_uv s1)
  | URecB s0 s1 s2 =>
      URecB (subst_uv sigma_uv s0) (subst_uc sigma_uv s1)
        (subst_uc sigma_uv s2)
  | URecProd s0 s1 =>
      URecProd (subst_uv sigma_uv s0)
        (subst_uc (up_uv_uv (up_uv_uv sigma_uv)) s1)
  | UHalt s0 => UHalt (subst_uv sigma_uv s0)
  | UErr => UErr
  | UFix s0 => UFix (subst_uc (up_uv_uv sigma_uv) s0)
  | UFixN s0 s1 => UFixN s0 (subst_uc (up_uv_uv sigma_uv) s1)
  end.

Lemma upId_uv_uv (sigma : nat -> uv) (Eq : forall x, sigma x = var_uv x) :
  forall x, up_uv_uv sigma x = var_uv x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_uv shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_uv (sigma_uv : nat -> uv)
(Eq_uv : forall x, sigma_uv x = var_uv x) (s : uv) {struct s} :
subst_uv sigma_uv s = s :=
  match s with
  | var_uv s0 => Eq_uv s0
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (idSubst_uv sigma_uv Eq_uv s0)
        (idSubst_uv sigma_uv Eq_uv s1)
  | UThunk s0 => congr_UThunk (idSubst_uc sigma_uv Eq_uv s0)
  end
with idSubst_uc (sigma_uv : nat -> uv)
(Eq_uv : forall x, sigma_uv x = var_uv x) (s : uc) {struct s} :
subst_uc sigma_uv s = s :=
  match s with
  | UForce s0 => congr_UForce (idSubst_uv sigma_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam (idSubst_uc (up_uv_uv sigma_uv) (upId_uv_uv _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (idSubst_uc sigma_uv Eq_uv s0)
        (idSubst_uv sigma_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (idSubst_uv sigma_uv Eq_uv s0)
        (idSubst_uc sigma_uv Eq_uv s1) (idSubst_uc sigma_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (idSubst_uv sigma_uv Eq_uv s0)
        (idSubst_uc (up_uv_uv (up_uv_uv sigma_uv))
           (upId_uv_uv _ (upId_uv_uv _ Eq_uv)) s1)
  | UHalt s0 => congr_UHalt (idSubst_uv sigma_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix (idSubst_uc (up_uv_uv sigma_uv) (upId_uv_uv _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (idSubst_uc (up_uv_uv sigma_uv) (upId_uv_uv _ Eq_uv) s1)
  end.

Lemma upExtRen_uv_uv (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_uv_uv xi x = upRen_uv_uv zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_uv (xi_uv : nat -> nat) (zeta_uv : nat -> nat)
(Eq_uv : forall x, xi_uv x = zeta_uv x) (s : uv) {struct s} :
ren_uv xi_uv s = ren_uv zeta_uv s :=
  match s with
  | var_uv s0 => ap (var_uv) (Eq_uv s0)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (extRen_uv xi_uv zeta_uv Eq_uv s0)
        (extRen_uv xi_uv zeta_uv Eq_uv s1)
  | UThunk s0 => congr_UThunk (extRen_uc xi_uv zeta_uv Eq_uv s0)
  end
with extRen_uc (xi_uv : nat -> nat) (zeta_uv : nat -> nat)
(Eq_uv : forall x, xi_uv x = zeta_uv x) (s : uc) {struct s} :
ren_uc xi_uv s = ren_uc zeta_uv s :=
  match s with
  | UForce s0 => congr_UForce (extRen_uv xi_uv zeta_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (extRen_uc (upRen_uv_uv xi_uv) (upRen_uv_uv zeta_uv)
           (upExtRen_uv_uv _ _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (extRen_uc xi_uv zeta_uv Eq_uv s0)
        (extRen_uv xi_uv zeta_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (extRen_uv xi_uv zeta_uv Eq_uv s0)
        (extRen_uc xi_uv zeta_uv Eq_uv s1) (extRen_uc xi_uv zeta_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (extRen_uv xi_uv zeta_uv Eq_uv s0)
        (extRen_uc (upRen_uv_uv (upRen_uv_uv xi_uv))
           (upRen_uv_uv (upRen_uv_uv zeta_uv))
           (upExtRen_uv_uv _ _ (upExtRen_uv_uv _ _ Eq_uv)) s1)
  | UHalt s0 => congr_UHalt (extRen_uv xi_uv zeta_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (extRen_uc (upRen_uv_uv xi_uv) (upRen_uv_uv zeta_uv)
           (upExtRen_uv_uv _ _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (extRen_uc (upRen_uv_uv xi_uv) (upRen_uv_uv zeta_uv)
           (upExtRen_uv_uv _ _ Eq_uv) s1)
  end.

Lemma upExt_uv_uv (sigma : nat -> uv) (tau : nat -> uv)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_uv_uv sigma x = up_uv_uv tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_uv shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_uv (sigma_uv : nat -> uv) (tau_uv : nat -> uv)
(Eq_uv : forall x, sigma_uv x = tau_uv x) (s : uv) {struct s} :
subst_uv sigma_uv s = subst_uv tau_uv s :=
  match s with
  | var_uv s0 => Eq_uv s0
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (ext_uv sigma_uv tau_uv Eq_uv s0)
        (ext_uv sigma_uv tau_uv Eq_uv s1)
  | UThunk s0 => congr_UThunk (ext_uc sigma_uv tau_uv Eq_uv s0)
  end
with ext_uc (sigma_uv : nat -> uv) (tau_uv : nat -> uv)
(Eq_uv : forall x, sigma_uv x = tau_uv x) (s : uc) {struct s} :
subst_uc sigma_uv s = subst_uc tau_uv s :=
  match s with
  | UForce s0 => congr_UForce (ext_uv sigma_uv tau_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (ext_uc (up_uv_uv sigma_uv) (up_uv_uv tau_uv) (upExt_uv_uv _ _ Eq_uv)
           s0)
  | UApp s0 s1 =>
      congr_UApp (ext_uc sigma_uv tau_uv Eq_uv s0)
        (ext_uv sigma_uv tau_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (ext_uv sigma_uv tau_uv Eq_uv s0)
        (ext_uc sigma_uv tau_uv Eq_uv s1) (ext_uc sigma_uv tau_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (ext_uv sigma_uv tau_uv Eq_uv s0)
        (ext_uc (up_uv_uv (up_uv_uv sigma_uv)) (up_uv_uv (up_uv_uv tau_uv))
           (upExt_uv_uv _ _ (upExt_uv_uv _ _ Eq_uv)) s1)
  | UHalt s0 => congr_UHalt (ext_uv sigma_uv tau_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (ext_uc (up_uv_uv sigma_uv) (up_uv_uv tau_uv) (upExt_uv_uv _ _ Eq_uv)
           s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (ext_uc (up_uv_uv sigma_uv) (up_uv_uv tau_uv) (upExt_uv_uv _ _ Eq_uv)
           s1)
  end.

Lemma up_ren_ren_uv_uv (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_uv_uv zeta) (upRen_uv_uv xi) x = upRen_uv_uv rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_uv (xi_uv : nat -> nat) (zeta_uv : nat -> nat)
(rho_uv : nat -> nat) (Eq_uv : forall x, funcomp zeta_uv xi_uv x = rho_uv x)
(s : uv) {struct s} : ren_uv zeta_uv (ren_uv xi_uv s) = ren_uv rho_uv s :=
  match s with
  | var_uv s0 => ap (var_uv) (Eq_uv s0)
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s0)
        (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s1)
  | UThunk s0 => congr_UThunk (compRenRen_uc xi_uv zeta_uv rho_uv Eq_uv s0)
  end
with compRenRen_uc (xi_uv : nat -> nat) (zeta_uv : nat -> nat)
(rho_uv : nat -> nat) (Eq_uv : forall x, funcomp zeta_uv xi_uv x = rho_uv x)
(s : uc) {struct s} : ren_uc zeta_uv (ren_uc xi_uv s) = ren_uc rho_uv s :=
  match s with
  | UForce s0 => congr_UForce (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (compRenRen_uc (upRen_uv_uv xi_uv) (upRen_uv_uv zeta_uv)
           (upRen_uv_uv rho_uv) (up_ren_ren _ _ _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (compRenRen_uc xi_uv zeta_uv rho_uv Eq_uv s0)
        (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s0)
        (compRenRen_uc xi_uv zeta_uv rho_uv Eq_uv s1)
        (compRenRen_uc xi_uv zeta_uv rho_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s0)
        (compRenRen_uc (upRen_uv_uv (upRen_uv_uv xi_uv))
           (upRen_uv_uv (upRen_uv_uv zeta_uv))
           (upRen_uv_uv (upRen_uv_uv rho_uv))
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_uv)) s1)
  | UHalt s0 => congr_UHalt (compRenRen_uv xi_uv zeta_uv rho_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (compRenRen_uc (upRen_uv_uv xi_uv) (upRen_uv_uv zeta_uv)
           (upRen_uv_uv rho_uv) (up_ren_ren _ _ _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (compRenRen_uc (upRen_uv_uv xi_uv) (upRen_uv_uv zeta_uv)
           (upRen_uv_uv rho_uv) (up_ren_ren _ _ _ Eq_uv) s1)
  end.

Lemma up_ren_subst_uv_uv (xi : nat -> nat) (tau : nat -> uv)
  (theta : nat -> uv) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_uv_uv tau) (upRen_uv_uv xi) x = up_uv_uv theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_uv shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_uv (xi_uv : nat -> nat) (tau_uv : nat -> uv)
(theta_uv : nat -> uv)
(Eq_uv : forall x, funcomp tau_uv xi_uv x = theta_uv x) (s : uv) {struct s} :
subst_uv tau_uv (ren_uv xi_uv s) = subst_uv theta_uv s :=
  match s with
  | var_uv s0 => Eq_uv s0
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s0)
        (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s1)
  | UThunk s0 =>
      congr_UThunk (compRenSubst_uc xi_uv tau_uv theta_uv Eq_uv s0)
  end
with compRenSubst_uc (xi_uv : nat -> nat) (tau_uv : nat -> uv)
(theta_uv : nat -> uv)
(Eq_uv : forall x, funcomp tau_uv xi_uv x = theta_uv x) (s : uc) {struct s} :
subst_uc tau_uv (ren_uc xi_uv s) = subst_uc theta_uv s :=
  match s with
  | UForce s0 =>
      congr_UForce (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (compRenSubst_uc (upRen_uv_uv xi_uv) (up_uv_uv tau_uv)
           (up_uv_uv theta_uv) (up_ren_subst_uv_uv _ _ _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (compRenSubst_uc xi_uv tau_uv theta_uv Eq_uv s0)
        (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s0)
        (compRenSubst_uc xi_uv tau_uv theta_uv Eq_uv s1)
        (compRenSubst_uc xi_uv tau_uv theta_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s0)
        (compRenSubst_uc (upRen_uv_uv (upRen_uv_uv xi_uv))
           (up_uv_uv (up_uv_uv tau_uv)) (up_uv_uv (up_uv_uv theta_uv))
           (up_ren_subst_uv_uv _ _ _ (up_ren_subst_uv_uv _ _ _ Eq_uv)) s1)
  | UHalt s0 => congr_UHalt (compRenSubst_uv xi_uv tau_uv theta_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (compRenSubst_uc (upRen_uv_uv xi_uv) (up_uv_uv tau_uv)
           (up_uv_uv theta_uv) (up_ren_subst_uv_uv _ _ _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (compRenSubst_uc (upRen_uv_uv xi_uv) (up_uv_uv tau_uv)
           (up_uv_uv theta_uv) (up_ren_subst_uv_uv _ _ _ Eq_uv) s1)
  end.

Lemma up_subst_ren_uv_uv (sigma : nat -> uv) (zeta_uv : nat -> nat)
  (theta : nat -> uv)
  (Eq : forall x, funcomp (ren_uv zeta_uv) sigma x = theta x) :
  forall x,
  funcomp (ren_uv (upRen_uv_uv zeta_uv)) (up_uv_uv sigma) x =
  up_uv_uv theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_uv shift (upRen_uv_uv zeta_uv)
                (funcomp shift zeta_uv) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_uv zeta_uv shift (funcomp shift zeta_uv)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_uv shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_uv (sigma_uv : nat -> uv) (zeta_uv : nat -> nat)
(theta_uv : nat -> uv)
(Eq_uv : forall x, funcomp (ren_uv zeta_uv) sigma_uv x = theta_uv x) 
(s : uv) {struct s} :
ren_uv zeta_uv (subst_uv sigma_uv s) = subst_uv theta_uv s :=
  match s with
  | var_uv s0 => Eq_uv s0
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s0)
        (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s1)
  | UThunk s0 =>
      congr_UThunk (compSubstRen_uc sigma_uv zeta_uv theta_uv Eq_uv s0)
  end
with compSubstRen_uc (sigma_uv : nat -> uv) (zeta_uv : nat -> nat)
(theta_uv : nat -> uv)
(Eq_uv : forall x, funcomp (ren_uv zeta_uv) sigma_uv x = theta_uv x) 
(s : uc) {struct s} :
ren_uc zeta_uv (subst_uc sigma_uv s) = subst_uc theta_uv s :=
  match s with
  | UForce s0 =>
      congr_UForce (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (compSubstRen_uc (up_uv_uv sigma_uv) (upRen_uv_uv zeta_uv)
           (up_uv_uv theta_uv) (up_subst_ren_uv_uv _ _ _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (compSubstRen_uc sigma_uv zeta_uv theta_uv Eq_uv s0)
        (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s0)
        (compSubstRen_uc sigma_uv zeta_uv theta_uv Eq_uv s1)
        (compSubstRen_uc sigma_uv zeta_uv theta_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s0)
        (compSubstRen_uc (up_uv_uv (up_uv_uv sigma_uv))
           (upRen_uv_uv (upRen_uv_uv zeta_uv)) (up_uv_uv (up_uv_uv theta_uv))
           (up_subst_ren_uv_uv _ _ _ (up_subst_ren_uv_uv _ _ _ Eq_uv)) s1)
  | UHalt s0 =>
      congr_UHalt (compSubstRen_uv sigma_uv zeta_uv theta_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (compSubstRen_uc (up_uv_uv sigma_uv) (upRen_uv_uv zeta_uv)
           (up_uv_uv theta_uv) (up_subst_ren_uv_uv _ _ _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (compSubstRen_uc (up_uv_uv sigma_uv) (upRen_uv_uv zeta_uv)
           (up_uv_uv theta_uv) (up_subst_ren_uv_uv _ _ _ Eq_uv) s1)
  end.

Lemma up_subst_subst_uv_uv (sigma : nat -> uv) (tau_uv : nat -> uv)
  (theta : nat -> uv)
  (Eq : forall x, funcomp (subst_uv tau_uv) sigma x = theta x) :
  forall x,
  funcomp (subst_uv (up_uv_uv tau_uv)) (up_uv_uv sigma) x = up_uv_uv theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_uv shift (up_uv_uv tau_uv)
                (funcomp (up_uv_uv tau_uv) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_uv tau_uv shift
                      (funcomp (ren_uv shift) tau_uv) (fun x => eq_refl)
                      (sigma n'))) (ap (ren_uv shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_uv (sigma_uv : nat -> uv) (tau_uv : nat -> uv)
(theta_uv : nat -> uv)
(Eq_uv : forall x, funcomp (subst_uv tau_uv) sigma_uv x = theta_uv x)
(s : uv) {struct s} :
subst_uv tau_uv (subst_uv sigma_uv s) = subst_uv theta_uv s :=
  match s with
  | var_uv s0 => Eq_uv s0
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s0)
        (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s1)
  | UThunk s0 =>
      congr_UThunk (compSubstSubst_uc sigma_uv tau_uv theta_uv Eq_uv s0)
  end
with compSubstSubst_uc (sigma_uv : nat -> uv) (tau_uv : nat -> uv)
(theta_uv : nat -> uv)
(Eq_uv : forall x, funcomp (subst_uv tau_uv) sigma_uv x = theta_uv x)
(s : uc) {struct s} :
subst_uc tau_uv (subst_uc sigma_uv s) = subst_uc theta_uv s :=
  match s with
  | UForce s0 =>
      congr_UForce (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (compSubstSubst_uc (up_uv_uv sigma_uv) (up_uv_uv tau_uv)
           (up_uv_uv theta_uv) (up_subst_subst_uv_uv _ _ _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (compSubstSubst_uc sigma_uv tau_uv theta_uv Eq_uv s0)
        (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s0)
        (compSubstSubst_uc sigma_uv tau_uv theta_uv Eq_uv s1)
        (compSubstSubst_uc sigma_uv tau_uv theta_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s0)
        (compSubstSubst_uc (up_uv_uv (up_uv_uv sigma_uv))
           (up_uv_uv (up_uv_uv tau_uv)) (up_uv_uv (up_uv_uv theta_uv))
           (up_subst_subst_uv_uv _ _ _ (up_subst_subst_uv_uv _ _ _ Eq_uv)) s1)
  | UHalt s0 =>
      congr_UHalt (compSubstSubst_uv sigma_uv tau_uv theta_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (compSubstSubst_uc (up_uv_uv sigma_uv) (up_uv_uv tau_uv)
           (up_uv_uv theta_uv) (up_subst_subst_uv_uv _ _ _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (compSubstSubst_uc (up_uv_uv sigma_uv) (up_uv_uv tau_uv)
           (up_uv_uv theta_uv) (up_subst_subst_uv_uv _ _ _ Eq_uv) s1)
  end.

Lemma renRen_uv (xi_uv : nat -> nat) (zeta_uv : nat -> nat) (s : uv) :
  ren_uv zeta_uv (ren_uv xi_uv s) = ren_uv (funcomp zeta_uv xi_uv) s.
Proof.
exact (compRenRen_uv xi_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_uv_pointwise (xi_uv : nat -> nat) (zeta_uv : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_uv zeta_uv) (ren_uv xi_uv))
    (ren_uv (funcomp zeta_uv xi_uv)).
Proof.
exact (fun s => compRenRen_uv xi_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma renRen_uc (xi_uv : nat -> nat) (zeta_uv : nat -> nat) (s : uc) :
  ren_uc zeta_uv (ren_uc xi_uv s) = ren_uc (funcomp zeta_uv xi_uv) s.
Proof.
exact (compRenRen_uc xi_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_uc_pointwise (xi_uv : nat -> nat) (zeta_uv : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_uc zeta_uv) (ren_uc xi_uv))
    (ren_uc (funcomp zeta_uv xi_uv)).
Proof.
exact (fun s => compRenRen_uc xi_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_uv (xi_uv : nat -> nat) (tau_uv : nat -> uv) (s : uv) :
  subst_uv tau_uv (ren_uv xi_uv s) = subst_uv (funcomp tau_uv xi_uv) s.
Proof.
exact (compRenSubst_uv xi_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_uv_pointwise (xi_uv : nat -> nat) (tau_uv : nat -> uv) :
  pointwise_relation _ eq (funcomp (subst_uv tau_uv) (ren_uv xi_uv))
    (subst_uv (funcomp tau_uv xi_uv)).
Proof.
exact (fun s => compRenSubst_uv xi_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_uc (xi_uv : nat -> nat) (tau_uv : nat -> uv) (s : uc) :
  subst_uc tau_uv (ren_uc xi_uv s) = subst_uc (funcomp tau_uv xi_uv) s.
Proof.
exact (compRenSubst_uc xi_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_uc_pointwise (xi_uv : nat -> nat) (tau_uv : nat -> uv) :
  pointwise_relation _ eq (funcomp (subst_uc tau_uv) (ren_uc xi_uv))
    (subst_uc (funcomp tau_uv xi_uv)).
Proof.
exact (fun s => compRenSubst_uc xi_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma substRen_uv (sigma_uv : nat -> uv) (zeta_uv : nat -> nat) (s : uv) :
  ren_uv zeta_uv (subst_uv sigma_uv s) =
  subst_uv (funcomp (ren_uv zeta_uv) sigma_uv) s.
Proof.
exact (compSubstRen_uv sigma_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma substRen_uv_pointwise (sigma_uv : nat -> uv) (zeta_uv : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_uv zeta_uv) (subst_uv sigma_uv))
    (subst_uv (funcomp (ren_uv zeta_uv) sigma_uv)).
Proof.
exact (fun s => compSubstRen_uv sigma_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma substRen_uc (sigma_uv : nat -> uv) (zeta_uv : nat -> nat) (s : uc) :
  ren_uc zeta_uv (subst_uc sigma_uv s) =
  subst_uc (funcomp (ren_uv zeta_uv) sigma_uv) s.
Proof.
exact (compSubstRen_uc sigma_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma substRen_uc_pointwise (sigma_uv : nat -> uv) (zeta_uv : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_uc zeta_uv) (subst_uc sigma_uv))
    (subst_uc (funcomp (ren_uv zeta_uv) sigma_uv)).
Proof.
exact (fun s => compSubstRen_uc sigma_uv zeta_uv _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_uv (sigma_uv : nat -> uv) (tau_uv : nat -> uv) (s : uv) :
  subst_uv tau_uv (subst_uv sigma_uv s) =
  subst_uv (funcomp (subst_uv tau_uv) sigma_uv) s.
Proof.
exact (compSubstSubst_uv sigma_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_uv_pointwise (sigma_uv : nat -> uv) (tau_uv : nat -> uv) :
  pointwise_relation _ eq (funcomp (subst_uv tau_uv) (subst_uv sigma_uv))
    (subst_uv (funcomp (subst_uv tau_uv) sigma_uv)).
Proof.
exact (fun s => compSubstSubst_uv sigma_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_uc (sigma_uv : nat -> uv) (tau_uv : nat -> uv) (s : uc) :
  subst_uc tau_uv (subst_uc sigma_uv s) =
  subst_uc (funcomp (subst_uv tau_uv) sigma_uv) s.
Proof.
exact (compSubstSubst_uc sigma_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_uc_pointwise (sigma_uv : nat -> uv) (tau_uv : nat -> uv) :
  pointwise_relation _ eq (funcomp (subst_uc tau_uv) (subst_uc sigma_uv))
    (subst_uc (funcomp (subst_uv tau_uv) sigma_uv)).
Proof.
exact (fun s => compSubstSubst_uc sigma_uv tau_uv _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_uv_uv (xi : nat -> nat) (sigma : nat -> uv)
  (Eq : forall x, funcomp (var_uv) xi x = sigma x) :
  forall x, funcomp (var_uv) (upRen_uv_uv xi) x = up_uv_uv sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_uv shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_uv (xi_uv : nat -> nat) (sigma_uv : nat -> uv)
(Eq_uv : forall x, funcomp (var_uv) xi_uv x = sigma_uv x) (s : uv) {struct s}
   : ren_uv xi_uv s = subst_uv sigma_uv s :=
  match s with
  | var_uv s0 => Eq_uv s0
  | UTru => congr_UTru
  | UFls => congr_UFls
  | UPair s0 s1 =>
      congr_UPair (rinst_inst_uv xi_uv sigma_uv Eq_uv s0)
        (rinst_inst_uv xi_uv sigma_uv Eq_uv s1)
  | UThunk s0 => congr_UThunk (rinst_inst_uc xi_uv sigma_uv Eq_uv s0)
  end
with rinst_inst_uc (xi_uv : nat -> nat) (sigma_uv : nat -> uv)
(Eq_uv : forall x, funcomp (var_uv) xi_uv x = sigma_uv x) (s : uc) {struct s}
   : ren_uc xi_uv s = subst_uc sigma_uv s :=
  match s with
  | UForce s0 => congr_UForce (rinst_inst_uv xi_uv sigma_uv Eq_uv s0)
  | ULam s0 =>
      congr_ULam
        (rinst_inst_uc (upRen_uv_uv xi_uv) (up_uv_uv sigma_uv)
           (rinstInst_up_uv_uv _ _ Eq_uv) s0)
  | UApp s0 s1 =>
      congr_UApp (rinst_inst_uc xi_uv sigma_uv Eq_uv s0)
        (rinst_inst_uv xi_uv sigma_uv Eq_uv s1)
  | URecB s0 s1 s2 =>
      congr_URecB (rinst_inst_uv xi_uv sigma_uv Eq_uv s0)
        (rinst_inst_uc xi_uv sigma_uv Eq_uv s1)
        (rinst_inst_uc xi_uv sigma_uv Eq_uv s2)
  | URecProd s0 s1 =>
      congr_URecProd (rinst_inst_uv xi_uv sigma_uv Eq_uv s0)
        (rinst_inst_uc (upRen_uv_uv (upRen_uv_uv xi_uv))
           (up_uv_uv (up_uv_uv sigma_uv))
           (rinstInst_up_uv_uv _ _ (rinstInst_up_uv_uv _ _ Eq_uv)) s1)
  | UHalt s0 => congr_UHalt (rinst_inst_uv xi_uv sigma_uv Eq_uv s0)
  | UErr => congr_UErr
  | UFix s0 =>
      congr_UFix
        (rinst_inst_uc (upRen_uv_uv xi_uv) (up_uv_uv sigma_uv)
           (rinstInst_up_uv_uv _ _ Eq_uv) s0)
  | UFixN s0 s1 =>
      congr_UFixN (eq_refl s0)
        (rinst_inst_uc (upRen_uv_uv xi_uv) (up_uv_uv sigma_uv)
           (rinstInst_up_uv_uv _ _ Eq_uv) s1)
  end.

Lemma rinstInst'_uv (xi_uv : nat -> nat) (s : uv) :
  ren_uv xi_uv s = subst_uv (funcomp (var_uv) xi_uv) s.
Proof.
exact (rinst_inst_uv xi_uv _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_uv_pointwise (xi_uv : nat -> nat) :
  pointwise_relation _ eq (ren_uv xi_uv) (subst_uv (funcomp (var_uv) xi_uv)).
Proof.
exact (fun s => rinst_inst_uv xi_uv _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_uc (xi_uv : nat -> nat) (s : uc) :
  ren_uc xi_uv s = subst_uc (funcomp (var_uv) xi_uv) s.
Proof.
exact (rinst_inst_uc xi_uv _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_uc_pointwise (xi_uv : nat -> nat) :
  pointwise_relation _ eq (ren_uc xi_uv) (subst_uc (funcomp (var_uv) xi_uv)).
Proof.
exact (fun s => rinst_inst_uc xi_uv _ (fun n => eq_refl) s).
Qed.

Lemma instId'_uv (s : uv) : subst_uv (var_uv) s = s.
Proof.
exact (idSubst_uv (var_uv) (fun n => eq_refl) s).
Qed.

Lemma instId'_uv_pointwise : pointwise_relation _ eq (subst_uv (var_uv)) id.
Proof.
exact (fun s => idSubst_uv (var_uv) (fun n => eq_refl) s).
Qed.

Lemma instId'_uc (s : uc) : subst_uc (var_uv) s = s.
Proof.
exact (idSubst_uc (var_uv) (fun n => eq_refl) s).
Qed.

Lemma instId'_uc_pointwise : pointwise_relation _ eq (subst_uc (var_uv)) id.
Proof.
exact (fun s => idSubst_uc (var_uv) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_uv (s : uv) : ren_uv id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_uv s) (rinstInst'_uv id s)).
Qed.

Lemma rinstId'_uv_pointwise : pointwise_relation _ eq (@ren_uv id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_uv s) (rinstInst'_uv id s)).
Qed.

Lemma rinstId'_uc (s : uc) : ren_uc id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_uc s) (rinstInst'_uc id s)).
Qed.

Lemma rinstId'_uc_pointwise : pointwise_relation _ eq (@ren_uc id) id.
Proof.
exact (fun s => eq_ind_r (fun t => t = s) (instId'_uc s) (rinstInst'_uc id s)).
Qed.

Lemma varL'_uv (sigma_uv : nat -> uv) (x : nat) :
  subst_uv sigma_uv (var_uv x) = sigma_uv x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_uv_pointwise (sigma_uv : nat -> uv) :
  pointwise_relation _ eq (funcomp (subst_uv sigma_uv) (var_uv)) sigma_uv.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_uv (xi_uv : nat -> nat) (x : nat) :
  ren_uv xi_uv (var_uv x) = var_uv (xi_uv x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_uv_pointwise (xi_uv : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_uv xi_uv) (var_uv))
    (funcomp (var_uv) xi_uv).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_uc X Y :=
    up_uc : X -> Y.

Class Up_uv X Y :=
    up_uv : X -> Y.

#[global] Instance Subst_uc : (Subst1 _ _ _) := @subst_uc.

#[global] Instance Subst_uv : (Subst1 _ _ _) := @subst_uv.

#[global] Instance Up_uv_uv : (Up_uv _ _) := @up_uv_uv.

#[global] Instance Ren_uc : (Ren1 _ _ _) := @ren_uc.

#[global] Instance Ren_uv : (Ren1 _ _ _) := @ren_uv.

#[global]
Instance VarInstance_uv : (Var _ _) := @var_uv.

Notation "s [ sigma_uv ]" := (subst_uc sigma_uv s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__uc" := up_uc (only printing)  : subst_scope.

Notation "s [ sigma_uv ]" := (subst_uv sigma_uv s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__uv" := up_uv (only printing)  : subst_scope.

Notation "↑__uv" := up_uv_uv (only printing)  : subst_scope.

Notation "s ⟨ xi_uv ⟩" := (ren_uc xi_uv s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_uv ⟩" := (ren_uv xi_uv s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_uv ( at level 1, only printing)  : subst_scope.

Notation "x '__uv'" := (@ids _ _ VarInstance_uv x)
( at level 5, format "x __uv", only printing)  : subst_scope.

Notation "x '__uv'" := (var_uv x) ( at level 5, format "x __uv")  :
subst_scope.

#[global]
Instance subst_uc_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_uc)).
Proof.
exact (fun f_uv g_uv Eq_uv s t Eq_st =>
       eq_ind s (fun t' => subst_uc f_uv s = subst_uc g_uv t')
         (ext_uc f_uv g_uv Eq_uv s) t Eq_st).
Qed.

#[global]
Instance subst_uc_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_uc)).
Proof.
exact (fun f_uv g_uv Eq_uv s => ext_uc f_uv g_uv Eq_uv s).
Qed.

#[global]
Instance subst_uv_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_uv)).
Proof.
exact (fun f_uv g_uv Eq_uv s t Eq_st =>
       eq_ind s (fun t' => subst_uv f_uv s = subst_uv g_uv t')
         (ext_uv f_uv g_uv Eq_uv s) t Eq_st).
Qed.

#[global]
Instance subst_uv_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_uv)).
Proof.
exact (fun f_uv g_uv Eq_uv s => ext_uv f_uv g_uv Eq_uv s).
Qed.

#[global]
Instance ren_uc_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_uc)).
Proof.
exact (fun f_uv g_uv Eq_uv s t Eq_st =>
       eq_ind s (fun t' => ren_uc f_uv s = ren_uc g_uv t')
         (extRen_uc f_uv g_uv Eq_uv s) t Eq_st).
Qed.

#[global]
Instance ren_uc_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_uc)).
Proof.
exact (fun f_uv g_uv Eq_uv s => extRen_uc f_uv g_uv Eq_uv s).
Qed.

#[global]
Instance ren_uv_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq)) (@ren_uv)).
Proof.
exact (fun f_uv g_uv Eq_uv s t Eq_st =>
       eq_ind s (fun t' => ren_uv f_uv s = ren_uv g_uv t')
         (extRen_uv f_uv g_uv Eq_uv s) t Eq_st).
Qed.

#[global]
Instance ren_uv_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_uv)).
Proof.
exact (fun f_uv g_uv Eq_uv s => extRen_uv f_uv g_uv Eq_uv s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_uv, Var, ids, Ren_uv, Ren1, ren1,
                      Ren_uc, Ren1, ren1, Up_uv_uv, Up_uv, up_uv, Subst_uv,
                      Subst1, subst1, Subst_uc, Subst1, subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_uv, Var, ids,
                                            Ren_uv, Ren1, ren1, Ren_uc, Ren1,
                                            ren1, Up_uv_uv, Up_uv, up_uv,
                                            Subst_uv, Subst1, subst1,
                                            Subst_uc, Subst1, subst1 
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_uc_pointwise
                 | progress setoid_rewrite substSubst_uc
                 | progress setoid_rewrite substSubst_uv_pointwise
                 | progress setoid_rewrite substSubst_uv
                 | progress setoid_rewrite substRen_uc_pointwise
                 | progress setoid_rewrite substRen_uc
                 | progress setoid_rewrite substRen_uv_pointwise
                 | progress setoid_rewrite substRen_uv
                 | progress setoid_rewrite renSubst_uc_pointwise
                 | progress setoid_rewrite renSubst_uc
                 | progress setoid_rewrite renSubst_uv_pointwise
                 | progress setoid_rewrite renSubst_uv
                 | progress setoid_rewrite renRen'_uc_pointwise
                 | progress setoid_rewrite renRen_uc
                 | progress setoid_rewrite renRen'_uv_pointwise
                 | progress setoid_rewrite renRen_uv
                 | progress setoid_rewrite varLRen'_uv_pointwise
                 | progress setoid_rewrite varLRen'_uv
                 | progress setoid_rewrite varL'_uv_pointwise
                 | progress setoid_rewrite varL'_uv
                 | progress setoid_rewrite rinstId'_uc_pointwise
                 | progress setoid_rewrite rinstId'_uc
                 | progress setoid_rewrite rinstId'_uv_pointwise
                 | progress setoid_rewrite rinstId'_uv
                 | progress setoid_rewrite instId'_uc_pointwise
                 | progress setoid_rewrite instId'_uc
                 | progress setoid_rewrite instId'_uv_pointwise
                 | progress setoid_rewrite instId'_uv
                 | progress unfold up_uv_uv, upRen_uv_uv, up_ren
                 | progress cbn[subst_uc subst_uv ren_uc ren_uv]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_uv, Var, ids, Ren_uv, Ren1, ren1, Ren_uc,
                  Ren1, ren1, Up_uv_uv, Up_uv, up_uv, Subst_uv, Subst1,
                  subst1, Subst_uc, Subst1, subst1 in *; asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_uc_pointwise;
                  try setoid_rewrite rinstInst'_uc;
                  try setoid_rewrite rinstInst'_uv_pointwise;
                  try setoid_rewrite rinstInst'_uv.

Ltac renamify := auto_unfold; try setoid_rewrite_left rinstInst'_uc_pointwise;
                  try setoid_rewrite_left rinstInst'_uc;
                  try setoid_rewrite_left rinstInst'_uv_pointwise;
                  try setoid_rewrite_left rinstInst'_uv.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_uc: rewrite.

#[global] Hint Opaque subst_uv: rewrite.

#[global] Hint Opaque ren_uc: rewrite.

#[global] Hint Opaque ren_uv: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

