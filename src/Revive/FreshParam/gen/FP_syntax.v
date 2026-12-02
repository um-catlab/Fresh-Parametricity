Require Import Revive.gen.core Revive.gen.unscoped.

Require Import Setoid Morphisms Relation_Definitions.


Module Core.

Inductive vty : Type :=
  | var_vty : nat -> vty
  | TBool : vty
  | TProd : vty -> vty -> vty
  | TU : cty -> vty
  | TCase : vty -> vty
  | TOSum : vty
with cty : Type :=
  | var_cty : nat -> cty
  | TObs : cty
  | TArr : vty -> cty -> cty
  | TAllV : cty -> cty
  | TAllC : cty -> cty.

Lemma congr_TBool : TBool = TBool.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TProd {s0 : vty} {s1 : vty} {t0 : vty} {t1 : vty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TProd s0 s1 = TProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TProd x s1) H0))
         (ap (fun x => TProd t0 x) H1)).
Qed.

Lemma congr_TU {s0 : cty} {t0 : cty} (H0 : s0 = t0) : TU s0 = TU t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TU x) H0)).
Qed.

Lemma congr_TCase {s0 : vty} {t0 : vty} (H0 : s0 = t0) : TCase s0 = TCase t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TCase x) H0)).
Qed.

Lemma congr_TOSum : TOSum = TOSum.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TObs : TObs = TObs.
Proof.
exact (eq_refl).
Qed.

Lemma congr_TArr {s0 : vty} {s1 : cty} {t0 : vty} {t1 : cty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TArr s0 s1 = TArr t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TArr x s1) H0))
         (ap (fun x => TArr t0 x) H1)).
Qed.

Lemma congr_TAllV {s0 : cty} {t0 : cty} (H0 : s0 = t0) : TAllV s0 = TAllV t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllV x) H0)).
Qed.

Lemma congr_TAllC {s0 : cty} {t0 : cty} (H0 : s0 = t0) : TAllC s0 = TAllC t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TAllC x) H0)).
Qed.

Lemma upRen_vty_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Lemma upRen_vty_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : vty)
{struct s} : vty :=
  match s with
  | var_vty s0 => var_vty (xi_vty s0)
  | TBool => TBool
  | TProd s0 s1 =>
      TProd (ren_vty xi_vty xi_cty s0) (ren_vty xi_vty xi_cty s1)
  | TU s0 => TU (ren_cty xi_vty xi_cty s0)
  | TCase s0 => TCase (ren_vty xi_vty xi_cty s0)
  | TOSum => TOSum
  end
with ren_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : cty) {struct s}
   : cty :=
  match s with
  | var_cty s0 => var_cty (xi_cty s0)
  | TObs => TObs
  | TArr s0 s1 => TArr (ren_vty xi_vty xi_cty s0) (ren_cty xi_vty xi_cty s1)
  | TAllV s0 =>
      TAllV (ren_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty) s0)
  | TAllC s0 =>
      TAllC (ren_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty) s0)
  end.

Lemma up_vty_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (scons (var_vty var_zero) (funcomp (ren_vty shift id) sigma)).
Defined.

Lemma up_vty_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty shift id) sigma).
Defined.

Lemma up_cty_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id shift) sigma).
Defined.

Lemma up_cty_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (scons (var_cty var_zero) (funcomp (ren_cty id shift) sigma)).
Defined.

Fixpoint subst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(s : vty) {struct s} : vty :=
  match s with
  | var_vty s0 => sigma_vty s0
  | TBool => TBool
  | TProd s0 s1 =>
      TProd (subst_vty sigma_vty sigma_cty s0)
        (subst_vty sigma_vty sigma_cty s1)
  | TU s0 => TU (subst_cty sigma_vty sigma_cty s0)
  | TCase s0 => TCase (subst_vty sigma_vty sigma_cty s0)
  | TOSum => TOSum
  end
with subst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (s : cty)
{struct s} : cty :=
  match s with
  | var_cty s0 => sigma_cty s0
  | TObs => TObs
  | TArr s0 s1 =>
      TArr (subst_vty sigma_vty sigma_cty s0)
        (subst_cty sigma_vty sigma_cty s1)
  | TAllV s0 =>
      TAllV (subst_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty) s0)
  | TAllC s0 =>
      TAllC (subst_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty) s0)
  end.

Lemma upId_vty_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_vty_vty sigma x = var_vty x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upId_vty_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_vty_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma upId_cty_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_cty_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma upId_cty_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_cty_cty sigma x = var_cty x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x) (s : vty) {struct s} :
subst_vty sigma_vty sigma_cty s = s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TU s0 => congr_TU (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with idSubst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x) (s : cty) {struct s} :
subst_cty sigma_vty sigma_cty s = s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (idSubst_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (upId_vty_vty _ Eq_vty) (upId_vty_cty _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (idSubst_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (upId_cty_vty _ Eq_vty) (upId_cty_cty _ Eq_cty) s0)
  end.

Lemma upExtRen_vty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_vty xi x = upRen_vty_vty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Lemma upExtRen_vty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_cty xi x = upRen_vty_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_vty xi x = upRen_cty_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_cty xi x = upRen_cty_cty zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x) (s : vty) {struct s} :
ren_vty xi_vty xi_cty s = ren_vty zeta_vty zeta_cty s :=
  match s with
  | var_vty s0 => ap (var_vty) (Eq_vty s0)
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with extRen_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x) (s : cty) {struct s} :
ren_cty xi_vty xi_cty s = ren_cty zeta_vty zeta_cty s :=
  match s with
  | var_cty s0 => ap (var_cty) (Eq_cty s0)
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (extRen_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (extRen_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty) s0)
  end.

Lemma upExt_vty_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_vty sigma x = up_vty_vty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma upExt_vty_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_cty sigma x = up_vty_cty tau x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma upExt_cty_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_vty sigma x = up_cty_vty tau x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma upExt_cty_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_cty sigma x = up_cty_cty tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x) (s : vty) {struct s} :
subst_vty sigma_vty sigma_cty s = subst_vty tau_vty tau_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with ext_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x) (s : cty) {struct s} :
subst_cty sigma_vty sigma_cty s = subst_cty tau_vty tau_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (ext_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (upExt_vty_vty _ _ Eq_vty) (upExt_vty_cty _ _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (ext_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (upExt_cty_vty _ _ Eq_vty) (upExt_cty_cty _ _ Eq_cty) s0)
  end.

Lemma up_ren_ren_vty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_vty zeta) (upRen_vty_vty xi) x = upRen_vty_vty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Lemma up_ren_ren_vty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_cty zeta) (upRen_vty_cty xi) x = upRen_vty_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_vty zeta) (upRen_cty_vty xi) x = upRen_cty_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_cty zeta) (upRen_cty_cty xi) x = upRen_cty_cty rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x) (s : vty) {struct
 s} :
ren_vty zeta_vty zeta_cty (ren_vty xi_vty xi_cty s) =
ren_vty rho_vty rho_cty s :=
  match s with
  | var_vty s0 => ap (var_vty) (Eq_vty s0)
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with compRenRen_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x) (s : cty) {struct
 s} :
ren_cty zeta_vty zeta_cty (ren_cty xi_vty xi_cty s) =
ren_cty rho_vty rho_cty s :=
  match s with
  | var_cty s0 => ap (var_cty) (Eq_cty s0)
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (compRenRen_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (up_ren_ren _ _ _ Eq_vty) Eq_cty s0)
  | TAllC s0 =>
      congr_TAllC
        (compRenRen_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty) Eq_vty
           (up_ren_ren _ _ _ Eq_cty) s0)
  end.

Lemma up_ren_subst_vty_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_vty tau) (upRen_vty_vty xi) x = up_vty_vty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma up_ren_subst_vty_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_cty tau) (upRen_vty_cty xi) x = up_vty_cty theta x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_vty tau) (upRen_cty_vty xi) x = up_cty_vty theta x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma up_ren_subst_cty_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_cty tau) (upRen_cty_cty xi) x = up_cty_cty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x) (s : vty) {struct
 s} :
subst_vty tau_vty tau_cty (ren_vty xi_vty xi_cty s) =
subst_vty theta_vty theta_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with compRenSubst_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x) (s : cty) {struct
 s} :
subst_cty tau_vty tau_cty (ren_cty xi_vty xi_cty s) =
subst_cty theta_vty theta_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (compRenSubst_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_vty theta_vty)
           (up_vty_cty theta_cty) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (compRenSubst_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_vty theta_vty)
           (up_cty_cty theta_cty) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty) s0)
  end.

Lemma up_subst_ren_vty_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty))
    (up_vty_vty sigma) x = up_vty_vty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_vty shift id (upRen_vty_vty zeta_vty)
                (upRen_vty_cty zeta_cty) (funcomp shift zeta_vty)
                (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_vty zeta_vty zeta_cty shift id
                      (funcomp shift zeta_vty) (funcomp id zeta_cty)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_vty shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_ren_vty_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty))
    (up_vty_cty sigma) x = up_vty_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty shift id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (funcomp shift zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty shift id
                  (funcomp shift zeta_vty) (funcomp id zeta_cty)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_cty shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty))
    (up_cty_vty sigma) x = up_cty_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id shift (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp shift zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id shift
                  (funcomp id zeta_vty) (funcomp shift zeta_cty)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vty id shift) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty))
    (up_cty_cty sigma) x = up_cty_cty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_cty id shift (upRen_cty_vty zeta_vty)
                (upRen_cty_cty zeta_cty) (funcomp id zeta_vty)
                (funcomp shift zeta_cty) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_cty zeta_vty zeta_cty id shift
                      (funcomp id zeta_vty) (funcomp shift zeta_cty)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_cty id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(s : vty) {struct s} :
ren_vty zeta_vty zeta_cty (subst_vty sigma_vty sigma_cty s) =
subst_vty theta_vty theta_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with compSubstRen_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(s : cty) {struct s} :
ren_cty zeta_vty zeta_cty (subst_cty sigma_vty sigma_cty s) =
subst_cty theta_vty theta_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (compSubstRen_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (compSubstRen_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty) s0)
  end.

Lemma up_subst_subst_vty_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_vty_vty tau_vty) (up_vty_cty tau_cty))
    (up_vty_vty sigma) x = up_vty_vty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_vty shift id (up_vty_vty tau_vty)
                (up_vty_cty tau_cty) (funcomp (up_vty_vty tau_vty) shift)
                (funcomp (up_vty_cty tau_cty) id) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_vty tau_vty tau_cty shift id
                      (funcomp (ren_vty shift id) tau_vty)
                      (funcomp (ren_cty shift id) tau_cty) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_vty shift id) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma up_subst_subst_vty_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_vty_vty tau_vty) (up_vty_cty tau_cty))
    (up_vty_cty sigma) x = up_vty_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty shift id (up_vty_vty tau_vty) (up_vty_cty tau_cty)
            (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty shift id
                  (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_cty shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_cty_vty tau_vty) (up_cty_cty tau_cty))
    (up_cty_vty sigma) x = up_cty_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id shift (up_cty_vty tau_vty) (up_cty_cty tau_cty)
            (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id shift
                  (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_vty id shift) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_cty_vty tau_vty) (up_cty_cty tau_cty))
    (up_cty_cty sigma) x = up_cty_cty theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_cty id shift (up_cty_vty tau_vty)
                (up_cty_cty tau_cty) (funcomp (up_cty_vty tau_vty) id)
                (funcomp (up_cty_cty tau_cty) shift) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_cty tau_vty tau_cty id shift
                      (funcomp (ren_vty id shift) tau_vty)
                      (funcomp (ren_cty id shift) tau_cty) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_cty id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(s : vty) {struct s} :
subst_vty tau_vty tau_cty (subst_vty sigma_vty sigma_cty s) =
subst_vty theta_vty theta_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with compSubstSubst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(s : cty) {struct s} :
subst_cty tau_vty tau_cty (subst_cty sigma_vty sigma_cty s) =
subst_cty theta_vty theta_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (compSubstSubst_cty (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_vty theta_vty)
           (up_vty_cty theta_cty) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (compSubstSubst_cty (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_vty theta_vty)
           (up_cty_cty theta_cty) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty) s0)
  end.

Lemma renRen_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : vty) :
  ren_vty zeta_vty zeta_cty (ren_vty xi_vty xi_cty s) =
  ren_vty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty) s.
Proof.
exact (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vty zeta_vty zeta_cty) (ren_vty xi_vty xi_cty))
    (ren_vty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)).
Proof.
exact (fun s =>
       compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : cty) :
  ren_cty zeta_vty zeta_cty (ren_cty xi_vty xi_cty s) =
  ren_cty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty) s.
Proof.
exact (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_cty zeta_vty zeta_cty) (ren_cty xi_vty xi_cty))
    (ren_cty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)).
Proof.
exact (fun s =>
       compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : vty) :
  subst_vty tau_vty tau_cty (ren_vty xi_vty xi_cty s) =
  subst_vty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty) s.
Proof.
exact (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_vty tau_vty tau_cty) (ren_vty xi_vty xi_cty))
    (subst_vty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)).
Proof.
exact (fun s =>
       compRenSubst_vty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : cty) :
  subst_cty tau_vty tau_cty (ren_cty xi_vty xi_cty s) =
  subst_cty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty) s.
Proof.
exact (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_cty tau_vty tau_cty) (ren_cty xi_vty xi_cty))
    (subst_cty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)).
Proof.
exact (fun s =>
       compRenSubst_cty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : vty) :
  ren_vty zeta_vty zeta_cty (subst_vty sigma_vty sigma_cty s) =
  subst_vty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty) s.
Proof.
exact (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_vty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vty zeta_vty zeta_cty) (subst_vty sigma_vty sigma_cty))
    (subst_vty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : cty) :
  ren_cty zeta_vty zeta_cty (subst_cty sigma_vty sigma_cty s) =
  subst_cty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty) s.
Proof.
exact (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_cty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_cty zeta_vty zeta_cty) (subst_cty sigma_vty sigma_cty))
    (subst_cty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : vty) :
  subst_vty tau_vty tau_cty (subst_vty sigma_vty sigma_cty s) =
  subst_vty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty) s.
Proof.
exact (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_vty tau_vty tau_cty) (subst_vty sigma_vty sigma_cty))
    (subst_vty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : cty) :
  subst_cty tau_vty tau_cty (subst_cty sigma_vty sigma_cty s) =
  subst_cty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty) s.
Proof.
exact (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_cty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_cty tau_vty tau_cty) (subst_cty sigma_vty sigma_cty))
    (subst_cty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_vty_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_vty_vty xi) x = up_vty_vty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vty shift id) (Eq n')
       | O => eq_refl
       end).
Qed.

Lemma rinstInst_up_vty_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_vty_cty xi) x = up_vty_cty sigma x.
Proof.
exact (fun n => ap (ren_cty shift id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_cty_vty xi) x = up_cty_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id shift) (Eq n)).
Qed.

Lemma rinstInst_up_cty_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_cty_cty xi) x = up_cty_cty sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_cty id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x) (s : vty)
{struct s} : ren_vty xi_vty xi_cty s = subst_vty sigma_vty sigma_cty s :=
  match s with
  | var_vty s0 => Eq_vty s0
  | TBool => congr_TBool
  | TProd s0 s1 =>
      congr_TProd
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TU s0 =>
      congr_TU
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | TCase s0 =>
      congr_TCase
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
  | TOSum => congr_TOSum
  end
with rinst_inst_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x) (s : cty)
{struct s} : ren_cty xi_vty xi_cty s = subst_cty sigma_vty sigma_cty s :=
  match s with
  | var_cty s0 => Eq_cty s0
  | TObs => congr_TObs
  | TArr s0 s1 =>
      congr_TArr
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TAllV s0 =>
      congr_TAllV
        (rinst_inst_cty (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty) s0)
  | TAllC s0 =>
      congr_TAllC
        (rinst_inst_cty (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty) s0)
  end.

Lemma rinstInst'_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : vty) :
  ren_vty xi_vty xi_cty s =
  subst_vty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty) s.
Proof.
exact (rinst_inst_vty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (ren_vty xi_vty xi_cty)
    (subst_vty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)).
Proof.
exact (fun s =>
       rinst_inst_vty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : cty) :
  ren_cty xi_vty xi_cty s =
  subst_cty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty) s.
Proof.
exact (rinst_inst_cty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (ren_cty xi_vty xi_cty)
    (subst_cty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)).
Proof.
exact (fun s =>
       rinst_inst_cty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_vty (s : vty) : subst_vty (var_vty) (var_cty) s = s.
Proof.
exact (idSubst_vty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_vty_pointwise :
  pointwise_relation _ eq (subst_vty (var_vty) (var_cty)) id.
Proof.
exact (fun s =>
       idSubst_vty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_cty (s : cty) : subst_cty (var_vty) (var_cty) s = s.
Proof.
exact (idSubst_cty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_cty_pointwise :
  pointwise_relation _ eq (subst_cty (var_vty) (var_cty)) id.
Proof.
exact (fun s =>
       idSubst_cty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstId'_vty (s : vty) : ren_vty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_vty s) (rinstInst'_vty id id s)).
Qed.

Lemma rinstId'_vty_pointwise : pointwise_relation _ eq (@ren_vty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_vty s) (rinstInst'_vty id id s)).
Qed.

Lemma rinstId'_cty (s : cty) : ren_cty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_cty s) (rinstInst'_cty id id s)).
Qed.

Lemma rinstId'_cty_pointwise : pointwise_relation _ eq (@ren_cty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_cty s) (rinstInst'_cty id id s)).
Qed.

Lemma varL'_vty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (x : nat) :
  subst_vty sigma_vty sigma_cty (var_vty x) = sigma_vty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_vty_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) :
  pointwise_relation _ eq (funcomp (subst_vty sigma_vty sigma_cty) (var_vty))
    sigma_vty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varL'_cty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) (x : nat) :
  subst_cty sigma_vty sigma_cty (var_cty x) = sigma_cty x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_cty_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty) :
  pointwise_relation _ eq (funcomp (subst_cty sigma_vty sigma_cty) (var_cty))
    sigma_cty.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_vty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (x : nat) :
  ren_vty xi_vty xi_cty (var_vty x) = var_vty (xi_vty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_vty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_vty xi_vty xi_cty) (var_vty))
    (funcomp (var_vty) xi_vty).
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_cty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (x : nat) :
  ren_cty xi_vty xi_cty (var_cty x) = var_cty (xi_cty x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_cty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_cty xi_vty xi_cty) (var_cty))
    (funcomp (var_cty) xi_cty).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive vl : Type :=
  | var_vl : nat -> vl
  | VTru : vl
  | VFls : vl
  | VPair : vl -> vl -> vl
  | VThunk : cm -> vl
  | VInj : vl -> vl -> vl
  | VName : nat -> vl
with cm : Type :=
  | Force : vl -> cm
  | Lam : vty -> cm -> cm
  | App : cm -> vl -> cm
  | TLamV : cm -> cm
  | TAppV : cm -> vty -> cm
  | TLamC : cm -> cm
  | TAppC : cm -> cty -> cm
  | RecB : vl -> cm -> cm -> cm
  | RecProd : vl -> cm -> cm
  | Halt : vl -> cm
  | Err : cm
  | Fix : cty -> cm -> cm
  | New : vty -> cm -> cm
  | RecOSum : vl -> vl -> cm -> cm -> cm.

Lemma congr_VTru : VTru = VTru.
Proof.
exact (eq_refl).
Qed.

Lemma congr_VFls : VFls = VFls.
Proof.
exact (eq_refl).
Qed.

Lemma congr_VPair {s0 : vl} {s1 : vl} {t0 : vl} {t1 : vl} (H0 : s0 = t0)
  (H1 : s1 = t1) : VPair s0 s1 = VPair t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => VPair x s1) H0))
         (ap (fun x => VPair t0 x) H1)).
Qed.

Lemma congr_VThunk {s0 : cm} {t0 : cm} (H0 : s0 = t0) : VThunk s0 = VThunk t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => VThunk x) H0)).
Qed.

Lemma congr_VInj {s0 : vl} {s1 : vl} {t0 : vl} {t1 : vl} (H0 : s0 = t0)
  (H1 : s1 = t1) : VInj s0 s1 = VInj t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => VInj x s1) H0))
         (ap (fun x => VInj t0 x) H1)).
Qed.

Lemma congr_VName {s0 : nat} {t0 : nat} (H0 : s0 = t0) : VName s0 = VName t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => VName x) H0)).
Qed.

Lemma congr_Force {s0 : vl} {t0 : vl} (H0 : s0 = t0) : Force s0 = Force t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Force x) H0)).
Qed.

Lemma congr_Lam {s0 : vty} {s1 : cm} {t0 : vty} {t1 : cm} (H0 : s0 = t0)
  (H1 : s1 = t1) : Lam s0 s1 = Lam t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Lam x s1) H0))
         (ap (fun x => Lam t0 x) H1)).
Qed.

Lemma congr_App {s0 : cm} {s1 : vl} {t0 : cm} {t1 : vl} (H0 : s0 = t0)
  (H1 : s1 = t1) : App s0 s1 = App t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => App x s1) H0))
         (ap (fun x => App t0 x) H1)).
Qed.

Lemma congr_TLamV {s0 : cm} {t0 : cm} (H0 : s0 = t0) : TLamV s0 = TLamV t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TLamV x) H0)).
Qed.

Lemma congr_TAppV {s0 : cm} {s1 : vty} {t0 : cm} {t1 : vty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TAppV s0 s1 = TAppV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TAppV x s1) H0))
         (ap (fun x => TAppV t0 x) H1)).
Qed.

Lemma congr_TLamC {s0 : cm} {t0 : cm} (H0 : s0 = t0) : TLamC s0 = TLamC t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => TLamC x) H0)).
Qed.

Lemma congr_TAppC {s0 : cm} {s1 : cty} {t0 : cm} {t1 : cty} (H0 : s0 = t0)
  (H1 : s1 = t1) : TAppC s0 s1 = TAppC t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => TAppC x s1) H0))
         (ap (fun x => TAppC t0 x) H1)).
Qed.

Lemma congr_RecB {s0 : vl} {s1 : cm} {s2 : cm} {t0 : vl} {t1 : cm} {t2 : cm}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  RecB s0 s1 s2 = RecB t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => RecB x s1 s2) H0))
            (ap (fun x => RecB t0 x s2) H1)) (ap (fun x => RecB t0 t1 x) H2)).
Qed.

Lemma congr_RecProd {s0 : vl} {s1 : cm} {t0 : vl} {t1 : cm} (H0 : s0 = t0)
  (H1 : s1 = t1) : RecProd s0 s1 = RecProd t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => RecProd x s1) H0))
         (ap (fun x => RecProd t0 x) H1)).
Qed.

Lemma congr_Halt {s0 : vl} {t0 : vl} (H0 : s0 = t0) : Halt s0 = Halt t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => Halt x) H0)).
Qed.

Lemma congr_Err : Err = Err.
Proof.
exact (eq_refl).
Qed.

Lemma congr_Fix {s0 : cty} {s1 : cm} {t0 : cty} {t1 : cm} (H0 : s0 = t0)
  (H1 : s1 = t1) : Fix s0 s1 = Fix t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => Fix x s1) H0))
         (ap (fun x => Fix t0 x) H1)).
Qed.

Lemma congr_New {s0 : vty} {s1 : cm} {t0 : vty} {t1 : cm} (H0 : s0 = t0)
  (H1 : s1 = t1) : New s0 s1 = New t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => New x s1) H0))
         (ap (fun x => New t0 x) H1)).
Qed.

Lemma congr_RecOSum {s0 : vl} {s1 : vl} {s2 : cm} {s3 : cm} {t0 : vl}
  {t1 : vl} {t2 : cm} {t3 : cm} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2)
  (H3 : s3 = t3) : RecOSum s0 s1 s2 s3 = RecOSum t0 t1 t2 t3.
Proof.
exact (eq_trans
         (eq_trans
            (eq_trans
               (eq_trans eq_refl (ap (fun x => RecOSum x s1 s2 s3) H0))
               (ap (fun x => RecOSum t0 x s2 s3) H1))
            (ap (fun x => RecOSum t0 t1 x s3) H2))
         (ap (fun x => RecOSum t0 t1 t2 x) H3)).
Qed.

Lemma upRen_vty_vl (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_vl (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vl_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vl_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vl_vl (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (s : vl) {struct s} : vl :=
  match s with
  | var_vl s0 => var_vl (xi_vl s0)
  | VTru => VTru
  | VFls => VFls
  | VPair s0 s1 =>
      VPair (ren_vl xi_vty xi_cty xi_vl s0) (ren_vl xi_vty xi_cty xi_vl s1)
  | VThunk s0 => VThunk (ren_cm xi_vty xi_cty xi_vl s0)
  | VInj s0 s1 =>
      VInj (ren_vl xi_vty xi_cty xi_vl s0) (ren_vl xi_vty xi_cty xi_vl s1)
  | VName s0 => VName s0
  end
with ren_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat) (xi_vl : nat -> nat)
(s : cm) {struct s} : cm :=
  match s with
  | Force s0 => Force (ren_vl xi_vty xi_cty xi_vl s0)
  | Lam s0 s1 =>
      Lam (ren_vty xi_vty xi_cty s0)
        (ren_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) s1)
  | App s0 s1 =>
      App (ren_cm xi_vty xi_cty xi_vl s0) (ren_vl xi_vty xi_cty xi_vl s1)
  | TLamV s0 =>
      TLamV
        (ren_cm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) s0)
  | TAppV s0 s1 =>
      TAppV (ren_cm xi_vty xi_cty xi_vl s0) (ren_vty xi_vty xi_cty s1)
  | TLamC s0 =>
      TLamC
        (ren_cm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) s0)
  | TAppC s0 s1 =>
      TAppC (ren_cm xi_vty xi_cty xi_vl s0) (ren_cty xi_vty xi_cty s1)
  | RecB s0 s1 s2 =>
      RecB (ren_vl xi_vty xi_cty xi_vl s0) (ren_cm xi_vty xi_cty xi_vl s1)
        (ren_cm xi_vty xi_cty xi_vl s2)
  | RecProd s0 s1 =>
      RecProd (ren_vl xi_vty xi_cty xi_vl s0)
        (ren_cm (upRen_vl_vty (upRen_vl_vty xi_vty))
           (upRen_vl_cty (upRen_vl_cty xi_cty))
           (upRen_vl_vl (upRen_vl_vl xi_vl)) s1)
  | Halt s0 => Halt (ren_vl xi_vty xi_cty xi_vl s0)
  | Err => Err
  | Fix s0 s1 =>
      Fix (ren_cty xi_vty xi_cty s0)
        (ren_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) s1)
  | New s0 s1 =>
      New (ren_vty xi_vty xi_cty s0)
        (ren_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      RecOSum (ren_vl xi_vty xi_cty xi_vl s0) (ren_vl xi_vty xi_cty xi_vl s1)
        (ren_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) s2) (ren_cm xi_vty xi_cty xi_vl s3)
  end.

Lemma up_vty_vl (sigma : nat -> vl) : nat -> vl.
Proof.
exact (funcomp (ren_vl shift id id) sigma).
Defined.

Lemma up_cty_vl (sigma : nat -> vl) : nat -> vl.
Proof.
exact (funcomp (ren_vl id shift id) sigma).
Defined.

Lemma up_vl_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id id) sigma).
Defined.

Lemma up_vl_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty id id) sigma).
Defined.

Lemma up_vl_vl (sigma : nat -> vl) : nat -> vl.
Proof.
exact (scons (var_vl var_zero) (funcomp (ren_vl id id shift) sigma)).
Defined.

Fixpoint subst_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (s : vl) {struct s} : vl :=
  match s with
  | var_vl s0 => sigma_vl s0
  | VTru => VTru
  | VFls => VFls
  | VPair s0 s1 =>
      VPair (subst_vl sigma_vty sigma_cty sigma_vl s0)
        (subst_vl sigma_vty sigma_cty sigma_vl s1)
  | VThunk s0 => VThunk (subst_cm sigma_vty sigma_cty sigma_vl s0)
  | VInj s0 s1 =>
      VInj (subst_vl sigma_vty sigma_cty sigma_vl s0)
        (subst_vl sigma_vty sigma_cty sigma_vl s1)
  | VName s0 => VName s0
  end
with subst_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (s : cm) {struct s} : cm :=
  match s with
  | Force s0 => Force (subst_vl sigma_vty sigma_cty sigma_vl s0)
  | Lam s0 s1 =>
      Lam (subst_vty sigma_vty sigma_cty s0)
        (subst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) s1)
  | App s0 s1 =>
      App (subst_cm sigma_vty sigma_cty sigma_vl s0)
        (subst_vl sigma_vty sigma_cty sigma_vl s1)
  | TLamV s0 =>
      TLamV
        (subst_cm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) s0)
  | TAppV s0 s1 =>
      TAppV (subst_cm sigma_vty sigma_cty sigma_vl s0)
        (subst_vty sigma_vty sigma_cty s1)
  | TLamC s0 =>
      TLamC
        (subst_cm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) s0)
  | TAppC s0 s1 =>
      TAppC (subst_cm sigma_vty sigma_cty sigma_vl s0)
        (subst_cty sigma_vty sigma_cty s1)
  | RecB s0 s1 s2 =>
      RecB (subst_vl sigma_vty sigma_cty sigma_vl s0)
        (subst_cm sigma_vty sigma_cty sigma_vl s1)
        (subst_cm sigma_vty sigma_cty sigma_vl s2)
  | RecProd s0 s1 =>
      RecProd (subst_vl sigma_vty sigma_cty sigma_vl s0)
        (subst_cm (up_vl_vty (up_vl_vty sigma_vty))
           (up_vl_cty (up_vl_cty sigma_cty)) (up_vl_vl (up_vl_vl sigma_vl))
           s1)
  | Halt s0 => Halt (subst_vl sigma_vty sigma_cty sigma_vl s0)
  | Err => Err
  | Fix s0 s1 =>
      Fix (subst_cty sigma_vty sigma_cty s0)
        (subst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) s1)
  | New s0 s1 =>
      New (subst_vty sigma_vty sigma_cty s0)
        (subst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      RecOSum (subst_vl sigma_vty sigma_cty sigma_vl s0)
        (subst_vl sigma_vty sigma_cty sigma_vl s1)
        (subst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) s2) (subst_cm sigma_vty sigma_cty sigma_vl s3)
  end.

Lemma upId_vty_vl (sigma : nat -> vl) (Eq : forall x, sigma x = var_vl x) :
  forall x, up_vty_vl sigma x = var_vl x.
Proof.
exact (fun n => ap (ren_vl shift id id) (Eq n)).
Qed.

Lemma upId_cty_vl (sigma : nat -> vl) (Eq : forall x, sigma x = var_vl x) :
  forall x, up_cty_vl sigma x = var_vl x.
Proof.
exact (fun n => ap (ren_vl id shift id) (Eq n)).
Qed.

Lemma upId_vl_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x) :
  forall x, up_vl_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upId_vl_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x) :
  forall x, up_vl_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upId_vl_vl (sigma : nat -> vl) (Eq : forall x, sigma x = var_vl x) :
  forall x, up_vl_vl sigma x = var_vl x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vl id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_vl : forall x, sigma_vl x = var_vl x) (s : vl) {struct s} :
subst_vl sigma_vty sigma_cty sigma_vl s = s :=
  match s with
  | var_vl s0 => Eq_vl s0
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with idSubst_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_vl : forall x, sigma_vl x = var_vl x) (s : cm) {struct s} :
subst_cm sigma_vty sigma_cty sigma_vl s = s :=
  match s with
  | Force s0 =>
      congr_Force
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upId_vl_vty _ Eq_vty) (upId_vl_cty _ Eq_cty)
           (upId_vl_vl _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (idSubst_cm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (upId_vty_vty _ Eq_vty)
           (upId_vty_cty _ Eq_cty) (upId_vty_vl _ Eq_vl) s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (idSubst_cm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (upId_cty_vty _ Eq_vty)
           (upId_cty_cty _ Eq_cty) (upId_cty_vl _ Eq_vl) s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_cm (up_vl_vty (up_vl_vty sigma_vty))
           (up_vl_cty (up_vl_cty sigma_cty)) (up_vl_vl (up_vl_vl sigma_vl))
           (upId_vl_vty _ (upId_vl_vty _ Eq_vty))
           (upId_vl_cty _ (upId_vl_cty _ Eq_cty))
           (upId_vl_vl _ (upId_vl_vl _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upId_vl_vty _ Eq_vty) (upId_vl_cty _ Eq_cty)
           (upId_vl_vl _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upId_vl_vty _ Eq_vty) (upId_vl_cty _ Eq_cty)
           (upId_vl_vl _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s0)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
        (idSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upId_vl_vty _ Eq_vty) (upId_vl_cty _ Eq_cty)
           (upId_vl_vl _ Eq_vl) s2)
        (idSubst_cm sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s3)
  end.

Lemma upExtRen_vty_vl (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_vl xi x = upRen_vty_vl zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_vl (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_vl xi x = upRen_cty_vl zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vl_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vl_vty xi x = upRen_vl_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vl_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vl_cty xi x = upRen_vl_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vl_vl (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vl_vl xi x = upRen_vl_vl zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_vl : nat -> nat) (Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_vl : forall x, xi_vl x = zeta_vl x) (s : vl) {struct s} :
ren_vl xi_vty xi_cty xi_vl s = ren_vl zeta_vty zeta_cty zeta_vl s :=
  match s with
  | var_vl s0 => ap (var_vl) (Eq_vl s0)
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with extRen_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_vl : nat -> nat) (Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_vl : forall x, xi_vl x = zeta_vl x) (s : cm) {struct s} :
ren_cm xi_vty xi_cty xi_vl s = ren_cm zeta_vty zeta_cty zeta_vl s :=
  match s with
  | Force s0 =>
      congr_Force
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upExtRen_vl_vty _ _ Eq_vty) (upExtRen_vl_cty _ _ Eq_cty)
           (upExtRen_vl_vl _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (extRen_cm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_vl zeta_vl)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty)
           (upExtRen_vty_vl _ _ Eq_vl) s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (extRen_cm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_vl zeta_vl)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty)
           (upExtRen_cty_vl _ _ Eq_vl) s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_cm (upRen_vl_vty (upRen_vl_vty xi_vty))
           (upRen_vl_cty (upRen_vl_cty xi_cty))
           (upRen_vl_vl (upRen_vl_vl xi_vl))
           (upRen_vl_vty (upRen_vl_vty zeta_vty))
           (upRen_vl_cty (upRen_vl_cty zeta_cty))
           (upRen_vl_vl (upRen_vl_vl zeta_vl))
           (upExtRen_vl_vty _ _ (upExtRen_vl_vty _ _ Eq_vty))
           (upExtRen_vl_cty _ _ (upExtRen_vl_cty _ _ Eq_cty))
           (upExtRen_vl_vl _ _ (upExtRen_vl_vl _ _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upExtRen_vl_vty _ _ Eq_vty) (upExtRen_vl_cty _ _ Eq_cty)
           (upExtRen_vl_vl _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upExtRen_vl_vty _ _ Eq_vty) (upExtRen_vl_cty _ _ Eq_cty)
           (upExtRen_vl_vl _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s0)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
        (extRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upExtRen_vl_vty _ _ Eq_vty) (upExtRen_vl_cty _ _ Eq_cty)
           (upExtRen_vl_vl _ _ Eq_vl) s2)
        (extRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s3)
  end.

Lemma upExt_vty_vl (sigma : nat -> vl) (tau : nat -> vl)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_vl sigma x = up_vty_vl tau x.
Proof.
exact (fun n => ap (ren_vl shift id id) (Eq n)).
Qed.

Lemma upExt_cty_vl (sigma : nat -> vl) (tau : nat -> vl)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_vl sigma x = up_cty_vl tau x.
Proof.
exact (fun n => ap (ren_vl id shift id) (Eq n)).
Qed.

Lemma upExt_vl_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vl_vty sigma x = up_vl_vty tau x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upExt_vl_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vl_cty sigma x = up_vl_cty tau x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upExt_vl_vl (sigma : nat -> vl) (tau : nat -> vl)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vl_vl sigma x = up_vl_vl tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vl id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_vl : nat -> vl) (Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_vl : forall x, sigma_vl x = tau_vl x) (s : vl) {struct s} :
subst_vl sigma_vty sigma_cty sigma_vl s = subst_vl tau_vty tau_cty tau_vl s
:=
  match s with
  | var_vl s0 => Eq_vl s0
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with ext_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_vl : nat -> vl) (Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_vl : forall x, sigma_vl x = tau_vl x) (s : cm) {struct s} :
subst_cm sigma_vty sigma_cty sigma_vl s = subst_cm tau_vty tau_cty tau_vl s
:=
  match s with
  | Force s0 =>
      congr_Force
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (upExt_vl_vty _ _ Eq_vty)
           (upExt_vl_cty _ _ Eq_cty) (upExt_vl_vl _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (ext_cm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_vl tau_vl) (upExt_vty_vty _ _ Eq_vty)
           (upExt_vty_cty _ _ Eq_cty) (upExt_vty_vl _ _ Eq_vl) s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (ext_cm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_vl tau_vl) (upExt_cty_vty _ _ Eq_vty)
           (upExt_cty_cty _ _ Eq_cty) (upExt_cty_vl _ _ Eq_vl) s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_cm (up_vl_vty (up_vl_vty sigma_vty))
           (up_vl_cty (up_vl_cty sigma_cty)) (up_vl_vl (up_vl_vl sigma_vl))
           (up_vl_vty (up_vl_vty tau_vty)) (up_vl_cty (up_vl_cty tau_cty))
           (up_vl_vl (up_vl_vl tau_vl))
           (upExt_vl_vty _ _ (upExt_vl_vty _ _ Eq_vty))
           (upExt_vl_cty _ _ (upExt_vl_cty _ _ Eq_cty))
           (upExt_vl_vl _ _ (upExt_vl_vl _ _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (upExt_vl_vty _ _ Eq_vty)
           (upExt_vl_cty _ _ Eq_cty) (upExt_vl_vl _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (upExt_vl_vty _ _ Eq_vty)
           (upExt_vl_cty _ _ Eq_cty) (upExt_vl_vl _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s0)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
        (ext_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (upExt_vl_vty _ _ Eq_vty)
           (upExt_vl_cty _ _ Eq_cty) (upExt_vl_vl _ _ Eq_vl) s2)
        (ext_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s3)
  end.

Lemma up_ren_ren_vty_vl (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_vl zeta) (upRen_vty_vl xi) x = upRen_vty_vl rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_vl (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_vl zeta) (upRen_cty_vl xi) x = upRen_cty_vl rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vl_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vl_vty zeta) (upRen_vl_vty xi) x = upRen_vl_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vl_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vl_cty zeta) (upRen_vl_cty xi) x = upRen_vl_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vl_vl (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x, funcomp (upRen_vl_vl zeta) (upRen_vl_vl xi) x = upRen_vl_vl rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_vl : nat -> nat) (rho_vty : nat -> nat) (rho_cty : nat -> nat)
(rho_vl : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_vl : forall x, funcomp zeta_vl xi_vl x = rho_vl x) (s : vl) {struct s} :
ren_vl zeta_vty zeta_cty zeta_vl (ren_vl xi_vty xi_cty xi_vl s) =
ren_vl rho_vty rho_cty rho_vl s :=
  match s with
  | var_vl s0 => ap (var_vl) (Eq_vl s0)
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with compRenRen_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_vl : nat -> nat) (rho_vty : nat -> nat) (rho_cty : nat -> nat)
(rho_vl : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_vl : forall x, funcomp zeta_vl xi_vl x = rho_vl x) (s : cm) {struct s} :
ren_cm zeta_vty zeta_cty zeta_vl (ren_cm xi_vty xi_cty xi_vl s) =
ren_cm rho_vty rho_cty rho_vl s :=
  match s with
  | Force s0 =>
      congr_Force
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_vty rho_vty) (upRen_vl_cty rho_cty) (upRen_vl_vl rho_vl)
           Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (compRenRen_cm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_vl zeta_vl)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (upRen_vty_vl rho_vl) (up_ren_ren _ _ _ Eq_vty) Eq_cty Eq_vl s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (compRenRen_cm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_vl zeta_vl)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty)
           (upRen_cty_vl rho_vl) Eq_vty (up_ren_ren _ _ _ Eq_cty) Eq_vl s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_cm (upRen_vl_vty (upRen_vl_vty xi_vty))
           (upRen_vl_cty (upRen_vl_cty xi_cty))
           (upRen_vl_vl (upRen_vl_vl xi_vl))
           (upRen_vl_vty (upRen_vl_vty zeta_vty))
           (upRen_vl_cty (upRen_vl_cty zeta_cty))
           (upRen_vl_vl (upRen_vl_vl zeta_vl))
           (upRen_vl_vty (upRen_vl_vty rho_vty))
           (upRen_vl_cty (upRen_vl_cty rho_cty))
           (upRen_vl_vl (upRen_vl_vl rho_vl)) Eq_vty Eq_cty
           (up_ren_ren _ _ _ (up_ren_ren _ _ _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_vty rho_vty) (upRen_vl_cty rho_cty) (upRen_vl_vl rho_vl)
           Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_vty rho_vty) (upRen_vl_cty rho_cty) (upRen_vl_vl rho_vl)
           Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
        (compRenRen_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_vty rho_vty) (upRen_vl_cty rho_cty) (upRen_vl_vl rho_vl)
           Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_vl) s2)
        (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s3)
  end.

Lemma up_ren_subst_vty_vl (xi : nat -> nat) (tau : nat -> vl)
  (theta : nat -> vl) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_vty_vl tau) (upRen_vty_vl xi) x = up_vty_vl theta x.
Proof.
exact (fun n => ap (ren_vl shift id id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_vl (xi : nat -> nat) (tau : nat -> vl)
  (theta : nat -> vl) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_cty_vl tau) (upRen_cty_vl xi) x = up_cty_vl theta x.
Proof.
exact (fun n => ap (ren_vl id shift id) (Eq n)).
Qed.

Lemma up_ren_subst_vl_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_vl_vty tau) (upRen_vl_vty xi) x = up_vl_vty theta x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma up_ren_subst_vl_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_vl_cty tau) (upRen_vl_cty xi) x = up_vl_cty theta x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma up_ren_subst_vl_vl (xi : nat -> nat) (tau : nat -> vl)
  (theta : nat -> vl) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_vl_vl tau) (upRen_vl_vl xi) x = up_vl_vl theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vl id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_vl : nat -> vl) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_vl : nat -> vl)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_vl : forall x, funcomp tau_vl xi_vl x = theta_vl x) (s : vl) {struct s} :
subst_vl tau_vty tau_cty tau_vl (ren_vl xi_vty xi_cty xi_vl s) =
subst_vl theta_vty theta_cty theta_vl s :=
  match s with
  | var_vl s0 => Eq_vl s0
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with compRenSubst_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_vl : nat -> vl) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_vl : nat -> vl)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_vl : forall x, funcomp tau_vl xi_vl x = theta_vl x) (s : cm) {struct s} :
subst_cm tau_vty tau_cty tau_vl (ren_cm xi_vty xi_cty xi_vl s) =
subst_cm theta_vty theta_cty theta_vl s :=
  match s with
  | Force s0 =>
      congr_Force
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_ren_subst_vl_vty _ _ _ Eq_vty)
           (up_ren_subst_vl_cty _ _ _ Eq_cty)
           (up_ren_subst_vl_vl _ _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (compRenSubst_cm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_vl tau_vl) (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_vl theta_vl) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty)
           (up_ren_subst_vty_vl _ _ _ Eq_vl) s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (compRenSubst_cm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_vl tau_vl) (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_vl theta_vl) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty)
           (up_ren_subst_cty_vl _ _ _ Eq_vl) s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_cm (upRen_vl_vty (upRen_vl_vty xi_vty))
           (upRen_vl_cty (upRen_vl_cty xi_cty))
           (upRen_vl_vl (upRen_vl_vl xi_vl)) (up_vl_vty (up_vl_vty tau_vty))
           (up_vl_cty (up_vl_cty tau_cty)) (up_vl_vl (up_vl_vl tau_vl))
           (up_vl_vty (up_vl_vty theta_vty))
           (up_vl_cty (up_vl_cty theta_cty)) (up_vl_vl (up_vl_vl theta_vl))
           (up_ren_subst_vl_vty _ _ _ (up_ren_subst_vl_vty _ _ _ Eq_vty))
           (up_ren_subst_vl_cty _ _ _ (up_ren_subst_vl_cty _ _ _ Eq_cty))
           (up_ren_subst_vl_vl _ _ _ (up_ren_subst_vl_vl _ _ _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_ren_subst_vl_vty _ _ _ Eq_vty)
           (up_ren_subst_vl_cty _ _ _ Eq_cty)
           (up_ren_subst_vl_vl _ _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_ren_subst_vl_vty _ _ _ Eq_vty)
           (up_ren_subst_vl_cty _ _ _ Eq_cty)
           (up_ren_subst_vl_vl _ _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compRenSubst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_ren_subst_vl_vty _ _ _ Eq_vty)
           (up_ren_subst_vl_cty _ _ _ Eq_cty)
           (up_ren_subst_vl_vl _ _ _ Eq_vl) s2)
        (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s3)
  end.

Lemma up_subst_ren_vty_vl (sigma : nat -> vl) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (theta : nat -> vl)
  (Eq : forall x,
        funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma x = theta x) :
  forall x,
  funcomp
    (ren_vl (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
       (upRen_vty_vl zeta_vl)) (up_vty_vl sigma) x = up_vty_vl theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vl shift id id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (upRen_vty_vl zeta_vl)
            (funcomp shift zeta_vty) (funcomp id zeta_cty)
            (funcomp id zeta_vl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vl zeta_vty zeta_cty zeta_vl shift id id
                  (funcomp shift zeta_vty) (funcomp id zeta_cty)
                  (funcomp id zeta_vl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_vl shift id id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_vl (sigma : nat -> vl) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (theta : nat -> vl)
  (Eq : forall x,
        funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma x = theta x) :
  forall x,
  funcomp
    (ren_vl (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
       (upRen_cty_vl zeta_vl)) (up_cty_vl sigma) x = up_cty_vl theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vl id shift id (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (upRen_cty_vl zeta_vl)
            (funcomp id zeta_vty) (funcomp shift zeta_cty)
            (funcomp id zeta_vl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vl zeta_vty zeta_cty zeta_vl id shift id
                  (funcomp id zeta_vty) (funcomp shift zeta_cty)
                  (funcomp id zeta_vl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_vl id shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_vl_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_vl_vty zeta_vty) (upRen_vl_cty zeta_cty))
    (up_vl_vty sigma) x = up_vl_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id id (upRen_vl_vty zeta_vty)
            (upRen_vl_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vl_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_vl_vty zeta_vty) (upRen_vl_cty zeta_cty))
    (up_vl_cty sigma) x = up_vl_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty id id (upRen_vl_vty zeta_vty)
            (upRen_vl_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vl_vl (sigma : nat -> vl) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (theta : nat -> vl)
  (Eq : forall x,
        funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma x = theta x) :
  forall x,
  funcomp
    (ren_vl (upRen_vl_vty zeta_vty) (upRen_vl_cty zeta_cty)
       (upRen_vl_vl zeta_vl)) (up_vl_vl sigma) x = up_vl_vl theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_vl id id shift (upRen_vl_vty zeta_vty)
                (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
                (funcomp id zeta_vty) (funcomp id zeta_cty)
                (funcomp shift zeta_vl) (fun x => eq_refl) (fun x => eq_refl)
                (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_vl zeta_vty zeta_cty zeta_vl id id shift
                      (funcomp id zeta_vty) (funcomp id zeta_cty)
                      (funcomp shift zeta_vl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_vl id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_vl : nat -> nat) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_vl : nat -> vl)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_vl : forall x,
         funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl x = theta_vl x)
(s : vl) {struct s} :
ren_vl zeta_vty zeta_cty zeta_vl (subst_vl sigma_vty sigma_cty sigma_vl s) =
subst_vl theta_vty theta_cty theta_vl s :=
  match s with
  | var_vl s0 => Eq_vl s0
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with compSubstRen_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(zeta_vl : nat -> nat) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_vl : nat -> vl)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_vl : forall x,
         funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl x = theta_vl x)
(s : cm) {struct s} :
ren_cm zeta_vty zeta_cty zeta_vl (subst_cm sigma_vty sigma_cty sigma_vl s) =
subst_cm theta_vty theta_cty theta_vl s :=
  match s with
  | Force s0 =>
      congr_Force
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_subst_ren_vl_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vl_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (compSubstRen_cm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (upRen_vty_vty zeta_vty)
           (upRen_vty_cty zeta_cty) (upRen_vty_vl zeta_vl)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty) (up_vty_vl theta_vl)
           (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vty_vl _ _ _ _ _ Eq_vl) s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (compSubstRen_cm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (upRen_cty_vty zeta_vty)
           (upRen_cty_cty zeta_cty) (upRen_cty_vl zeta_vl)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty) (up_cty_vl theta_vl)
           (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_cty_vl _ _ _ _ _ Eq_vl) s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_cm (up_vl_vty (up_vl_vty sigma_vty))
           (up_vl_cty (up_vl_cty sigma_cty)) (up_vl_vl (up_vl_vl sigma_vl))
           (upRen_vl_vty (upRen_vl_vty zeta_vty))
           (upRen_vl_cty (upRen_vl_cty zeta_cty))
           (upRen_vl_vl (upRen_vl_vl zeta_vl))
           (up_vl_vty (up_vl_vty theta_vty))
           (up_vl_cty (up_vl_cty theta_cty)) (up_vl_vl (up_vl_vl theta_vl))
           (up_subst_ren_vl_vty _ _ _ _ (up_subst_ren_vl_vty _ _ _ _ Eq_vty))
           (up_subst_ren_vl_cty _ _ _ _ (up_subst_ren_vl_cty _ _ _ _ Eq_cty))
           (up_subst_ren_vl_vl _ _ _ _ _ (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl))
           s1)
  | Halt s0 =>
      congr_Halt
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_subst_ren_vl_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vl_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_subst_ren_vl_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vl_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compSubstRen_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_subst_ren_vl_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vl_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl) s2)
        (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s3)
  end.

Lemma up_subst_subst_vty_vl (sigma : nat -> vl) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (theta : nat -> vl)
  (Eq : forall x, funcomp (subst_vl tau_vty tau_cty tau_vl) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_vl (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_vl tau_vl))
    (up_vty_vl sigma) x = up_vty_vl theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vl shift id id (up_vty_vty tau_vty)
            (up_vty_cty tau_cty) (up_vty_vl tau_vl)
            (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id) (funcomp (up_vty_vl tau_vl) id)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vl tau_vty tau_cty tau_vl shift id id
                  (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty)
                  (funcomp (ren_vl shift id id) tau_vl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vl shift id id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_vl (sigma : nat -> vl) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (theta : nat -> vl)
  (Eq : forall x, funcomp (subst_vl tau_vty tau_cty tau_vl) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_vl (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_vl tau_vl))
    (up_cty_vl sigma) x = up_cty_vl theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vl id shift id (up_cty_vty tau_vty)
            (up_cty_cty tau_cty) (up_cty_vl tau_vl)
            (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift)
            (funcomp (up_cty_vl tau_vl) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vl tau_vty tau_cty tau_vl id shift id
                  (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty)
                  (funcomp (ren_vl id shift id) tau_vl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vl id shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_vl_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_vl_vty tau_vty) (up_vl_cty tau_cty))
    (up_vl_vty sigma) x = up_vl_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id id (up_vl_vty tau_vty) (up_vl_cty tau_cty)
            (funcomp (up_vl_vty tau_vty) id) (funcomp (up_vl_cty tau_cty) id)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vl_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_vl_vty tau_vty) (up_vl_cty tau_cty))
    (up_vl_cty sigma) x = up_vl_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty id id (up_vl_vty tau_vty) (up_vl_cty tau_cty)
            (funcomp (up_vl_vty tau_vty) id) (funcomp (up_vl_cty tau_cty) id)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vl_vl (sigma : nat -> vl) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (theta : nat -> vl)
  (Eq : forall x, funcomp (subst_vl tau_vty tau_cty tau_vl) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_vl (up_vl_vty tau_vty) (up_vl_cty tau_cty) (up_vl_vl tau_vl))
    (up_vl_vl sigma) x = up_vl_vl theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_vl id id shift (up_vl_vty tau_vty)
                (up_vl_cty tau_cty) (up_vl_vl tau_vl)
                (funcomp (up_vl_vty tau_vty) id)
                (funcomp (up_vl_cty tau_cty) id)
                (funcomp (up_vl_vl tau_vl) shift) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_vl tau_vty tau_cty tau_vl id id shift
                      (funcomp (ren_vty id id) tau_vty)
                      (funcomp (ren_cty id id) tau_cty)
                      (funcomp (ren_vl id id shift) tau_vl)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_vl id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_vl : nat -> vl) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_vl : nat -> vl)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_vl : forall x,
         funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl x = theta_vl x)
(s : vl) {struct s} :
subst_vl tau_vty tau_cty tau_vl (subst_vl sigma_vty sigma_cty sigma_vl s) =
subst_vl theta_vty theta_cty theta_vl s :=
  match s with
  | var_vl s0 => Eq_vl s0
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with compSubstSubst_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
(tau_vl : nat -> vl) (theta_vty : nat -> vty) (theta_cty : nat -> cty)
(theta_vl : nat -> vl)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_vl : forall x,
         funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl x = theta_vl x)
(s : cm) {struct s} :
subst_cm tau_vty tau_cty tau_vl (subst_cm sigma_vty sigma_cty sigma_vl s) =
subst_cm theta_vty theta_cty theta_vl s :=
  match s with
  | Force s0 =>
      congr_Force
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_subst_subst_vl_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vl_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (compSubstSubst_cm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_vty tau_vty) (up_vty_cty tau_cty)
           (up_vty_vl tau_vl) (up_vty_vty theta_vty) (up_vty_cty theta_cty)
           (up_vty_vl theta_vl) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vty_vl _ _ _ _ _ Eq_vl) s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (compSubstSubst_cm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_vty tau_vty) (up_cty_cty tau_cty)
           (up_cty_vl tau_vl) (up_cty_vty theta_vty) (up_cty_cty theta_cty)
           (up_cty_vl theta_vl) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_cty_vl _ _ _ _ _ Eq_vl) s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_cm (up_vl_vty (up_vl_vty sigma_vty))
           (up_vl_cty (up_vl_cty sigma_cty)) (up_vl_vl (up_vl_vl sigma_vl))
           (up_vl_vty (up_vl_vty tau_vty)) (up_vl_cty (up_vl_cty tau_cty))
           (up_vl_vl (up_vl_vl tau_vl)) (up_vl_vty (up_vl_vty theta_vty))
           (up_vl_cty (up_vl_cty theta_cty)) (up_vl_vl (up_vl_vl theta_vl))
           (up_subst_subst_vl_vty _ _ _ _
              (up_subst_subst_vl_vty _ _ _ _ Eq_vty))
           (up_subst_subst_vl_cty _ _ _ _
              (up_subst_subst_vl_cty _ _ _ _ Eq_cty))
           (up_subst_subst_vl_vl _ _ _ _ _
              (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_subst_subst_vl_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vl_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_subst_subst_vl_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vl_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s0)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compSubstSubst_cm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_vty tau_vty) (up_vl_cty tau_cty)
           (up_vl_vl tau_vl) (up_vl_vty theta_vty) (up_vl_cty theta_cty)
           (up_vl_vl theta_vl) (up_subst_subst_vl_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vl_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl) s2)
        (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s3)
  end.

Lemma renRen_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) (s : vl) :
  ren_vl zeta_vty zeta_cty zeta_vl (ren_vl xi_vty xi_cty xi_vl s) =
  ren_vl (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_vl xi_vl) s.
Proof.
exact (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen'_vl_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) (ren_vl xi_vty xi_cty xi_vl))
    (ren_vl (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_vl xi_vl)).
Proof.
exact (fun s =>
       compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) (s : cm) :
  ren_cm zeta_vty zeta_cty zeta_vl (ren_cm xi_vty xi_cty xi_vl s) =
  ren_cm (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_vl xi_vl) s.
Proof.
exact (compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen'_cm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_cm zeta_vty zeta_cty zeta_vl) (ren_cm xi_vty xi_cty xi_vl))
    (ren_cm (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_vl xi_vl)).
Proof.
exact (fun s =>
       compRenRen_cm xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_vl : nat -> vl) (s : vl) :
  subst_vl tau_vty tau_cty tau_vl (ren_vl xi_vty xi_cty xi_vl s) =
  subst_vl (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_vl xi_vl) s.
Proof.
exact (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_vl_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_vl : nat -> vl) :
  pointwise_relation _ eq
    (funcomp (subst_vl tau_vty tau_cty tau_vl) (ren_vl xi_vty xi_cty xi_vl))
    (subst_vl (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_vl xi_vl)).
Proof.
exact (fun s =>
       compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_vl : nat -> vl) (s : cm) :
  subst_cm tau_vty tau_cty tau_vl (ren_cm xi_vty xi_cty xi_vl s) =
  subst_cm (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_vl xi_vl) s.
Proof.
exact (compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_cm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_vl : nat -> vl) :
  pointwise_relation _ eq
    (funcomp (subst_cm tau_vty tau_cty tau_vl) (ren_cm xi_vty xi_cty xi_vl))
    (subst_cm (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_vl xi_vl)).
Proof.
exact (fun s =>
       compRenSubst_cm xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl _ _ _
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) (s : vl) :
  ren_vl zeta_vty zeta_cty zeta_vl (subst_vl sigma_vty sigma_cty sigma_vl s) =
  subst_vl (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl) s.
Proof.
exact (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty zeta_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_vl_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_vl zeta_vty zeta_cty zeta_vl)
       (subst_vl sigma_vty sigma_cty sigma_vl))
    (subst_vl (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl)).
Proof.
exact (fun s =>
       compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty zeta_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) (s : cm) :
  ren_cm zeta_vty zeta_cty zeta_vl (subst_cm sigma_vty sigma_cty sigma_vl s) =
  subst_cm (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl) s.
Proof.
exact (compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty zeta_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_cm_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
  (zeta_vl : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_cm zeta_vty zeta_cty zeta_vl)
       (subst_cm sigma_vty sigma_cty sigma_vl))
    (subst_cm (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl)).
Proof.
exact (fun s =>
       compSubstRen_cm sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty zeta_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_vl : nat -> vl) (s : vl) :
  subst_vl tau_vty tau_cty tau_vl (subst_vl sigma_vty sigma_cty sigma_vl s) =
  subst_vl (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl) s.
Proof.
exact (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_vl_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_vl : nat -> vl) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) :
  pointwise_relation _ eq
    (funcomp (subst_vl tau_vty tau_cty tau_vl)
       (subst_vl sigma_vty sigma_cty sigma_vl))
    (subst_vl (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl)).
Proof.
exact (fun s =>
       compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_cm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (tau_vty : nat -> vty) (tau_cty : nat -> cty)
  (tau_vl : nat -> vl) (s : cm) :
  subst_cm tau_vty tau_cty tau_vl (subst_cm sigma_vty sigma_cty sigma_vl s) =
  subst_cm (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl) s.
Proof.
exact (compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_cm_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_vl : nat -> vl) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) :
  pointwise_relation _ eq
    (funcomp (subst_cm tau_vty tau_cty tau_vl)
       (subst_cm sigma_vty sigma_cty sigma_vl))
    (subst_cm (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl)).
Proof.
exact (fun s =>
       compSubstSubst_cm sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl
         _ _ _ (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_vty_vl (xi : nat -> nat) (sigma : nat -> vl)
  (Eq : forall x, funcomp (var_vl) xi x = sigma x) :
  forall x, funcomp (var_vl) (upRen_vty_vl xi) x = up_vty_vl sigma x.
Proof.
exact (fun n => ap (ren_vl shift id id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_vl (xi : nat -> nat) (sigma : nat -> vl)
  (Eq : forall x, funcomp (var_vl) xi x = sigma x) :
  forall x, funcomp (var_vl) (upRen_cty_vl xi) x = up_cty_vl sigma x.
Proof.
exact (fun n => ap (ren_vl id shift id) (Eq n)).
Qed.

Lemma rinstInst_up_vl_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_vl_vty xi) x = up_vl_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma rinstInst_up_vl_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_vl_cty xi) x = up_vl_cty sigma x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma rinstInst_up_vl_vl (xi : nat -> nat) (sigma : nat -> vl)
  (Eq : forall x, funcomp (var_vl) xi x = sigma x) :
  forall x, funcomp (var_vl) (upRen_vl_vl xi) x = up_vl_vl sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_vl id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_vl : forall x, funcomp (var_vl) xi_vl x = sigma_vl x) (s : vl) {struct s}
   : ren_vl xi_vty xi_cty xi_vl s = subst_vl sigma_vty sigma_cty sigma_vl s
:=
  match s with
  | var_vl s0 => Eq_vl s0
  | VTru => congr_VTru
  | VFls => congr_VFls
  | VPair s0 s1 =>
      congr_VPair
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
  | VThunk s0 =>
      congr_VThunk
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
  | VInj s0 s1 =>
      congr_VInj
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
  | VName s0 => congr_VName (eq_refl s0)
  end
with rinst_inst_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_vl : forall x, funcomp (var_vl) xi_vl x = sigma_vl x) (s : cm) {struct s}
   : ren_cm xi_vty xi_cty xi_vl s = subst_cm sigma_vty sigma_cty sigma_vl s
:=
  match s with
  | Force s0 =>
      congr_Force
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
  | Lam s0 s1 =>
      congr_Lam
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (rinstInst_up_vl_vty _ _ Eq_vty)
           (rinstInst_up_vl_cty _ _ Eq_cty) (rinstInst_up_vl_vl _ _ Eq_vl) s1)
  | App s0 s1 =>
      congr_App
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
  | TLamV s0 =>
      congr_TLamV
        (rinst_inst_cm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty) (rinstInst_up_vty_vl _ _ Eq_vl)
           s0)
  | TAppV s0 s1 =>
      congr_TAppV
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | TLamC s0 =>
      congr_TLamC
        (rinst_inst_cm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty) (rinstInst_up_cty_vl _ _ Eq_vl)
           s0)
  | TAppC s0 s1 =>
      congr_TAppC
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | RecB s0 s1 s2 =>
      congr_RecB
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s2)
  | RecProd s0 s1 =>
      congr_RecProd
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_cm (upRen_vl_vty (upRen_vl_vty xi_vty))
           (upRen_vl_cty (upRen_vl_cty xi_cty))
           (upRen_vl_vl (upRen_vl_vl xi_vl))
           (up_vl_vty (up_vl_vty sigma_vty))
           (up_vl_cty (up_vl_cty sigma_cty)) (up_vl_vl (up_vl_vl sigma_vl))
           (rinstInst_up_vl_vty _ _ (rinstInst_up_vl_vty _ _ Eq_vty))
           (rinstInst_up_vl_cty _ _ (rinstInst_up_vl_cty _ _ Eq_cty))
           (rinstInst_up_vl_vl _ _ (rinstInst_up_vl_vl _ _ Eq_vl)) s1)
  | Halt s0 =>
      congr_Halt
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
  | Err => congr_Err
  | Fix s0 s1 =>
      congr_Fix
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (rinstInst_up_vl_vty _ _ Eq_vty)
           (rinstInst_up_vl_cty _ _ Eq_cty) (rinstInst_up_vl_vl _ _ Eq_vl) s1)
  | New s0 s1 =>
      congr_New
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (rinstInst_up_vl_vty _ _ Eq_vty)
           (rinstInst_up_vl_cty _ _ Eq_cty) (rinstInst_up_vl_vl _ _ Eq_vl) s1)
  | RecOSum s0 s1 s2 s3 =>
      congr_RecOSum
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s0)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
        (rinst_inst_cm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (rinstInst_up_vl_vty _ _ Eq_vty)
           (rinstInst_up_vl_cty _ _ Eq_cty) (rinstInst_up_vl_vl _ _ Eq_vl) s2)
        (rinst_inst_cm xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s3)
  end.

Lemma rinstInst'_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (s : vl) :
  ren_vl xi_vty xi_cty xi_vl s =
  subst_vl (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_vl) xi_vl) s.
Proof.
exact (rinst_inst_vl xi_vty xi_cty xi_vl _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_vl_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) :
  pointwise_relation _ eq (ren_vl xi_vty xi_cty xi_vl)
    (subst_vl (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_vl) xi_vl)).
Proof.
exact (fun s =>
       rinst_inst_vl xi_vty xi_cty xi_vl _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_cm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (s : cm) :
  ren_cm xi_vty xi_cty xi_vl s =
  subst_cm (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_vl) xi_vl) s.
Proof.
exact (rinst_inst_cm xi_vty xi_cty xi_vl _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_cm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) :
  pointwise_relation _ eq (ren_cm xi_vty xi_cty xi_vl)
    (subst_cm (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_vl) xi_vl)).
Proof.
exact (fun s =>
       rinst_inst_cm xi_vty xi_cty xi_vl _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_vl (s : vl) : subst_vl (var_vty) (var_cty) (var_vl) s = s.
Proof.
exact (idSubst_vl (var_vty) (var_cty) (var_vl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_vl_pointwise :
  pointwise_relation _ eq (subst_vl (var_vty) (var_cty) (var_vl)) id.
Proof.
exact (fun s =>
       idSubst_vl (var_vty) (var_cty) (var_vl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_cm (s : cm) : subst_cm (var_vty) (var_cty) (var_vl) s = s.
Proof.
exact (idSubst_cm (var_vty) (var_cty) (var_vl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_cm_pointwise :
  pointwise_relation _ eq (subst_cm (var_vty) (var_cty) (var_vl)) id.
Proof.
exact (fun s =>
       idSubst_cm (var_vty) (var_cty) (var_vl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_vl (s : vl) : ren_vl id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_vl s) (rinstInst'_vl id id id s)).
Qed.

Lemma rinstId'_vl_pointwise : pointwise_relation _ eq (@ren_vl id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_vl s) (rinstInst'_vl id id id s)).
Qed.

Lemma rinstId'_cm (s : cm) : ren_cm id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_cm s) (rinstInst'_cm id id id s)).
Qed.

Lemma rinstId'_cm_pointwise : pointwise_relation _ eq (@ren_cm id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_cm s) (rinstInst'_cm id id id s)).
Qed.

Lemma varL'_vl (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (x : nat) :
  subst_vl sigma_vty sigma_cty sigma_vl (var_vl x) = sigma_vl x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_vl_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) :
  pointwise_relation _ eq
    (funcomp (subst_vl sigma_vty sigma_cty sigma_vl) (var_vl)) sigma_vl.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_vl (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (x : nat) :
  ren_vl xi_vty xi_cty xi_vl (var_vl x) = var_vl (xi_vl x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_vl_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_vl xi_vty xi_cty xi_vl) (var_vl))
    (funcomp (var_vl) xi_vl).
Proof.
exact (fun x => eq_refl).
Qed.

Inductive lty : Type :=
  | LProp : lty
  | LArrV : vty -> lty -> lty
  | LArrL : lty -> lty -> lty.

Lemma congr_LProp : LProp = LProp.
Proof.
exact (eq_refl).
Qed.

Lemma congr_LArrV {s0 : vty} {s1 : lty} {t0 : vty} {t1 : lty} (H0 : s0 = t0)
  (H1 : s1 = t1) : LArrV s0 s1 = LArrV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LArrV x s1) H0))
         (ap (fun x => LArrV t0 x) H1)).
Qed.

Lemma congr_LArrL {s0 : lty} {s1 : lty} {t0 : lty} {t1 : lty} (H0 : s0 = t0)
  (H1 : s1 = t1) : LArrL s0 s1 = LArrL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LArrL x s1) H0))
         (ap (fun x => LArrL t0 x) H1)).
Qed.

Fixpoint ren_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : lty)
{struct s} : lty :=
  match s with
  | LProp => LProp
  | LArrV s0 s1 =>
      LArrV (ren_vty xi_vty xi_cty s0) (ren_lty xi_vty xi_cty s1)
  | LArrL s0 s1 =>
      LArrL (ren_lty xi_vty xi_cty s0) (ren_lty xi_vty xi_cty s1)
  end.

Fixpoint subst_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(s : lty) {struct s} : lty :=
  match s with
  | LProp => LProp
  | LArrV s0 s1 =>
      LArrV (subst_vty sigma_vty sigma_cty s0)
        (subst_lty sigma_vty sigma_cty s1)
  | LArrL s0 s1 =>
      LArrL (subst_lty sigma_vty sigma_cty s0)
        (subst_lty sigma_vty sigma_cty s1)
  end.

Fixpoint idSubst_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x) (s : lty) {struct s} :
subst_lty sigma_vty sigma_cty s = s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_lty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL (idSubst_lty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_lty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  end.

Fixpoint extRen_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x) (s : lty) {struct s} :
ren_lty xi_vty xi_cty s = ren_lty zeta_vty zeta_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_lty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (extRen_lty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_lty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
  end.

Fixpoint ext_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x) (s : lty) {struct s} :
subst_lty sigma_vty sigma_cty s = subst_lty tau_vty tau_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_lty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (ext_lty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_lty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
  end.

Fixpoint compRenRen_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (rho_vty : nat -> nat)
(rho_cty : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x) (s : lty) {struct
 s} :
ren_lty zeta_vty zeta_cty (ren_lty xi_vty xi_cty s) =
ren_lty rho_vty rho_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
  end.

Fixpoint compRenSubst_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x) (s : lty) {struct
 s} :
subst_lty tau_vty tau_cty (ren_lty xi_vty xi_cty s) =
subst_lty theta_vty theta_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_lty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (compRenSubst_lty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_lty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
  end.

Fixpoint compSubstRen_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(s : lty) {struct s} :
ren_lty zeta_vty zeta_cty (subst_lty sigma_vty sigma_cty s) =
subst_lty theta_vty theta_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  end.

Fixpoint compSubstSubst_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(tau_vty : nat -> vty) (tau_cty : nat -> cty) (theta_vty : nat -> vty)
(theta_cty : nat -> cty)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(s : lty) {struct s} :
subst_lty tau_vty tau_cty (subst_lty sigma_vty sigma_cty s) =
subst_lty theta_vty theta_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
  end.

Lemma renRen_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : lty) :
  ren_lty zeta_vty zeta_cty (ren_lty xi_vty xi_cty s) =
  ren_lty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty) s.
Proof.
exact (compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renRen'_lty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_lty zeta_vty zeta_cty) (ren_lty xi_vty xi_cty))
    (ren_lty (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)).
Proof.
exact (fun s =>
       compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : lty) :
  subst_lty tau_vty tau_cty (ren_lty xi_vty xi_cty s) =
  subst_lty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty) s.
Proof.
exact (compRenSubst_lty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma renSubst_lty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_lty tau_vty tau_cty) (ren_lty xi_vty xi_cty))
    (subst_lty (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)).
Proof.
exact (fun s =>
       compRenSubst_lty xi_vty xi_cty tau_vty tau_cty _ _ (fun n => eq_refl)
         (fun n => eq_refl) s).
Qed.

Lemma substRen_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (s : lty) :
  ren_lty zeta_vty zeta_cty (subst_lty sigma_vty sigma_cty s) =
  subst_lty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty) s.
Proof.
exact (compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_lty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_lty zeta_vty zeta_cty) (subst_lty sigma_vty sigma_cty))
    (subst_lty (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_lty (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (s : lty) :
  subst_lty tau_vty tau_cty (subst_lty sigma_vty sigma_cty s) =
  subst_lty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty) s.
Proof.
exact (compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_lty_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (tau_vty : nat -> vty) (tau_cty : nat -> cty) :
  pointwise_relation _ eq
    (funcomp (subst_lty tau_vty tau_cty) (subst_lty sigma_vty sigma_cty))
    (subst_lty (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)).
Proof.
exact (fun s =>
       compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty _ _
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Fixpoint rinst_inst_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x) (s : lty)
{struct s} : ren_lty xi_vty xi_cty s = subst_lty sigma_vty sigma_cty s :=
  match s with
  | LProp => congr_LProp
  | LArrV s0 s1 =>
      congr_LArrV
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_lty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  | LArrL s0 s1 =>
      congr_LArrL
        (rinst_inst_lty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_lty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
  end.

Lemma rinstInst'_lty (xi_vty : nat -> nat) (xi_cty : nat -> nat) (s : lty) :
  ren_lty xi_vty xi_cty s =
  subst_lty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty) s.
Proof.
exact (rinst_inst_lty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstInst'_lty_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat) :
  pointwise_relation _ eq (ren_lty xi_vty xi_cty)
    (subst_lty (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)).
Proof.
exact (fun s =>
       rinst_inst_lty xi_vty xi_cty _ _ (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_lty (s : lty) : subst_lty (var_vty) (var_cty) s = s.
Proof.
exact (idSubst_lty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma instId'_lty_pointwise :
  pointwise_relation _ eq (subst_lty (var_vty) (var_cty)) id.
Proof.
exact (fun s =>
       idSubst_lty (var_vty) (var_cty) (fun n => eq_refl) (fun n => eq_refl)
         s).
Qed.

Lemma rinstId'_lty (s : lty) : ren_lty id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_lty s) (rinstInst'_lty id id s)).
Qed.

Lemma rinstId'_lty_pointwise : pointwise_relation _ eq (@ren_lty id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_lty s) (rinstInst'_lty id id s)).
Qed.

Inductive ltm : Type :=
  | var_ltm : nat -> ltm
  | LLamV : vty -> ltm -> ltm
  | LAppV : ltm -> vl -> ltm
  | LLamL : lty -> ltm -> ltm
  | LAppL : ltm -> ltm -> ltm
  | PEq : vty -> vl -> vl -> ltm
  | PImp : ltm -> ltm -> ltm
  | PAllV : vty -> ltm -> ltm
  | PAllL : lty -> ltm -> ltm
  | PAllTV : ltm -> ltm
  | PAllTC : ltm -> ltm
  | PAdm : cty -> cty -> ltm -> ltm.

Lemma congr_LLamV {s0 : vty} {s1 : ltm} {t0 : vty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LLamV s0 s1 = LLamV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LLamV x s1) H0))
         (ap (fun x => LLamV t0 x) H1)).
Qed.

Lemma congr_LAppV {s0 : ltm} {s1 : vl} {t0 : ltm} {t1 : vl} (H0 : s0 = t0)
  (H1 : s1 = t1) : LAppV s0 s1 = LAppV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LAppV x s1) H0))
         (ap (fun x => LAppV t0 x) H1)).
Qed.

Lemma congr_LLamL {s0 : lty} {s1 : ltm} {t0 : lty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LLamL s0 s1 = LLamL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LLamL x s1) H0))
         (ap (fun x => LLamL t0 x) H1)).
Qed.

Lemma congr_LAppL {s0 : ltm} {s1 : ltm} {t0 : ltm} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : LAppL s0 s1 = LAppL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => LAppL x s1) H0))
         (ap (fun x => LAppL t0 x) H1)).
Qed.

Lemma congr_PEq {s0 : vty} {s1 : vl} {s2 : vl} {t0 : vty} {t1 : vl} {t2 : vl}
  (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) : PEq s0 s1 s2 = PEq t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PEq x s1 s2) H0))
            (ap (fun x => PEq t0 x s2) H1)) (ap (fun x => PEq t0 t1 x) H2)).
Qed.

Lemma congr_PImp {s0 : ltm} {s1 : ltm} {t0 : ltm} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : PImp s0 s1 = PImp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PImp x s1) H0))
         (ap (fun x => PImp t0 x) H1)).
Qed.

Lemma congr_PAllV {s0 : vty} {s1 : ltm} {t0 : vty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : PAllV s0 s1 = PAllV t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PAllV x s1) H0))
         (ap (fun x => PAllV t0 x) H1)).
Qed.

Lemma congr_PAllL {s0 : lty} {s1 : ltm} {t0 : lty} {t1 : ltm} (H0 : s0 = t0)
  (H1 : s1 = t1) : PAllL s0 s1 = PAllL t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => PAllL x s1) H0))
         (ap (fun x => PAllL t0 x) H1)).
Qed.

Lemma congr_PAllTV {s0 : ltm} {t0 : ltm} (H0 : s0 = t0) :
  PAllTV s0 = PAllTV t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PAllTV x) H0)).
Qed.

Lemma congr_PAllTC {s0 : ltm} {t0 : ltm} (H0 : s0 = t0) :
  PAllTC s0 = PAllTC t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => PAllTC x) H0)).
Qed.

Lemma congr_PAdm {s0 : cty} {s1 : cty} {s2 : ltm} {t0 : cty} {t1 : cty}
  {t2 : ltm} (H0 : s0 = t0) (H1 : s1 = t1) (H2 : s2 = t2) :
  PAdm s0 s1 s2 = PAdm t0 t1 t2.
Proof.
exact (eq_trans
         (eq_trans (eq_trans eq_refl (ap (fun x => PAdm x s1 s2) H0))
            (ap (fun x => PAdm t0 x s2) H1)) (ap (fun x => PAdm t0 t1 x) H2)).
Qed.

Lemma upRen_vty_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_cty_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_vl_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_vty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_cty (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_vl (xi : nat -> nat) : nat -> nat.
Proof.
exact (xi).
Defined.

Lemma upRen_ltm_ltm (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (xi_ltm : nat -> nat) (s : ltm) {struct s} : ltm :=
  match s with
  | var_ltm s0 => var_ltm (xi_ltm s0)
  | LLamV s0 s1 =>
      LLamV (ren_vty xi_vty xi_cty s0)
        (ren_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) s1)
  | LAppV s0 s1 =>
      LAppV (ren_ltm xi_vty xi_cty xi_vl xi_ltm s0)
        (ren_vl xi_vty xi_cty xi_vl s1)
  | LLamL s0 s1 =>
      LLamL (ren_lty xi_vty xi_cty s0)
        (ren_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm) s1)
  | LAppL s0 s1 =>
      LAppL (ren_ltm xi_vty xi_cty xi_vl xi_ltm s0)
        (ren_ltm xi_vty xi_cty xi_vl xi_ltm s1)
  | PEq s0 s1 s2 =>
      PEq (ren_vty xi_vty xi_cty s0) (ren_vl xi_vty xi_cty xi_vl s1)
        (ren_vl xi_vty xi_cty xi_vl s2)
  | PImp s0 s1 =>
      PImp (ren_ltm xi_vty xi_cty xi_vl xi_ltm s0)
        (ren_ltm xi_vty xi_cty xi_vl xi_ltm s1)
  | PAllV s0 s1 =>
      PAllV (ren_vty xi_vty xi_cty s0)
        (ren_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) s1)
  | PAllL s0 s1 =>
      PAllL (ren_lty xi_vty xi_cty s0)
        (ren_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm) s1)
  | PAllTV s0 =>
      PAllTV
        (ren_ltm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_ltm xi_ltm) s0)
  | PAllTC s0 =>
      PAllTC
        (ren_ltm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_ltm xi_ltm) s0)
  | PAdm s0 s1 s2 =>
      PAdm (ren_cty xi_vty xi_cty s0) (ren_cty xi_vty xi_cty s1)
        (ren_ltm xi_vty xi_cty xi_vl xi_ltm s2)
  end.

Lemma up_vty_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (funcomp (ren_ltm shift id id id) sigma).
Defined.

Lemma up_cty_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (funcomp (ren_ltm id shift id id) sigma).
Defined.

Lemma up_vl_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (funcomp (ren_ltm id id shift id) sigma).
Defined.

Lemma up_ltm_vty (sigma : nat -> vty) : nat -> vty.
Proof.
exact (funcomp (ren_vty id id) sigma).
Defined.

Lemma up_ltm_cty (sigma : nat -> cty) : nat -> cty.
Proof.
exact (funcomp (ren_cty id id) sigma).
Defined.

Lemma up_ltm_vl (sigma : nat -> vl) : nat -> vl.
Proof.
exact (funcomp (ren_vl id id id) sigma).
Defined.

Lemma up_ltm_ltm (sigma : nat -> ltm) : nat -> ltm.
Proof.
exact (scons (var_ltm var_zero) (funcomp (ren_ltm id id id shift) sigma)).
Defined.

Fixpoint subst_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (s : ltm) {struct s} : 
ltm :=
  match s with
  | var_ltm s0 => sigma_ltm s0
  | LLamV s0 s1 =>
      LLamV (subst_vty sigma_vty sigma_cty s0)
        (subst_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) s1)
  | LAppV s0 s1 =>
      LAppV (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s0)
        (subst_vl sigma_vty sigma_cty sigma_vl s1)
  | LLamL s0 s1 =>
      LLamL (subst_lty sigma_vty sigma_cty s0)
        (subst_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm) s1)
  | LAppL s0 s1 =>
      LAppL (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s0)
        (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s1)
  | PEq s0 s1 s2 =>
      PEq (subst_vty sigma_vty sigma_cty s0)
        (subst_vl sigma_vty sigma_cty sigma_vl s1)
        (subst_vl sigma_vty sigma_cty sigma_vl s2)
  | PImp s0 s1 =>
      PImp (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s0)
        (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s1)
  | PAllV s0 s1 =>
      PAllV (subst_vty sigma_vty sigma_cty s0)
        (subst_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) s1)
  | PAllL s0 s1 =>
      PAllL (subst_lty sigma_vty sigma_cty s0)
        (subst_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm) s1)
  | PAllTV s0 =>
      PAllTV
        (subst_ltm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_ltm sigma_ltm) s0)
  | PAllTC s0 =>
      PAllTC
        (subst_ltm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_ltm sigma_ltm) s0)
  | PAdm s0 s1 s2 =>
      PAdm (subst_cty sigma_vty sigma_cty s0)
        (subst_cty sigma_vty sigma_cty s1)
        (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s2)
  end.

Lemma upId_vty_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x)
  : forall x, up_vty_ltm sigma x = var_ltm x.
Proof.
exact (fun n => ap (ren_ltm shift id id id) (Eq n)).
Qed.

Lemma upId_cty_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x)
  : forall x, up_cty_ltm sigma x = var_ltm x.
Proof.
exact (fun n => ap (ren_ltm id shift id id) (Eq n)).
Qed.

Lemma upId_vl_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x) :
  forall x, up_vl_ltm sigma x = var_ltm x.
Proof.
exact (fun n => ap (ren_ltm id id shift id) (Eq n)).
Qed.

Lemma upId_ltm_vty (sigma : nat -> vty) (Eq : forall x, sigma x = var_vty x)
  : forall x, up_ltm_vty sigma x = var_vty x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upId_ltm_cty (sigma : nat -> cty) (Eq : forall x, sigma x = var_cty x)
  : forall x, up_ltm_cty sigma x = var_cty x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upId_ltm_vl (sigma : nat -> vl) (Eq : forall x, sigma x = var_vl x) :
  forall x, up_ltm_vl sigma x = var_vl x.
Proof.
exact (fun n => ap (ren_vl id id id) (Eq n)).
Qed.

Lemma upId_ltm_ltm (sigma : nat -> ltm) (Eq : forall x, sigma x = var_ltm x)
  : forall x, up_ltm_ltm sigma x = var_ltm x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm)
(Eq_vty : forall x, sigma_vty x = var_vty x)
(Eq_cty : forall x, sigma_cty x = var_cty x)
(Eq_vl : forall x, sigma_vl x = var_vl x)
(Eq_ltm : forall x, sigma_ltm x = var_ltm x) (s : ltm) {struct s} :
subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s = s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamV s0 s1 =>
      congr_LLamV (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (upId_vl_vty _ Eq_vty)
           (upId_vl_cty _ Eq_cty) (upId_vl_vl _ Eq_vl) (upId_vl_ltm _ Eq_ltm)
           s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (idSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm Eq_vty Eq_cty
           Eq_vl Eq_ltm s0)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL (idSubst_lty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm)
           (upId_ltm_vty _ Eq_vty) (upId_ltm_cty _ Eq_cty)
           (upId_ltm_vl _ Eq_vl) (upId_ltm_ltm _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (idSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm Eq_vty Eq_cty
           Eq_vl Eq_ltm s0)
        (idSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm Eq_vty Eq_cty
           Eq_vl Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s1)
        (idSubst_vl sigma_vty sigma_cty sigma_vl Eq_vty Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (idSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm Eq_vty Eq_cty
           Eq_vl Eq_ltm s0)
        (idSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm Eq_vty Eq_cty
           Eq_vl Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV (idSubst_vty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (upId_vl_vty _ Eq_vty)
           (upId_vl_cty _ Eq_cty) (upId_vl_vl _ Eq_vl) (upId_vl_ltm _ Eq_ltm)
           s1)
  | PAllL s0 s1 =>
      congr_PAllL (idSubst_lty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm)
           (upId_ltm_vty _ Eq_vty) (upId_ltm_cty _ Eq_cty)
           (upId_ltm_vl _ Eq_vl) (upId_ltm_ltm _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (idSubst_ltm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_ltm sigma_ltm)
           (upId_vty_vty _ Eq_vty) (upId_vty_cty _ Eq_cty)
           (upId_vty_vl _ Eq_vl) (upId_vty_ltm _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (idSubst_ltm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_ltm sigma_ltm)
           (upId_cty_vty _ Eq_vty) (upId_cty_cty _ Eq_cty)
           (upId_cty_vl _ Eq_vl) (upId_cty_ltm _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (idSubst_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (idSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm Eq_vty Eq_cty
           Eq_vl Eq_ltm s2)
  end.

Lemma upExtRen_vty_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vty_ltm xi x = upRen_vty_ltm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_cty_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_cty_ltm xi x = upRen_cty_ltm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_vl_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_vl_ltm xi x = upRen_vl_ltm zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_vty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_vty xi x = upRen_ltm_vty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_cty (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_cty xi x = upRen_ltm_cty zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_vl (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_vl xi x = upRen_ltm_vl zeta x.
Proof.
exact (fun n => Eq n).
Qed.

Lemma upExtRen_ltm_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_ltm_ltm xi x = upRen_ltm_ltm zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (xi_ltm : nat -> nat) (zeta_vty : nat -> nat)
(zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
(Eq_vty : forall x, xi_vty x = zeta_vty x)
(Eq_cty : forall x, xi_cty x = zeta_cty x)
(Eq_vl : forall x, xi_vl x = zeta_vl x)
(Eq_ltm : forall x, xi_ltm x = zeta_ltm x) (s : ltm) {struct s} :
ren_ltm xi_vty xi_cty xi_vl xi_ltm s =
ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm s :=
  match s with
  | var_ltm s0 => ap (var_ltm) (Eq_ltm s0)
  | LLamV s0 s1 =>
      congr_LLamV
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_ltm zeta_ltm) (upExtRen_vl_vty _ _ Eq_vty)
           (upExtRen_vl_cty _ _ Eq_cty) (upExtRen_vl_vl _ _ Eq_vl)
           (upExtRen_vl_ltm _ _ Eq_ltm) s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (extRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (extRen_lty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm)
           (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
           (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)
           (upExtRen_ltm_vty _ _ Eq_vty) (upExtRen_ltm_cty _ _ Eq_cty)
           (upExtRen_ltm_vl _ _ Eq_vl) (upExtRen_ltm_ltm _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (extRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (extRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s1)
        (extRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl Eq_vty
           Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (extRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (extRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (extRen_vty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_ltm zeta_ltm) (upExtRen_vl_vty _ _ Eq_vty)
           (upExtRen_vl_cty _ _ Eq_cty) (upExtRen_vl_vl _ _ Eq_vl)
           (upExtRen_vl_ltm _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (extRen_lty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm)
           (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
           (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)
           (upExtRen_ltm_vty _ _ Eq_vty) (upExtRen_ltm_cty _ _ Eq_cty)
           (upExtRen_ltm_vl _ _ Eq_vl) (upExtRen_ltm_ltm _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (extRen_ltm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_ltm xi_ltm)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upRen_vty_vl zeta_vl) (upRen_vty_ltm zeta_ltm)
           (upExtRen_vty_vty _ _ Eq_vty) (upExtRen_vty_cty _ _ Eq_cty)
           (upExtRen_vty_vl _ _ Eq_vl) (upExtRen_vty_ltm _ _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (extRen_ltm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_ltm xi_ltm)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upRen_cty_vl zeta_vl) (upRen_cty_ltm zeta_ltm)
           (upExtRen_cty_vty _ _ Eq_vty) (upExtRen_cty_cty _ _ Eq_cty)
           (upExtRen_cty_vl _ _ Eq_vl) (upExtRen_cty_ltm _ _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s0)
        (extRen_cty xi_vty xi_cty zeta_vty zeta_cty Eq_vty Eq_cty s1)
        (extRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s2)
  end.

Lemma upExt_vty_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vty_ltm sigma x = up_vty_ltm tau x.
Proof.
exact (fun n => ap (ren_ltm shift id id id) (Eq n)).
Qed.

Lemma upExt_cty_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_cty_ltm sigma x = up_cty_ltm tau x.
Proof.
exact (fun n => ap (ren_ltm id shift id id) (Eq n)).
Qed.

Lemma upExt_vl_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_vl_ltm sigma x = up_vl_ltm tau x.
Proof.
exact (fun n => ap (ren_ltm id id shift id) (Eq n)).
Qed.

Lemma upExt_ltm_vty (sigma : nat -> vty) (tau : nat -> vty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_vty sigma x = up_ltm_vty tau x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma upExt_ltm_cty (sigma : nat -> cty) (tau : nat -> cty)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_cty sigma x = up_ltm_cty tau x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma upExt_ltm_vl (sigma : nat -> vl) (tau : nat -> vl)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_vl sigma x = up_ltm_vl tau x.
Proof.
exact (fun n => ap (ren_vl id id id) (Eq n)).
Qed.

Lemma upExt_ltm_ltm (sigma : nat -> ltm) (tau : nat -> ltm)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_ltm_ltm sigma x = up_ltm_ltm tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (tau_vty : nat -> vty)
(tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
(Eq_vty : forall x, sigma_vty x = tau_vty x)
(Eq_cty : forall x, sigma_cty x = tau_cty x)
(Eq_vl : forall x, sigma_vl x = tau_vl x)
(Eq_ltm : forall x, sigma_ltm x = tau_ltm x) (s : ltm) {struct s} :
subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s =
subst_ltm tau_vty tau_cty tau_vl tau_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamV s0 s1 =>
      congr_LLamV
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (up_vl_vty tau_vty)
           (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
           (upExt_vl_vty _ _ Eq_vty) (upExt_vl_cty _ _ Eq_cty)
           (upExt_vl_vl _ _ Eq_vl) (upExt_vl_ltm _ _ Eq_ltm) s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (ext_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty tau_cty
           tau_vl tau_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (ext_lty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm) (up_ltm_vty tau_vty)
           (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
           (upExt_ltm_vty _ _ Eq_vty) (upExt_ltm_cty _ _ Eq_cty)
           (upExt_ltm_vl _ _ Eq_vl) (upExt_ltm_ltm _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (ext_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty tau_cty
           tau_vl tau_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (ext_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty tau_cty
           tau_vl tau_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s1)
        (ext_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty tau_vl Eq_vty
           Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (ext_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty tau_cty
           tau_vl tau_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (ext_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty tau_cty
           tau_vl tau_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (ext_vty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (up_vl_vty tau_vty)
           (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
           (upExt_vl_vty _ _ Eq_vty) (upExt_vl_cty _ _ Eq_cty)
           (upExt_vl_vl _ _ Eq_vl) (upExt_vl_ltm _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (ext_lty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm) (up_ltm_vty tau_vty)
           (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
           (upExt_ltm_vty _ _ Eq_vty) (upExt_ltm_cty _ _ Eq_cty)
           (upExt_ltm_vl _ _ Eq_vl) (upExt_ltm_ltm _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (ext_ltm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_ltm sigma_ltm) (up_vty_vty tau_vty)
           (up_vty_cty tau_cty) (up_vty_vl tau_vl) (up_vty_ltm tau_ltm)
           (upExt_vty_vty _ _ Eq_vty) (upExt_vty_cty _ _ Eq_cty)
           (upExt_vty_vl _ _ Eq_vl) (upExt_vty_ltm _ _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (ext_ltm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_ltm sigma_ltm) (up_cty_vty tau_vty)
           (up_cty_cty tau_cty) (up_cty_vl tau_vl) (up_cty_ltm tau_ltm)
           (upExt_cty_vty _ _ Eq_vty) (upExt_cty_cty _ _ Eq_cty)
           (upExt_cty_vl _ _ Eq_vl) (upExt_cty_ltm _ _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s0)
        (ext_cty sigma_vty sigma_cty tau_vty tau_cty Eq_vty Eq_cty s1)
        (ext_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty tau_cty
           tau_vl tau_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s2)
  end.

Lemma up_ren_ren_vty_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vty_ltm zeta) (upRen_vty_ltm xi) x = upRen_vty_ltm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_cty_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_cty_ltm zeta) (upRen_cty_ltm xi) x = upRen_cty_ltm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_vl_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_vl_ltm zeta) (upRen_vl_ltm xi) x = upRen_vl_ltm rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_vty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_vty zeta) (upRen_ltm_vty xi) x = upRen_ltm_vty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_cty (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_cty zeta) (upRen_ltm_cty xi) x = upRen_ltm_cty rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_vl (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_vl zeta) (upRen_ltm_vl xi) x = upRen_ltm_vl rho x.
Proof.
exact (Eq).
Qed.

Lemma up_ren_ren_ltm_ltm (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_ltm_ltm zeta) (upRen_ltm_ltm xi) x = upRen_ltm_ltm rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (xi_ltm : nat -> nat) (zeta_vty : nat -> nat)
(zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
(rho_vty : nat -> nat) (rho_cty : nat -> nat) (rho_vl : nat -> nat)
(rho_ltm : nat -> nat)
(Eq_vty : forall x, funcomp zeta_vty xi_vty x = rho_vty x)
(Eq_cty : forall x, funcomp zeta_cty xi_cty x = rho_cty x)
(Eq_vl : forall x, funcomp zeta_vl xi_vl x = rho_vl x)
(Eq_ltm : forall x, funcomp zeta_ltm xi_ltm x = rho_ltm x) (s : ltm) {struct
 s} :
ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm
  (ren_ltm xi_vty xi_cty xi_vl xi_ltm s) =
ren_ltm rho_vty rho_cty rho_vl rho_ltm s :=
  match s with
  | var_ltm s0 => ap (var_ltm) (Eq_ltm s0)
  | LLamV s0 s1 =>
      congr_LLamV
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_ltm zeta_ltm) (upRen_vl_vty rho_vty)
           (upRen_vl_cty rho_cty) (upRen_vl_vl rho_vl) (upRen_vl_ltm rho_ltm)
           Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_vl) Eq_ltm s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm rho_vty rho_cty rho_vl rho_ltm Eq_vty Eq_cty Eq_vl Eq_ltm
           s0)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm)
           (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
           (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)
           (upRen_ltm_vty rho_vty) (upRen_ltm_cty rho_cty)
           (upRen_ltm_vl rho_vl) (upRen_ltm_ltm rho_ltm) Eq_vty Eq_cty Eq_vl
           (up_ren_ren _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm rho_vty rho_cty rho_vl rho_ltm Eq_vty Eq_cty Eq_vl Eq_ltm
           s0)
        (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm rho_vty rho_cty rho_vl rho_ltm Eq_vty Eq_cty Eq_vl Eq_ltm
           s1)
  | PEq s0 s1 s2 =>
      congr_PEq
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s1)
        (compRenRen_vl xi_vty xi_cty xi_vl zeta_vty zeta_cty zeta_vl rho_vty
           rho_cty rho_vl Eq_vty Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm rho_vty rho_cty rho_vl rho_ltm Eq_vty Eq_cty Eq_vl Eq_ltm
           s0)
        (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm rho_vty rho_cty rho_vl rho_ltm Eq_vty Eq_cty Eq_vl Eq_ltm
           s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (compRenRen_vty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_ltm zeta_ltm) (upRen_vl_vty rho_vty)
           (upRen_vl_cty rho_cty) (upRen_vl_vl rho_vl) (upRen_vl_ltm rho_ltm)
           Eq_vty Eq_cty (up_ren_ren _ _ _ Eq_vl) Eq_ltm s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (compRenRen_lty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm)
           (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
           (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)
           (upRen_ltm_vty rho_vty) (upRen_ltm_cty rho_cty)
           (upRen_ltm_vl rho_vl) (upRen_ltm_ltm rho_ltm) Eq_vty Eq_cty Eq_vl
           (up_ren_ren _ _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (compRenRen_ltm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_ltm xi_ltm)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upRen_vty_vl zeta_vl) (upRen_vty_ltm zeta_ltm)
           (upRen_vty_vty rho_vty) (upRen_vty_cty rho_cty)
           (upRen_vty_vl rho_vl) (upRen_vty_ltm rho_ltm)
           (up_ren_ren _ _ _ Eq_vty) Eq_cty Eq_vl Eq_ltm s0)
  | PAllTC s0 =>
      congr_PAllTC
        (compRenRen_ltm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_ltm xi_ltm)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upRen_cty_vl zeta_vl) (upRen_cty_ltm zeta_ltm)
           (upRen_cty_vty rho_vty) (upRen_cty_cty rho_cty)
           (upRen_cty_vl rho_vl) (upRen_cty_ltm rho_ltm) Eq_vty
           (up_ren_ren _ _ _ Eq_cty) Eq_vl Eq_ltm s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s0)
        (compRenRen_cty xi_vty xi_cty zeta_vty zeta_cty rho_vty rho_cty
           Eq_vty Eq_cty s1)
        (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
           zeta_ltm rho_vty rho_cty rho_vl rho_ltm Eq_vty Eq_cty Eq_vl Eq_ltm
           s2)
  end.

Lemma up_ren_subst_vty_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_vty_ltm tau) (upRen_vty_ltm xi) x = up_vty_ltm theta x.
Proof.
exact (fun n => ap (ren_ltm shift id id id) (Eq n)).
Qed.

Lemma up_ren_subst_cty_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_cty_ltm tau) (upRen_cty_ltm xi) x = up_cty_ltm theta x.
Proof.
exact (fun n => ap (ren_ltm id shift id id) (Eq n)).
Qed.

Lemma up_ren_subst_vl_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_vl_ltm tau) (upRen_vl_ltm xi) x = up_vl_ltm theta x.
Proof.
exact (fun n => ap (ren_ltm id id shift id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_vty (xi : nat -> nat) (tau : nat -> vty)
  (theta : nat -> vty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_ltm_vty tau) (upRen_ltm_vty xi) x = up_ltm_vty theta x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_cty (xi : nat -> nat) (tau : nat -> cty)
  (theta : nat -> cty) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_ltm_cty tau) (upRen_ltm_cty xi) x = up_ltm_cty theta x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_vl (xi : nat -> nat) (tau : nat -> vl)
  (theta : nat -> vl) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x, funcomp (up_ltm_vl tau) (upRen_ltm_vl xi) x = up_ltm_vl theta x.
Proof.
exact (fun n => ap (ren_vl id id id) (Eq n)).
Qed.

Lemma up_ren_subst_ltm_ltm (xi : nat -> nat) (tau : nat -> ltm)
  (theta : nat -> ltm) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_ltm_ltm tau) (upRen_ltm_ltm xi) x = up_ltm_ltm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (xi_ltm : nat -> nat) (tau_vty : nat -> vty)
(tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_vl : nat -> vl)
(theta_ltm : nat -> ltm)
(Eq_vty : forall x, funcomp tau_vty xi_vty x = theta_vty x)
(Eq_cty : forall x, funcomp tau_cty xi_cty x = theta_cty x)
(Eq_vl : forall x, funcomp tau_vl xi_vl x = theta_vl x)
(Eq_ltm : forall x, funcomp tau_ltm xi_ltm x = theta_ltm x) (s : ltm) {struct
 s} :
subst_ltm tau_vty tau_cty tau_vl tau_ltm
  (ren_ltm xi_vty xi_cty xi_vl xi_ltm s) =
subst_ltm theta_vty theta_cty theta_vl theta_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamV s0 s1 =>
      congr_LLamV
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (up_vl_vty tau_vty)
           (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_vl_ltm theta_ltm) (up_ren_subst_vl_vty _ _ _ Eq_vty)
           (up_ren_subst_vl_cty _ _ _ Eq_cty)
           (up_ren_subst_vl_vl _ _ _ Eq_vl)
           (up_ren_subst_vl_ltm _ _ _ Eq_ltm) s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
           tau_ltm theta_vty theta_cty theta_vl theta_ltm Eq_vty Eq_cty Eq_vl
           Eq_ltm s0)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (compRenSubst_lty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm) (up_ltm_vty tau_vty)
           (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
           (up_ltm_vty theta_vty) (up_ltm_cty theta_cty) (up_ltm_vl theta_vl)
           (up_ltm_ltm theta_ltm) (up_ren_subst_ltm_vty _ _ _ Eq_vty)
           (up_ren_subst_ltm_cty _ _ _ Eq_cty)
           (up_ren_subst_ltm_vl _ _ _ Eq_vl)
           (up_ren_subst_ltm_ltm _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
           tau_ltm theta_vty theta_cty theta_vl theta_ltm Eq_vty Eq_cty Eq_vl
           Eq_ltm s0)
        (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
           tau_ltm theta_vty theta_cty theta_vl theta_ltm Eq_vty Eq_cty Eq_vl
           Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compRenSubst_vl xi_vty xi_cty xi_vl tau_vty tau_cty tau_vl theta_vty
           theta_cty theta_vl Eq_vty Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
           tau_ltm theta_vty theta_cty theta_vl theta_ltm Eq_vty Eq_cty Eq_vl
           Eq_ltm s0)
        (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
           tau_ltm theta_vty theta_cty theta_vl theta_ltm Eq_vty Eq_cty Eq_vl
           Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (compRenSubst_vty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (up_vl_vty tau_vty)
           (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_vl_ltm theta_ltm) (up_ren_subst_vl_vty _ _ _ Eq_vty)
           (up_ren_subst_vl_cty _ _ _ Eq_cty)
           (up_ren_subst_vl_vl _ _ _ Eq_vl)
           (up_ren_subst_vl_ltm _ _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (compRenSubst_lty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm) (up_ltm_vty tau_vty)
           (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
           (up_ltm_vty theta_vty) (up_ltm_cty theta_cty) (up_ltm_vl theta_vl)
           (up_ltm_ltm theta_ltm) (up_ren_subst_ltm_vty _ _ _ Eq_vty)
           (up_ren_subst_ltm_cty _ _ _ Eq_cty)
           (up_ren_subst_ltm_vl _ _ _ Eq_vl)
           (up_ren_subst_ltm_ltm _ _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (compRenSubst_ltm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_ltm xi_ltm) (up_vty_vty tau_vty)
           (up_vty_cty tau_cty) (up_vty_vl tau_vl) (up_vty_ltm tau_ltm)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty) (up_vty_vl theta_vl)
           (up_vty_ltm theta_ltm) (up_ren_subst_vty_vty _ _ _ Eq_vty)
           (up_ren_subst_vty_cty _ _ _ Eq_cty)
           (up_ren_subst_vty_vl _ _ _ Eq_vl)
           (up_ren_subst_vty_ltm _ _ _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (compRenSubst_ltm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_ltm xi_ltm) (up_cty_vty tau_vty)
           (up_cty_cty tau_cty) (up_cty_vl tau_vl) (up_cty_ltm tau_ltm)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty) (up_cty_vl theta_vl)
           (up_cty_ltm theta_ltm) (up_ren_subst_cty_vty _ _ _ Eq_vty)
           (up_ren_subst_cty_cty _ _ _ Eq_cty)
           (up_ren_subst_cty_vl _ _ _ Eq_vl)
           (up_ren_subst_cty_ltm _ _ _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s0)
        (compRenSubst_cty xi_vty xi_cty tau_vty tau_cty theta_vty theta_cty
           Eq_vty Eq_cty s1)
        (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
           tau_ltm theta_vty theta_cty theta_vl theta_ltm Eq_vty Eq_cty Eq_vl
           Eq_ltm s2)
  end.

Lemma up_subst_ren_vty_ltm (sigma : nat -> ltm) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma x =
        theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
       (upRen_vty_vl zeta_vl) (upRen_vty_ltm zeta_ltm)) (up_vty_ltm sigma) x =
  up_vty_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ltm shift id id id (upRen_vty_vty zeta_vty)
            (upRen_vty_cty zeta_cty) (upRen_vty_vl zeta_vl)
            (upRen_vty_ltm zeta_ltm) (funcomp shift zeta_vty)
            (funcomp id zeta_cty) (funcomp id zeta_vl) (funcomp id zeta_ltm)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ltm zeta_vty zeta_cty zeta_vl zeta_ltm shift id id
                  id (funcomp shift zeta_vty) (funcomp id zeta_cty)
                  (funcomp id zeta_vl) (funcomp id zeta_ltm)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm shift id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_cty_ltm (sigma : nat -> ltm) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma x =
        theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
       (upRen_cty_vl zeta_vl) (upRen_cty_ltm zeta_ltm)) (up_cty_ltm sigma) x =
  up_cty_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ltm id shift id id (upRen_cty_vty zeta_vty)
            (upRen_cty_cty zeta_cty) (upRen_cty_vl zeta_vl)
            (upRen_cty_ltm zeta_ltm) (funcomp id zeta_vty)
            (funcomp shift zeta_cty) (funcomp id zeta_vl)
            (funcomp id zeta_ltm) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ltm zeta_vty zeta_cty zeta_vl zeta_ltm id shift id
                  id (funcomp id zeta_vty) (funcomp shift zeta_cty)
                  (funcomp id zeta_vl) (funcomp id zeta_ltm)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm id shift id id) (Eq n)))).
Qed.

Lemma up_subst_ren_vl_ltm (sigma : nat -> ltm) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma x =
        theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_vl_vty zeta_vty) (upRen_vl_cty zeta_cty)
       (upRen_vl_vl zeta_vl) (upRen_vl_ltm zeta_ltm)) (up_vl_ltm sigma) x =
  up_vl_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_ltm id id shift id (upRen_vl_vty zeta_vty)
            (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
            (upRen_vl_ltm zeta_ltm) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (funcomp shift zeta_vl)
            (funcomp id zeta_ltm) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_ltm zeta_vty zeta_cty zeta_vl zeta_ltm id id shift
                  id (funcomp id zeta_vty) (funcomp id zeta_cty)
                  (funcomp shift zeta_vl) (funcomp id zeta_ltm)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm id id shift id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_vty (sigma : nat -> vty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> vty)
  (Eq : forall x, funcomp (ren_vty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_vty (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty))
    (up_ltm_vty sigma) x = up_ltm_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vty id id (upRen_ltm_vty zeta_vty)
            (upRen_ltm_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_cty (sigma : nat -> cty) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (theta : nat -> cty)
  (Eq : forall x, funcomp (ren_cty zeta_vty zeta_cty) sigma x = theta x) :
  forall x,
  funcomp (ren_cty (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty))
    (up_ltm_cty sigma) x = up_ltm_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_cty id id (upRen_ltm_vty zeta_vty)
            (upRen_ltm_cty zeta_cty) (funcomp id zeta_vty)
            (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_cty zeta_vty zeta_cty id id (funcomp id zeta_vty)
                  (funcomp id zeta_cty) (fun x => eq_refl) (fun x => eq_refl)
                  (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_vl (sigma : nat -> vl) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (theta : nat -> vl)
  (Eq : forall x,
        funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma x = theta x) :
  forall x,
  funcomp
    (ren_vl (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
       (upRen_ltm_vl zeta_vl)) (up_ltm_vl sigma) x = up_ltm_vl theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenRen_vl id id id (upRen_ltm_vty zeta_vty)
            (upRen_ltm_cty zeta_cty) (upRen_ltm_vl zeta_vl)
            (funcomp id zeta_vty) (funcomp id zeta_cty) (funcomp id zeta_vl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compRenRen_vl zeta_vty zeta_cty zeta_vl id id id
                  (funcomp id zeta_vty) (funcomp id zeta_cty)
                  (funcomp id zeta_vl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_vl id id id) (Eq n)))).
Qed.

Lemma up_subst_ren_ltm_ltm (sigma : nat -> ltm) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma x =
        theta x) :
  forall x,
  funcomp
    (ren_ltm (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
       (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)) (up_ltm_ltm sigma) x =
  up_ltm_ltm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_ltm id id id shift (upRen_ltm_vty zeta_vty)
                (upRen_ltm_cty zeta_cty) (upRen_ltm_vl zeta_vl)
                (upRen_ltm_ltm zeta_ltm) (funcomp id zeta_vty)
                (funcomp id zeta_cty) (funcomp id zeta_vl)
                (funcomp shift zeta_ltm) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_ltm zeta_vty zeta_cty zeta_vl zeta_ltm id id
                      id shift (funcomp id zeta_vty) (funcomp id zeta_cty)
                      (funcomp id zeta_vl) (funcomp shift zeta_ltm)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_ltm id id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (zeta_vty : nat -> nat)
(zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_vl : nat -> vl)
(theta_ltm : nat -> ltm)
(Eq_vty : forall x,
          funcomp (ren_vty zeta_vty zeta_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (ren_cty zeta_vty zeta_cty) sigma_cty x = theta_cty x)
(Eq_vl : forall x,
         funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl x = theta_vl x)
(Eq_ltm : forall x,
          funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma_ltm x =
          theta_ltm x) (s : ltm) {struct s} :
ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm
  (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s) =
subst_ltm theta_vty theta_cty theta_vl theta_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamV s0 s1 =>
      congr_LLamV
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_ltm zeta_ltm) (up_vl_vty theta_vty)
           (up_vl_cty theta_cty) (up_vl_vl theta_vl) (up_vl_ltm theta_ltm)
           (up_subst_ren_vl_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vl_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl)
           (up_subst_ren_vl_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
           zeta_cty zeta_vl zeta_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm)
           (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
           (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)
           (up_ltm_vty theta_vty) (up_ltm_cty theta_cty) (up_ltm_vl theta_vl)
           (up_ltm_ltm theta_ltm) (up_subst_ren_ltm_vty _ _ _ _ Eq_vty)
           (up_subst_ren_ltm_cty _ _ _ _ Eq_cty)
           (up_subst_ren_ltm_vl _ _ _ _ _ Eq_vl)
           (up_subst_ren_ltm_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
           zeta_cty zeta_vl zeta_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
           zeta_cty zeta_vl zeta_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compSubstRen_vl sigma_vty sigma_cty sigma_vl zeta_vty zeta_cty
           zeta_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
           zeta_cty zeta_vl zeta_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
           zeta_cty zeta_vl zeta_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (compSubstRen_vty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (upRen_vl_vty zeta_vty)
           (upRen_vl_cty zeta_cty) (upRen_vl_vl zeta_vl)
           (upRen_vl_ltm zeta_ltm) (up_vl_vty theta_vty)
           (up_vl_cty theta_cty) (up_vl_vl theta_vl) (up_vl_ltm theta_ltm)
           (up_subst_ren_vl_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vl_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vl_vl _ _ _ _ _ Eq_vl)
           (up_subst_ren_vl_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (compSubstRen_lty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm)
           (upRen_ltm_vty zeta_vty) (upRen_ltm_cty zeta_cty)
           (upRen_ltm_vl zeta_vl) (upRen_ltm_ltm zeta_ltm)
           (up_ltm_vty theta_vty) (up_ltm_cty theta_cty) (up_ltm_vl theta_vl)
           (up_ltm_ltm theta_ltm) (up_subst_ren_ltm_vty _ _ _ _ Eq_vty)
           (up_subst_ren_ltm_cty _ _ _ _ Eq_cty)
           (up_subst_ren_ltm_vl _ _ _ _ _ Eq_vl)
           (up_subst_ren_ltm_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (compSubstRen_ltm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_ltm sigma_ltm)
           (upRen_vty_vty zeta_vty) (upRen_vty_cty zeta_cty)
           (upRen_vty_vl zeta_vl) (upRen_vty_ltm zeta_ltm)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty) (up_vty_vl theta_vl)
           (up_vty_ltm theta_ltm) (up_subst_ren_vty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_vty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_vty_vl _ _ _ _ _ Eq_vl)
           (up_subst_ren_vty_ltm _ _ _ _ _ _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (compSubstRen_ltm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_ltm sigma_ltm)
           (upRen_cty_vty zeta_vty) (upRen_cty_cty zeta_cty)
           (upRen_cty_vl zeta_vl) (upRen_cty_ltm zeta_ltm)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty) (up_cty_vl theta_vl)
           (up_cty_ltm theta_ltm) (up_subst_ren_cty_vty _ _ _ _ Eq_vty)
           (up_subst_ren_cty_cty _ _ _ _ Eq_cty)
           (up_subst_ren_cty_vl _ _ _ _ _ Eq_vl)
           (up_subst_ren_cty_ltm _ _ _ _ _ _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstRen_cty sigma_vty sigma_cty zeta_vty zeta_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
           zeta_cty zeta_vl zeta_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s2)
  end.

Lemma up_subst_subst_vty_ltm (sigma : nat -> ltm) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_ltm (up_vty_vty tau_vty) (up_vty_cty tau_cty) (up_vty_vl tau_vl)
       (up_vty_ltm tau_ltm)) (up_vty_ltm sigma) x = up_vty_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ltm shift id id id (up_vty_vty tau_vty)
            (up_vty_cty tau_cty) (up_vty_vl tau_vl) (up_vty_ltm tau_ltm)
            (funcomp (up_vty_vty tau_vty) shift)
            (funcomp (up_vty_cty tau_cty) id) (funcomp (up_vty_vl tau_vl) id)
            (funcomp (up_vty_ltm tau_ltm) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ltm tau_vty tau_cty tau_vl tau_ltm shift id id
                  id (funcomp (ren_vty shift id) tau_vty)
                  (funcomp (ren_cty shift id) tau_cty)
                  (funcomp (ren_vl shift id id) tau_vl)
                  (funcomp (ren_ltm shift id id id) tau_ltm)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm shift id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_cty_ltm (sigma : nat -> ltm) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_ltm (up_cty_vty tau_vty) (up_cty_cty tau_cty) (up_cty_vl tau_vl)
       (up_cty_ltm tau_ltm)) (up_cty_ltm sigma) x = up_cty_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ltm id shift id id (up_cty_vty tau_vty)
            (up_cty_cty tau_cty) (up_cty_vl tau_vl) (up_cty_ltm tau_ltm)
            (funcomp (up_cty_vty tau_vty) id)
            (funcomp (up_cty_cty tau_cty) shift)
            (funcomp (up_cty_vl tau_vl) id) (funcomp (up_cty_ltm tau_ltm) id)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ltm tau_vty tau_cty tau_vl tau_ltm id shift id
                  id (funcomp (ren_vty id shift) tau_vty)
                  (funcomp (ren_cty id shift) tau_cty)
                  (funcomp (ren_vl id shift id) tau_vl)
                  (funcomp (ren_ltm id shift id id) tau_ltm)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm id shift id id) (Eq n)))).
Qed.

Lemma up_subst_subst_vl_ltm (sigma : nat -> ltm) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_ltm (up_vl_vty tau_vty) (up_vl_cty tau_cty) (up_vl_vl tau_vl)
       (up_vl_ltm tau_ltm)) (up_vl_ltm sigma) x = up_vl_ltm theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_ltm id id shift id (up_vl_vty tau_vty)
            (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
            (funcomp (up_vl_vty tau_vty) id) (funcomp (up_vl_cty tau_cty) id)
            (funcomp (up_vl_vl tau_vl) shift)
            (funcomp (up_vl_ltm tau_ltm) id) (fun x => eq_refl)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_ltm tau_vty tau_cty tau_vl tau_ltm id id shift
                  id (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_vl id id shift) tau_vl)
                  (funcomp (ren_ltm id id shift id) tau_ltm)
                  (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n)))
            (ap (ren_ltm id id shift id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_vty (sigma : nat -> vty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> vty)
  (Eq : forall x, funcomp (subst_vty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_vty (up_ltm_vty tau_vty) (up_ltm_cty tau_cty))
    (up_ltm_vty sigma) x = up_ltm_vty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vty id id (up_ltm_vty tau_vty) (up_ltm_cty tau_cty)
            (funcomp (up_ltm_vty tau_vty) id)
            (funcomp (up_ltm_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_vty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_cty (sigma : nat -> cty) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (theta : nat -> cty)
  (Eq : forall x, funcomp (subst_cty tau_vty tau_cty) sigma x = theta x) :
  forall x,
  funcomp (subst_cty (up_ltm_vty tau_vty) (up_ltm_cty tau_cty))
    (up_ltm_cty sigma) x = up_ltm_cty theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_cty id id (up_ltm_vty tau_vty) (up_ltm_cty tau_cty)
            (funcomp (up_ltm_vty tau_vty) id)
            (funcomp (up_ltm_cty tau_cty) id) (fun x => eq_refl)
            (fun x => eq_refl) (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_cty tau_vty tau_cty id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty) (fun x => eq_refl)
                  (fun x => eq_refl) (sigma n))) (ap (ren_cty id id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_vl (sigma : nat -> vl) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (theta : nat -> vl)
  (Eq : forall x, funcomp (subst_vl tau_vty tau_cty tau_vl) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_vl (up_ltm_vty tau_vty) (up_ltm_cty tau_cty) (up_ltm_vl tau_vl))
    (up_ltm_vl sigma) x = up_ltm_vl theta x.
Proof.
exact (fun n =>
       eq_trans
         (compRenSubst_vl id id id (up_ltm_vty tau_vty) (up_ltm_cty tau_cty)
            (up_ltm_vl tau_vl) (funcomp (up_ltm_vty tau_vty) id)
            (funcomp (up_ltm_cty tau_cty) id) (funcomp (up_ltm_vl tau_vl) id)
            (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
            (sigma n))
         (eq_trans
            (eq_sym
               (compSubstRen_vl tau_vty tau_cty tau_vl id id id
                  (funcomp (ren_vty id id) tau_vty)
                  (funcomp (ren_cty id id) tau_cty)
                  (funcomp (ren_vl id id id) tau_vl) (fun x => eq_refl)
                  (fun x => eq_refl) (fun x => eq_refl) (sigma n)))
            (ap (ren_vl id id id) (Eq n)))).
Qed.

Lemma up_subst_subst_ltm_ltm (sigma : nat -> ltm) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
  (theta : nat -> ltm)
  (Eq : forall x,
        funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma x = theta x)
  :
  forall x,
  funcomp
    (subst_ltm (up_ltm_vty tau_vty) (up_ltm_cty tau_cty) (up_ltm_vl tau_vl)
       (up_ltm_ltm tau_ltm)) (up_ltm_ltm sigma) x = up_ltm_ltm theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenSubst_ltm id id id shift (up_ltm_vty tau_vty)
                (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
                (funcomp (up_ltm_vty tau_vty) id)
                (funcomp (up_ltm_cty tau_cty) id)
                (funcomp (up_ltm_vl tau_vl) id)
                (funcomp (up_ltm_ltm tau_ltm) shift) (fun x => eq_refl)
                (fun x => eq_refl) (fun x => eq_refl) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_ltm tau_vty tau_cty tau_vl tau_ltm id id id
                      shift (funcomp (ren_vty id id) tau_vty)
                      (funcomp (ren_cty id id) tau_cty)
                      (funcomp (ren_vl id id id) tau_vl)
                      (funcomp (ren_ltm id id id shift) tau_ltm)
                      (fun x => eq_refl) (fun x => eq_refl)
                      (fun x => eq_refl) (fun x => eq_refl) (sigma n')))
                (ap (ren_ltm id id id shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
(sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (tau_vty : nat -> vty)
(tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
(theta_vty : nat -> vty) (theta_cty : nat -> cty) (theta_vl : nat -> vl)
(theta_ltm : nat -> ltm)
(Eq_vty : forall x,
          funcomp (subst_vty tau_vty tau_cty) sigma_vty x = theta_vty x)
(Eq_cty : forall x,
          funcomp (subst_cty tau_vty tau_cty) sigma_cty x = theta_cty x)
(Eq_vl : forall x,
         funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl x = theta_vl x)
(Eq_ltm : forall x,
          funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma_ltm x =
          theta_ltm x) (s : ltm) {struct s} :
subst_ltm tau_vty tau_cty tau_vl tau_ltm
  (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s) =
subst_ltm theta_vty theta_cty theta_vl theta_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamV s0 s1 =>
      congr_LLamV
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (up_vl_vty tau_vty)
           (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_vl_ltm theta_ltm) (up_subst_subst_vl_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vl_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl)
           (up_subst_subst_vl_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
           tau_cty tau_vl tau_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm) (up_ltm_vty tau_vty)
           (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
           (up_ltm_vty theta_vty) (up_ltm_cty theta_cty) (up_ltm_vl theta_vl)
           (up_ltm_ltm theta_ltm) (up_subst_subst_ltm_vty _ _ _ _ Eq_vty)
           (up_subst_subst_ltm_cty _ _ _ _ Eq_cty)
           (up_subst_subst_ltm_vl _ _ _ _ _ Eq_vl)
           (up_subst_subst_ltm_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
           tau_cty tau_vl tau_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
           tau_cty tau_vl tau_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s1)
        (compSubstSubst_vl sigma_vty sigma_cty sigma_vl tau_vty tau_cty
           tau_vl theta_vty theta_cty theta_vl Eq_vty Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
           tau_cty tau_vl tau_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
           tau_cty tau_vl tau_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (compSubstSubst_vty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_ltm (up_vl_vty sigma_vty) (up_vl_cty sigma_cty)
           (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm) (up_vl_vty tau_vty)
           (up_vl_cty tau_cty) (up_vl_vl tau_vl) (up_vl_ltm tau_ltm)
           (up_vl_vty theta_vty) (up_vl_cty theta_cty) (up_vl_vl theta_vl)
           (up_vl_ltm theta_ltm) (up_subst_subst_vl_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vl_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vl_vl _ _ _ _ _ Eq_vl)
           (up_subst_subst_vl_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (compSubstSubst_lty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_ltm (up_ltm_vty sigma_vty) (up_ltm_cty sigma_cty)
           (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm) (up_ltm_vty tau_vty)
           (up_ltm_cty tau_cty) (up_ltm_vl tau_vl) (up_ltm_ltm tau_ltm)
           (up_ltm_vty theta_vty) (up_ltm_cty theta_cty) (up_ltm_vl theta_vl)
           (up_ltm_ltm theta_ltm) (up_subst_subst_ltm_vty _ _ _ _ Eq_vty)
           (up_subst_subst_ltm_cty _ _ _ _ Eq_cty)
           (up_subst_subst_ltm_vl _ _ _ _ _ Eq_vl)
           (up_subst_subst_ltm_ltm _ _ _ _ _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (compSubstSubst_ltm (up_vty_vty sigma_vty) (up_vty_cty sigma_cty)
           (up_vty_vl sigma_vl) (up_vty_ltm sigma_ltm) (up_vty_vty tau_vty)
           (up_vty_cty tau_cty) (up_vty_vl tau_vl) (up_vty_ltm tau_ltm)
           (up_vty_vty theta_vty) (up_vty_cty theta_cty) (up_vty_vl theta_vl)
           (up_vty_ltm theta_ltm) (up_subst_subst_vty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_vty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_vty_vl _ _ _ _ _ Eq_vl)
           (up_subst_subst_vty_ltm _ _ _ _ _ _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (compSubstSubst_ltm (up_cty_vty sigma_vty) (up_cty_cty sigma_cty)
           (up_cty_vl sigma_vl) (up_cty_ltm sigma_ltm) (up_cty_vty tau_vty)
           (up_cty_cty tau_cty) (up_cty_vl tau_vl) (up_cty_ltm tau_ltm)
           (up_cty_vty theta_vty) (up_cty_cty theta_cty) (up_cty_vl theta_vl)
           (up_cty_ltm theta_ltm) (up_subst_subst_cty_vty _ _ _ _ Eq_vty)
           (up_subst_subst_cty_cty _ _ _ _ Eq_cty)
           (up_subst_subst_cty_vl _ _ _ _ _ Eq_vl)
           (up_subst_subst_cty_ltm _ _ _ _ _ _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s0)
        (compSubstSubst_cty sigma_vty sigma_cty tau_vty tau_cty theta_vty
           theta_cty Eq_vty Eq_cty s1)
        (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
           tau_cty tau_vl tau_ltm theta_vty theta_cty theta_vl theta_ltm
           Eq_vty Eq_cty Eq_vl Eq_ltm s2)
  end.

Lemma renRen_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
  (s : ltm) :
  ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm
    (ren_ltm xi_vty xi_cty xi_vl xi_ltm s) =
  ren_ltm (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
    (funcomp zeta_vl xi_vl) (funcomp zeta_ltm xi_ltm) s.
Proof.
exact (compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
         zeta_ltm _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renRen'_ltm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm)
       (ren_ltm xi_vty xi_cty xi_vl xi_ltm))
    (ren_ltm (funcomp zeta_vty xi_vty) (funcomp zeta_cty xi_cty)
       (funcomp zeta_vl xi_vl) (funcomp zeta_ltm xi_ltm)).
Proof.
exact (fun s =>
       compRenRen_ltm xi_vty xi_cty xi_vl xi_ltm zeta_vty zeta_cty zeta_vl
         zeta_ltm _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
  (s : ltm) :
  subst_ltm tau_vty tau_cty tau_vl tau_ltm
    (ren_ltm xi_vty xi_cty xi_vl xi_ltm s) =
  subst_ltm (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
    (funcomp tau_vl xi_vl) (funcomp tau_ltm xi_ltm) s.
Proof.
exact (compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
         tau_ltm _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma renSubst_ltm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm) :
  pointwise_relation _ eq
    (funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm)
       (ren_ltm xi_vty xi_cty xi_vl xi_ltm))
    (subst_ltm (funcomp tau_vty xi_vty) (funcomp tau_cty xi_cty)
       (funcomp tau_vl xi_vl) (funcomp tau_ltm xi_ltm)).
Proof.
exact (fun s =>
       compRenSubst_ltm xi_vty xi_cty xi_vl xi_ltm tau_vty tau_cty tau_vl
         tau_ltm _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (zeta_vty : nat -> nat)
  (zeta_cty : nat -> nat) (zeta_vl : nat -> nat) (zeta_ltm : nat -> nat)
  (s : ltm) :
  ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm
    (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s) =
  subst_ltm (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
    (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
    (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl)
    (funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma_ltm) s.
Proof.
exact (compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
         zeta_cty zeta_vl zeta_ltm _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substRen_ltm_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm)
  (zeta_vty : nat -> nat) (zeta_cty : nat -> nat) (zeta_vl : nat -> nat)
  (zeta_ltm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm)
       (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm))
    (subst_ltm (funcomp (ren_vty zeta_vty zeta_cty) sigma_vty)
       (funcomp (ren_cty zeta_vty zeta_cty) sigma_cty)
       (funcomp (ren_vl zeta_vty zeta_cty zeta_vl) sigma_vl)
       (funcomp (ren_ltm zeta_vty zeta_cty zeta_vl zeta_ltm) sigma_ltm)).
Proof.
exact (fun s =>
       compSubstRen_ltm sigma_vty sigma_cty sigma_vl sigma_ltm zeta_vty
         zeta_cty zeta_vl zeta_ltm _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (tau_vty : nat -> vty)
  (tau_cty : nat -> cty) (tau_vl : nat -> vl) (tau_ltm : nat -> ltm)
  (s : ltm) :
  subst_ltm tau_vty tau_cty tau_vl tau_ltm
    (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s) =
  subst_ltm (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
    (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
    (funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl)
    (funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma_ltm) s.
Proof.
exact (compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
         tau_cty tau_vl tau_ltm _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma substSubst_ltm_pointwise (sigma_vty : nat -> vty)
  (sigma_cty : nat -> cty) (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm)
  (tau_vty : nat -> vty) (tau_cty : nat -> cty) (tau_vl : nat -> vl)
  (tau_ltm : nat -> ltm) :
  pointwise_relation _ eq
    (funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm)
       (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm))
    (subst_ltm (funcomp (subst_vty tau_vty tau_cty) sigma_vty)
       (funcomp (subst_cty tau_vty tau_cty) sigma_cty)
       (funcomp (subst_vl tau_vty tau_cty tau_vl) sigma_vl)
       (funcomp (subst_ltm tau_vty tau_cty tau_vl tau_ltm) sigma_ltm)).
Proof.
exact (fun s =>
       compSubstSubst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm tau_vty
         tau_cty tau_vl tau_ltm _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_vty_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_vty_ltm xi) x = up_vty_ltm sigma x.
Proof.
exact (fun n => ap (ren_ltm shift id id id) (Eq n)).
Qed.

Lemma rinstInst_up_cty_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_cty_ltm xi) x = up_cty_ltm sigma x.
Proof.
exact (fun n => ap (ren_ltm id shift id id) (Eq n)).
Qed.

Lemma rinstInst_up_vl_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_vl_ltm xi) x = up_vl_ltm sigma x.
Proof.
exact (fun n => ap (ren_ltm id id shift id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_vty (xi : nat -> nat) (sigma : nat -> vty)
  (Eq : forall x, funcomp (var_vty) xi x = sigma x) :
  forall x, funcomp (var_vty) (upRen_ltm_vty xi) x = up_ltm_vty sigma x.
Proof.
exact (fun n => ap (ren_vty id id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_cty (xi : nat -> nat) (sigma : nat -> cty)
  (Eq : forall x, funcomp (var_cty) xi x = sigma x) :
  forall x, funcomp (var_cty) (upRen_ltm_cty xi) x = up_ltm_cty sigma x.
Proof.
exact (fun n => ap (ren_cty id id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_vl (xi : nat -> nat) (sigma : nat -> vl)
  (Eq : forall x, funcomp (var_vl) xi x = sigma x) :
  forall x, funcomp (var_vl) (upRen_ltm_vl xi) x = up_ltm_vl sigma x.
Proof.
exact (fun n => ap (ren_vl id id id) (Eq n)).
Qed.

Lemma rinstInst_up_ltm_ltm (xi : nat -> nat) (sigma : nat -> ltm)
  (Eq : forall x, funcomp (var_ltm) xi x = sigma x) :
  forall x, funcomp (var_ltm) (upRen_ltm_ltm xi) x = up_ltm_ltm sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_ltm id id id shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
(xi_vl : nat -> nat) (xi_ltm : nat -> nat) (sigma_vty : nat -> vty)
(sigma_cty : nat -> cty) (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm)
(Eq_vty : forall x, funcomp (var_vty) xi_vty x = sigma_vty x)
(Eq_cty : forall x, funcomp (var_cty) xi_cty x = sigma_cty x)
(Eq_vl : forall x, funcomp (var_vl) xi_vl x = sigma_vl x)
(Eq_ltm : forall x, funcomp (var_ltm) xi_ltm x = sigma_ltm x) (s : ltm)
{struct s} :
ren_ltm xi_vty xi_cty xi_vl xi_ltm s =
subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s :=
  match s with
  | var_ltm s0 => Eq_ltm s0
  | LLamV s0 s1 =>
      congr_LLamV
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (up_vl_vty sigma_vty)
           (up_vl_cty sigma_cty) (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm)
           (rinstInst_up_vl_vty _ _ Eq_vty) (rinstInst_up_vl_cty _ _ Eq_cty)
           (rinstInst_up_vl_vl _ _ Eq_vl) (rinstInst_up_vl_ltm _ _ Eq_ltm) s1)
  | LAppV s0 s1 =>
      congr_LAppV
        (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm sigma_vty sigma_cty
           sigma_vl sigma_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
  | LLamL s0 s1 =>
      congr_LLamL
        (rinst_inst_lty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm) (up_ltm_vty sigma_vty)
           (up_ltm_cty sigma_cty) (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm)
           (rinstInst_up_ltm_vty _ _ Eq_vty)
           (rinstInst_up_ltm_cty _ _ Eq_cty) (rinstInst_up_ltm_vl _ _ Eq_vl)
           (rinstInst_up_ltm_ltm _ _ Eq_ltm) s1)
  | LAppL s0 s1 =>
      congr_LAppL
        (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm sigma_vty sigma_cty
           sigma_vl sigma_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm sigma_vty sigma_cty
           sigma_vl sigma_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PEq s0 s1 s2 =>
      congr_PEq
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s1)
        (rinst_inst_vl xi_vty xi_cty xi_vl sigma_vty sigma_cty sigma_vl
           Eq_vty Eq_cty Eq_vl s2)
  | PImp s0 s1 =>
      congr_PImp
        (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm sigma_vty sigma_cty
           sigma_vl sigma_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s0)
        (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm sigma_vty sigma_cty
           sigma_vl sigma_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s1)
  | PAllV s0 s1 =>
      congr_PAllV
        (rinst_inst_vty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_ltm (upRen_vl_vty xi_vty) (upRen_vl_cty xi_cty)
           (upRen_vl_vl xi_vl) (upRen_vl_ltm xi_ltm) (up_vl_vty sigma_vty)
           (up_vl_cty sigma_cty) (up_vl_vl sigma_vl) (up_vl_ltm sigma_ltm)
           (rinstInst_up_vl_vty _ _ Eq_vty) (rinstInst_up_vl_cty _ _ Eq_cty)
           (rinstInst_up_vl_vl _ _ Eq_vl) (rinstInst_up_vl_ltm _ _ Eq_ltm) s1)
  | PAllL s0 s1 =>
      congr_PAllL
        (rinst_inst_lty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_ltm (upRen_ltm_vty xi_vty) (upRen_ltm_cty xi_cty)
           (upRen_ltm_vl xi_vl) (upRen_ltm_ltm xi_ltm) (up_ltm_vty sigma_vty)
           (up_ltm_cty sigma_cty) (up_ltm_vl sigma_vl) (up_ltm_ltm sigma_ltm)
           (rinstInst_up_ltm_vty _ _ Eq_vty)
           (rinstInst_up_ltm_cty _ _ Eq_cty) (rinstInst_up_ltm_vl _ _ Eq_vl)
           (rinstInst_up_ltm_ltm _ _ Eq_ltm) s1)
  | PAllTV s0 =>
      congr_PAllTV
        (rinst_inst_ltm (upRen_vty_vty xi_vty) (upRen_vty_cty xi_cty)
           (upRen_vty_vl xi_vl) (upRen_vty_ltm xi_ltm) (up_vty_vty sigma_vty)
           (up_vty_cty sigma_cty) (up_vty_vl sigma_vl) (up_vty_ltm sigma_ltm)
           (rinstInst_up_vty_vty _ _ Eq_vty)
           (rinstInst_up_vty_cty _ _ Eq_cty) (rinstInst_up_vty_vl _ _ Eq_vl)
           (rinstInst_up_vty_ltm _ _ Eq_ltm) s0)
  | PAllTC s0 =>
      congr_PAllTC
        (rinst_inst_ltm (upRen_cty_vty xi_vty) (upRen_cty_cty xi_cty)
           (upRen_cty_vl xi_vl) (upRen_cty_ltm xi_ltm) (up_cty_vty sigma_vty)
           (up_cty_cty sigma_cty) (up_cty_vl sigma_vl) (up_cty_ltm sigma_ltm)
           (rinstInst_up_cty_vty _ _ Eq_vty)
           (rinstInst_up_cty_cty _ _ Eq_cty) (rinstInst_up_cty_vl _ _ Eq_vl)
           (rinstInst_up_cty_ltm _ _ Eq_ltm) s0)
  | PAdm s0 s1 s2 =>
      congr_PAdm
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s0)
        (rinst_inst_cty xi_vty xi_cty sigma_vty sigma_cty Eq_vty Eq_cty s1)
        (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm sigma_vty sigma_cty
           sigma_vl sigma_ltm Eq_vty Eq_cty Eq_vl Eq_ltm s2)
  end.

Lemma rinstInst'_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) (s : ltm) :
  ren_ltm xi_vty xi_cty xi_vl xi_ltm s =
  subst_ltm (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
    (funcomp (var_vl) xi_vl) (funcomp (var_ltm) xi_ltm) s.
Proof.
exact (rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_ltm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) :
  pointwise_relation _ eq (ren_ltm xi_vty xi_cty xi_vl xi_ltm)
    (subst_ltm (funcomp (var_vty) xi_vty) (funcomp (var_cty) xi_cty)
       (funcomp (var_vl) xi_vl) (funcomp (var_ltm) xi_ltm)).
Proof.
exact (fun s =>
       rinst_inst_ltm xi_vty xi_cty xi_vl xi_ltm _ _ _ _ (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_ltm (s : ltm) :
  subst_ltm (var_vty) (var_cty) (var_vl) (var_ltm) s = s.
Proof.
exact (idSubst_ltm (var_vty) (var_cty) (var_vl) (var_ltm) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma instId'_ltm_pointwise :
  pointwise_relation _ eq (subst_ltm (var_vty) (var_cty) (var_vl) (var_ltm))
    id.
Proof.
exact (fun s =>
       idSubst_ltm (var_vty) (var_cty) (var_vl) (var_ltm) (fun n => eq_refl)
         (fun n => eq_refl) (fun n => eq_refl) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_ltm (s : ltm) : ren_ltm id id id id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_ltm s)
         (rinstInst'_ltm id id id id s)).
Qed.

Lemma rinstId'_ltm_pointwise :
  pointwise_relation _ eq (@ren_ltm id id id id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_ltm s)
         (rinstInst'_ltm id id id id s)).
Qed.

Lemma varL'_ltm (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) (x : nat) :
  subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm (var_ltm x) = sigma_ltm x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_ltm_pointwise (sigma_vty : nat -> vty) (sigma_cty : nat -> cty)
  (sigma_vl : nat -> vl) (sigma_ltm : nat -> ltm) :
  pointwise_relation _ eq
    (funcomp (subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm) (var_ltm))
    sigma_ltm.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_ltm (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) (x : nat) :
  ren_ltm xi_vty xi_cty xi_vl xi_ltm (var_ltm x) = var_ltm (xi_ltm x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_ltm_pointwise (xi_vty : nat -> nat) (xi_cty : nat -> nat)
  (xi_vl : nat -> nat) (xi_ltm : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_ltm xi_vty xi_cty xi_vl xi_ltm) (var_ltm))
    (funcomp (var_ltm) xi_ltm).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_ltm X Y :=
    up_ltm : X -> Y.

Class Up_lty X Y :=
    up_lty : X -> Y.

Class Up_cm X Y :=
    up_cm : X -> Y.

Class Up_vl X Y :=
    up_vl : X -> Y.

Class Up_cty X Y :=
    up_cty : X -> Y.

Class Up_vty X Y :=
    up_vty : X -> Y.

#[global] Instance Subst_ltm : (Subst4 _ _ _ _ _ _) := @subst_ltm.

#[global] Instance Up_ltm_ltm : (Up_ltm _ _) := @up_ltm_ltm.

#[global] Instance Up_ltm_vl : (Up_vl _ _) := @up_ltm_vl.

#[global] Instance Up_ltm_cty : (Up_cty _ _) := @up_ltm_cty.

#[global] Instance Up_ltm_vty : (Up_vty _ _) := @up_ltm_vty.

#[global] Instance Up_vl_ltm : (Up_ltm _ _) := @up_vl_ltm.

#[global] Instance Up_cty_ltm : (Up_ltm _ _) := @up_cty_ltm.

#[global] Instance Up_vty_ltm : (Up_ltm _ _) := @up_vty_ltm.

#[global] Instance Ren_ltm : (Ren4 _ _ _ _ _ _) := @ren_ltm.

#[global] Instance VarInstance_ltm : (Var _ _) := @var_ltm.

#[global] Instance Subst_lty : (Subst2 _ _ _ _) := @subst_lty.

#[global] Instance Ren_lty : (Ren2 _ _ _ _) := @ren_lty.

#[global] Instance Subst_cm : (Subst3 _ _ _ _ _) := @subst_cm.

#[global] Instance Subst_vl : (Subst3 _ _ _ _ _) := @subst_vl.

#[global] Instance Up_vl_vl : (Up_vl _ _) := @up_vl_vl.

#[global] Instance Up_vl_cty : (Up_cty _ _) := @up_vl_cty.

#[global] Instance Up_vl_vty : (Up_vty _ _) := @up_vl_vty.

#[global] Instance Up_cty_vl : (Up_vl _ _) := @up_cty_vl.

#[global] Instance Up_vty_vl : (Up_vl _ _) := @up_vty_vl.

#[global] Instance Ren_cm : (Ren3 _ _ _ _ _) := @ren_cm.

#[global] Instance Ren_vl : (Ren3 _ _ _ _ _) := @ren_vl.

#[global] Instance VarInstance_vl : (Var _ _) := @var_vl.

#[global] Instance Subst_cty : (Subst2 _ _ _ _) := @subst_cty.

#[global] Instance Subst_vty : (Subst2 _ _ _ _) := @subst_vty.

#[global] Instance Up_cty_cty : (Up_cty _ _) := @up_cty_cty.

#[global] Instance Up_cty_vty : (Up_vty _ _) := @up_cty_vty.

#[global] Instance Up_vty_cty : (Up_cty _ _) := @up_vty_cty.

#[global] Instance Up_vty_vty : (Up_vty _ _) := @up_vty_vty.

#[global] Instance Ren_cty : (Ren2 _ _ _ _) := @ren_cty.

#[global] Instance Ren_vty : (Ren2 _ _ _ _) := @ren_vty.

#[global] Instance VarInstance_cty : (Var _ _) := @var_cty.

#[global]
Instance VarInstance_vty : (Var _ _) := @var_vty.

Notation "s [ sigma_vty ; sigma_cty ; sigma_vl ; sigma_ltm ]" :=
(subst_ltm sigma_vty sigma_cty sigma_vl sigma_ltm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__ltm" := up_ltm (only printing)  : subst_scope.

Notation "↑__ltm" := up_ltm_ltm (only printing)  : subst_scope.

Notation "↑__vl" := up_ltm_vl (only printing)  : subst_scope.

Notation "↑__cty" := up_ltm_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_ltm_vty (only printing)  : subst_scope.

Notation "↑__ltm" := up_vl_ltm (only printing)  : subst_scope.

Notation "↑__ltm" := up_cty_ltm (only printing)  : subst_scope.

Notation "↑__ltm" := up_vty_ltm (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_vl ; xi_ltm ⟩" :=
(ren_ltm xi_vty xi_cty xi_vl xi_ltm s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_ltm ( at level 1, only printing)  : subst_scope.

Notation "x '__ltm'" := (@ids _ _ VarInstance_ltm x)
( at level 5, format "x __ltm", only printing)  : subst_scope.

Notation "x '__ltm'" := (var_ltm x) ( at level 5, format "x __ltm")  :
subst_scope.

Notation "s [ sigma_vty ; sigma_cty ]" := (subst_lty sigma_vty sigma_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__lty" := up_lty (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ⟩" := (ren_lty xi_vty xi_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ; sigma_vl ]" :=
(subst_cm sigma_vty sigma_cty sigma_vl s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__cm" := up_cm (only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ; sigma_vl ]" :=
(subst_vl sigma_vty sigma_cty sigma_vl s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__vl" := up_vl (only printing)  : subst_scope.

Notation "↑__vl" := up_vl_vl (only printing)  : subst_scope.

Notation "↑__cty" := up_vl_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_vl_vty (only printing)  : subst_scope.

Notation "↑__vl" := up_cty_vl (only printing)  : subst_scope.

Notation "↑__vl" := up_vty_vl (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_vl ⟩" := (ren_cm xi_vty xi_cty xi_vl s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ; xi_vl ⟩" := (ren_vl xi_vty xi_cty xi_vl s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_vl ( at level 1, only printing)  : subst_scope.

Notation "x '__vl'" := (@ids _ _ VarInstance_vl x)
( at level 5, format "x __vl", only printing)  : subst_scope.

Notation "x '__vl'" := (var_vl x) ( at level 5, format "x __vl")  :
subst_scope.

Notation "s [ sigma_vty ; sigma_cty ]" := (subst_cty sigma_vty sigma_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__cty" := up_cty (only printing)  : subst_scope.

Notation "s [ sigma_vty ; sigma_cty ]" := (subst_vty sigma_vty sigma_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__vty" := up_vty (only printing)  : subst_scope.

Notation "↑__cty" := up_cty_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_cty_vty (only printing)  : subst_scope.

Notation "↑__cty" := up_vty_cty (only printing)  : subst_scope.

Notation "↑__vty" := up_vty_vty (only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ⟩" := (ren_cty xi_vty xi_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_vty ; xi_cty ⟩" := (ren_vty xi_vty xi_cty s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := var_cty ( at level 1, only printing)  : subst_scope.

Notation "x '__cty'" := (@ids _ _ VarInstance_cty x)
( at level 5, format "x __cty", only printing)  : subst_scope.

Notation "x '__cty'" := (var_cty x) ( at level 5, format "x __cty")  :
subst_scope.

Notation "'var'" := var_vty ( at level 1, only printing)  : subst_scope.

Notation "x '__vty'" := (@ids _ _ VarInstance_vty x)
( at level 5, format "x __vty", only printing)  : subst_scope.

Notation "x '__vty'" := (var_vty x) ( at level 5, format "x __vty")  :
subst_scope.

#[global]
Instance subst_ltm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq) (respectful eq eq)))))
    (@subst_ltm)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl f_ltm g_ltm
          Eq_ltm s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_ltm f_vty f_cty f_vl f_ltm s =
          subst_ltm g_vty g_cty g_vl g_ltm t')
         (ext_ltm f_vty f_cty f_vl f_ltm g_vty g_cty g_vl g_ltm Eq_vty Eq_cty
            Eq_vl Eq_ltm s) t Eq_st).
Qed.

#[global]
Instance subst_ltm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))))
    (@subst_ltm)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl f_ltm g_ltm
          Eq_ltm s =>
       ext_ltm f_vty f_cty f_vl f_ltm g_vty g_cty g_vl g_ltm Eq_vty Eq_cty
         Eq_vl Eq_ltm s).
Qed.

#[global]
Instance ren_ltm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq) (respectful eq eq)))))
    (@ren_ltm)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl f_ltm g_ltm
          Eq_ltm s t Eq_st =>
       eq_ind s
         (fun t' =>
          ren_ltm f_vty f_cty f_vl f_ltm s =
          ren_ltm g_vty g_cty g_vl g_ltm t')
         (extRen_ltm f_vty f_cty f_vl f_ltm g_vty g_cty g_vl g_ltm Eq_vty
            Eq_cty Eq_vl Eq_ltm s) t Eq_st).
Qed.

#[global]
Instance ren_ltm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq)
             (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))))
    (@ren_ltm)).
Proof.
exact (fun
         f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl f_ltm g_ltm
          Eq_ltm s =>
       extRen_ltm f_vty f_cty f_vl f_ltm g_vty g_cty g_vl g_ltm Eq_vty Eq_cty
         Eq_vl Eq_ltm s).
Qed.

#[global]
Instance subst_lty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_lty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s
         (fun t' => subst_lty f_vty f_cty s = subst_lty g_vty g_cty t')
         (ext_lty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance subst_lty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_lty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       ext_lty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance ren_lty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@ren_lty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s (fun t' => ren_lty f_vty f_cty s = ren_lty g_vty g_cty t')
         (extRen_lty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance ren_lty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_lty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       extRen_lty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance subst_cm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@subst_cm)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_cm f_vty f_cty f_vl s = subst_cm g_vty g_cty g_vl t')
         (ext_cm f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s) t
         Eq_st).
Qed.

#[global]
Instance subst_cm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@subst_cm)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s =>
       ext_cm f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s).
Qed.

#[global]
Instance subst_vl_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@subst_vl)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s t Eq_st =>
       eq_ind s
         (fun t' =>
          subst_vl f_vty f_cty f_vl s = subst_vl g_vty g_cty g_vl t')
         (ext_vl f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s) t
         Eq_st).
Qed.

#[global]
Instance subst_vl_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@subst_vl)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s =>
       ext_vl f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s).
Qed.

#[global]
Instance ren_cm_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@ren_cm)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s t Eq_st =>
       eq_ind s
         (fun t' => ren_cm f_vty f_cty f_vl s = ren_cm g_vty g_cty g_vl t')
         (extRen_cm f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s)
         t Eq_st).
Qed.

#[global]
Instance ren_cm_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@ren_cm)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s =>
       extRen_cm f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s).
Qed.

#[global]
Instance ren_vl_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (respectful eq eq))))
    (@ren_vl)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s t Eq_st =>
       eq_ind s
         (fun t' => ren_vl f_vty f_cty f_vl s = ren_vl g_vty g_cty g_vl t')
         (extRen_vl f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s)
         t Eq_st).
Qed.

#[global]
Instance ren_vl_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq)
          (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))))
    (@ren_vl)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty f_vl g_vl Eq_vl s =>
       extRen_vl f_vty f_cty f_vl g_vty g_cty g_vl Eq_vty Eq_cty Eq_vl s).
Qed.

#[global]
Instance subst_cty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s
         (fun t' => subst_cty f_vty f_cty s = subst_cty g_vty g_cty t')
         (ext_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance subst_cty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       ext_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance subst_vty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq)))
    (@subst_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s
         (fun t' => subst_vty f_vty f_cty s = subst_vty g_vty g_cty t')
         (ext_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance subst_vty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@subst_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       ext_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance ren_cty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@ren_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s (fun t' => ren_cty f_vty f_cty s = ren_cty g_vty g_cty t')
         (extRen_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance ren_cty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_cty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       extRen_cty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

#[global]
Instance ren_vty_morphism :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (respectful eq eq))) (@ren_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s t Eq_st =>
       eq_ind s (fun t' => ren_vty f_vty f_cty s = ren_vty g_vty g_cty t')
         (extRen_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s) t Eq_st).
Qed.

#[global]
Instance ren_vty_morphism2 :
 (Proper
    (respectful (pointwise_relation _ eq)
       (respectful (pointwise_relation _ eq) (pointwise_relation _ eq)))
    (@ren_vty)).
Proof.
exact (fun f_vty g_vty Eq_vty f_cty g_cty Eq_cty s =>
       extRen_vty f_vty f_cty g_vty g_cty Eq_vty Eq_cty s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_vty, Var, ids, VarInstance_cty, Var,
                      ids, Ren_vty, Ren2, ren2, Ren_cty, Ren2, ren2,
                      Up_vty_vty, Up_vty, up_vty, Up_vty_cty, Up_cty, up_cty,
                      Up_cty_vty, Up_vty, up_vty, Up_cty_cty, Up_cty, up_cty,
                      Subst_vty, Subst2, subst2, Subst_cty, Subst2, subst2,
                      VarInstance_vl, Var, ids, Ren_vl, Ren3, ren3, Ren_cm,
                      Ren3, ren3, Up_vty_vl, Up_vl, up_vl, Up_cty_vl, Up_vl,
                      up_vl, Up_vl_vty, Up_vty, up_vty, Up_vl_cty, Up_cty,
                      up_cty, Up_vl_vl, Up_vl, up_vl, Subst_vl, Subst3,
                      subst3, Subst_cm, Subst3, subst3, Ren_lty, Ren2, ren2,
                      Subst_lty, Subst2, subst2, VarInstance_ltm, Var, ids,
                      Ren_ltm, Ren4, ren4, Up_vty_ltm, Up_ltm, up_ltm,
                      Up_cty_ltm, Up_ltm, up_ltm, Up_vl_ltm, Up_ltm, up_ltm,
                      Up_ltm_vty, Up_vty, up_vty, Up_ltm_cty, Up_cty, up_cty,
                      Up_ltm_vl, Up_vl, up_vl, Up_ltm_ltm, Up_ltm, up_ltm,
                      Subst_ltm, Subst4, subst4.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_vty, Var, ids,
                                            VarInstance_cty, Var, ids,
                                            Ren_vty, Ren2, ren2, Ren_cty,
                                            Ren2, ren2, Up_vty_vty, Up_vty,
                                            up_vty, Up_vty_cty, Up_cty,
                                            up_cty, Up_cty_vty, Up_vty,
                                            up_vty, Up_cty_cty, Up_cty,
                                            up_cty, Subst_vty, Subst2,
                                            subst2, Subst_cty, Subst2,
                                            subst2, VarInstance_vl, Var, ids,
                                            Ren_vl, Ren3, ren3, Ren_cm, Ren3,
                                            ren3, Up_vty_vl, Up_vl, up_vl,
                                            Up_cty_vl, Up_vl, up_vl,
                                            Up_vl_vty, Up_vty, up_vty,
                                            Up_vl_cty, Up_cty, up_cty,
                                            Up_vl_vl, Up_vl, up_vl, Subst_vl,
                                            Subst3, subst3, Subst_cm, Subst3,
                                            subst3, Ren_lty, Ren2, ren2,
                                            Subst_lty, Subst2, subst2,
                                            VarInstance_ltm, Var, ids,
                                            Ren_ltm, Ren4, ren4, Up_vty_ltm,
                                            Up_ltm, up_ltm, Up_cty_ltm,
                                            Up_ltm, up_ltm, Up_vl_ltm,
                                            Up_ltm, up_ltm, Up_ltm_vty,
                                            Up_vty, up_vty, Up_ltm_cty,
                                            Up_cty, up_cty, Up_ltm_vl, Up_vl,
                                            up_vl, Up_ltm_ltm, Up_ltm,
                                            up_ltm, Subst_ltm, Subst4, subst4
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_ltm_pointwise
                 | progress setoid_rewrite substSubst_ltm
                 | progress setoid_rewrite substRen_ltm_pointwise
                 | progress setoid_rewrite substRen_ltm
                 | progress setoid_rewrite renSubst_ltm_pointwise
                 | progress setoid_rewrite renSubst_ltm
                 | progress setoid_rewrite renRen'_ltm_pointwise
                 | progress setoid_rewrite renRen_ltm
                 | progress setoid_rewrite substSubst_lty_pointwise
                 | progress setoid_rewrite substSubst_lty
                 | progress setoid_rewrite substRen_lty_pointwise
                 | progress setoid_rewrite substRen_lty
                 | progress setoid_rewrite renSubst_lty_pointwise
                 | progress setoid_rewrite renSubst_lty
                 | progress setoid_rewrite renRen'_lty_pointwise
                 | progress setoid_rewrite renRen_lty
                 | progress setoid_rewrite substSubst_cm_pointwise
                 | progress setoid_rewrite substSubst_cm
                 | progress setoid_rewrite substSubst_vl_pointwise
                 | progress setoid_rewrite substSubst_vl
                 | progress setoid_rewrite substRen_cm_pointwise
                 | progress setoid_rewrite substRen_cm
                 | progress setoid_rewrite substRen_vl_pointwise
                 | progress setoid_rewrite substRen_vl
                 | progress setoid_rewrite renSubst_cm_pointwise
                 | progress setoid_rewrite renSubst_cm
                 | progress setoid_rewrite renSubst_vl_pointwise
                 | progress setoid_rewrite renSubst_vl
                 | progress setoid_rewrite renRen'_cm_pointwise
                 | progress setoid_rewrite renRen_cm
                 | progress setoid_rewrite renRen'_vl_pointwise
                 | progress setoid_rewrite renRen_vl
                 | progress setoid_rewrite substSubst_cty_pointwise
                 | progress setoid_rewrite substSubst_cty
                 | progress setoid_rewrite substSubst_vty_pointwise
                 | progress setoid_rewrite substSubst_vty
                 | progress setoid_rewrite substRen_cty_pointwise
                 | progress setoid_rewrite substRen_cty
                 | progress setoid_rewrite substRen_vty_pointwise
                 | progress setoid_rewrite substRen_vty
                 | progress setoid_rewrite renSubst_cty_pointwise
                 | progress setoid_rewrite renSubst_cty
                 | progress setoid_rewrite renSubst_vty_pointwise
                 | progress setoid_rewrite renSubst_vty
                 | progress setoid_rewrite renRen'_cty_pointwise
                 | progress setoid_rewrite renRen_cty
                 | progress setoid_rewrite renRen'_vty_pointwise
                 | progress setoid_rewrite renRen_vty
                 | progress setoid_rewrite varLRen'_ltm_pointwise
                 | progress setoid_rewrite varLRen'_ltm
                 | progress setoid_rewrite varL'_ltm_pointwise
                 | progress setoid_rewrite varL'_ltm
                 | progress setoid_rewrite rinstId'_ltm_pointwise
                 | progress setoid_rewrite rinstId'_ltm
                 | progress setoid_rewrite instId'_ltm_pointwise
                 | progress setoid_rewrite instId'_ltm
                 | progress setoid_rewrite rinstId'_lty_pointwise
                 | progress setoid_rewrite rinstId'_lty
                 | progress setoid_rewrite instId'_lty_pointwise
                 | progress setoid_rewrite instId'_lty
                 | progress setoid_rewrite varLRen'_vl_pointwise
                 | progress setoid_rewrite varLRen'_vl
                 | progress setoid_rewrite varL'_vl_pointwise
                 | progress setoid_rewrite varL'_vl
                 | progress setoid_rewrite rinstId'_cm_pointwise
                 | progress setoid_rewrite rinstId'_cm
                 | progress setoid_rewrite rinstId'_vl_pointwise
                 | progress setoid_rewrite rinstId'_vl
                 | progress setoid_rewrite instId'_cm_pointwise
                 | progress setoid_rewrite instId'_cm
                 | progress setoid_rewrite instId'_vl_pointwise
                 | progress setoid_rewrite instId'_vl
                 | progress setoid_rewrite varLRen'_cty_pointwise
                 | progress setoid_rewrite varLRen'_cty
                 | progress setoid_rewrite varLRen'_vty_pointwise
                 | progress setoid_rewrite varLRen'_vty
                 | progress setoid_rewrite varL'_cty_pointwise
                 | progress setoid_rewrite varL'_cty
                 | progress setoid_rewrite varL'_vty_pointwise
                 | progress setoid_rewrite varL'_vty
                 | progress setoid_rewrite rinstId'_cty_pointwise
                 | progress setoid_rewrite rinstId'_cty
                 | progress setoid_rewrite rinstId'_vty_pointwise
                 | progress setoid_rewrite rinstId'_vty
                 | progress setoid_rewrite instId'_cty_pointwise
                 | progress setoid_rewrite instId'_cty
                 | progress setoid_rewrite instId'_vty_pointwise
                 | progress setoid_rewrite instId'_vty
                 | progress
                    unfold up_ltm_ltm, up_ltm_vl, up_ltm_cty, up_ltm_vty,
                     up_vl_ltm, up_cty_ltm, up_vty_ltm, upRen_ltm_ltm,
                     upRen_ltm_vl, upRen_ltm_cty, upRen_ltm_vty,
                     upRen_vl_ltm, upRen_cty_ltm, upRen_vty_ltm, up_vl_vl,
                     up_vl_cty, up_vl_vty, up_cty_vl, up_vty_vl, upRen_vl_vl,
                     upRen_vl_cty, upRen_vl_vty, upRen_cty_vl, upRen_vty_vl,
                     up_cty_cty, up_cty_vty, up_vty_cty, up_vty_vty,
                     upRen_cty_cty, upRen_cty_vty, upRen_vty_cty,
                     upRen_vty_vty, up_ren
                 | progress
                    cbn[subst_ltm ren_ltm subst_lty ren_lty subst_cm subst_vl
                       ren_cm ren_vl subst_cty subst_vty ren_cty ren_vty]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_vty, Var, ids, VarInstance_cty, Var, ids,
                  Ren_vty, Ren2, ren2, Ren_cty, Ren2, ren2, Up_vty_vty,
                  Up_vty, up_vty, Up_vty_cty, Up_cty, up_cty, Up_cty_vty,
                  Up_vty, up_vty, Up_cty_cty, Up_cty, up_cty, Subst_vty,
                  Subst2, subst2, Subst_cty, Subst2, subst2, VarInstance_vl,
                  Var, ids, Ren_vl, Ren3, ren3, Ren_cm, Ren3, ren3,
                  Up_vty_vl, Up_vl, up_vl, Up_cty_vl, Up_vl, up_vl,
                  Up_vl_vty, Up_vty, up_vty, Up_vl_cty, Up_cty, up_cty,
                  Up_vl_vl, Up_vl, up_vl, Subst_vl, Subst3, subst3, Subst_cm,
                  Subst3, subst3, Ren_lty, Ren2, ren2, Subst_lty, Subst2,
                  subst2, VarInstance_ltm, Var, ids, Ren_ltm, Ren4, ren4,
                  Up_vty_ltm, Up_ltm, up_ltm, Up_cty_ltm, Up_ltm, up_ltm,
                  Up_vl_ltm, Up_ltm, up_ltm, Up_ltm_vty, Up_vty, up_vty,
                  Up_ltm_cty, Up_cty, up_cty, Up_ltm_vl, Up_vl, up_vl,
                  Up_ltm_ltm, Up_ltm, up_ltm, Subst_ltm, Subst4, subst4 
                  in *; asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_ltm_pointwise;
                  try setoid_rewrite rinstInst'_ltm;
                  try setoid_rewrite rinstInst'_lty_pointwise;
                  try setoid_rewrite rinstInst'_lty;
                  try setoid_rewrite rinstInst'_cm_pointwise;
                  try setoid_rewrite rinstInst'_cm;
                  try setoid_rewrite rinstInst'_vl_pointwise;
                  try setoid_rewrite rinstInst'_vl;
                  try setoid_rewrite rinstInst'_cty_pointwise;
                  try setoid_rewrite rinstInst'_cty;
                  try setoid_rewrite rinstInst'_vty_pointwise;
                  try setoid_rewrite rinstInst'_vty.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_ltm_pointwise;
                  try setoid_rewrite_left rinstInst'_ltm;
                  try setoid_rewrite_left rinstInst'_lty_pointwise;
                  try setoid_rewrite_left rinstInst'_lty;
                  try setoid_rewrite_left rinstInst'_cm_pointwise;
                  try setoid_rewrite_left rinstInst'_cm;
                  try setoid_rewrite_left rinstInst'_vl_pointwise;
                  try setoid_rewrite_left rinstInst'_vl;
                  try setoid_rewrite_left rinstInst'_cty_pointwise;
                  try setoid_rewrite_left rinstInst'_cty;
                  try setoid_rewrite_left rinstInst'_vty_pointwise;
                  try setoid_rewrite_left rinstInst'_vty.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_ltm: rewrite.

#[global] Hint Opaque ren_ltm: rewrite.

#[global] Hint Opaque subst_lty: rewrite.

#[global] Hint Opaque ren_lty: rewrite.

#[global] Hint Opaque subst_cm: rewrite.

#[global] Hint Opaque subst_vl: rewrite.

#[global] Hint Opaque ren_cm: rewrite.

#[global] Hint Opaque ren_vl: rewrite.

#[global] Hint Opaque subst_cty: rewrite.

#[global] Hint Opaque subst_vty: rewrite.

#[global] Hint Opaque ren_cty: rewrite.

#[global] Hint Opaque ren_vty: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.

