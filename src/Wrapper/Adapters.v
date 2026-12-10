(* Adapters between the two interfaces of an L type B̲: Source (B̲ itself) and
   Target (⟦B̲⟧). At a value universal the adapter adds or discards the case argument
   according to the interface: a Target producer is called with a fresh case, a Target
   consumer receives a case it ignores.
     up B̲ = adaptC Source Target B̲        down B̲ = adaptC Target Source B̲
   adaptC Target Target B̲ is the wrapper Wc B̲. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import CtxEquiv.
From Revive.FreshParam.Wrapper Require Import Translate.
Import ListNotations.

Inductive iface := Source | Target.

Definition viewV (i : iface) (A : vty) : vty := match i with Source => A | Target => trV A end.
Definition viewC (i : iface) (B : cty) : cty := match i with Source => B | Target => trC B end.

(* ΛX. m, or ΛX. λσ:Case X. m *)
Definition intro (i : iface) (m : cm) : cm :=
  match i with Source => TLamV m | Target => TLamV (Lam (TCase (var_vty 0)) m) end.

(* eliminate m : ∀X. viewC from B̲ at X, under the binders intro to adds *)
Definition elim (to from : iface) (m : cm) : cm :=
  let r := match to with Source => id | Target => shift end in
  match from with
  | Source => TAppV (ren_cm shift id r m) (var_vty 0)
  | Target => New (var_vty 0) (App (TAppV (ren_cm shift id (fun i => S (r i)) m) (var_vty 0)) (var_vl 0))
  end.

Fixpoint adaptV (from to : iface) (A : vty) (v : vl) (k : cm) : cm :=
  match A with
  | TProd A1 A2 =>
      RecProd v (adaptV from to A1 (var_vl 1) (adaptV from to A2 (var_vl 1)
        (subst_cm var_vty var_cty
           (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) k)))
  | TU B => vsubst1 k (VThunk (adaptC from to B (Force v)))
  | _ => vsubst1 k v
  end
with adaptC (from to : iface) (B : cty) (m : cm) : cm :=
  match B with
  | TArr A C => Lam (viewV to A) (adaptV to from A (var_vl 0)
      (adaptC from to C (App (ren_cm id id (fun i => S (S i)) m) (var_vl 0))))
  | TAllV C => intro to (adaptC from to C (elim to from m))
  | TAllC C => TLamC (adaptC from to C (TAppC (ren_cm id shift id m) (var_cty 0)))
  | _ => m
  end.

Definition up (B : cty) : cm -> cm := adaptC Source Target B.
Definition down (B : cty) : cm -> cm := adaptC Target Source B.

Lemma adapt_wrapper :
  (forall A v k, adaptV Target Target A v k = Wv A v k) /\
  (forall B m, adaptC Target Target B m = Wc B m).
Proof.
  apply vty_cty_ind; intros; cbn; try reflexivity;
    repeat match goal with H : forall _, _ |- _ => rewrite H end; reflexivity.
Qed.

Lemma viewV_pair i A A' : viewV i (TProd A A') = TProd (viewV i A) (viewV i A').
Proof. destruct i; reflexivity. Qed.
Lemma viewV_thunk i B : viewV i (TU B) = TU (viewC i B).
Proof. destruct i; reflexivity. Qed.
Lemma viewC_arr i A B : viewC i (TArr A B) = TArr (viewV i A) (viewC i B).
Proof. destruct i; reflexivity. Qed.
Lemma viewC_allC i B : viewC i (TAllC B) = TAllC (viewC i B).
Proof. destruct i; reflexivity. Qed.

(* the term context under the binders intro adds *)
Definition inner_env (i : iface) (Γ : list vty) : list vty :=
  match i with Source => shiftV Γ | Target => TCase (var_vty 0) :: shiftV Γ end.

Lemma intro_typed i Σ Γ B m :
  L_OSum ∣ shiftV Σ ∣ inner_env i Γ ⊢c m : viewC i B ->
  L_OSum ∣ Σ ∣ Γ ⊢c intro i m : viewC i (TAllV B).
Proof. intros H; destruct i; cbn in *; repeat constructor; auto. Qed.

Lemma elim_typed to from Σ Γ B m :
  L_OSum ∣ Σ ∣ Γ ⊢c m : viewC from (TAllV B) ->
  L_OSum ∣ shiftV Σ ∣ inner_env to Γ ⊢c elim to from m : viewC from B.
Proof.
  intros HM. destruct from.
  - change (L_OSum ∣ Σ ∣ Γ ⊢c m : TAllV B) in HM.
    destruct to; cbn [elim inner_env viewC]; rewrite <- (vinst_ren_up B).
    all: eapply T_TAppV; [exact I |].
    all: eapply (proj2 (typed_ren L_OSum) _ _ _ _ HM shift id); intros i; cbn;
         unfold shiftV; now rewrite nth_error_map.
  - change (L_OSum ∣ Σ ∣ Γ ⊢c m : TAllV (TArr (TCase (var_vty 0)) (trC B))) in HM.
    destruct to; cbn [elim inner_env viewC].
    all: eapply T_New; [reflexivity |].
    all: eapply (T_App _ _ _ _ _ (TCase (var_vty 0))); [| apply T_Var; reflexivity].
    all: rewrite <- (vinst_ren_up (trC B));
      change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC B)) (var_vty 0)))
        with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC B))) (var_vty 0));
      eapply T_TAppV; [exact I |].
    all: eapply (proj2 (typed_ren L_OSum) _ _ _ _ HM shift id); intros i; cbn;
         unfold shiftV; now rewrite nth_error_map.
Qed.

Lemma adapters_typed :
  (forall A from to Σ Γ v k B, plV A = true ->
     L_OSum ∣ Σ ∣ Γ ⊢v v : viewV from A -> L_OSum ∣ Σ ∣ viewV to A :: Γ ⊢c k : B ->
     L_OSum ∣ Σ ∣ Γ ⊢c adaptV from to A v k : B) /\
  (forall B from to Σ Γ m, plC B = true ->
     L_OSum ∣ Σ ∣ Γ ⊢c m : viewC from B -> L_OSum ∣ Σ ∣ Γ ⊢c adaptC from to B m : viewC to B).
Proof.
  apply vty_cty_ind; intros; cbn [adaptV adaptC] in *;
    rewrite ?viewV_pair, ?viewV_thunk, ?viewC_arr, ?viewC_allC in *; cbn [plV plC] in *;
    try discriminate.
  - destruct from, to; eapply typed_vsubst1; eassumption.
  - destruct from, to; eapply typed_vsubst1; eassumption.
  - apply Bool.andb_true_iff in H1 as [HA HB]. eapply T_RecProd; [eassumption |].
    eapply H; [exact HA | constructor; reflexivity |].
    eapply H0; [exact HB | constructor; reflexivity |].
    eapply typed_csubst; [| eassumption].
    intros [|i] A0 E; cbn in E; [injection E as <-; constructor; constructor; reflexivity | constructor; exact E].
  - eapply typed_vsubst1; [eassumption |]. apply T_Thunk. eapply H; [assumption | econstructor; eassumption].
  - destruct from, to; assumption.
  - destruct from, to; assumption.
  - apply Bool.andb_true_iff in H1 as [HA HB]. apply T_Lam; [exact I |].
    eapply H; [exact HA | constructor; reflexivity |]. eapply H0; [exact HB |].
    eapply T_App; [| constructor; reflexivity]. eapply typed_cren; [reflexivity | eassumption].
  - eapply intro_typed. eapply H; [assumption |]. apply elim_typed; assumption.
  - constructor. eapply H; [assumption |]. rewrite <- (cinst_ren_up (viewC from c)).
    eapply T_TAppC; [exact I |].
    eapply (proj2 (typed_ren L_OSum) _ _ _ _ H1 id shift); intros i; unfold shiftC; now rewrite nth_error_map.
Qed.

(* the adapter as a one-hole context: (λf. adapt (force f)) (thunk □) *)
Definition boundary_context (from to : iface) (B : cty) : cctx :=
  CAppR (Lam (TU (viewC from B)) (adaptC from to B (Force (var_vl 0)))) (VCThunk CHole).

Lemma boundary_typed from to Γ B : plC B = true ->
  L_OSum ∣ Γ ⊢ viewC from B ⇝c boundary_context from to B : Γ ⊢ viewC to B.
Proof.
  intros Hb. eapply CT_AppR; [| apply VCT_Thunk, CT_Hole].
  apply T_Lam; [exact I |]. apply (proj2 adapters_typed); [exact Hb |].
  apply T_Force, T_Var; reflexivity.
Qed.
