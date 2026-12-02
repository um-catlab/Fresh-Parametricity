(* Polarity-directed coercions between the ordinary and explicit-case
   presentations. An inbound universal always discards its caller's tag.
   Calling an explicit-case universal always allocates a new private case. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
Import ListNotations.

Definition viewV tagged A := if tagged : bool then trV A else A.
Definition viewC tagged B := if tagged : bool then trC B else B.
Definition introV tagged m := if tagged : bool then TLamV (Lam (TCase (var_vty 0)) m) else TLamV m.
Definition elimV introduced called m :=
 let r := if introduced : bool then unscoped.shift else id in
 if called : bool then
   New (var_vty 0) (App (TAppV (ren_cm unscoped.shift id (fun i => S (r i)) m) (var_vty 0)) (var_vl 0))
 else TAppV (ren_cm unscoped.shift id r m) (var_vty 0).

Fixpoint adaptV (src dst : bool) A v k := match A with
 | TProd X Y => RecProd v (adaptV src dst X (var_vl 1) (adaptV src dst Y (var_vl 1)
       (subst_cm var_vty var_cty
         (scons (VPair (var_vl 1) (var_vl 0)) (fun n => var_vl (S (S (S (S n)))))) k)))
 | TU B => vsubst1 k (VThunk (adaptC src dst B (Force v)))
 | _ => vsubst1 k v
 end
with adaptC (src dst : bool) B m := match B with
 | TArr A C => Lam (viewV dst A) (adaptV dst src A (var_vl 0)
      (adaptC src dst C (App (ren_cm id id (fun i => S (S i)) m) (var_vl 0))))
 | TAllV C => introV dst (adaptC src dst C (elimV dst src m))
 | TAllC C => TLamC (adaptC src dst C (TAppC (ren_cm id unscoped.shift id m) (var_cty 0)))
 | _ => m
 end.

Lemma old_wrapper :
 (forall A v k, adaptV true true A v k = Wv A v k) /\
 (forall B m, adaptC true true B m = Wc B m).
Proof. apply vty_cty_ind; intros; cbn; congruence || now repeat match goal with H : forall _, _ |- _ => rewrite H end. Qed.

Lemma viewV_pair d A A' : viewV d (TProd A A') = TProd (viewV d A) (viewV d A').
Proof. destruct d;reflexivity. Qed.
Lemma viewV_thunk d B : viewV d (TU B) = TU (viewC d B).
Proof. destruct d;reflexivity. Qed.
Lemma viewC_arr d A B : viewC d (TArr A B) = TArr (viewV d A) (viewC d B).
Proof. destruct d;reflexivity. Qed.
Lemma viewC_allC d B : viewC d (TAllC B) = TAllC (viewC d B).
Proof. destruct d;reflexivity. Qed.

Definition inner_env (tag : bool) Γ := if tag then TCase (var_vty 0) :: shiftV Γ else shiftV Γ.
Lemma intro_typed tag S Γ B m : FPL ∣ shiftV S ∣ inner_env tag Γ ⊢c m : viewC tag B ->
 FPL ∣ S ∣ Γ ⊢c introV tag m : viewC tag (TAllV B).
Proof. intros H;destruct tag;cbn in *; repeat constructor; auto. Qed.
Lemma elim_typed added called S Γ B m : FPL ∣ S ∣ Γ ⊢c m : viewC called (TAllV B) ->
 FPL ∣ shiftV S ∣ inner_env added Γ ⊢c elimV added called m : viewC called B.
Proof.
 intros HM. destruct called.
 - change (FPL ∣ S ∣ Γ ⊢c m : TAllV (TArr (TCase (var_vty 0)) (trC B))) in HM.
   destruct added; cbn [elimV inner_env viewC].
   all: eapply T_New; [reflexivity|].
   all: eapply (T_App _ _ _ _ _ (TCase (var_vty 0))); [|apply T_Var; reflexivity].
   all: rewrite <-(vinst_ren_up (trC B));
   change (TArr (TCase (var_vty 0)) (vinst (ren_cty (up_ren shift) id (trC B)) (var_vty 0)))
      with (vinst (TArr (TCase (var_vty 0)) (ren_cty (up_ren shift) id (trC B))) (var_vty 0));
   eapply T_TAppV; [exact I|].
   all: eapply (proj2 (typed_ren FPL) _ _ _ _ HM shift id); intros i;cbn;unfold shiftV;now rewrite nth_error_map.
 - change (FPL ∣ S ∣ Γ ⊢c m : TAllV B) in HM.
   destruct added;cbn [elimV inner_env viewC]; rewrite <-(vinst_ren_up B).
   all: eapply T_TAppV; [exact I|]. 
   all: eapply (proj2 (typed_ren FPL) _ _ _ _ HM shift id);intros i;cbn;unfold shiftV;now rewrite nth_error_map.
Qed.

Lemma adapters_typed :
 (forall A src dst S Γ v k B, plV A = true ->
   FPL ∣ S ∣ Γ ⊢v v : viewV src A -> FPL ∣ S ∣ viewV dst A :: Γ ⊢c k : B ->
   FPL ∣ S ∣ Γ ⊢c adaptV src dst A v k : B) /\
 (forall B src dst S Γ m, plC B = true ->
   FPL ∣ S ∣ Γ ⊢c m : viewC src B -> FPL ∣ S ∣ Γ ⊢c adaptC src dst B m : viewC dst B).
Proof.
 apply vty_cty_ind; intros; cbn [adaptV adaptC] in *;
 rewrite ?viewV_pair, ?viewV_thunk, ?viewC_arr, ?viewC_allC in *; cbn [plV plC] in *; try discriminate.
 - destruct src,dst; eapply typed_vsubst1; eassumption.
 - destruct src,dst; eapply typed_vsubst1; eassumption.
 - apply Bool.andb_true_iff in H1 as [HA HB]. eapply T_RecProd; [eassumption|].
   eapply H;[exact HA|constructor;reflexivity|]. eapply H0;[exact HB|constructor;reflexivity|].
   eapply typed_csubst;[|eassumption]. intros [|i] A0 E;cbn in E;[injection E as <-;constructor;constructor;reflexivity|constructor;exact E].
 - eapply typed_vsubst1; [eassumption|]. apply T_Thunk. eapply H;[assumption|econstructor;eassumption].
 - destruct src,dst;assumption.
 - destruct src,dst;assumption.
 - apply Bool.andb_true_iff in H1 as [HA HB]. apply T_Lam;[exact I|].
   eapply H;[exact HA|constructor;reflexivity|]. eapply H0;[exact HB|].
   eapply T_App;[|constructor;reflexivity]. eapply typed_cren; [reflexivity|eassumption].
 - eapply intro_typed. eapply H; [assumption|]. apply elim_typed;assumption.
 - constructor. eapply H;[assumption|]. rewrite <-(cinst_ren_up (viewC src c)). eapply T_TAppC;[exact I|].
   eapply (proj2 (typed_ren FPL) _ _ _ _ H1 id shift);intros i;unfold shiftC; now rewrite nth_error_map.
Qed.
Print Assumptions adapters_typed.
