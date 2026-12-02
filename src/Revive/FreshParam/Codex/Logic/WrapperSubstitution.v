(* Does wrapping commute with type substitution up to contextual equivalence?
   A computation variable has no eliminators of its own. Its wrapper is the
   identity. After instantiation at ∀X.Obs, a wrapper must freshen the name
   supplied to its argument. A target client can observe this difference. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate OblTests.
Import ListNotations.

Definition Z := var_cty 0.
Definition T := TAllV TObs.
Definition read_x := Force (var_vl 0).

Lemma read_x_before : [TU Z] ⊢PLc read_x : Z.
Proof. constructor. constructor. reflexivity. Qed.

Definition wrap_then_substitute :=
  tsubstC (WG [TU Z] Z (trc read_x)) (trC T).
Definition substitute_then_wrap :=
  WG [TU (cinst Z T)] (cinst Z T) (trc (tsubstC read_x T)).

Definition client_ty := TU (TArr (TU (trC T)) (trC T)).
Definition probe_context :=
  CAppR
    (Lam client_ty
      (New TBool
        (App
          (TAppV
            (App (Force (var_vl 1)) (VThunk eqB))
            TBool)
          (var_vl 0))))
    (VCThunk (CLam (TU (trC T)) CHole)).

Lemma probe_context_typed :
  ctx_typed FPL probe_context [TU (trC T)] (trC T).
Proof.
  unfold ctx_typed, probe_context.
  apply (CT_AppR _ _ _ _ _ _ client_ty).
  - constructor; [exact I |]. constructor; [reflexivity |].
    apply (T_App _ _ _ _ _ (TCase TBool)).
    + apply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) TObs));
        [exact I |].
      apply (T_App _ _ _ _ _ (TU (trC T))).
      * constructor. constructor. reflexivity.
      * constructor. unfold eqB. constructor. constructor; [exact I |].
        eapply T_RecOSum; [reflexivity | constructor; reflexivity | | |].
        -- econstructor; [reflexivity | constructor; reflexivity | constructor].
        -- constructor. constructor.
        -- constructor. constructor.
    + constructor. reflexivity.
  - constructor. constructor; [exact I |]. constructor.
Qed.

Theorem wrapped_substitution_separated :
  halts (cplug probe_context wrap_then_substitute) VTru /\
  halts (cplug probe_context substitute_then_wrap) VFls.
Proof. split; eexists; cbn; run. Qed.

Corollary wrapped_substitution_is_not_natural :
  ~ ([TU (trC T)] ⊢FPL wrap_then_substitute ≅ substitute_then_wrap : trC T).
Proof.
  intros [_ [_ HC]].
  destruct (HC _ probe_context_typed) as [Hb _].
  destruct wrapped_substitution_separated as [Hl Hr].
  apply Hb in Hl. discriminate (halts_det _ _ _ Hl Hr).
Qed.

Print Assumptions wrapped_substitution_is_not_natural.

(* The same client with an independent name at the final type application. *)
Definition fresh_probe_context :=
  CAppR
    (Lam client_ty
      (New TBool
        (New TBool
          (App
            (TAppV
              (App (Force (var_vl 2)) (VThunk (ren_cm id id shift eqB)))
              TBool)
            (var_vl 0)))))
    (VCThunk (CLam (TU (trC T)) CHole)).

Lemma fresh_probe_context_typed :
  ctx_typed FPL fresh_probe_context [TU (trC T)] (trC T).
Proof.
  unfold ctx_typed, fresh_probe_context.
  apply (CT_AppR _ _ _ _ _ _ client_ty).
  - constructor; [exact I |]. constructor; [reflexivity |].
    constructor; [reflexivity |]. apply (T_App _ _ _ _ _ (TCase TBool)).
    + apply (T_TAppV _ _ _ _ (TArr (TCase (var_vty 0)) TObs));
        [exact I |].
      apply (T_App _ _ _ _ _ (TU (trC T))).
      * constructor. constructor. reflexivity.
      * constructor. apply typed_cwk.
        unfold eqB. constructor. constructor; [exact I |].
        eapply T_RecOSum; [reflexivity | constructor; reflexivity | | |].
        -- econstructor; [reflexivity | constructor; reflexivity | constructor].
        -- constructor. constructor.
        -- constructor. constructor.
    + constructor. reflexivity.
  - constructor. constructor; [exact I |]. constructor.
Qed.

(* This consequence makes no assumption about the term's implementation.
   Preserving the abstract wrapper at this concrete specialization is already
   incompatible with independence of the caller's choice of case. *)
Theorem natural_specialization_observes_aliases (M : cm) :
  ([TU (trC T)] ⊢FPL wrap_then_substitute ≅ M : trC T) ->
  halts (cplug probe_context M) VTru /\
  halts (cplug fresh_probe_context M) VFls.
Proof.
  intros [_ [_ H]].
  destruct (H _ probe_context_typed) as [Hshared _].
  destruct (H _ fresh_probe_context_typed) as [Hfresh _].
  split.
  - apply Hshared, wrapped_substitution_separated.
  - apply Hfresh. eexists; cbn; run.
Qed.

Corollary no_natural_fresh_specialization (M : cm) :
  ([TU (trC T)] ⊢FPL wrap_then_substitute ≅ M : trC T) ->
  ~ same_outcome (cplug probe_context M) (cplug fresh_probe_context M).
Proof.
  intros H [Hobs _].
  destruct (natural_specialization_observes_aliases _ H) as [Ht Hf].
  apply Hobs in Ht. discriminate (halts_det _ _ _ Ht Hf).
Qed.

Print Assumptions no_natural_fresh_specialization.
