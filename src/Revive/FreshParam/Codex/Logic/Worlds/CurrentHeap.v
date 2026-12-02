(* Testing function arguments only in the current heap cannot validate
   imports. At the empty heap every supported value is different from every
   name. A target Church producer calls its consumer with a newly allocated
   name. Two typed consumers that agree on all current arguments then differ
   on the producer's argument. This refutes the current-heap bridge even when
   the producer passes through the actual source wrapper. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Translate FPLSubst OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Instantiation.
Import ListNotations.

Definition key := TCase TBool.
Definition X := var_vty 0.
Definition result (b : bool) := if b then VTru else VFls.
Definition inspect b := Lam key (RecOSum (var_vl 0) (VInj (var_vl 0) VTru) (Halt (result b)) Err).
Definition consume b := VThunk (inspect b).

Definition make_key :=
  TLamC (Lam (TU (TArr key (var_cty 0)))
    (New TBool (App (Force (var_vl 1)) (var_vl 0)))).
Definition wrap_make_key :=
  subst_cm (fun _ => key) var_cty (scons (VThunk make_key) var_vl)
    (Wc (FTy X) (Force (var_vl 0))).
Definition invoke f b := App (TAppC f TObs) (consume b).

Lemma make_key_typed : [] ∣ [] ⊢FPLc make_key : FTy key.
Proof.
  repeat constructor; try reflexivity. eapply T_App; [apply T_Force,T_Var; reflexivity|apply T_Var; reflexivity].
Qed.
Lemma consumer_typed b : [] ∣ [] ⊢FPLv consume b : TU (TArr key TObs).
Proof.
  apply T_Thunk,T_Lam; [exact I|]. eapply T_RecOSum; [reflexivity|apply T_Var; reflexivity| | |].
  - econstructor; [reflexivity | apply T_Var; reflexivity | constructor].
  - constructor. destruct b; constructor.
  - constructor; exact I.
Qed.
Lemma wrapped_typed : [] ∣ [] ⊢FPLc wrap_make_key : FTy key.
Proof.
  unfold wrap_make_key.
  assert (HT : [] ∣ [TU (trC (FTy X))] ⊢FPLc Wc (FTy X) (Force (var_vl 0)) : trC (FTy X)).
  { apply (proj2 W_typed),T_Force,T_Var; reflexivity. }
  change (FPL ∣ [] ∣ [] ⊢c subst_cm (fun _ => key) var_cty (scons (VThunk make_key) var_vl)
    (Wc (FTy X) (Force (var_vl 0))) : subst_cty (fun _ => key) var_cty (trC (FTy X))).
  apply (proj2 (typed_subst FPL) _ _ _ _ HT); [split; reflexivity|].
  intros [|[|i]] A H; try discriminate. injection H as <-. constructor. exact make_key_typed.
Qed.

Lemma runs_make_key b : reaches [] (invoke make_key b) (if b then yes else no).
Proof. destruct b; eexists; run. Qed.
Lemma runs_wrapped b : reaches [] (invoke wrap_make_key b) (if b then yes else no).
Proof. destruct b; eexists; run. Qed.

Lemma supported_not_name x : supported_v [] x -> forall n, x <> VName n.
Proof. intros H n ->. specialize (H S ltac:(intros i Hi; cbn in Hi; lia)). cbn in H. injection H; lia. Qed.

Lemma blocked x b : supported_v [] x -> forall o, ~ reaches [] (App (inspect b) x) o.
Proof.
  intros Hx o H. assert (Hst : step [] (App (inspect b) x) []
    (RecOSum x (VInj x VTru) (Halt (result b)) Err)).
  { destruct b; constructor. }
  apply (observe_prefix _ _ _ _ (St_step _ _ _ _ _ _ Hst (St_refl _ _)) o) in H.
  destruct H as [L E]. inversion E; subst.
  - destruct o; discriminate.
  - match goal with h : step _ (RecOSum _ _ _ _) _ _ |- _ => inversion h; subst end.
    all: eapply supported_not_name; [eassumption|reflexivity].
Qed.

Lemma consumers_agree b c x y : supported_v [] x -> supported_v [] y ->
  observe [] [] (App (inspect b) x) (App (inspect c) y).
Proof. intros Hx Hy o; split; intros H; exfalso; [exact (blocked x b Hx o H)|exact (blocked y c Hy o H)]. Qed.
Lemma consume_support b : supported_v [] (consume b).
Proof. destruct b; intros f H; reflexivity. Qed.

Local Abbreviation G := pairs_of_heaps.
Lemma consumer_related e w b c :
  origin G w = [] -> destination G w = [] ->
  (forall m n, observe [] [] m n -> cr G e 0 w m n) ->
  value G (TU (TArr X (var_cty 0))) e w (consume b) (consume c).
Proof.
  intros Hl Hr HR. exists (inspect b),(inspect c). split; [reflexivity|]. split; [reflexivity|].
  intros x y Hx Hy _ _ _. apply HR,consumers_agree; rewrite ?Hl, ?Hr in *; assumption.
Qed.

Theorem current_heap_rejects f :
  (forall b, reaches [] (invoke f b) (if b then yes else no)) ->
  forall a, ~ computation G (FTy X) (diagonal G a) (identity G []) f f.
Proof.
  intros Hrun a H. set (O := object_c G a TObs).
  pose proof (H O O _ (diag_c_sat G O) (diag_c_closed G O)) as Hf.
  specialize (Hf (consume true) (consume false) (consume_support true) (consume_support false)).
  assert (Heq : observe [] [] (invoke f true) (invoke f false)).
  { apply Hf; try apply eq_refl.
    all: eapply consumer_related; [reflexivity|reflexivity|]; cbn; intros; auto. intros _. exact H0. }
  pose proof (proj1 (Heq yes) (Hrun true)) as Hl. destruct Hl as [L Hl].
  destruct (Hrun false) as [K Hr]. discriminate (steps_halt_det _ _ _ _ Hl _ _ Hr).
Qed.

Theorem supported_current_heap_counterexample a :
  ([] ∣ [] ⊢FPLc wrap_make_key : FTy key) /\
  ~ computation G (FTy X) (diagonal G a) (identity G []) wrap_make_key wrap_make_key.
Proof. split; [apply wrapped_typed|apply current_heap_rejects,runs_wrapped]. Qed.

Print Assumptions supported_current_heap_counterexample.
