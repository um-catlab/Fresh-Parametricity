(* Definable computations of Church type F A can be run against an abstract
   answer and a single fresh continuation variable. Any finite normal form
   at this answer is either error or an invocation of that continuation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Safety OblTests.
Import ListNotations.

Definition answer := var_cty 0.
Definition callback A := TU (TArr A answer).
Definition call v := App (Force (var_vl 0)) v.
Inductive neutral A : cty -> cm -> Prop :=
| operator : neutral A (TArr A answer) (Force (var_vl 0))
| invocation v : [callback A] ⊢PLv v : A -> neutral A answer (call v).

Lemma singleton_value A i T : nth_error [callback A] i = Some T -> i = 0 /\ T = callback A.
Proof. intros H. destruct i as [|[|i]]; try discriminate; inversion H; auto. Qed.
Lemma variable_thunk A Σ v B : PL ∣ Σ ∣ [callback A] ⊢v v : TU B ->
  (exists m, v = VThunk m) \/ (v = var_vl 0 /\ B = TArr A answer).
Proof.
  inversion 1; subst; eauto. match goal with E : nth_error _ _ = _ |- _ =>
    destruct (singleton_value _ _ _ E) as [-> Eq]; injection Eq as ->; auto end.
Qed.
Lemma variable_bool A Σ v : PL ∣ Σ ∣ [callback A] ⊢v v : TBool -> v = VTru \/ v = VFls.
Proof. inversion 1; subst; auto. match goal with E : nth_error _ _ = _ |- _ => destruct (singleton_value _ _ _ E); discriminate end. Qed.
Lemma variable_prod A Σ v B C : PL ∣ Σ ∣ [callback A] ⊢v v : TProd B C -> exists x y, v = VPair x y.
Proof. inversion 1; subst; eauto. match goal with E : nth_error _ _ = _ |- _ => destruct (singleton_value _ _ _ E); discriminate end. Qed.

Theorem symbolic_progress A L Γ M B : PL ∣ L ∣ Γ ⊢c M : B -> L = [] -> Γ = [callback A] ->
  terminal M \/ neutral A B M \/ exists M', ⟨[] ∣ M⟩ ↦ ⟨[] ∣ M'⟩.
Proof.
  induction 1; intros EL EG; subst; try discriminate; try solve [left; constructor].
  - destruct (variable_thunk _ _ _ _ H) as [(m & ->)|[-> ->]];
      [right; right; eexists; constructor|right; left; constructor].
  - destruct (IHctyped eq_refl eq_refl) as [Ht|[Hn|(m & Hs)]].
    + right; right. inversion Ht; subst; try (inversion H; fail); eexists; [apply S_Beta|apply S_ErrApp].
    + inversion Hn; subst. right; left; constructor; assumption.
    + right; right; eexists; apply S_App,Hs.
  - destruct (IHctyped eq_refl eq_refl) as [Ht|[Hn|(m & Hs)]].
    + right; right. inversion Ht; subst; try (inversion H0; fail); eexists; [apply S_BetaV|apply S_ErrAppV].
    + inversion Hn.
    + right; right; eexists; apply S_AppV,Hs.
  - destruct (IHctyped eq_refl eq_refl) as [Ht|[Hn|(m & Hs)]].
    + right; right. inversion Ht; subst; try (inversion H0; fail); eexists; [apply S_BetaC|apply S_ErrAppC].
    + inversion Hn.
    + right; right; eexists; apply S_AppC,Hs.
  - destruct (variable_bool _ _ _ H) as [-> | ->]; right; right; eexists; constructor.
  - destruct (variable_prod _ _ _ _ _ H) as (x & y & ->). right; right; eexists; constructor.
  - right; right; eexists; constructor.
Qed.

Theorem answer_progress A M : [callback A] ⊢PLc M : answer ->
  M = Err \/ (exists v, M = call v /\ [callback A] ⊢PLv v : A) \/ exists M', ⟨[] ∣ M⟩ ↦ ⟨[] ∣ M'⟩.
Proof.
  intros HT. destruct (symbolic_progress A _ _ _ _ HT eq_refl eq_refl) as [Ht|[Hn|Hs]]; [|inversion Hn; subst; eauto 6|eauto].
  inversion Ht; subst; try (inversion HT; fail); auto.
Qed.

Definition shift_answer A := ren_vty id shift A.
Definition generic p := App (TAppC (ren_cm id shift shift p) answer) (var_vl 0).
Definition fill_answer C k M := subst_cm var_vty (scons C var_cty) (scons k var_vl) M.
Definition fill_payload C k v := subst_vl var_vty (scons C var_cty) (scons k var_vl) v.
Lemma shift_F A : ren_cty id shift (FTy A) = FTy (shift_answer A).
Proof. unfold FTy,shift_answer. cbn. f_equal; f_equal; f_equal; f_equal. rewrite !renRen_vty. apply extRen_vty; reflexivity. Qed.
Lemma generic_typed p A : [] ⊢PLc p : FTy A -> [callback (shift_answer A)] ⊢PLc generic p : answer.
Proof.
  intro H. apply (T_App _ _ _ _ _ (callback (shift_answer A))); [|apply T_Var; reflexivity].
  unfold callback. rewrite <- FTy_inst. apply T_TAppC; [reflexivity|]. fold (FTy (shift_answer A)). rewrite <- shift_F.
  apply (proj2 (typed_ren PL) _ _ _ _ H id shift shift). apply ren_ok_shiftC_cons.
Qed.
Lemma fill_generic C k p : fill_answer C k (generic p) = App (TAppC p C) k.
Proof. unfold generic, fill_answer; cbn. f_equal; f_equal. rewrite renSubst_cm. apply idSubst_cm; reflexivity. Qed.
Lemma fill_scoped A C k v :
  plC C = true -> [] ⊢PLv k : TU (TArr A C) -> [callback (shift_answer A)] ⊢PLv v : shift_answer A ->
  [] ⊢PLv fill_payload C k v : A.
Proof.
  intros HC Hk Hv. unfold fill_payload. pose proof (proj1 (typed_subst PL) _ _ _ _ Hv var_vty (scons C var_cty) (scons k var_vl) []) as H.
  assert (subst_vty var_vty (scons C var_cty) (shift_answer A) = A) as E
    by (unfold shift_answer; rewrite renSubst_vty; apply idSubst_vty; reflexivity).
  rewrite E in H. apply H.
  - split; [reflexivity|intros [|i]; [exact HC|reflexivity]].
  - intros [|[|i]] T Ht; try discriminate. injection Ht as <-. unfold callback; cbn. now rewrite E.
Qed.
