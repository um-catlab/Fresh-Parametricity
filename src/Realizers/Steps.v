(* One-step reduction of the realizers (syntax in UC.sig).
     v ::= x | true | false | (v, v) | zero | succ v | thunk m
     m ::= force v | λx. m | m v | rec_𝔹 v {m | m} | rec_× v {x, y. m} | rec_ℕ v {m | x. m}
         | halt v | ℧
         | fix x. m | fixₙ x. m | catch x. m | abort m | choose m m
   The only evaluation context is application to a value, so a computation is a head
   under a stack k = [v₁; …; vₙ] of arguments, plug k m = m v₁ ⋯ vₙ.
   Three kinds of step:
     pure      m ⤳ m'          β-steps, closed under [·] v
     control   catch x. m  under k  becomes  m[escape k / x]  under k
               abort m     under k  becomes  m  (the whole stack is discarded)
     choice    choose l r  under k  becomes  l or r under k, chosen by the next bit of
               the script s; an exhausted script takes l
   A configuration ⟪ s ∣ m ⟫ pairs a script with a computation. Pure and control steps
   leave the script alone; a choice consumes one bit. At most one step applies. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Realizers Require Export UC_syntax.
Import ListNotations.

Definition usubst1 (M : uc) (V : uv) : uc := subst_uc (scons V var_uv) M.
Definition usubst2 (M : uc) (V W : uv) : uc := subst_uc (scons W (scons V var_uv)) M.

(* ---------- Terminals ---------- *)

Inductive uterm : uc -> Prop :=
| UT_Lam M :  uterm (ULam M)
| UT_Halt V : uterm (UHalt V)
| UT_Err :    uterm UErr.

(* ---------- Pure steps ---------- *)

Reserved Notation "M ⤳ M'" (at level 70).

Inductive ustep : uc -> uc -> Prop :=
| US_Force M :       UForce (UThunk M) ⤳ M
| US_Beta M V :      UApp (ULam M) V ⤳ usubst1 M V
| US_RecT M N :      URecB UTru M N ⤳ M
| US_RecF M N :      URecB UFls M N ⤳ N
| US_RecProd V W M : URecProd (UPair V W) M ⤳ usubst2 M V W
| US_RecZ M N :      URecNat UZero M N ⤳ M
| US_RecS V M N :    URecNat (USucc V) M N ⤳ usubst1 N V
| US_Fix M :         UFix M ⤳ usubst1 M (UThunk (UFix M))
| US_FixS n M :      UFixN (S n) M ⤳ usubst1 M (UThunk (UFixN n M))
| US_Fix0 M :        UFixN 0 M ⤳ UFixN 0 M
| US_App M M' V :    M ⤳ M' -> UApp M V ⤳ UApp M' V
| US_ErrApp V :      UApp UErr V ⤳ UErr
where "M ⤳ M'" := (ustep M M').

Lemma uterm_no_ustep T M : uterm T -> ~ T ⤳ M.
Proof. intros HT H. inversion HT; subst; inversion H. Qed.

Lemma ustep_det M M1 M2 : M ⤳ M1 -> M ⤳ M2 -> M1 = M2.
Proof.
  intros H1. revert M2. induction H1; intros M2 H2; inversion H2; subst; try reflexivity;
    try (match goal with H : ULam _ ⤳ _ |- _ => inversion H end);
    try (match goal with H : UErr ⤳ _ |- _ => inversion H end);
    try (inversion H1; fail).
  f_equal. auto.
Qed.

(* ---------- Stacks ---------- *)

(* plug [v₁; …; vₙ] m = m v₁ ⋯ vₙ: the head of the list is the innermost argument *)
Fixpoint plug (k : list uv) (m : uc) : uc :=
  match k with [] => m | v :: k => plug k (UApp m v) end.

Lemma plug_app k h m : plug (k ++ h) m = plug h (plug k m).
Proof. revert m. induction k; intros m; cbn; auto. Qed.

Lemma plug_ustep k M M' : M ⤳ M' -> plug k M ⤳ plug k M'.
Proof. revert M M'. induction k; intros M M' H; cbn; [exact H | apply IHk; constructor; exact H]. Qed.

(* the escape for stack k: given a thunk, discard the current stack and force the
   thunk under k. Its variables are shifted under the binder for the thunk. *)
Definition escape (k : list uv) : uv :=
  UThunk (ULam (UAbort (plug (map (ren_uv shift) k) (UForce (var_uv 0))))).

(* ---------- Scripts ---------- *)

Definition script : Type := list bool.

(* the next bit selects the right branch on true; an exhausted script reads false *)
Definition advance (s : script) : script := tl s.
Definition select {A : Type} (s : script) (l r : A) : A := if hd false s then r else l.

(* ---------- Effect steps: control and choice ---------- *)

(* estep s k m s' n: the head of m, under the stack k, performs a control or choice
   step, leaving script s' and computation n. The stack is collected by descending
   the application spine. *)
Inductive estep (s : script) : list uv -> uc -> script -> uc -> Prop :=
| ES_Catch k M :    estep s k (UCatch M) s (plug k (usubst1 M (escape k)))
| ES_Abort k M :    estep s k (UAbort M) s M
| ES_Choose k L R : estep s k (UChoose L R) (advance s) (plug k (select s L R))
| ES_App k M V s' N : estep s (V :: k) M s' N -> estep s k (UApp M V) s' N.

Lemma estep_det s k M s1 N1 : estep s k M s1 N1 ->
  forall s2 N2, estep s k M s2 N2 -> s1 = s2 /\ N1 = N2.
Proof. induction 1; intros s2 N2 E; inversion E; subst; auto. Qed.

Lemma estep_no_ustep s k M s' N : estep s k M s' N -> forall M', ~ M ⤳ M'.
Proof.
  induction 1; intros M' E; inversion E; subst.
  all: try solve [eapply IHestep; eassumption].
  all: match goal with H : estep _ _ _ _ _ |- _ => inversion H end.
Qed.

Lemma uterm_no_estep s k T s' N : uterm T -> ~ estep s k T s' N.
Proof. intros HT E. inversion HT; subst; inversion E. Qed.

(* an effect step under part of the stack is an effect step of the plugged term *)
Lemma estep_plug s k h M s' N : estep s (k ++ h) M s' N -> estep s h (plug k M) s' N.
Proof. revert M. induction k; intros M E; cbn in *; auto using ES_App. Qed.

Lemma estep_at s k M s' N : estep s k M s' N -> estep s [] (plug k M) s' N.
Proof. intros E. apply estep_plug. rewrite app_nil_r. exact E. Qed.

(* ---------- One step of a configuration ---------- *)

Reserved Notation "⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ M' ⟫" (at level 70, s at level 0, s' at level 0).

Inductive step : script -> uc -> script -> uc -> Prop :=
| S_Pure s M M' :   M ⤳ M' -> ⟪ s ∣ M ⟫ ⟶ ⟪ s ∣ M' ⟫
| S_Effect s M s' M' : estep s [] M s' M' -> ⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ M' ⟫
where "⟪ s ∣ M ⟫ ⟶ ⟪ s' ∣ M' ⟫" := (step s M s' M').

Lemma step_det s M s1 M1 s2 M2 :
  ⟪ s ∣ M ⟫ ⟶ ⟪ s1 ∣ M1 ⟫ -> ⟪ s ∣ M ⟫ ⟶ ⟪ s2 ∣ M2 ⟫ -> s1 = s2 /\ M1 = M2.
Proof.
  intros H1 H2. destruct H1 as [? ? ? P1 | ? ? ? ? E1]; inversion H2 as [? ? ? P2 | ? ? ? ? E2]; subst.
  - split; [reflexivity | eapply ustep_det; eassumption].
  - exfalso. eapply estep_no_ustep; eassumption.
  - exfalso. eapply estep_no_ustep; eassumption.
  - eapply estep_det; eassumption.
Qed.

Lemma uterm_no_step s T s' M : uterm T -> ~ ⟪ s ∣ T ⟫ ⟶ ⟪ s' ∣ M ⟫.
Proof.
  intros HT H. inversion H; subst; [eapply uterm_no_ustep | eapply uterm_no_estep]; eassumption.
Qed.
