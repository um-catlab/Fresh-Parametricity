From Stdlib Require Import List.
Require Import core unscoped Syntax Untyped.
From Language Require Import Typing Scoping Erasure OpSem ClosedReturns.
From Model Require Import PER Types Trackers SemSubst Fundamental.
From EqTheory Require Import EqTheory Soundness.
From LogicShallow Require Import Interface Derived RelInterp.
Import ListNotations.

(* The PER model as an instance of ParamLogic.

   PROP is Prop, and a sequent holds when its hypotheses imply its
   conclusion. The domain is the model's: values are closed realizers,
   types are PERs, and pEq T is T itself. 𝓛 syntax is interpreted by
   den_vty, den_cty and erase-and-close. Type application is erased, so
   ctapp ignores its type argument. *)

Definition perEntails (Φ : list Prop) (φ : Prop) : Prop :=
  (forall ψ, In ψ Φ -> ψ) -> φ.

Definition closed_ret (v : ClosedVal) : ClosedComp :=
  exist closed_cm (URet (proj1_sig v)) (S_Ret 0 _ (proj2_sig v)).

Lemma closed_returns_ret v : closed_returns (closed_ret v) v.
Proof. constructor. Qed.

(* ---- The instance ------------------------------------------------- *)

#[export] Instance PERLogic : ParamLogic.
Proof.
  refine (Build_ParamLogic Prop perEntails (fun Q => Q) (fun P Q => P -> Q)
            (fun T P => forall x : T, P x)
            ClosedVal ClosedComp VPER CPER
            (fun T v w => T v w) (fun T M N => T M N)
            closed_pair closed_inl closed_inr closed_force closed_app
            (fun M _ => M) closed_ret
            den_vty den_cty
            (fun _ γ V => eraseCl_vl V γ) (fun _ γ M => eraseCl_cm M γ)
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
    unfold perEntails.
  - (* l_hyp *) intros Φ φ Hin H. exact (H φ Hin).
  - (* l_weaken *) intros Φ Φ' φ Hincl H K. apply H. intros ψ Hψ. exact (K ψ (Hincl ψ Hψ)).
  - (* l_imp_intro *) intros Φ φ ψ H K Hφ. apply H.
    intros χ [<- | Hχ]; [exact Hφ | exact (K χ Hχ)].
  - (* l_imp_elim *) intros Φ φ ψ H K L. exact (H L (K L)).
  - (* l_all_intro *) intros T Φ P H K x. exact (H x K).
  - (* l_all_elim *) intros T Φ P x H K. exact (H K x).
  - (* l_pure_intro *) intros Φ Q HQ _. exact HQ.
  - (* l_pure_elim *) intros Φ Q ψ H K L. exact (K (H L) L).
  - (* l_eq_sym *) intros Φ T v w H K. exact (rsym T (H K)).
  - (* l_eq_trans *) intros Φ T u v w H H' K. exact (rtrans T (H K) (H' K)).
  - (* l_eqC_sym *) intros Φ T M N H K. exact (rsym T (H K)).
  - (* l_eqC_trans *) intros Φ T M N P H H' K. exact (rtrans T (H K) (H' K)).
  - (* l_ret_resp *) intros Φ η A v w H K.
    exists v, w. split; [apply closed_returns_ret | split; [apply closed_returns_ret | exact (H K)]].
  - (* ty_var *) reflexivity.
  - (* l_fund *) intros Φ Γ V A η γ γ' HV Hγ K.
    apply (proj1 fundamental Γ V A HV η γ γ'). intros i B Hi. exact (Hγ i B Hi K).
  - (* l_eq_ax *) intros Φ Γ V W A η γ γ' H Hγ K.
    apply (proj1 soundness Γ V W A H η γ γ'). intros i B Hi. exact (Hγ i B Hi K).
  - (* cI_force *) intros η γ V. apply eraseCl_cm_force.
  - (* cI_app *) intros η γ M V. apply eraseCl_cm_app.
  - (* cI_tapp *) intros η γ M A. apply closed_comp_ext. reflexivity.
  - (* cI_ret *) intros η γ V. apply closed_comp_ext. reflexivity.
Defined.

(* ---- The encoded connectives are Rocq's ---------------------------- *)

Lemma per_and (φ ψ : Prop) : @pAnd PERLogic φ ψ <-> φ /\ ψ.
Proof. split; [intro H; apply H; intros a b; exact (conj a b) | intros [a b] p k; exact (k a b)]. Qed.

Lemma per_or (φ ψ : Prop) : @pOr PERLogic φ ψ <-> φ \/ ψ.
Proof.
  split.
  - intro H. apply H; [intro a; left; exact a | intro b; right; exact b].
  - intros [a | b] p k l; [exact (k a) | exact (l b)].
Qed.

Lemma per_exin (T : VPER) (P : ClosedVal -> Prop) :
  @pExIn PERLogic T P <-> exists v, T v v /\ P v.
Proof.
  split.
  - intro H. apply H. intros v Hv. apply per_and in Hv. exact (ex_intro _ v Hv).
  - intros (v & Hv & K) p k. apply (k v), per_and. exact (conj Hv K).
Qed.

(* ---- Identity extension, ⇒, for the PER instance --------------------

   relV (idEnv η) A v w ⇒ [[A]]η v w goes through at ∀ by definition: the
   relation may be any PER, and [[∀X. B]] is the intersection over PERs.
   At A → B it needs the converse direction ⇐ at the argument type A, and
   ⇐ fails at ∀ without edges. So ⇒ holds when ∀ occurs only positively,
   and ⇐ when ∀ occurs only negatively. okV p A says that every ∀ in A
   occurs with polarity p (true: positive). *)

Fixpoint okV (p : bool) (A : vty) {struct A} : Prop :=
  match A with
  | var_vty _ | TUnit => True
  | TProd A1 A2 | TSum A1 A2 => okV p A1 /\ okV p A2
  | TU B => okC p B
  end
with okC (p : bool) (B : cty) {struct B} : Prop :=
  match B with
  | TArr A B => okV (negb p) A /\ okC p B
  | TAllV B => if p then okC p B else False
  | TF A => okV p A
  end.

Section IdExtPER.

Local Notation env η Rel := (REnv (L := PERLogic) η η Rel).

Local Lemma member_l (T : VPER) v w : T v w -> T v v.
Proof. intro H. exact (rtrans T H (rsym T H)). Qed.

Local Lemma member_r (T : VPER) v w : T v w -> T w w.
Proof. intro H. exact (rtrans T (rsym T H) H). Qed.

Local Lemma memberC_r (T : CPER) M N : T M N -> T N N.
Proof. intro H. exact (rtrans T (rsym T H) H). Qed.

(* Both directions, by mutual induction on types, at any environment that
   relates each variable by its own PER. *)
Lemma per_idext_mut :
  (forall A (η : tyenv) (Rel : nat -> ClosedVal -> ClosedVal -> Prop),
     (forall i v w, Rel i v w <-> η i v w) -> forall v w,
     (okV true A -> @relV PERLogic (env η Rel) A v w -> den_vty η A v w) /\
     (okV false A -> den_vty η A v w -> @relV PERLogic (env η Rel) A v w)) /\
  (forall B (η : tyenv) (Rel : nat -> ClosedVal -> ClosedVal -> Prop),
     (forall i v w, Rel i v w <-> η i v w) -> forall M N,
     (okC true B -> @relC PERLogic (env η Rel) B M N -> den_cty η B M N) /\
     (okC false B -> den_cty η B M N -> @relC PERLogic (env η Rel) B M N)).
Proof.
  apply type_mut.
  - (* X *) intros i η Rel HR v w.
    split; intros _ K; [exact (proj1 (HR i v w) K) | exact (proj2 (HR i v w) K)].
  - (* Unit *) intros η Rel HR v w. split; intros _ K; exact K.
  - (* A1 × A2 *) intros A1 IH1 A2 IH2 η Rel HR v w. split; intros [ok1 ok2] K.
    + cbn [relV] in K.
      apply per_exin in K as (x1 & _ & K). apply per_exin in K as (x2 & _ & K).
      apply per_exin in K as (y1 & _ & K). apply per_exin in K as (y2 & _ & K).
      apply per_and in K as (Ev & K). apply per_and in K as (Ew & K).
      apply per_and in K as (K1 & K2).
      set (T := den_vty η (TProd A1 A2)).
      assert (Hp : T (closed_pair x1 x2) (closed_pair y1 y2)).
      { exists x1, x2, y1, y2. repeat split.
        - exact (proj1 (IH1 η Rel HR x1 y1) ok1 K1).
        - exact (proj1 (IH2 η Rel HR x2 y2) ok2 K2). }
      exact (rtrans T Ev (rtrans T Hp (rsym T Ew))).
    + set (T := den_vty η (TProd A1 A2)).
      assert (Kv : T v v) by exact (member_l T v w K).
      assert (Kw : T w w) by exact (member_r T v w K).
      destruct K as (x1 & x2 & y1 & y2 & -> & -> & K1 & K2).
      cbn [relV]. apply per_exin. exists x1. split; [exact (member_l _ _ _ K1) |].
      apply per_exin. exists x2. split; [exact (member_l _ _ _ K2) |].
      apply per_exin. exists y1. split; [exact (member_r _ _ _ K1) |].
      apply per_exin. exists y2. split; [exact (member_r _ _ _ K2) |].
      apply per_and. split; [exact Kv |].
      apply per_and. split; [exact Kw |].
      apply per_and. split.
      * exact (proj2 (IH1 η Rel HR x1 y1) ok1 K1).
      * exact (proj2 (IH2 η Rel HR x2 y2) ok2 K2).
  - (* U B *) intros B IH η Rel HR v w.
    exact (IH η Rel HR (closed_force v) (closed_force w)).
  - (* A1 + A2 *) intros A1 IH1 A2 IH2 η Rel HR v w. split; intros [ok1 ok2] K.
    + cbn [relV] in K. set (T := den_vty η (TSum A1 A2)).
      apply per_or in K as [K | K].
      * apply per_exin in K as (x & _ & K). apply per_exin in K as (y & _ & K).
        apply per_and in K as (Ev & K). apply per_and in K as (Ew & K1).
        assert (Hp : T (closed_inl x) (closed_inl y)).
        { left. exists x, y. repeat split. exact (proj1 (IH1 η Rel HR x y) ok1 K1). }
        exact (rtrans T Ev (rtrans T Hp (rsym T Ew))).
      * apply per_exin in K as (x & _ & K). apply per_exin in K as (y & _ & K).
        apply per_and in K as (Ev & K). apply per_and in K as (Ew & K2).
        assert (Hp : T (closed_inr x) (closed_inr y)).
        { right. exists x, y. repeat split. exact (proj1 (IH2 η Rel HR x y) ok2 K2). }
        exact (rtrans T Ev (rtrans T Hp (rsym T Ew))).
    + set (T := den_vty η (TSum A1 A2)).
      assert (Kv : T v v) by exact (member_l T v w K).
      assert (Kw : T w w) by exact (member_r T v w K).
      cbn [relV]. apply per_or.
      destruct K as [(x & y & -> & -> & K1) | (x & y & -> & -> & K2)]; [left | right];
        apply per_exin; exists x; (split; [eapply member_l; eassumption |]);
        apply per_exin; exists y; (split; [eapply member_r; eassumption |]);
        apply per_and; (split; [exact Kv |]);
        apply per_and; (split; [exact Kw |]).
      * exact (proj2 (IH1 η Rel HR x y) ok1 K1).
      * exact (proj2 (IH2 η Rel HR x y) ok2 K2).
  - (* A → B *) intros A IHA B IHB η Rel HR M N. split; intros [okA okB] K.
    + intros V W HVW.
      assert (HV : den_vty η A V V) by exact (member_l _ _ _ HVW).
      assert (HW : den_vty η A W W) by exact (member_r _ _ _ HVW).
      exact (proj1 (IHB η Rel HR _ _) okB
               (K V HV W HW (proj2 (IHA η Rel HR V W) okA HVW))).
    + cbn [relC]. intros V HV W HW Hr.
      exact (proj2 (IHB η Rel HR _ _) okB (K V W (proj1 (IHA η Rel HR V W) okA Hr))).
  - (* ∀X. B *) intros B IHB η Rel HR M N. split; intros ok K.
    + intros P.
      assert (HP : @RespRel PERLogic P P (fun v w => P v w)).
      { split; intros u Φ v1 v2 He H HΦ.
        - exact (rtrans P (rsym P (He HΦ)) (H HΦ)).
        - exact (rtrans P (H HΦ) (He HΦ)). }
      assert (HR' : forall i v w, scons (fun v w : ClosedVal => P v w) Rel i v w <-> scons P η i v w).
      { intros [|i] v w; cbn; [reflexivity | apply HR]. }
      exact (proj1 (IHB (scons P η) _ HR' M N) ok (K P P (fun v w => P v w) HP)).
    + destruct ok.
  - (* F A *) intros A IHA η Rel HR M N. split; intros ok K.
    + cbn [relC] in K. set (T := den_cty η (TF A)).
      apply per_exin in K as (v & _ & K). apply per_exin in K as (w & _ & K).
      apply per_and in K as (EM & K). apply per_and in K as (EN & Kr).
      assert (Hr : T (closed_ret v) (closed_ret w)).
      { exists v, w. split; [apply closed_returns_ret |].
        split; [apply closed_returns_ret | exact (proj1 (IHA η Rel HR v w) ok Kr)]. }
      exact (rtrans T EM (rtrans T Hr (rsym T EN))).
    + destruct K as (V & W & HM & HN & HVW).
      cbn [relC]. apply per_exin. exists V. split; [exact (member_l _ _ _ HVW) |].
      apply per_exin. exists W. split; [exact (member_r _ _ _ HVW) |].
      apply per_and. split.
      { exists V, V. split; [exact HM |].
        split; [apply closed_returns_ret | exact (member_l _ _ _ HVW)]. }
      apply per_and. split.
      { exists W, W. split; [exact HN |].
        split; [apply closed_returns_ret | exact (member_r _ _ _ HVW)]. }
      exact (proj2 (IHA η Rel HR V W) ok HVW).
Qed.

Local Lemma idEnv_rel (η : tyenv) i v w : @pEq PERLogic (η i) v w <-> η i v w.
Proof. reflexivity. Qed.

(* IdExt ⇒ for types whose ∀s are all positive. *)
Theorem per_idext_fwd η A v w :
  okV true A -> @relV PERLogic (idEnv η) A v w -> @pEq PERLogic (tyV η A) v w.
Proof. exact (proj1 (proj1 per_idext_mut A η _ (idEnv_rel η) v w)). Qed.

(* IdExt ⇐ for types whose ∀s are all negative. *)
Theorem per_idext_bwd η A v w :
  okV false A -> @pEq PERLogic (tyV η A) v w -> @relV PERLogic (idEnv η) A v w.
Proof. exact (proj2 (proj1 per_idext_mut A η _ (idEnv_rel η) v w)). Qed.

End IdExtPER.
