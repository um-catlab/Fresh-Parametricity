From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
Import ListNotations.

Definition result_cm (o : option vl) : cm :=
  match o with Some b => Halt b | None => Err end.
Definition ground_outcome (S : list vty) (M : cm) (o : option vl) : Prop :=
  exists S', ⟨S ∣ M⟩ ↦* ⟨S' ∣ result_cm o⟩.

Section simulation.
Variables marker P Q : cm.

(* The first term is the control. The second and third carry the two fillings. *)
Inductive markC : cm -> cm -> cm -> Prop :=
| mc_hole tv tc gm g tv' tc' g' :
    (forall i, markV (gm i) (g i) (g' i)) ->
    markC (subst_cm tv tc gm marker) (subst_cm tv tc g P) (subst_cm tv' tc' g' Q)
| mc_force a b c : markV a b c -> markC (Force a) (Force b) (Force c)
| mc_lam A a b c : markC a b c -> markC (Lam A a) (Lam A b) (Lam A c)
| mc_app a b c x y z : markC a b c -> markV x y z -> markC (App a x) (App b y) (App c z)
| mc_tlamV a b c : markC a b c -> markC (TLamV a) (TLamV b) (TLamV c)
| mc_tappV A a b c : markC a b c -> markC (TAppV a A) (TAppV b A) (TAppV c A)
| mc_tlamC a b c : markC a b c -> markC (TLamC a) (TLamC b) (TLamC c)
| mc_tappC B a b c : markC a b c -> markC (TAppC a B) (TAppC b B) (TAppC c B)
| mc_recB v w u a b c x y z : markV v w u -> markC a b c -> markC x y z ->
    markC (RecB v a x) (RecB w b y) (RecB u c z)
| mc_recProd v w u a b c : markV v w u -> markC a b c ->
    markC (RecProd v a) (RecProd w b) (RecProd u c)
| mc_halt a b c : markV a b c -> markC (Halt a) (Halt b) (Halt c)
| mc_err : markC Err Err Err
| mc_fix B a b c : markC a b c -> markC (Fix B a) (Fix B b) (Fix B c)
| mc_new A a b c : markC a b c -> markC (New A a) (New A b) (New A c)
| mc_osum s t r v w u a b c x y z :
    markV s t r -> markV v w u -> markC a b c -> markC x y z ->
    markC (RecOSum s v a x) (RecOSum t w b y) (RecOSum r u c z)
with markV : vl -> vl -> vl -> Prop :=
| mv_var n : markV (var_vl n) (var_vl n) (var_vl n)
| mv_true : markV VTru VTru VTru
| mv_false : markV VFls VFls VFls
| mv_pair a b c x y z : markV a b c -> markV x y z ->
    markV (VPair a x) (VPair b y) (VPair c z)
| mv_thunk a b c : markC a b c -> markV (VThunk a) (VThunk b) (VThunk c)
| mv_inj s t r a b c : markV s t r -> markV a b c ->
    markV (VInj s a) (VInj t b) (VInj r c)
| mv_name n : markV (VName n) (VName n) (VName n).

Scheme markC_ind' := Induction for markC Sort Prop
with markV_ind' := Induction for markV Sort Prop.
Combined Scheme marks_ind from markC_ind', markV_ind'.

Scheme syntax_v_ind := Induction for vl Sort Prop
with syntax_c_ind := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind from syntax_v_ind, syntax_c_ind.

Lemma mark_refl :
  (forall v, markV v v v) /\ (forall m, markC m m m).
Proof. apply vl_cm_ind; intros; constructor; assumption. Qed.

Lemma mark_ren :
  (forall a b c, markC a b c -> forall u v r,
    markC (ren_cm u v r a) (ren_cm u v r b) (ren_cm u v r c)) /\
  (forall a b c, markV a b c -> forall u v r,
    markV (ren_vl u v r a) (ren_vl u v r b) (ren_vl u v r c)).
Proof.
  apply marks_ind; intros; cbn; try solve [constructor; auto].
  rewrite !substRen_cm. constructor. intro i. apply H.
Qed.

Definition mark_subs (g h k : nat -> vl) := forall i, markV (g i) (h i) (k i).

Local Hint Resolve mv_var : core.

Lemma marks_upV g h k : mark_subs g h k ->
  mark_subs (up_vty_vl g) (up_vty_vl h) (up_vty_vl k).
Proof. intros H i. apply (proj2 mark_ren), H. Qed.
Lemma marks_upC g h k : mark_subs g h k ->
  mark_subs (up_cty_vl g) (up_cty_vl h) (up_cty_vl k).
Proof. intros H i. apply (proj2 mark_ren), H. Qed.
Lemma marks_up g h k : mark_subs g h k ->
  mark_subs (up_vl_vl g) (up_vl_vl h) (up_vl_vl k).
Proof. intros H [|i]; [constructor | apply (proj2 mark_ren), H]. Qed.

Local Hint Resolve marks_upV marks_upC marks_up : core.

Lemma mark_subst :
  (forall a b c, markC a b c -> forall u v g h k, mark_subs g h k ->
    markC (subst_cm u v g a) (subst_cm u v h b) (subst_cm u v k c)) /\
  (forall a b c, markV a b c -> forall u v g h k, mark_subs g h k ->
    markV (subst_vl u v g a) (subst_vl u v h b) (subst_vl u v k c)).
Proof.
  apply marks_ind; intros; cbn; try solve [constructor; auto | eauto].
  rewrite !substSubst_cm. constructor. intro i. apply H; assumption.
Qed.

Lemma mark_context :
  (forall C, markC (cplug C marker) (cplug C P) (cplug C Q)) /\
  (forall V, markV (vplug V marker) (vplug V P) (vplug V Q)).
Proof.
  apply ctx_ind; intros; cbn;
    try solve [constructor; first [assumption | apply (proj1 mark_refl) | apply (proj2 mark_refl)]].
  rewrite <- (instId'_cm marker), <- (instId'_cm P), <- (instId'_cm Q). constructor. intro i. constructor.
Qed.

Lemma mark_vsubst1 a b c x y z :
  markC a b c -> markV x y z ->
  markC (vsubst1 a x) (vsubst1 b y) (vsubst1 c z).
Proof.
  intros H K. apply (proj1 mark_subst); [exact H |].
  intros [|n]; [exact K | constructor].
Qed.
Lemma mark_vsubst2 a b c x y z x' y' z' :
  markC a b c -> markV x y z -> markV x' y' z' ->
  markC (vsubst2 a x x') (vsubst2 b y y') (vsubst2 c z z').
Proof.
  intros H K J. apply (proj1 mark_subst); [exact H |].
  intros [|[|n]]; [exact J | exact K | constructor].
Qed.
Lemma mark_tsubstV a b c A :
  markC a b c -> markC (tsubstV a A) (tsubstV b A) (tsubstV c A).
Proof. intros H. apply (proj1 mark_subst); [exact H | intro; constructor]. Qed.
Lemma mark_tsubstC a b c B :
  markC a b c -> markC (tsubstC a B) (tsubstC b B) (tsubstC c B).
Proof. intros H. apply (proj1 mark_subst); [exact H | intro; constructor]. Qed.

Create HintDb marks.
Local Hint Constructors markC markV step : marks.
Local Hint Resolve mark_vsubst1 mark_vsubst2 mark_tsubstV mark_tsubstC : marks.

(* The active computation is reached by following the operator positions. *)
Inductive active : cm -> cm -> cm -> Prop :=
| active_here tv tc gm g tv' tc' g' :
    (forall i, markV (gm i) (g i) (g' i)) ->
    active (subst_cm tv tc gm marker) (subst_cm tv tc g P) (subst_cm tv' tc' g' Q)
| active_app m a b x y z : active m a b -> markV x y z ->
    active (App m x) (App a y) (App b z)
| active_tv m a b A : active m a b -> active (TAppV m A) (TAppV a A) (TAppV b A)
| active_tc m a b B : active m a b -> active (TAppC m B) (TAppC a B) (TAppC b B).

Local Hint Constructors active : marks.

Lemma control_step S m S' m' :
  ⟨S ∣ m⟩ ↦ ⟨S' ∣ m'⟩ -> forall a b, markC m a b ->
  active m a b \/
  exists a' b', ⟨S ∣ a⟩ ↦ ⟨S' ∣ a'⟩ /\ ⟨S ∣ b⟩ ↦ ⟨S' ∣ b'⟩ /\ markC m' a' b'.
Proof.
  induction 1; intros a b Hmark; inversion Hmark; subst; clear Hmark;
    try solve [left; eauto with marks];
    repeat match goal with
    | H : markV (VThunk _) _ _ |- _ => inversion H; subst; clear H
    | H : markV (VPair _ _) _ _ |- _ => inversion H; subst; clear H
    | H : markV (VInj _ _) _ _ |- _ => inversion H; subst; clear H
    | H : markV (VName _) _ _ |- _ => inversion H; subst; clear H
    | H : markV VTru _ _ |- _ => inversion H; subst; clear H
    | H : markV VFls _ _ |- _ => inversion H; subst; clear H
    | H : markC (Lam _ _) _ _ |- _ => inversion H; subst; clear H
    | H : markC (TLamV _) _ _ |- _ => inversion H; subst; clear H
    | H : markC (TLamC _) _ _ |- _ => inversion H; subst; clear H
    | H : markC Err _ _ |- _ => inversion H; subst; clear H
    end;
    try solve [left; eauto with marks];
    try match goal with
      | IH : forall a b, markC ?m a b -> _, H : markC ?m _ _ |- _ =>
          destruct (IH _ _ H) as [? | (? & ? & ? & ? & ?)]
    end; eauto 9 with marks.
  all: left; match goal with E : subst_cm _ _ _ marker = _ |- _ => rewrite <- E end; eauto with marks.
Qed.
Hypothesis active_match :
  forall S m a b o, active m a b -> FPL ∣ S ∣ [] ⊢c m : TObs ->
    ground_outcome S a o -> ground_outcome S b o.

Lemma at_terminal S m a b :
  FPL ∣ S ∣ [] ⊢c m : TObs -> terminal m -> markC m a b ->
  forall o, ground_outcome S a o -> ground_outcome S b o.
Proof.
  intros HT Hterminal HR o Hl.
  destruct (terminal_obs _ _ _ HT Hterminal) as [[v ->] | ->].
  - inversion HT; subst.
    match goal with Hv : _ ∣ _ ∣ [] ⊢v v : TBool |- _ =>
      destruct (canon_bool _ _ _ Hv) as [-> | ->]
    end; inversion HR; subst.
    all: try solve [eapply active_match; [eapply active_here; eassumption | | exact Hl]; congruence].
    all: match goal with
      | H : markV _ _ _ |- _ => inversion H; subst; assumption
      | E : subst_cm _ _ _ marker = _ |- _ => eapply active_match; [eapply active_here; eassumption | rewrite E; exact HT | exact Hl]
      end.
  - inversion HR; subst; try assumption.
    eapply active_match; [eapply active_here; eassumption | | exact Hl]. congruence.
Qed.

Lemma trace_match S a S' a' :
  ⟨S ∣ a⟩ ↦* ⟨S' ∣ a'⟩ ->
  forall m b o, a' = result_cm o ->
    markC m a b -> FPL ∣ S ∣ [] ⊢c m : TObs -> ground_outcome S b o.
Proof.
  induction 1 as [S a | S a S1 a1 S2 a2 Hs Hrun IH];
    intros m b o Hend Hmark HT;
    destruct (progress _ _ _ _ HT) as [Ht | (S1' & m1 & Hctl)].
  - eapply at_terminal; eauto. exists S. rewrite <- Hend. constructor.
  - destruct (control_step _ _ _ _ Hctl _ _ Hmark) as [Hact | (a1 & b1 & Hl & _)].
    + eapply active_match; eauto. exists S. rewrite <- Hend. constructor.
    + subst a. destruct o; inversion Hl.
  - eapply at_terminal; eauto. exists S2. rewrite <- Hend. econstructor; eassumption.
  - destruct (control_step _ _ _ _ Hctl _ _ Hmark) as [Hact | (a' & b1 & Hl & Hr & Hmark1)].
    + eapply active_match; eauto. exists S2. rewrite <- Hend. econstructor; eassumption.
    + destruct (step_det _ _ _ _ Hs _ _ Hl) as [<- <-].
      pose proof (preservation _ _ _ _ _ Hctl _ _ HT) as HT1.
      destruct (IH _ _ _ Hend Hmark1 HT1) as [S3 H3].
      exists S3. econstructor; eassumption.
Qed.

Lemma context_match Γ B C o :
  FPL ∣ [] ∣ Γ ⊢c marker : B -> ctx_typed FPL C Γ B ->
  ground_outcome [] (cplug C P) o -> ground_outcome [] (cplug C Q) o.
Proof.
  intros Ht HC [S Hrun].
  eapply trace_match; [exact Hrun | reflexivity | apply (proj1 mark_context) |].
  exact (proj1 (plug_typed _ _ _ _ Ht) _ _ _ HC).
Qed.
End simulation.
