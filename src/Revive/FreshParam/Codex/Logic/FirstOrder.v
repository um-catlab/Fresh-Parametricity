(* Public first-order interfaces: a curried list of boolean/product arguments
   ending in Obs. Both the context and the implementations may use arbitrary
   higher-order, polymorphic FPL internally. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate FPLSubst.
From Revive.FreshParam.Codex.Logic Require Import Marked.
Import ListNotations.

Inductive data := Boolean | Product (a b : data).
Fixpoint dtype d :=
  match d with Boolean => TBool | Product a b => TProd (dtype a) (dtype b) end.
Fixpoint iface ds :=
  match ds with [] => TObs | d :: ds' => TArr (dtype d) (iface ds') end.
Inductive datum : data -> vl -> Prop :=
| dat_true : datum Boolean VTru
| dat_false : datum Boolean VFls
| dat_pair d e x y : datum d x -> datum e y -> datum (Product d e) (VPair x y).
Definition arguments := Forall2 datum.

Lemma datum_typed d v : datum d v -> forall L S Γ, L ∣ S ∣ Γ ⊢v v : dtype d.
Proof. induction 1; intros; cbn; constructor; auto. Qed.
Lemma dtype_pl d : plV (dtype d) = true.
Proof. induction d; cbn; congruence || now rewrite IHd1, IHd2. Qed.
Lemma dtype_tr d : trV (dtype d) = dtype d.
Proof. induction d; cbn; congruence. Qed.
Lemma iface_tr ds : trC (iface ds) = iface ds.
Proof. induction ds; cbn; [reflexivity | now rewrite dtype_tr, IHds]. Qed.
Lemma dtype_sub d tv tc : subst_vty tv tc (dtype d) = dtype d.
Proof. induction d; cbn; congruence. Qed.
Lemma dtype_ren d u v : ren_vty u v (dtype d) = dtype d.
Proof. induction d; cbn; congruence. Qed.
Lemma datum_sub d x : datum d x -> forall tv tc g, subst_vl tv tc g x = x.
Proof. induction 1; intros; cbn; congruence. Qed.
Lemma datum_tr d x : datum d x -> trv x = x.
Proof. induction 1; cbn; congruence. Qed.

Fixpoint apps (M : cm) (vs : list vl) : cm :=
  match vs with [] => M | v :: vs' => apps (App M v) vs' end.
Lemma apps_cat vs ws M : apps M (vs ++ ws) = apps (apps M vs) ws.
Proof. revert M; induction vs; cbn; auto. Qed.

Fixpoint control ds : cm :=
  match ds with [] => Halt VTru | d :: ds' => Lam (dtype d) (control ds') end.

Lemma control_ren ds u v r : ren_cm u v r (control ds) = control ds.
Proof. revert u v r; induction ds; intros; cbn; [reflexivity | now rewrite dtype_ren, IHds]. Qed.
Lemma control_sub ds tv tc g : subst_cm tv tc g (control ds) = control ds.
Proof. revert tv tc g; induction ds; intros; cbn; [reflexivity | now rewrite dtype_sub, IHds]. Qed.
Lemma control_typed ds S Γ : FPL ∣ S ∣ Γ ⊢c control ds : iface ds.
Proof. revert Γ; induction ds; intros; cbn; [constructor; constructor | constructor; [exact I | auto]]. Qed.
Lemma control_unique ds S Γ B : FPL ∣ S ∣ Γ ⊢c control ds : B -> B = iface ds.
Proof.
  revert Γ B. induction ds; cbn; intros Γ B H; inversion H; subst.
  - reflexivity.
  - f_equal; eauto.
Qed.

(* At a data type, every well-typed target argument is a name-free PL value.
   It cannot contain a marked computation in a thunk. *)
Lemma data_exact K P Q d S x y z :
  FPL ∣ S ∣ [] ⊢v x : dtype d -> markV K P Q x y z ->
  datum d x /\ x = y /\ x = z.
Proof.
  revert x y z. induction d; intros x y z Ht Hr.
  - destruct (canon_bool _ _ _ Ht) as [-> | ->]; inversion Hr; subst;
      repeat split; constructor.
  - destruct (canon_prod _ _ _ _ _ Ht) as (u & v & ->).
    inversion Ht; subst. inversion Hr; subst.
    match goal with
    | Hx : markV _ _ _ u _ _, Hy : markV _ _ _ v _ _,
      Tx : FPL ∣ _ ∣ [] ⊢v u : _, Ty : FPL ∣ _ ∣ [] ⊢v v : _ |- _ =>
        destruct (IHd1 _ _ _ Tx Hx) as (? & <- & <-);
        destruct (IHd2 _ _ _ Ty Hy) as (? & <- & <-)
    end. repeat split; constructor; assumption.
Qed.

Definition closes_data ds (g h : nat -> vl) :=
  forall i d, nth_error ds i = Some d -> datum d (g i) /\ g i = h i.

Lemma decompose_active K inputs ds P Q m a b :
  (forall tv tc gm g h S B,
    (forall i, markV K P Q (gm i) (g i) (h i)) ->
    FPL ∣ S ∣ [] ⊢c subst_cm tv tc gm K : B -> B = iface ds /\ closes_data inputs g h) ->
  active K P Q m a b ->
  forall S B, FPL ∣ S ∣ [] ⊢c m : B ->
  exists pre post vs tv tc g tv' tc' g',
    ds = pre ++ post /\ B = iface post /\ arguments pre vs /\
    a = apps (subst_cm tv tc g P) vs /\ b = apps (subst_cm tv' tc' g' Q) vs /\ closes_data inputs g g'.
Proof.
  intros HK. induction 1; intros S B0 Ht.
  - destruct (HK _ _ _ _ _ _ _ H Ht) as [-> HG].
    exists [], ds, [], tv, tc, g, tv', tc', g'. repeat split; [constructor | eapply HG; eassumption | eapply HG; eassumption].
  - inversion Ht; subst.
    match goal with Hm : FPL ∣ _ ∣ [] ⊢c m : _ |- _ =>
      destruct (IHactive _ _ Hm)
        as (pre & post & vs & tv & tc & g & tv' & tc' & g' & -> & E & Hvs & -> & -> & HG)
    end.
    destruct post as [|d post]; cbn in E; [discriminate | injection E as -> ->].
    match goal with Hx : FPL ∣ _ ∣ [] ⊢v x : _ |- _ =>
      destruct (data_exact _ _ _ _ _ _ _ _ Hx H0) as (Hd & <- & <-)
    end.
    exists (pre ++ [d]), post, (vs ++ [x]), tv, tc, g, tv', tc', g'.
    rewrite <- app_assoc, !apps_cat. cbn. repeat split.
    + apply Forall2_app; [exact Hvs | constructor; [exact Hd | constructor]].
    + eapply HG; eassumption.
    + eapply HG; eassumption.
  - inversion Ht; subst.
    match goal with Hm : FPL ∣ _ ∣ [] ⊢c m : _ |- _ =>
      destruct (IHactive _ _ Hm) as (pre & post & vs & tv & tc & g & tv' & tc' & g' & _ & E & _)
    end. destruct post; discriminate.
  - inversion Ht; subst.
    match goal with Hm : FPL ∣ _ ∣ [] ⊢c m : _ |- _ =>
      destruct (IHactive _ _ Hm) as (pre & post & vs & tv & tc & g & tv' & tc' & g' & _ & E & _)
    end. destruct post; discriminate.
Qed.

Lemma control_inputs ds P Q tv tc gm g h S B :
  (forall i, markV (control ds) P Q (gm i) (g i) (h i)) ->
  FPL ∣ S ∣ [] ⊢c subst_cm tv tc gm (control ds) : B -> B = iface ds /\ closes_data [] g h.
Proof.
  intros _ H. rewrite control_sub in H. split; [eapply control_unique; exact H |].
  intros [|i] d Hi; discriminate.
Qed.

Lemma closes_data_sym ds g h : closes_data ds g h -> closes_data ds h g.
Proof. intros H i d E. destruct (H i d E) as [Hd He]. rewrite <- He. auto. Qed.

Lemma first_order_marked_context Γ inputs ds K P Q :
  FPL ∣ [] ∣ Γ ⊢c K : iface ds ->
  (forall L R tv tc gm g h S B, (forall i, markV K L R (gm i) (g i) (h i)) ->
    FPL ∣ S ∣ [] ⊢c subst_cm tv tc gm K : B -> B = iface ds /\ closes_data inputs g h) ->
  FPL ∣ [] ∣ Γ ⊢c P : iface ds -> FPL ∣ [] ∣ Γ ⊢c Q : iface ds ->
  (forall vs, arguments ds vs -> forall tv tc g tv' tc' g' S o,
    closes_data inputs g g' ->
    ground_outcome S (apps (subst_cm tv tc g P) vs) o <->
    ground_outcome S (apps (subst_cm tv' tc' g' Q) vs) o) ->
  Γ ⊢FPL P ≅ Q : iface ds.
Proof.
  intros HK HK' HP HQ Hunif. split; [exact HP | split; [exact HQ |]]. intros C HC.
  assert (Ho : forall o, ground_outcome [] (cplug C P) o <-> ground_outcome [] (cplug C Q) o).
  { intro o. split.
    all: eapply (context_match K); try exact HK; try exact HC;
      intros S m a b obs Ha Ht Hout;
      destruct (decompose_active _ _ _ _ _ _ _ _ (HK' _ _) Ha _ _ Ht)
        as (pre & post & vs & tv & tc & g & tv' & tc' & g' & E & T & Hvs & -> & -> & HG);
      destruct post; try discriminate; rewrite app_nil_r in E; subst pre;
      eapply Hunif; eauto using closes_data_sym. }
  split; [intro b; apply (Ho (Some b)) | apply (Ho None)].
Qed.

Theorem first_order_context Γ ds P Q :
  FPL ∣ [] ∣ Γ ⊢c P : iface ds -> FPL ∣ [] ∣ Γ ⊢c Q : iface ds ->
  (forall vs, arguments ds vs -> forall tv tc g tv' tc' g' S o,
    ground_outcome S (apps (subst_cm tv tc g P) vs) o <->
    ground_outcome S (apps (subst_cm tv' tc' g' Q) vs) o) ->
  Γ ⊢FPL P ≅ Q : iface ds.
Proof.
  intros HP HQ H. eapply (first_order_marked_context Γ [] ds (control ds));
    [apply control_typed | apply control_inputs | exact HP | exact HQ |].
  intros; apply H; assumption.
Qed.

(* Administrative reductions inserted by W are pure at a first-order
   interface. The CPS value wrapper reconstructs exactly its input tree. *)
Lemma steps_append S M S' M' S'' M'' :
  steps S M S' M' -> steps S' M' S'' M'' -> steps S M S'' M''.
Proof. induction 1; eauto using steps. Qed.

Lemma reduce_data d v : datum d v -> forall S tv tc g V K,
  subst_vl tv tc g V = v ->
  steps S (subst_cm tv tc g (Wv (dtype d) V K))
        S (subst_cm tv tc (scons v g) K).
Proof.
  induction 1; intros S tv tc g V K Hv.
  - cbn [dtype Wv]. unfold vsubst1. asimpl.
    erewrite ext_cm; [constructor | reflexivity | reflexivity |].
    intros [|i]; cbn; [exact Hv | reflexivity].
  - cbn [dtype Wv]. unfold vsubst1. asimpl.
    erewrite ext_cm; [constructor | reflexivity | reflexivity |].
    intros [|i]; cbn; [exact Hv | reflexivity].
  - cbn [dtype Wv subst_cm]. rewrite Hv. eapply St_step; [apply S_RecProd |].
    rewrite sub_vl2.
    eapply steps_append; [eapply IHdatum1; reflexivity |].
    eapply steps_append; [eapply IHdatum2; reflexivity |].
    rewrite substSubst_cm.
    erewrite ext_cm; [constructor | reflexivity | reflexivity |].
    intros [|i]; reflexivity.
Qed.

Lemma apply_step S M S' N vs :
  step S M S' N -> step S (apps M vs) S' (apps N vs).
Proof. revert M N; induction vs; intros; cbn; eauto using step. Qed.
Lemma apply_steps S M S' N vs :
  steps S M S' N -> steps S (apps M vs) S' (apps N vs).
Proof. induction 1; eauto using steps, apply_step. Qed.

Lemma reduce_wrapping ds vs : arguments ds vs -> forall S tv tc g M,
  steps S (apps (subst_cm tv tc g (Wc (iface ds) M)) vs)
        S (apps (subst_cm tv tc g M) vs).
Proof.
  induction 1; intros S tv tc g M; [constructor |].
  cbn [iface Wc apps subst_cm]. eapply St_step; [apply apply_step, S_Beta |].
  rewrite sub_vl1. eapply steps_append.
  - apply apply_steps. eapply reduce_data; [eassumption | reflexivity].
  - eapply steps_append; [apply IHForall2 |].
    cbn [subst_cm subst_vl]. rewrite renSubst_cm.
    erewrite ext_cm; [constructor | reflexivity | reflexivity | reflexivity].
Qed.

Lemma apps_sub ds vs : arguments ds vs -> forall M tv tc g,
  subst_cm tv tc g (trc (apps M vs)) = apps (subst_cm tv tc g (trc M)) vs.
Proof.
  induction 1; intros; [reflexivity |]. cbn [apps]. rewrite IHForall2.
  cbn [trc subst_cm]. now rewrite (datum_tr _ _ H), (datum_sub _ _ H).
Qed.

Lemma apps_source ds vs : arguments ds vs -> forall M,
  [] ⊢PLc M : iface ds -> [] ⊢PLc apps M vs : TObs.
Proof.
  induction 1; intros; [assumption |].
  cbn [apps]. eapply IHForall2. econstructor; [eassumption | eapply datum_typed; eassumption].
Qed.

Print Assumptions first_order_context.
Print Assumptions reduce_wrapping.
