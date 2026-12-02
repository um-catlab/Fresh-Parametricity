(* Close an arbitrary source client with target callbacks. Its first foreign
   interaction can only be a tail invocation on public data. This permits
   the uniform callback representative to restart its own private supply. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Adequacy.
From Revive.FreshParam.Codex.Logic Require Import FirstOrder.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import Staging Testing.
From Revive.FreshParam.Codex.Bridge Require Import Observers Run.
Import ListNotations.

Definition provider ds := TU (iface ds).
Definition providers dss := map provider dss.
Lemma lookup_provider dss i A : nth_error (providers dss) i = Some A ->
  exists ds, nth_error dss i = Some ds /\ A = provider ds.
Proof. unfold providers. rewrite nth_error_map. destruct (nth_error dss i); inversion 1; eauto. Qed.

Lemma input_bool dss S x : PL ∣ S ∣ providers dss ⊢v x : TBool -> x = VTru \/ x = VFls.
Proof. inversion 1; subst; auto. match goal with E : nth_error _ _ = _ |- _ =>
  destruct (lookup_provider _ _ _ E) as (? & _ & D); discriminate end. Qed.
Lemma input_prod dss S x A B : PL ∣ S ∣ providers dss ⊢v x : TProd A B -> exists v w, x = VPair v w.
Proof. inversion 1; subst; eauto. match goal with E : nth_error _ _ = _ |- _ =>
  destruct (lookup_provider _ _ _ E) as (? & _ & D); discriminate end. Qed.
Lemma input_thunk dss S x B : PL ∣ S ∣ providers dss ⊢v x : TU B ->
  (exists m, x = VThunk m) \/ (exists i ds, x = var_vl i /\ nth_error dss i = Some ds /\ B = iface ds).
Proof. inversion 1; subst; eauto. match goal with E : nth_error _ _ = _ |- _ =>
  destruct (lookup_provider _ _ _ E) as (ds & E' & D); injection D as ->; eauto 7 end. Qed.
Lemma canonical_data dss S d x : PL ∣ S ∣ providers dss ⊢v x : dtype d -> datum d x.
Proof.
  revert x. induction d; intros x H; [destruct (input_bool _ _ _ H) as [->| ->]; constructor|].
  destruct (input_prod _ _ _ _ _ H) as (v & w & ->). inversion H; subst. constructor; auto.
Qed.

Definition neutral dss B m := exists i pre post vs,
  nth_error dss i = Some (pre++post) /\ B = iface post /\
  m = apps (Force (var_vl i)) vs /\ arguments pre vs.
Theorem symbolic_progress dss L Γ M B : PL ∣ L ∣ Γ ⊢c M : B -> L = [] -> Γ = providers dss ->
  terminal M \/ neutral dss B M \/ exists N, ⟨[] ∣ M⟩ ↦ ⟨[] ∣ N⟩.
Proof.
  induction 1; intros EL EG; subst; try discriminate; try solve [left;constructor].
  - destruct (input_thunk _ _ _ _ H) as [(m & ->)|(i & ds & -> & Hi & ->)].
    + right; right. eexists. constructor.
    + right; left. exists i,[],ds,[]. repeat split; auto. constructor.
  - destruct (IHctyped eq_refl eq_refl) as [Ht|[(i & pre & post & vs & Hv & E & -> & Hvs)|(m & Hs)]].
    + right; right. inversion Ht; subst; try (inversion H; fail); eexists; [apply S_Beta|apply S_ErrApp].
    + destruct post as [|d ds]; [discriminate|]. injection E as -> ->.
      right; left. exists i,(pre++[d]),ds,(vs++[V]). rewrite <- app_assoc,apps_cat. repeat split; auto.
      apply Forall2_app; [exact Hvs|constructor; [eapply canonical_data; eassumption|constructor]].
    + right; right; eexists; apply S_App,Hs.
  - destruct (IHctyped eq_refl eq_refl) as [Ht|[(i & pre & post & vs & Hv & E & _)|(m & Hs)]].
    + right; right. inversion Ht; subst; try (inversion H0; fail); eexists; [apply S_BetaV|apply S_ErrAppV].
    + destruct post; discriminate.
    + right; right; eexists; apply S_AppV,Hs.
  - destruct (IHctyped eq_refl eq_refl) as [Ht|[(i & pre & post & vs & Hv & E & _)|(m & Hs)]].
    + right; right. inversion Ht; subst; try (inversion H0; fail); eexists; [apply S_BetaC|apply S_ErrAppC].
    + destruct post; discriminate.
    + right; right; eexists; apply S_AppC,Hs.
  - destruct (input_bool _ _ _ H) as [->| ->]; right; right; eexists; constructor.
  - destruct (input_prod _ _ _ _ _ H) as (v & w & ->). right; right; eexists; constructor.
  - right; right; eexists; constructor.
Qed.

Inductive event := finish (o : observed) | invoke (i : nat) (args : list vl).
Definition leaf e := match e with finish o => observation o | invoke i args => apps (Force (var_vl i)) args end.
Definition permitted dss e := match e with finish _ => True
  | invoke i args => exists ds, nth_error dss i = Some ds /\ arguments ds args end.
Theorem ground_progress dss M : providers dss ⊢PLc M : TObs ->
  (exists e, permitted dss e /\ M = leaf e) \/ exists N, ⟨[] ∣ M⟩ ↦ ⟨[] ∣ N⟩.
Proof.
  intros HM. destruct (symbolic_progress dss _ _ _ _ HM eq_refl eq_refl) as [Ht|[(i & pre & post & vs & Hp & E & -> & Hv)|Hs]].
  - left. inversion Ht; subst; try (inversion HM; fail); [|exists (finish error); split; constructor].
    inversion HM; subst. match goal with H : PL ∣ _ ∣ _ ⊢v _ : TBool |- _ =>
      destruct (input_bool _ _ _ H) as [->| ->]; [exists (finish yes)|exists (finish no)]; split; constructor end.
  - destruct post; [|discriminate]. rewrite app_nil_r in Hp. left. exists (invoke i vs). cbn [permitted]. eauto.
  - auto.
Qed.

(* Only names drawn from the initial store can occur literally in typed
   code. The heap may grow while the source client runs to its first call. *)
Lemma support_typing L :
  (forall S Γ v A, L ∣ S ∣ Γ ⊢v v : A -> supported_v S v) /\
  (forall S Γ m B, L ∣ S ∣ Γ ⊢c m : B -> supported_c S m).
Proof.
  apply typed_ind; unfold supported_v,supported_c; cbn; intros; f_equal; auto.
  - apply H. apply nth_error_Some. congruence.
  - apply H. unfold fixes,shiftV; rewrite length_map. assumption.
  - apply H. unfold fixes,shiftC; rewrite length_map. assumption.
Qed.
Lemma grows S m T n : step S m T n -> length S <= length T.
Proof. induction 1; try assumption; try lia. rewrite length_app; lia. Qed.
Lemma path_grows k S m T n : path k S m T n -> length S <= length T.
Proof. induction 1; [lia|pose proof (grows _ _ _ _ H); lia]. Qed.

Inductive trace dss : cm -> event -> Prop :=
| found e : permitted dss e -> trace dss (leaf e) e
| more M N e : step [] M [] N -> trace dss N e -> trace dss M e.

Definition callbacks dss S (fs : nat -> cm) :=
  forall i ds, nth_error dss i = Some ds -> FPL ∣ S ∣ [] ⊢c fs i : iface ds.
Definition close_target (dss : list (list data)) (fs : nat -> cm) i :=
  match nth_error dss i with Some _ => VThunk (fs i) | None => var_vl (i - length dss) end.
Definition event_result fs S e o :=
  match e with finish x => x = o | invoke i vs => reaches S (apps (fs i) vs) o end.

Lemma observation_injective a b : observation a = observation b -> a = b.
Proof. destruct a,b; inversion 1; reflexivity. Qed.
Lemma obs_leaf S x o : reaches S (observation x) o <-> x = o.
Proof.
  split; [intros [T H]; apply to_path in H as [i Hi]; apply observation_injective; eapply terminal_path_eq; [destruct x; constructor|exact Hi]|].
  intros ->. exists S. constructor.
Qed.
Lemma residual_apps ds vs : arguments ds vs -> forall m,
  (forall p, residual m p -> p = trc m) -> forall P,
  residual (apps m vs) P -> P = trc (apps m vs).
Proof.
  induction 1; intros m Hm P HP; cbn in *; [auto|]. apply IHForall2; [|assumption].
  intros q Hq. destruct (arg_inv _ _ _ Hq) as (p & -> & Hp). now rewrite (Hm _ Hp).
Qed.
Lemma residual_invoke ds i vs : arguments ds vs -> forall P, residual (leaf (invoke i vs)) P ->
  P = trc (leaf (invoke i vs)).
Proof. intros HT P H. eapply residual_apps; [exact HT| |exact H]. inversion 1; reflexivity. Qed.

Lemma target_leaf dss fs S : callbacks dss S fs -> forall e, permitted dss e ->
  forall L tv tc P o, length S <= length L -> residual (leaf e) P ->
    (reaches L (subst_cm tv tc (close_target dss fs) P) o <-> event_result fs S e o).
Proof.
  intros Hfs [a|i vs] Hperm L tv tc P o HL HR.
  - destruct a; inversion HR; subst; first [exact (obs_leaf L yes o)|exact (obs_leaf L no o)|exact (obs_leaf L error o)].
  - destruct Hperm as (ds & Hds & Hvs).
    rewrite (residual_invoke _ _ _ Hvs _ HR). unfold leaf. rewrite (apps_sub _ _ Hvs).
    cbn [trc trv subst_cm subst_vl event_result]. unfold close_target. rewrite Hds.
    change (reaches L (apps (Force (VThunk (fs i))) vs) o <-> reaches S (apps (fs i) vs) o).
    rewrite (observe_prefix _ _ _ _ (apply_steps _ _ _ _ vs (St_step _ _ _ _ _ _ (S_Force _ _) (St_refl _ _))) o).
    symmetry. apply garbage; [exact HL|]. eapply (proj2 (support_typing FPL)).
    eapply apps_typed; [apply Hfs,Hds|exact Hvs].
Qed.

Section target.
Context dss S fs (Hfs : callbacks dss S fs) (tv : nat -> vty) (tc : nat -> cty).

Lemma target_forward M e : trace dss M e -> providers dss ⊢PLc M : TObs ->
  forall L P o, length S <= length L -> residual M P -> event_result fs S e o ->
  reaches L (subst_cm tv tc (close_target dss fs) P) o.
Proof.
  induction 1; intros HM L P o HL HR He.
  - apply (target_leaf _ _ _ Hfs _ H _ _ _ _ _ HL HR),He.
  - destruct (simulate_open_instance _ tv tc (close_target dss fs) _ _ _ _ H HM L P HR) as (K & Q & [k Hp] & HQ).
    apply (observe_prefix _ _ _ _ (from_path _ _ _ _ _ Hp) o). apply IHtrace; eauto using preservation.
    pose proof (path_grows _ _ _ _ _ Hp); lia.
Qed.

Lemma target_backward k : forall L P T o,
  path k L (subst_cm tv tc (close_target dss fs) P) T (observation o) ->
  forall M, providers dss ⊢PLc M : TObs -> length S <= length L -> residual M P ->
  exists e, trace dss M e /\ event_result fs S e o.
Proof.
  induction k as [k IH] using Wf_nat.lt_wf_ind.
  intros L P T o Hp M HM HL HR. destruct (ground_progress _ _ HM) as [(e & Hperm & ->)|(N & Hs)].
  - exists e. split; [constructor;exact Hperm|]. apply (target_leaf _ _ _ Hfs _ Hperm L tv tc P o HL HR).
    exists T. eapply from_path;exact Hp.
  - destruct (simulate_open_instance _ tv tc (close_target dss fs) _ _ _ _ Hs HM L P HR) as (K & Q & [i Hi] & HQ).
    destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hp ltac:(destruct o;constructor)) as (j & E & Hj).
    assert (HK : length S <= length K) by (pose proof (path_grows _ _ _ _ _ Hi); lia).
    destruct (IH j ltac:(lia) _ _ _ _ Hj _ (preservation _ _ _ _ _ Hs _ _ HM) HK HQ) as (e & Ht & He).
    exists e. split; [eapply more;eassumption|assumption].
Qed.

Theorem target_trace M L o : providers dss ⊢PLc M : TObs -> length S <= length L ->
  (reaches L (subst_cm tv tc (close_target dss fs) (trc M)) o <->
   exists e, trace dss M e /\ event_result fs S e o).
Proof.
  intros HM HL. split.
  - intros [T H]; apply to_path in H as [k H]. exact (target_backward k L _ T o H M HM HL (Simulation.code M)).
  - intros (e & Ht & He). eapply target_forward; eauto using Simulation.code.
Qed.
End target.

Definition uobservation a := erc (observation a).
Lemma uobs_term a : uterm (uobservation a).
Proof. destruct a; constructor. Qed.
Lemma ground_machine S f o : FPL ∣ S ∣ [] ⊢c f : TObs ->
  (Run.conf S f var_uv dummy ⇓ uobservation o <-> reaches S f o).
Proof.
  intros HF. split; [intros [Hu Hterm]|intros [T H]; split; [destruct o; exact (Run.forward _ _ _ _ H var_uv dummy)|apply uobs_term]].
  destruct (usteps_n _ _ Hu) as (k & Hk).
  destruct (Run.reflect k S f _ Hterm HF Hk) as (T & m & H & Ht & E). exists T.
  assert (Hm := steps_typed _ _ _ _ _ H _ HF).
  destruct (terminal_obs _ _ _ Hm Ht) as [[b ->]| ->].
  - assert (Hb : b = VTru \/ b = VFls) by (inversion Hm; subst; eapply canon_bool; eassumption).
    destruct Hb as [->| ->],o; discriminate || exact H.
  - destruct o; discriminate || exact H.
Qed.
Lemma datum_usub d v : datum d v -> forall σ, subst_uv σ (erv v) = erv v.
Proof. induction 1; cbn; congruence. Qed.
Lemma close_apps ds vs : arguments ds vs -> forall m σ,
  subst_uc σ (erc (apps m vs)) = plug (map erv vs) (subst_uc σ (erc m)).
Proof. induction 1; cbn; intros; [reflexivity|]. rewrite IHForall2. cbn. now rewrite (datum_usub _ _ H). Qed.
Lemma consume_args ds vs : arguments ds vs -> forall f S pre,
  plug (map erv vs) (observer ds f var_uv S pre) ⤳*
  observer [] f var_uv S (pre ++ map erv vs).
Proof.
  induction 1; intros f S pre; cbn [map plug].
  - rewrite app_nil_r. constructor.
  - eapply usteps_trans; [apply plug_steps,usteps_one,observer_step|].
    pose proof (IHForall2 f S (pre ++ [erv y])) as Hrun. now rewrite <- app_assoc in Hrun.
Qed.
Definition close_pure dss fs S i :=
  match nth_error dss i with Some ds => UThunk (observer ds (fs i) var_uv S [])
                         | None => var_uv (i - length dss) end.
Lemma pure_leaf dss fs S : callbacks dss S fs -> forall e, permitted dss e -> forall o,
  (subst_uc (close_pure dss fs S) (erc (leaf e)) ⇓ uobservation o <-> event_result fs S e o).
Proof.
  intros Hfs [a|i vs] Hperm o.
  - replace (subst_uc (close_pure dss fs S) (erc (leaf (finish a)))) with (uobservation a) by (destruct a; reflexivity). change (uobservation a ⇓ uobservation o <-> a = o). split.
    + intros H. pose proof (ueval_det _ _ _ H (conj (USt_refl _) (uobs_term a))) as E.
      destruct a,o; discriminate || reflexivity.
    + intros ->. split; [constructor|apply uobs_term].
  - destruct Hperm as (ds & Hds & Hvs).
    unfold leaf. rewrite (close_apps _ _ Hvs). cbn [subst_uc subst_uv erc erv]. unfold close_pure.
    rewrite Hds,(ueval_steps _ _ _ (plug_steps _ _ _ (steps_force _))),
              (ueval_steps _ _ _ (consume_args _ _ Hvs _ _ [])).
    cbn [app observer]. unfold event_result. 
    pose proof (ground_machine _ _ o (apps_typed _ _ _ _ (Hfs _ _ Hds) Hvs)) as H.
    unfold Run.conf,unsigned in H. now rewrite machine_apps,(data_codes _ _ _ Hvs) in H.
Qed.
Lemma substituted_sim Γ M N σ : step [] M [] N -> Γ ⊢PLc M : TObs ->
  uplus (subst_uc σ (erc M)) (subst_uc σ (erc N)) \/
  subst_uc σ (erc M) = subst_uc σ (erc N) /\ ntappC N < ntappC M.
Proof.
  intros Hs HM. destruct (erase_sim _ _ _ _ Hs _ _ HM) as [(p & Hp & Hq)|[E Hlt]].
  - left. exists (subst_uc σ p). split; eauto using usub_step,usub_steps.
  - right. rewrite E. auto.
Qed.
Section pure.
Context dss S fs (Hfs : callbacks dss S fs).
Let σ := close_pure dss fs S.
Lemma pure_forward M e : trace dss M e -> providers dss ⊢PLc M : TObs -> forall o,
  event_result fs S e o -> subst_uc σ (erc M) ⇓ uobservation o.
Proof.
  induction 1; intros HM o He; [apply (pure_leaf _ _ _ Hfs _ H o), He|].
  destruct (substituted_sim _ _ _ σ H HM) as [Hp|[-> _]]; [apply (ueval_steps _ _ _ (plus_steps _ _ Hp))|]; 
    eapply IHtrace; eauto using preservation.
Qed.
Lemma pure_backward k : forall M o, providers dss ⊢PLc M : TObs ->
  ustepsn k (subst_uc σ (erc M)) (uobservation o) -> exists e, trace dss M e /\ event_result fs S e o.
Proof.
  induction k as [k IHk] using Wf_nat.lt_wf_ind. intros M.
  remember (ntappC M) as n eqn:E. revert M E.
  induction n as [n IHn] using Wf_nat.lt_wf_ind. intros M E o HM Hk.
  destruct (ground_progress _ _ HM) as [(e & Hp & ->)|(N & Hs)].
  - exists e. split; [constructor;assumption|]. apply (pure_leaf _ _ _ Hfs _ Hp o).
    split; [apply ustepsn_usteps with k,Hk|apply uobs_term].
  - assert (HN := preservation _ _ _ _ _ Hs _ _ HM).
    assert (EX : exists e, trace dss N e /\ event_result fs S e o).
    { destruct (substituted_sim _ _ _ σ Hs HM) as [Hp|[HE Hlt]].
      - destruct (shorter _ _ _ _ (uobs_term _) Hk Hp) as (j & Hj & Hrun). eapply IHk; eassumption.
      - rewrite HE in Hk. exact (IHn (ntappC N) ltac:(lia) N eq_refl o HN Hk). }
    destruct EX as (e & Ht & Ho). exists e. split; [eapply more; eassumption|assumption].
Qed.
Theorem pure_trace M o : providers dss ⊢PLc M : TObs ->
  (subst_uc σ (erc M) ⇓ uobservation o <-> exists e, trace dss M e /\ event_result fs S e o).
Proof.
  intro HM. split.
  - intros [Hu Ht]. destruct (usteps_n _ _ Hu) as (k & Hk). apply (pure_backward k M o HM Hk).
  - intros (e & Htr & He). eapply pure_forward; eassumption.
Qed.
End pure.

Theorem uniform_callbacks dss S fs : callbacks dss S fs ->
  forall M, providers dss ⊢PLc M : TObs -> forall L tv tc o, length S <= length L ->
  (reaches L (subst_cm tv tc (close_target dss fs) (trc M)) o <->
   subst_uc (close_pure dss fs S) (erc M) ⇓ uobservation o).
Proof. intros Hfs M HM L tv tc o HL. rewrite (target_trace _ _ _ Hfs _ _ _ _ _ HM HL). symmetry. now apply pure_trace. Qed.
Print Assumptions uniform_callbacks.
