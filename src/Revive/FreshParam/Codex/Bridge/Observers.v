(* A target foreground computation with only public data inputs represents
   a well-defined map in the original (pure) PL realizer PER. The same pure
   representative works for every choice of actual input, at any initial
   heap in which its target code is well typed. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy CtxEquiv.
From Revive.FreshParam.Codex.Logic Require Import FirstOrder.
From Revive.FreshParam.Codex.Bridge Require Import Run Encode.
Import ListNotations.

Lemma plug_terminal k m : uterm (plug k m) -> uterm m.
Proof. revert m. induction k; intros m H; [exact H|]. apply IHk in H. inversion H. Qed.
Lemma plug_step_inv k m p : plug k m ⤳ p ->
  (exists n, m ⤳ n /\ p = plug k n) \/ uterm m.
Proof.
  revert m p. induction k; intros m p Hp.
  - left. exists p. auto.
  - destruct (IHk (UApp m a) p Hp) as [(n & Hs & ->)|Ht]; [|inversion Ht].
    inversion Hs; subst; [right;constructor|left;eauto|right;constructor].
Qed.
Lemma expose_head k m o : plug k m ⇓ o ->
  exists t, m ⇓ t /\ plug k t ⇓ o.
Proof.
  intros [Hs Ho]. destruct (usteps_n _ _ Hs) as (i & Hi). clear Hs.
  remember (plug k m) as p eqn:Ep. revert m Ep.
  induction Hi; intros m ->.
  - exists m. split; split; try constructor; [eapply plug_terminal; eassumption|assumption].
  - destruct (plug_step_inv k m _ H) as [(u & Hn & ->)|Ht].
    + destruct (IHHi Ho u eq_refl) as (t & Hm & Hk). exists t. split; [apply (ueval_step _ _ _ Hn), Hm|assumption].
    + exists m. split; split; try constructor; try assumption. econstructor; [eassumption|apply ustepsn_usteps with n; assumption].
Qed.

Lemma obs_ident t : obs t -> Lift obs_rel t t.
Proof.
  intros [->|[->| ->]].
  - right; right. exists (UHalt UTru),(UHalt UTru). repeat split; try constructor; try discriminate. exists UTru. unfold bool_rel. tauto.
  - right; right. exists (UHalt UFls),(UHalt UFls). repeat split; try constructor; try discriminate. exists UFls. unfold bool_rel. tauto.
  - right; left. repeat split; constructor.
Qed.
Lemma ground_domain m : (forall t, m ⇓ t -> obs t) -> obsC m m.
Proof.
  intros Hobs k l Hkl o Ho. split; intros H.
  - destruct (expose_head _ _ _ H) as (t & Ht & Hu).
    apply (ueval_steps _ _ _ (plug_steps l _ _ (proj1 Ht))).
    exact (proj1 (Hkl _ _ (obs_ident _ (Hobs _ Ht)) o Ho) Hu).
  - destruct (expose_head _ _ _ H) as (t & Ht & Hu).
    apply (ueval_steps _ _ _ (plug_steps k _ _ (proj1 Ht))).
    exact (proj2 (Hkl _ _ (obs_ident _ (Hobs _ Ht)) o Ho) Hu).
Qed.

Lemma compiled_ground_domain S f : FPL ∣ S ∣ [] ⊢c f : TObs ->
  obsC (Run.conf S f var_uv dummy) (Run.conf S f var_uv dummy).
Proof.
  intros HT. apply ground_domain. intros u [Hu Hterm]. destruct (usteps_n _ _ Hu) as (n & Hn).
  destruct (Run.reflect n S f u Hterm HT Hn) as (L & m & Hs & Ht & <-).
  pose proof (steps_typed _ _ _ _ _ Hs _ HT) as Hm.
  destruct (terminal_obs _ _ _ Hm Ht) as [[b ->]| ->]; [|right;right;reflexivity].
  assert (b = VTru \/ b = VFls) as [->| ->] by (inversion Hm; subst; eapply canon_bool; eassumption).
  - left;reflexivity.
  - right;left;reflexivity.
Qed.

Lemma data_realizes d (η : penv) v w : tPV (semV (dtype d)) η v w ->
  exists x, datum d x /\ v = erv x /\ w = erv x.
Proof.
  revert v w. induction d; intros v w H.
  - destruct H as [[-> ->]|[-> ->]]; [exists VTru|exists VFls]; repeat split; constructor.
  - destruct H as (a & b & x & y & -> & -> & Hx & Hy).
    destruct (IHd1 _ _ Hx) as (l & Hl & -> & ->), (IHd2 _ _ Hy) as (r & Hr & -> & ->).
    exists (VPair l r). repeat split; try reflexivity. constructor; assumption.
Qed.
Lemma data_code d x : datum d x -> forall ρ, encV x ρ = erv x.
Proof. induction 1; intros; cbn; congruence. Qed.

(* Accumulate ordinary source-level arguments, then run the encoded target
   body with the same arguments on its explicit stack and its chosen supply. *)
Fixpoint add_args (vs : list uv) k :=
  match vs with [] => k | v :: vs' => frame v (add_args vs' k) end.
Fixpoint observer (ds : list data) (f : cm) (ρ : env) (S : list vty) (vs : list uv) : uc :=
  match ds with
  | [] => run (encC f) ρ (add_args vs dummy) (number (length S))
  | _ :: ds' => ULam (observer ds' f (raise ρ) S (map up vs ++ [var_uv 0]))
  end.

Lemma subst_args σ vs k :
  subst_uv σ (add_args vs k) = add_args (map (subst_uv σ) vs) (subst_uv σ k).
Proof. induction vs; cbn; [reflexivity|]. now rewrite IHvs. Qed.
Lemma map_raise_values σ vs : map (subst_uv (up_uv_uv σ)) (map up vs) = map up (map (subst_uv σ) vs).
Proof. rewrite !map_map. apply map_ext. apply sub_up. Qed.
Lemma observer_sub ds f σ ρ η S vs :
  maps σ ρ η -> subst_uc σ (observer ds f ρ S vs) = observer ds f η S (map (subst_uv σ) vs).
Proof.
  revert σ ρ η vs. induction ds; intros σ ρ η vs Hmap; cbn [observer subst_uc].
  - rewrite (proj2 (proj2 natural f) _ _ _ Hmap), subst_args, num_subst. reflexivity.
  - f_equal. rewrite (IHds _ _ (raise η)); [|apply maps_raise,Hmap].
    rewrite map_app, map_raise_values. reflexivity.
Qed.
Lemma observer_step d ds f ρ S vs x :
  UApp (observer (d::ds) f ρ S vs) x ⤳ observer ds f ρ S (vs ++ [x]).
Proof.
  replace (observer ds f ρ S (vs ++ [x])) with (usubst1 (observer ds f (raise ρ) S (map up vs ++ [var_uv 0])) x); [constructor|].
  unfold usubst1. rewrite (observer_sub _ _ _ _ ρ _ _ (drop_map1 _ _)).
  rewrite map_app,map_map. cbn. f_equal. f_equal.
  transitivity (map id vs); [apply map_ext; intro v; apply drop1|apply map_id].
Qed.

Lemma args_app vs ws k : add_args (vs++ws) k = add_args vs (add_args ws k).
Proof. induction vs; cbn; [reflexivity|]. now rewrite IHvs. Qed.
Lemma machine_apps f ρ vs k s :
  run (encC (apps f vs)) ρ k s = run (encC f) ρ (add_args (map (fun v => encV v ρ) vs) k) s.
Proof. revert f. induction vs; [reflexivity|]. intros. cbn [apps]. rewrite IHvs. reflexivity. Qed.
Lemma apps_typed S ds f vs : FPL ∣ S ∣ [] ⊢c f : iface ds -> arguments ds vs -> FPL ∣ S ∣ [] ⊢c apps f vs : TObs.
Proof.
  intros Hf Hs. revert f Hf. induction Hs as [|d v ds vs Hv Hs IH]; intros f Hf; cbn; [exact Hf|].
  apply IH. econstructor; [exact Hf|apply datum_typed,Hv].
Qed.
Lemma data_codes ds (vs : list vl) ρ : arguments ds vs ->
  map (fun v => encV v ρ) vs = map erv vs.
Proof. induction 1; cbn; [reflexivity|]. rewrite (data_code _ _ H), IHForall2. reflexivity. Qed.

Theorem observer_typed ds pre f S vs η :
  FPL ∣ S ∣ [] ⊢c f : iface (pre ++ ds) -> arguments pre vs ->
  tPC (semC (iface ds)) η (observer ds f var_uv S (map erv vs))
                          (observer ds f var_uv S (map erv vs)).
Proof.
  revert pre vs. induction ds as [|d ds IH]; intros pre vs Hf Hvs.
  - rewrite app_nil_r in Hf. pose proof (apps_typed _ _ _ _ Hf Hvs) as Ht.
    pose proof (compiled_ground_domain _ _ Ht) as H. unfold Run.conf,unsigned in H.
    rewrite machine_apps,(data_codes _ _ _ Hvs) in H. exact H.
  - intros v w Hv Hw Hvw. destruct (data_realizes _ _ _ _ Hvw) as (x & Hx & -> & ->).
    eapply per_expand; [eapply USt_step; [apply observer_step|constructor]|
                        eapply USt_step; [apply observer_step|constructor]|].
    replace (map erv vs ++ [erv x]) with (map erv (vs ++ [x])) by now rewrite map_app.
    apply (IH (pre++[d])); [now rewrite <- app_assoc|].
    apply Forall2_app; [exact Hvs|constructor; [exact Hx|constructor]].
Qed.
Print Assumptions observer_typed.
