(* Transfer for open PL terms with first-order data supplied by the target.
   These are ordinary instances of the existing WG, including its Wvars.
   A single PL closing context supplies exactly the data chosen by an FPL
   observer. Its argument terms can contain arbitrary polymorphic code. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy PLLogic FPLSubst Translate CtxEquiv.
From Revive.FreshParam.Codex.Logic Require Import GroundContext FirstOrder DataContext FirstOrderTransfer.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Fixpoint env_for (ds : list data) (g : nat -> vl) : nat -> vl :=
  match ds with
  | [] => var_vl
  | _ :: rest => scons (g 0) (env_for rest (fun i => g (S i)))
  end.

Lemma data_head d ds g h : closes_data (d :: ds) g h -> datum d (g 0) /\ g 0 = h 0.
Proof. intros H. exact (H 0 d eq_refl). Qed.
Lemma data_tail d ds g h : closes_data (d :: ds) g h ->
  closes_data ds (fun i => g (S i)) (fun i => h (S i)).
Proof. intros H i a E. exact (H (S i) a E). Qed.
Lemma data_left ds g h : closes_data ds g h -> closes_data ds g g.
Proof. intros H i d E. split; [exact (proj1 (H _ _ E)) | reflexivity]. Qed.

Lemma env_for_agree ds g h : closes_data ds g h -> forall i, env_for ds g i = env_for ds h i.
Proof.
  revert g h. induction ds as [|d rest IH]; intros g h H [|i]; cbn; try reflexivity.
  - exact (proj2 (data_head _ _ _ _ H)).
  - apply IH. exact (data_tail _ _ _ _ H).
Qed.

Lemma env_for_lookup ds g i d : nth_error ds i = Some d -> env_for ds g i = g i.
Proof. revert g i; induction ds; intros g [|i] E; cbn in *; try discriminate; try reflexivity. exact (IHds (fun n => g (S n)) i E). Qed.

Lemma env_for_comp ds g tv tc : closes_data ds g g -> forall i,
  subst_vl tv tc (fun n => g (length ds + n)) (trv (env_for ds g i)) = g i.
Proof.
  revert g. induction ds as [|d rest IH]; intros g H [|i]; cbn; try reflexivity.
  - destruct (data_head _ _ _ _ H) as [Hd _]. now rewrite (datum_tr _ _ Hd), (datum_sub _ _ Hd).
  - exact (IH _ (data_tail _ _ _ _ H) i).
Qed.

Lemma close_translate inputs g tv tc M : closes_data inputs g g ->
  subst_cm tv tc (fun i => g (length inputs + i))
    (trc (subst_cm var_vty var_cty (env_for inputs g) M)) =
  subst_cm tv tc g (trc M).
Proof.
  intros H. rewrite (proj2 trt_subst), substSubst_cm.
  apply ext_cm; [reflexivity | reflexivity | intro i; apply (env_for_comp _ _ _ _ H)].
Qed.

Lemma close_source_typed inputs g M :
  closes_data inputs g g -> map dtype inputs ⊢PLc M : TObs ->
  [] ⊢PLc subst_cm var_vty var_cty (env_for inputs g) M : TObs.
Proof.
  intros H HT. eapply typed_csubst; [|exact HT].
  intros i A E. rewrite nth_error_map in E.
  destruct (nth_error inputs i) as [d|] eqn:Ed; [|discriminate]. injection E as <-.
  rewrite (env_for_lookup _ _ _ _ Ed). apply (datum_typed _ _ (proj1 (H _ _ Ed))).
Qed.

(* A closing context nests lets for the supplied free variables. *)
Fixpoint binding_context ds g C :=
  match ds with
  | [] => C
  | d :: rest => binding_context rest (fun i => g (S i))
       (CAppL (CLam (dtype d) C) (g 0))
  end.

Lemma binding_context_typed ds g Γ B C :
  closes_data ds g g -> PL ∣ Γ ⊢ B ⇝c C : map dtype ds ⊢ TObs ->
  ctx_typed PL (binding_context ds g C) Γ B.
Proof.
  revert g C. induction ds as [|d rest IH]; cbn; intros g C H HC.
  - exact HC.
  - apply IH; [exact (data_tail _ _ _ _ H) |].
    econstructor; [constructor; [apply dtype_pl | exact HC] |].
    apply (datum_typed _ _ (proj1 (data_head _ _ _ _ H))).
Qed.

Lemma binding_reduces ds g C M S :
  closes_data ds g g ->
  steps S (cplug (binding_context ds g C) M) S
    (subst_cm var_vty var_cty (env_for ds g) (cplug C M)).
Proof.
  revert g C. induction ds as [|d rest IH]; intros g C H; cbn [binding_context env_for].
  - rewrite instId'_cm. constructor.
  - eapply steps_append; [apply IH; exact (data_tail _ _ _ _ H) |].
    cbn [cplug subst_cm]. rewrite (datum_sub _ _ (proj1 (data_head _ _ _ _ H))).
    eapply St_step; [apply S_Beta |]. rewrite sub_vl1. constructor.
Qed.

Lemma apps_typed_in ds vs : arguments ds vs -> forall Γ M,
  Γ ⊢PLc M : iface ds -> Γ ⊢PLc apps M vs : TObs.
Proof.
  induction 1; intros; [assumption |]. apply IHForall2.
  econstructor; [eassumption | eapply datum_typed; eassumption].
Qed.
Lemma args_context_open ds vs : arguments ds vs -> forall Γ B C Δ,
  PL ∣ Γ ⊢ B ⇝c C : Δ ⊢ iface ds -> PL ∣ Γ ⊢ B ⇝c app_context C vs : Δ ⊢ TObs.
Proof.
  induction 1; intros; [assumption |]. apply IHForall2.
  econstructor; [eassumption | eapply datum_typed; eassumption].
Qed.

Lemma tested_wrapper inputs ds M g tv tc vs S o :
  closes_data inputs g g -> arguments ds vs -> map dtype inputs ⊢PLc M : iface ds ->
  ground_outcome S (apps (subst_cm tv tc g (WG (map dtype inputs) (iface ds) (trc M))) vs) o <->
  ground_outcome [] (subst_cm var_vty var_cty (env_for inputs g) (apps M vs)) o.
Proof.
  intros Hg Hvs HM. unfold WG.
  rewrite (strip_ground_prefix _ _ _ _ (apply_steps _ _ _ _ vs
    (reduce_env inputs 0 tv tc g S _ (fun i d E => proj1 (Hg i d E))))),
    (strip_ground_prefix _ _ _ _ (reduce_wrapping _ _ Hvs S tv tc g (trc M))).
  rewrite <- (apps_sub _ _ Hvs M), <- (close_translate inputs g tv tc (apps M vs) Hg).
  apply translated_ground_outcome. apply close_source_typed; [exact Hg |].
  exact (apps_typed_in _ _ Hvs _ _ HM).
Qed.

Theorem open_first_order_from_context inputs ds M N :
  map dtype inputs ⊢PL M ≅ N : iface ds ->
  map trV (map dtype inputs) ⊢FPL WG (map dtype inputs) (iface ds) (trc M) ≅
    WG (map dtype inputs) (iface ds) (trc N) : trC (iface ds).
Proof.
  intros [HM [HN HC]].
  assert (HΓ : map trV (map dtype inputs) = map dtype inputs).
  { rewrite map_map. apply map_ext. apply dtype_tr. }
  rewrite HΓ, iface_tr. apply data_context.
  - pose proof (trW_typed _ _ _ HM) as T. now rewrite HΓ, iface_tr in T.
  - pose proof (trW_typed _ _ _ HN) as T. now rewrite HΓ, iface_tr in T.
  - intros vs Hvs tv tc g tv' tc' h S o Hag.
    pose proof (data_left _ _ _ Hag) as Hg.
    pose proof (data_left _ _ _ (closes_data_sym _ _ _ Hag)) as Hh.
    rewrite (tested_wrapper _ _ _ _ _ _ _ _ _ Hg Hvs HM),
            (tested_wrapper _ _ _ _ _ _ _ _ _ Hh Hvs HN).
    assert (EN : subst_cm var_vty var_cty (env_for inputs h) (apps N vs) =
                 subst_cm var_vty var_cty (env_for inputs g) (apps N vs)).
    { apply ext_cm; [reflexivity | reflexivity |].
      intros i. symmetry. exact (env_for_agree _ _ _ Hag i). }
    rewrite EN.
    pose proof (binding_context_typed inputs g _ _ _ Hg
      (args_context_open _ _ Hvs _ _ _ _ (CT_Hole _ (map dtype inputs) (iface ds)))) as Hct.
    pose proof (HC _ Hct) as Hobs.
    pose proof (binding_reduces inputs g (app_context CHole vs) M [] Hg) as Hleft.
    pose proof (binding_reduces inputs g (app_context CHole vs) N [] Hg) as Hright.
    rewrite app_context_plug in Hleft, Hright. cbn [cplug] in Hleft, Hright.
    rewrite <- (strip_ground_prefix _ _ _ _ Hleft), <- (strip_ground_prefix _ _ _ _ Hright).
    destruct Hobs as [Hb He]. destruct o; [apply Hb | exact He].
Qed.

Theorem open_first_order_transfer inputs ds M N :
  map dtype inputs ⊢PLc M : iface ds -> map dtype inputs ⊢PLc N : iface ds ->
  map dtype inputs ⨾ [] ⨾ [] ⊩ PEqC (iface ds) M N ->
  map trV (map dtype inputs) ⊢FPL WG (map dtype inputs) (iface ds) (trc M) ≅
    WG (map dtype inputs) (iface ds) (trc N) : trC (iface ds).
Proof. intros. apply open_first_order_from_context, adequacy; assumption. Qed.

Print Assumptions open_first_order_from_context.
Print Assumptions open_first_order_transfer.
