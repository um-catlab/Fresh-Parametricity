(* Preservation at abstract-data interfaces. Generic evaluation runs the
   entire source program once with independent variables at the opaque leaves.
   Its trace specializes to every target representation and to a Boolean
   source test. The wrapper's fresh allocation is the allocation already
   present in the translation of that generic source test. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy CtxEquiv Translate PLLogic FPLSubst.
From Revive.FreshParam.Codex.Logic Require Import AbstractData Opaque OpaqueTransfer FirstOrder FirstOrderTransfer GroundContext.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Fixpoint holes p := match p with Wild => 1 | Yes | No => 0 | Join p q => holes p + holes q end.
Fixpoint interpret p (g : nat -> vl) : vl :=
  match p with
  | Wild => g 0 | Yes => VTru | No => VFls
  | Join p q => VPair (interpret p g) (interpret q (fun i => g (holes p + i)))
  end.
Fixpoint bindings p (v : vl) (g : nat -> vl) : nat -> vl :=
  match p, v with
  | Wild, v => scons v g
  | Join p q, VPair x y => bindings p x (bindings q y g)
  | _, _ => g
  end.
Lemma bindings_drop p v : fits p v -> forall g i, bindings p v g (holes p + i) = g i.
Proof.
  induction 1; intros; cbn; try reflexivity.
  rewrite <- Nat.add_assoc, IHfits1, IHfits2. reflexivity.
Qed.
Lemma interpret_ext p g h : (forall i, i < holes p -> g i = h i) -> interpret p g = interpret p h.
Proof.
  revert g h. induction p; intros g h H; cbn; try reflexivity.
  - apply H. cbn; lia.
  - f_equal; [apply IHp1 | apply IHp2]; intros i Hi; apply H; cbn; lia.
Qed.
Lemma interpret_bindings p v : fits p v -> forall g, interpret p (bindings p v g) = v.
Proof.
  induction 1; intros; cbn; try reflexivity. rewrite IHfits1. f_equal.
  transitivity (interpret q (bindings q w g)); [|apply IHfits2]. apply interpret_ext. intros; apply bindings_drop; assumption.
Qed.
Lemma interpret_sub p tv tc g h : subst_vl tv tc g (interpret p h) =
  interpret p (fun i => subst_vl tv tc g (h i)).
Proof. revert h; induction p; cbn; intros; congruence || now rewrite IHp1, IHp2. Qed.
Lemma interpret_tr p h : trv (interpret p h) = interpret p (fun i => trv (h i)).
Proof. revert h; induction p; cbn; intros; congruence || now rewrite IHp1, IHp2. Qed.
Lemma interp_fits p g : fits p (interpret p g).
Proof. revert g; induction p; intros; cbn; constructor; auto. Qed.

Lemma interpret_typed p L S Γ A h :
  (forall i, i < holes p -> L ∣ S ∣ Γ ⊢v h i : A) -> L ∣ S ∣ Γ ⊢v interpret p h : field_ty (shape p) A.
Proof.
  revert h. induction p; intros h H; cbn; try constructor.
  - apply H. cbn; lia.
  - apply IHp1; intros; apply H; cbn; lia.
  - apply IHp2; intros; apply H; cbn; lia.
Qed.

Definition atoms p := repeat (var_vty 0) (holes p).
Lemma atoms_opaque p : opaque_context (atoms p).
Proof.
  intros i A H. unfold atoms in H. apply nth_error_In in H. apply repeat_spec in H.
  exists 0; assumption.
Qed.

Definition generic_test p M :=
  App (TAppV (ren_cm shift id (Nat.add (holes p)) M) (var_vty 0)) (interpret p var_vl).
Definition bool_test p M := App (TAppV M TBool) (interpret p (fun _ => VTru)).
Definition source_test_context p := CAppL (CTAppV CHole TBool) (interpret p (fun _ => VTru)).

Lemma source_test_typed p : ctx_typed PL (source_test_context p) [] (abstract_sig (shape p)).
Proof.
  unfold source_test_context. econstructor.
  - change (TArr (field_ty (shape p) TBool) TObs) with
      (TArr (field_ty (shape p) TBool) TObs).
    replace (TArr (field_ty (shape p) TBool) TObs) with
      (vinst (TArr (field_ty (shape p) (var_vty 0)) TObs) TBool)
      by (unfold vinst; cbn; now rewrite field_sub).
    econstructor; [reflexivity | constructor].
  - apply interpret_typed. intros; constructor.
Qed.

Lemma generic_typed p M : [] ⊢PLc M : abstract_sig (shape p) ->
  atoms p ⊢PLc generic_test p M : TObs.
Proof.
  intro HM. unfold generic_test.
  apply (T_App _ _ _ _ _ (field_ty (shape p) (var_vty 0)) _).
  - replace (TArr (field_ty (shape p) (var_vty 0)) TObs) with
      (vinst (TArr (field_ty (shape p) (var_vty 0)) TObs) (var_vty 0))
      by (unfold vinst; cbn; now rewrite field_sub).
    constructor; [reflexivity |].
    pose proof (proj2 (typed_ren PL) _ _ _ _ HM shift id (Nat.add (holes p)) (atoms p)) as Hren.
    rewrite abstract_ren in Hren. apply Hren. intros i; unfold atoms.
    replace (nth_error (repeat (var_vty 0) (holes p)) (holes p + i)) with (@None vty) by (symmetry; apply nth_error_None; rewrite repeat_length; lia). destruct i; reflexivity.
  - apply interpret_typed. intros i Hi. constructor. unfold atoms. apply nth_error_repeat; exact Hi.
Qed.

Lemma bool_typed p M : [] ⊢PLc M : abstract_sig (shape p) -> [] ⊢PLc bool_test p M : TObs.
Proof. intro H. exact (proj1 (plug_typed _ _ _ _ H) _ _ _ (source_test_typed p)). Qed.

Lemma specialize_bool_test p M :
  subst_cm (scons TBool var_vty) var_cty (bindings p (interpret p (fun _ => VTru)) var_vl)
    (generic_test p M) = bool_test p M.
Proof.
  unfold generic_test, bool_test. cbn [subst_cm subst_vty]. rewrite interpret_sub, renSubst_cm.
  f_equal.
  - f_equal. apply idSubst_cm; try reflexivity. intro i. apply bindings_drop, interp_fits.
  - apply interpret_bindings, interp_fits.
Qed.

Definition target_call M A v := App (New A (App (TAppV (ren_cm id id shift M) A) (var_vl 0))) v.

Lemma specialize_translation p M A v tv tc g : fits p v ->
  subst_cm (scons A tv) tc (bindings p v g) (trc (generic_test p M)) =
  target_call (subst_cm tv tc g (trc M)) A v.
Proof.
  intro Hv. unfold generic_test, target_call. cbn [trc subst_cm trV subst_vty].
  rewrite interpret_tr, interpret_sub. cbn [trv subst_vl]. rewrite (interpret_bindings _ _ Hv).
  rewrite (proj2 trt_ren). f_equal. f_equal. f_equal. f_equal.
  rewrite !renSubst_cm, substRen_cm. apply ext_cm; try reflexivity.
  - intro i. change (ren_vl id id shift (bindings p v g (holes p + i)) = ren_vl id id shift (g i)). now rewrite (bindings_drop _ _ Hv).
  - change (ren_vty id id A = A). apply rinstId'_vty.
Qed.

Lemma field_wrapper p v : fits p v -> forall S tv tc g V K, subst_vl tv tc g V = v ->
  steps S (subst_cm tv tc g (Wv (field_ty (shape p) (var_vty 0)) V K)) S (subst_cm tv tc (scons v g) K).
Proof.
  induction 1; intros S tv tc g V K Hv.
  1-3: cbn [shape field_ty Wv]; unfold vsubst1; asimpl;
    erewrite ext_cm; [constructor | reflexivity | reflexivity | ];
    intros [|i]; cbn; [exact Hv | reflexivity].
  cbn [shape field_ty Wv subst_cm]. rewrite Hv. eapply St_step; [apply S_RecProd |].
  rewrite sub_vl2. eapply steps_append; [eapply IHfits1; reflexivity |].
  eapply steps_append; [eapply IHfits2; reflexivity |]. rewrite substSubst_cm.
  erewrite ext_cm; [constructor | reflexivity | reflexivity | ]. intros [|i]; reflexivity.
Qed.

Lemma open_public_wrapper S tv tc g A s body :
  steps S (App (TAppV (subst_cm tv tc g (TLamV (Lam (TCase (var_vty 0)) body))) A) s)
        S (subst_cm (scons A tv) tc (scons s g) body).
Proof.
  eapply St_step; [apply S_App, S_BetaV |].
  change (steps S (App (tsubstV (subst_cm (up_vty_vty tv) (up_vty_cty tc) (up_vty_vl g)
    (Lam (TCase (var_vty 0)) body)) A) s) S (subst_cm (scons A tv) tc (scons s g) body)).
  rewrite sub_tyV. eapply St_step; [apply S_Beta |]. rewrite sub_vl1. constructor.
Qed.

Lemma apply_public_field p S tv tc g M v : fits p v ->
  steps S (App (subst_cm tv tc g (Wc (TArr (field_ty (shape p) (var_vty 0)) TObs) M)) v)
        S (App (subst_cm tv tc g M) v).
Proof.
  intro Hv. cbn [Wc subst_cm]. eapply St_step; [apply S_Beta |]. rewrite sub_vl1.
  eapply steps_append; [eapply field_wrapper; [exact Hv | reflexivity] |].
  cbn [subst_cm subst_vl]. rewrite renSubst_cm. erewrite ext_cm; [constructor | reflexivity | reflexivity | reflexivity].
Qed.

Lemma wrapper_call p M A s x tv tc g S : fits p x ->
  steps S (App (App (TAppV (subst_cm tv tc g (WG [] (abstract_sig (shape p)) M)) A) s) x)
        S (target_call (subst_cm tv tc g M) A x).
Proof.
  intro Hx. unfold WG, abstract_sig; cbn [Wvars].
  eapply steps_append; [eapply (apply_steps S _ S _ [x]), open_public_wrapper |].
  eapply steps_append; [eapply apply_public_field; exact Hx |].
  unfold target_call; cbn [subst_cm subst_vty subst_vl].
  rewrite !renSubst_cm, substRen_cm. change (up_vl_vty (scons A tv) 0) with (ren_vty id id A). rewrite rinstId'_vty. constructor.
Qed.

Theorem wrapped_sample p M : [] ⊢PLc M : abstract_sig (shape p) ->
  forall tv tc g A s x, fits p x -> forall S o,
    ground_outcome S (App (App (TAppV (subst_cm tv tc g (WG [] (abstract_sig (shape p)) (trc M))) A) s) x) o <->
    ground_outcome [] (bool_test p M) o.
Proof.
  intros HM tv tc g A s x Hx S o.
  rewrite (strip_ground_prefix _ _ _ _ (wrapper_call _ _ _ _ _ _ _ _ _ Hx)).
  rewrite <- (specialize_translation _ _ _ _ _ _ _ Hx).
  rewrite (translated_opaque_outcome _ (atoms_opaque p) _ _ _ _ _ _ (generic_typed _ _ HM)).
  rewrite <- (specialize_bool_test p M).
  symmetry. apply (opaque_specialize (atoms p)); [apply atoms_opaque | apply generic_typed; assumption |].
  rewrite specialize_bool_test. apply bool_typed; assumption.
Qed.

Theorem abstract_data_from_context d M N :
  [] ⊢PL M ≅ N : abstract_sig d ->
  [] ⊢FPL WG [] (abstract_sig d) (trc M) ≅ WG [] (abstract_sig d) (trc N) : trC (abstract_sig d).
Proof.
  intros [HM [HN HC]]. rewrite abstract_tr. apply abstract_context.
  - rewrite <- abstract_tr; exact (trW_typed _ _ _ HM).
  - rewrite <- abstract_tr; exact (trW_typed _ _ _ HN).
  - intros tv tc g tv' tc' g' A s t x y p -> Hx Hy S o.
    rewrite (wrapped_sample _ _ HM _ _ _ _ _ _ Hx), (wrapped_sample _ _ HN _ _ _ _ _ _ Hy).
    destruct (HC _ (source_test_typed p)) as [Hb He].
    destruct o; [apply Hb | exact He].
Qed.

Theorem abstract_data_transfer d M N :
  [] ⊢PLc M : abstract_sig d -> [] ⊢PLc N : abstract_sig d ->
  [] ⨾ [] ⨾ [] ⊩ PEqC (abstract_sig d) M N ->
  [] ⊢FPL WG [] (abstract_sig d) (trc M) ≅ WG [] (abstract_sig d) (trc N) : trC (abstract_sig d).
Proof. intros HM HN HD. apply abstract_data_from_context, adequacy; assumption. Qed.

Print Assumptions abstract_data_from_context.
Print Assumptions abstract_data_transfer.
