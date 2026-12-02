(* Close the pure-program result under arbitrary PL contexts. A demanded
   roundtrip has exactly two eliminations at Obs. Error reachability is also
   invariant under changing a Boolean payload of halt. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy Derived Translate CtxEquiv PLRules OblTests.
From Revive.FreshParam.Codex.Pure Require Import Church Factor Return Dictionary Errors.
From Revive.FreshParam.Codex.Operational Require Import ChurchDictionary.
From Revive.FreshParam.Codex.Logic Require Import Marked.
Import ListNotations.

Lemma F_sub tv tc A : subst_cty tv tc (FTy A) = FTy (subst_vty tv tc A).
Proof. unfold FTy; cbn. do 4 f_equal. rewrite renSubst_vty,substRen_vty. apply ext_vty; intros; reflexivity. Qed.
Lemma D_sub tv tc A B : subst_vty tv tc (dict A B) = dict (subst_vty tv tc A) (subst_vty tv tc B).
Proof. unfold dict,converter. cbn [subst_vty subst_cty]. now rewrite !F_sub. Qed.
Lemma provider_sub tv tc A : subst_cty tv tc (provider A) = provider (subst_vty tv tc A).
Proof.
  unfold provider; cbn [subst_cty]. rewrite F_sub,D_sub. cbn [subst_vty]. f_equal; f_equal; f_equal.
  rewrite renSubst_vty,substRen_vty. apply ext_vty; intros; reflexivity.
Qed.
Lemma inst_domain Y : vinst (TArr (TU (provider X)) TObs) Y = TArr (TU (provider Y)) TObs.
Proof. unfold vinst; cbn [subst_cty subst_vty]. now rewrite provider_sub. Qed.

Definition inspector := TLamV (Lam (TU (provider X)) (Halt VTru)).
Lemma inspector_typed : [] ⊢PLc inspector : interface.
Proof. apply T_TLamV,T_Lam; [reflexivity|apply T_Halt,T_True]. Qed.
Lemma inspector_sub tv tc g : subst_cm tv tc g inspector = inspector.
Proof. unfold inspector; cbn [subst_cm subst_vl subst_vty]. now rewrite provider_sub. Qed.
Lemma payload_closed b tv tc g : subst_cm tv tc g (roundtrip (bit b)) = roundtrip (bit b).
Proof. destruct b; reflexivity. Qed.
Lemma inspector_unique S B : PL ∣ S ∣ [] ⊢c inspector : B -> B = interface.
Proof. unfold inspector. intro H. repeat match goal with H : _ ∣ _ ∣ _ ⊢c _ : _ |- _ => inversion H; clear H; subst end. reflexivity. Qed.

Inductive demand (b : bool) : cty -> cm -> Prop :=
| untouched : demand b interface (roundtrip (bit b))
| typed_at Y : plV Y = true -> demand b (TArr (TU (provider Y)) TObs) (TAppV (roundtrip (bit b)) Y)
| supplied Y f : plV Y = true -> demand b TObs (App (TAppV (roundtrip (bit b)) Y) f).
Lemma active_stage b Q m a c : active inspector (roundtrip (bit b)) Q m a c -> forall S B,
  PL ∣ S ∣ [] ⊢c m : B -> demand b B a.
Proof.
  induction 1; intros S T HT.
  - rewrite inspector_sub in HT. rewrite (inspector_unique _ _ HT), payload_closed. constructor.
  - inversion HT; subst. match goal with H : PL ∣ _ ∣ [] ⊢c m : _ |- _ => specialize (IHactive _ _ H) end.
    inversion IHactive; subst. now constructor.
  - inversion HT; subst. match goal with H : PL ∣ _ ∣ [] ⊢c m : _ |- _ => specialize (IHactive _ _ H) end.
    inversion IHactive; subst. rewrite inst_domain. now constructor.
  - inversion HT; subst. match goal with H : PL ∣ _ ∣ [] ⊢c m : _ |- _ => specialize (IHactive _ _ H) end.
    inversion IHactive.
Qed.

Lemma round_argument_typed b Y f : [] ⊢PLc App (TAppV (roundtrip (bit b)) Y) f : TObs ->
  [] ⊢PLv f : TU (provider Y).
Proof.
  intro H. inversion H; subst. match goal with Ht : _ ∣ _ ∣ _ ⊢c TAppV _ _ : _ |- _ => inversion Ht; subst end.
  match goal with Ht : _ ∣ _ ∣ _ ⊢c roundtrip _ : _ |- _ => unfold roundtrip in Ht end.
  match goal with Ht : _ ∣ _ ∣ _ ⊢c TLamV _ : _ |- _ => inversion Ht; subst end.
  match goal with Ht : _ ∣ _ ∣ _ ⊢c Lam _ _ : _ |- _ => inversion Ht; subst end.
  match goal with E : vinst _ _ = _ |- _ => unfold vinst in E; cbn [subst_vty subst_cty] in E; rewrite provider_sub in E; injection E as Eq _; subst; assumption end.
Qed.
Lemma expose_round b Y f : ⟨[] ∣ App (TAppV (roundtrip (bit b)) Y) f⟩ ↦* ⟨[] ∣ local_call b Y f⟩.
Proof.
  eapply St_step; [apply S_App,S_BetaV|]. eapply St_step; [apply S_Beta|].
  destruct b; cbn; unfold local_call,consume_fields,ask,bind,bit,vsubst1,tsubstV; cbn; asimpl; unfold dict,converter,FTy; cbn.
  all: replace (subst_vty var_vty (funcomp var_cty shift) Y) with (ren_vty id shift Y) by (apply rinst_inst_vty; reflexivity); constructor.
Qed.

Lemma active_no_halt b Q m a c v :
  active inspector (roundtrip (bit b)) Q m a c ->
  [] ⊢PLc m : TObs -> [] ⊢PLc a : TObs -> ~ halts a v.
Proof.
  intros H Hm Ha Hv. pose proof (active_stage _ _ _ _ _ H _ _ Hm) as Hd.
  inversion Hd; subst. eapply no_source_roundtrip; [eassumption|eapply round_argument_typed; eassumption|].
  eapply halts_suffix; [apply expose_round|exact Hv].
Qed.

Lemma pure_heap S m S' m' : step S m S' m' -> forall Γ B, PL ∣ S ∣ Γ ⊢c m : B -> S' = S.
Proof.
  induction 1; intros Γ T Ht; try reflexivity; inversion Ht; subst; eauto; discriminate.
Qed.

Lemma terminal_agreement b Q m a c :
  markC inspector (roundtrip (bit b)) Q m a c ->
  [] ⊢PLc m : TObs -> terminal m -> a = c.
Proof.
  intros H Hm Ht. destruct (terminal_obs _ _ _ Hm Ht) as [(v & ->)| ->].
  - inversion Hm; subst. match goal with Hv : _ ∣ _ ∣ [] ⊢v v : TBool |- _ =>
      destruct (canon_bool _ _ _ Hv) as [-> | ->] end;
    inversion H; subst; try discriminate;
    match goal with Hv : markV _ _ _ _ _ _ |- _ => inversion Hv; reflexivity end.
  - inversion H; subst; congruence.
Qed.

Lemma left_halt b Q S a J z : ⟨S ∣ a⟩ ↦* ⟨J ∣ z⟩ ->
  forall m c v, S = [] -> z = Halt v ->
  markC inspector (roundtrip (bit b)) Q m a c ->
  [] ⊢PLc m : TObs -> [] ⊢PLc a : TObs -> halts c v.
Proof.
  induction 1 as [S a | S a S1 a1 S2 a2 Hstep Hrun IH];
    intros m c v -> Hend Hmark Hm Ha;
    destruct (progress _ _ _ _ Hm) as [Ht | (Sc & m1 & Hctl)].
  - rewrite <- (terminal_agreement _ _ _ _ _ Hmark Hm Ht), Hend. exists []; constructor.
  - destruct (control_step _ _ _ _ _ _ _ Hctl _ _ Hmark) as [Hact | (a1 & c1 & Hl & _)].
    + exfalso. eapply active_no_halt; [exact Hact|exact Hm|exact Ha|]. exists []; rewrite Hend; constructor.
    + subst a; inversion Hl.
  - rewrite <- (terminal_agreement _ _ _ _ _ Hmark Hm Ht). exists S2; rewrite <- Hend. econstructor; eassumption.
  - destruct (control_step _ _ _ _ _ _ _ Hctl _ _ Hmark) as [Hact | (a' & c1 & Hl & Hr & Hmark1)].
    + exfalso. eapply active_no_halt; [exact Hact|exact Hm|exact Ha|].
      exists S2; rewrite <- Hend. econstructor; eassumption.
    + destruct (step_det _ _ _ _ Hstep _ _ Hl) as [<- <-].
      pose proof (pure_heap _ _ _ _ Hstep _ _ Ha) as E. subst S1.
      destruct (IH _ _ _ eq_refl Hend Hmark1 (preservation _ _ _ _ _ Hctl _ _ Hm)
                   (preservation _ _ _ _ _ Hstep _ _ Ha)) as [K Hk].
      exists K; econstructor; eassumption.
Qed.

Lemma round_typed b : [] ⊢PLc roundtrip (bit b) : interface.
Proof. destruct b; [apply roundtrip_typed_true|apply roundtrip_typed_false]. Qed.

Lemma halt_in_context C b Q v : ctx_typed PL C [] interface ->
  halts (cplug C (roundtrip (bit b))) v -> halts (cplug C Q) v.
Proof.
  intros HC (K & Hrun). eapply left_halt; [exact Hrun|reflexivity|reflexivity|apply (proj1 (mark_context _ _ _))| |].
  - exact (proj1 (plug_typed _ _ _ _ inspector_typed) _ _ _ HC).
  - exact (proj1 (plug_typed _ _ _ _ (round_typed b)) _ _ _ HC).
Qed.

Theorem source_contextual : [] ⊢PL roundtrip VTru ≅ roundtrip VFls : interface.
Proof.
  split; [apply roundtrip_typed_true|]. split; [apply roundtrip_typed_false|].
  intros C HC. split.
  - intro v; split; [apply (halt_in_context C true)|apply (halt_in_context C false)]; assumption.
  - apply error_in_context. reflexivity.
Qed.

Theorem not_fully_abstract :
  ([] ⊢PL roundtrip VTru ≅ roundtrip VFls : interface) /\
  ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof. split; [exact source_contextual|exact separates_roundtrips]. Qed.
Print Assumptions not_fully_abstract.
