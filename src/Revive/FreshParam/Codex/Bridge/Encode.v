(* State and the entire elimination stack are arguments of each suspended
   computation. This gives a uniform supply operation even at an abstract
   computation type. The output language is exactly Realizers.uc. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OpSem Fundamental PLRules.
From Revive.FreshParam.Codex.Bridge Require Export Names.
Import ListNotations.

Definition env := nat -> uv.
Definition up v := ren_uv shift v.
Definition raise (ρ : env) : env := fun i => up (ρ i).
Definition up2 v := up (up v).
Definition raise2 ρ := raise (raise ρ).

Record code := Code { proc : env -> uc; run : env -> uv -> uv -> uc }.
Definition call p k s := UApp (UApp p k) s.
Definition program (p : env -> uc) : code :=
  Code p (fun ρ k s => call (p ρ) k s).
Definition machine (f : env -> uv -> uv -> uc) : code :=
  Code (fun ρ => ULam (ULam (f (raise2 ρ) (var_uv 1) (var_uv 0)))) f.
Definition delay m := UForce (UThunk m).
Definition frame v k := UPair v k.
Definition dummy := UFls.

Fixpoint encV (V : vl) : env -> uv :=
  match V with
  | var_vl i => fun ρ => ρ i
  | VTru => fun _ => UTru
  | VFls => fun _ => UFls
  | VPair v w => fun ρ => UPair (encV v ρ) (encV w ρ)
  | VThunk m => fun ρ => UThunk (proc (encC m) ρ)
  | VInj x v => fun ρ => UPair (encV x ρ) (encV v ρ)
  | VName i => fun _ => number i
  end
with encC (M : cm) : code :=
  match M with
  | Force v => program (fun ρ => UForce (encV v ρ))
  | Lam _ m => machine (fun ρ k s =>
      URecProd k (run (encC m) (scons (var_uv 1) (raise2 ρ)) (var_uv 0) (up2 s)))
  | App m v => machine (fun ρ k s => run (encC m) ρ (frame (encV v ρ) k) s)
  | TLamV m | TLamC m => machine (fun ρ k s =>
      URecProd k (run (encC m) (raise2 ρ) (var_uv 0) (up2 s)))
  | TAppV m _ | TAppC m _ => machine (fun ρ k s => run (encC m) ρ (frame dummy k) s)
  | RecB v m n => machine (fun ρ k s =>
      URecB (encV v ρ) (run (encC m) ρ k s) (run (encC n) ρ k s))
  | RecProd v m => machine (fun ρ k s =>
      URecProd (encV v ρ) (run (encC m)
        (scons (var_uv 0) (scons (var_uv 1) (raise2 ρ))) (up2 k) (up2 s)))
  | Halt v => machine (fun ρ _ _ => UHalt (encV v ρ))
  | Err => machine (fun _ _ _ => UErr)
  | Fix _ m => program (fun ρ => UFix (proc (encC m) (scons (var_uv 0) (raise ρ))))
  | New _ m => machine (fun ρ k s =>
      delay (run (encC m) (scons s ρ) k (successor s)))
  | RecOSum x v m n => machine (fun ρ k s =>
      URecProd (encV v ρ) (branch (up2 (encV x ρ)) (var_uv 1)
        (run (encC m) (scons (var_uv 0) (raise2 ρ)) (up2 k) (up2 s))
        (run (encC n) (raise2 ρ) (up2 k) (up2 s))))
  end.

Definition start (M : cm) : uc := run (encC M) var_uv dummy (number 0).

Lemma sub_up σ v : subst_uv (up_uv_uv σ) (up v) = up (subst_uv σ v).
Proof. unfold up. rewrite renSubst_uv, substRen_uv. apply ext_uv. reflexivity. Qed.
Lemma sub_up2 σ v : subst_uv (up_uv_uv (up_uv_uv σ)) (up2 v) = up2 (subst_uv σ v).
Proof. unfold up2. rewrite !sub_up. reflexivity. Qed.
Definition maps (σ : env) (ρ η : env) := forall x, subst_uv σ (ρ x) = η x.
Lemma maps_raise σ ρ η : maps σ ρ η -> maps (up_uv_uv σ) (raise ρ) (raise η).
Proof. intros H x. unfold raise. rewrite sub_up,H. reflexivity. Qed.
Lemma maps_cons σ ρ η a b : maps σ ρ η -> subst_uv σ a = b ->
  maps σ (scons a ρ) (scons b η).
Proof. intros H Ha [|x]; [exact Ha|apply H]. Qed.

Definition natV (f : env -> uv) :=
  forall σ ρ η, maps σ ρ η -> subst_uv σ (f ρ) = f η.
Definition natP (f : env -> uc) :=
  forall σ ρ η, maps σ ρ η -> subst_uc σ (f ρ) = f η.
Definition natR (f : env -> uv -> uv -> uc) :=
  forall σ ρ η, maps σ ρ η -> forall k s,
    subst_uc σ (f ρ k s) = f η (subst_uv σ k) (subst_uv σ s).
Definition natC c := natP (proc c) /\ natR (run c).

Lemma machine_nat f : natR f -> natC (machine f).
Proof.
  intros H. split; [|exact H]. intros σ ρ η Hmap. cbn [machine proc subst_uc]. f_equal. f_equal.
  apply H. apply maps_raise, maps_raise, Hmap.
Qed.
Lemma program_nat p : natP p -> natC (program p).
Proof. intros H. split; [exact H|]. intros σ ρ η Hmap k s. unfold program,run,call. cbn [subst_uc]. rewrite (H σ ρ η Hmap). reflexivity. Qed.

Ltac map_context :=
  first [assumption | apply maps_cons; [map_context|reflexivity] | apply maps_raise; map_context].

Theorem natural :
  (forall V, natV (encV V)) /\ (forall M, natC (encC M)).
Proof.
  apply vl_cm_ind; cbn [encV encC]; intros; try apply machine_nat; try apply program_nat;
    intros σ ρ η Hmap; try (intros k s);
    repeat match goal with X : natC _ |- _ => destruct X as [? ?] end;
    cbn [subst_uv subst_uc frame successor dummy delay]; try reflexivity.
  - apply Hmap.
  - f_equal; [apply H|apply H0]; assumption.
  - f_equal. eauto.
  - f_equal; [apply H|apply H0]; assumption.
  - apply num_subst.
  - f_equal. apply H; assumption.
  - f_equal. match goal with H : natR _ |- _ => rewrite (H _ _ (scons (var_uv 1) (raise2 η))); [rewrite sub_up2; reflexivity|map_context] end.
  - match goal with H : natR _ |- _ => rewrite (H _ _ η Hmap) end.
    cbn [frame subst_uv]. match goal with H : natV _ |- _ => rewrite (H _ _ _ Hmap) end. reflexivity.
  - f_equal. match goal with H : natR _ |- _ => rewrite (H _ _ (raise2 η)); [rewrite sub_up2; reflexivity|map_context] end.
  - match goal with H : natR _ |- _ => rewrite (H _ _ η Hmap) end. reflexivity.
  - f_equal. match goal with H : natR _ |- _ => rewrite (H _ _ (raise2 η)); [rewrite sub_up2; reflexivity|map_context] end.
  - match goal with H : natR _ |- _ => rewrite (H _ _ η Hmap) end. reflexivity.
  - f_equal; eauto.
  - f_equal; [eauto|]. match goal with H : natR _ |- _ => rewrite (H _ _ (scons (var_uv 0) (scons (var_uv 1) (raise2 η)))); [rewrite !sub_up2; reflexivity|map_context] end.
  - f_equal; eauto.
  - f_equal. match goal with H : natP _ |- _ => apply H; map_context end.
  - f_equal. f_equal. match goal with H : natR _ |- _ => rewrite (H _ _ (scons (subst_uv σ s) η)); [reflexivity|map_context] end.
  - f_equal; [eauto|]. rewrite branch_subst, !sub_up2.
    repeat match goal with H : natV _ |- _ => rewrite (H _ _ _ Hmap) end. f_equal.
    + match goal with H : natR _ |- _ => rewrite (H _ _ (scons (var_uv 0) (raise2 η))); [rewrite !sub_up2; reflexivity|map_context] end.
    + match goal with H : natR _ |- _ => rewrite (H _ _ (raise2 η)); [rewrite !sub_up2; reflexivity|map_context] end.
Qed.

Definition agrees ξ (ρ η : env) := forall i, ρ i = η (ξ i).
Lemma agrees_raise ξ ρ η : agrees ξ ρ η -> agrees ξ (raise ρ) (raise η).
Proof. intros H i. unfold raise. rewrite H. reflexivity. Qed.
Lemma agrees_cons ξ ρ η a :
  agrees ξ ρ η -> agrees (up_ren ξ) (scons a ρ) (scons a η).
Proof. intros H [|i]; [reflexivity|apply H]. Qed.
Definition renV ξ (f g : env -> uv) :=
  forall ρ η, agrees ξ ρ η -> f ρ = g η.
Definition renP ξ (f g : env -> uc) :=
  forall ρ η, agrees ξ ρ η -> f ρ = g η.
Definition renR ξ (f g : env -> uv -> uv -> uc) :=
  forall ρ η, agrees ξ ρ η -> forall k s, f ρ k s = g η k s.
Definition renC ξ a b := renP ξ (proc a) (proc b) /\ renR ξ (run a) (run b).

Lemma machine_ren ξ f g : renR ξ f g -> renC ξ (machine f) (machine g).
Proof.
  intros H. split; [|exact H]. intros ρ η Hr. cbn. f_equal. f_equal.
  apply H, agrees_raise, agrees_raise, Hr.
Qed.
Lemma program_ren ξ f g : renP ξ f g -> renC ξ (program f) (program g).
Proof.
  intros H. split; [exact H|]. intros ρ η Hr k s. unfold program,run,call. rewrite (H ρ η Hr). reflexivity.
Qed.

Ltac rcontext :=
  first [assumption | apply agrees_cons; rcontext | apply agrees_raise; rcontext].
Ltac rterm :=
  first [reflexivity | match goal with H : agrees _ _ _ |- _ => apply H end |
    match goal with IH : forall a b c, renV _ _ _ |- _ => eapply IH; rcontext end |
    match goal with IH : forall a b c, renC _ _ _ |- _ => eapply (proj1 (IH _ _ _)); rcontext end |
    match goal with IH : forall a b c, renC _ _ _ |- _ => eapply (proj2 (IH _ _ _)); rcontext end |
    progress f_equal; rterm].

Theorem source_ren :
  (forall v ξv ξc ξx, renV ξx (encV v) (encV (ren_vl ξv ξc ξx v))) /\
  (forall m ξv ξc ξx, renC ξx (encC m) (encC (ren_cm ξv ξc ξx m))).
Proof.
  apply vl_cm_ind; intros; cbn [ren_vl ren_cm encV encC];
    try apply machine_ren; try apply program_ren; intros ρ η Hmap; try (intros k s); try rterm.
  rewrite (H0 ξv ξc ξx ρ η Hmap). apply (proj2 (H _ _ _)); exact Hmap.
Qed.

(* A simultaneous program substitution is represented by the values obtained
   by interpreting its images in the environment of the resulting term. *)
Definition realizes (θ : nat -> vl) (ρ η : env) := forall i, ρ i = encV (θ i) η.
Lemma realizes_raise θ ρ η : realizes θ ρ η -> realizes θ (raise ρ) (raise η).
Proof.
  intros H i. unfold raise at 1. rewrite H.
  transitivity (subst_uv (fun x => var_uv (shift x)) (encV (θ i) η)).
  { apply rinstInst'_uv. }
  apply (proj1 natural). intros n. unfold raise,up. symmetry. apply rinstInst'_uv.
Qed.
Lemma realizes_cons θ ρ η a : realizes θ ρ η ->
  realizes (up_vl_vl θ) (scons a ρ) (scons a η).
Proof.
  intros H [|i]; [reflexivity|]. change (ρ i = encV (ren_vl id id shift (θ i)) (scons a η)).
  rewrite H. apply (proj1 source_ren). intros n. reflexivity.
Qed.
Lemma realizes_typesV θ ρ η : realizes θ ρ η -> realizes (up_vty_vl θ) ρ η.
Proof. intros H i. rewrite H. apply (proj1 source_ren). intros n. reflexivity. Qed.
Lemma realizes_typesC θ ρ η : realizes θ ρ η -> realizes (up_cty_vl θ) ρ η.
Proof. intros H i. rewrite H. apply (proj1 source_ren). intros n. reflexivity. Qed.

Definition subV θ (f g : env -> uv) :=
  forall ρ η, realizes θ ρ η -> f ρ = g η.
Definition subP θ (f g : env -> uc) :=
  forall ρ η, realizes θ ρ η -> f ρ = g η.
Definition subR θ (f g : env -> uv -> uv -> uc) :=
  forall ρ η, realizes θ ρ η -> forall k s, f ρ k s = g η k s.
Definition subC θ a b := subP θ (proc a) (proc b) /\ subR θ (run a) (run b).

Lemma machine_sub θ f g : subR θ f g -> subC θ (machine f) (machine g).
Proof.
  intros H. split; [|exact H]. intros ρ η Hr. cbn. f_equal. f_equal.
  apply H, realizes_raise, realizes_raise, Hr.
Qed.
Lemma program_sub θ f g : subP θ f g -> subC θ (program f) (program g).
Proof.
  intros H. split; [exact H|]. intros ρ η Hr k s. unfold program,run,call. rewrite (H ρ η Hr). reflexivity.
Qed.

Ltac scontext :=
  first [assumption | apply realizes_cons; scontext | apply realizes_typesV; scontext |
         apply realizes_typesC; scontext | apply realizes_raise; scontext].
Ltac sterm :=
  first [reflexivity | match goal with H : realizes _ _ _ |- _ => apply H end |
    match goal with IH : forall a b c, subV _ _ _ |- _ => eapply IH; scontext end |
    match goal with IH : forall a b c, subC _ _ _ |- _ => eapply (proj1 (IH _ _ _)); scontext end |
    match goal with IH : forall a b c, subC _ _ _ |- _ => eapply (proj2 (IH _ _ _)); scontext end |
    progress f_equal; sterm].

Theorem source_sub :
  (forall v τv τc θ, subV θ (encV v) (encV (subst_vl τv τc θ v))) /\
  (forall m τv τc θ, subC θ (encC m) (encC (subst_cm τv τc θ m))).
Proof.
  apply vl_cm_ind; intros; cbn [subst_vl subst_cm encV encC];
    try apply machine_sub; try apply program_sub; intros ρ η Hmap; try (intros k s); try sterm.
  rewrite (H0 τv τc θ ρ η Hmap). apply (proj2 (H _ _ _)); exact Hmap.
Qed.

Print Assumptions source_sub.
