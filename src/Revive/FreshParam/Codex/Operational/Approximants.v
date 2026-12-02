(* Finite unfolding of a target fixpoint. The force/thunk on a positive
   approximant takes exactly the step that unfolds the corresponding fix,
   so matching a finite run uses its ordinary reduction length as budget. *)
From Stdlib Require Import List Lia Arith.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv PLRules.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Definition loop B := Fix B (Force (var_vl 0)).
Fixpoint approximate n B M :=
  match n with
  | 0 => loop B
  | S n => Force (VThunk (vsubst1 M (VThunk (approximate n B M))))
  end.

Lemma subst_approx n B M tv tc γ :
  subst_cm tv tc γ (approximate n B M) =
    approximate n (subst_cty tv tc B) (subst_cm (up_vl_vty tv) (up_vl_cty tc) (up_vl_vl γ) M).
Proof.
  induction n; [reflexivity|]. cbn [approximate subst_cm subst_vl].
  rewrite sub_beta. cbn [subst_vl]. rewrite IHn. reflexivity.
Qed.

Lemma ren_beta tv tc γ M v : ren_cm tv tc γ (vsubst1 M v) =
  vsubst1 (ren_cm tv tc (up_ren γ) M) (ren_vl tv tc γ v).
Proof.
  unfold vsubst1. rewrite substRen_cm, renSubst_cm. apply ext_cm; try (intros n; reflexivity).
  intros [|n]; reflexivity.
Qed.

Lemma ren_approx n B M tv tc γ : ren_cm tv tc γ (approximate n B M) =
  approximate n (ren_cty tv tc B) (ren_cm tv tc (up_ren γ) M).
Proof.
  induction n; [reflexivity|]. cbn [approximate ren_cm ren_vl].
  rewrite ren_beta. cbn [ren_vl]. rewrite IHn. reflexivity.
Qed.

Inductive val_ap (b : nat) : vl -> vl -> Prop :=
| A_var x : val_ap b (var_vl x) (var_vl x)
| A_true : val_ap b VTru VTru
| A_false : val_ap b VFls VFls
| A_name n : val_ap b (VName n) (VName n)
| A_pair u u' v v' : val_ap b u u' -> val_ap b v v' -> val_ap b (VPair u v) (VPair u' v')
| A_inj u u' v v' : val_ap b u u' -> val_ap b v v' -> val_ap b (VInj u v) (VInj u' v')
| A_thunk m m' : comp_ap b m m' -> val_ap b (VThunk m) (VThunk m')
with comp_ap (b : nat) : cm -> cm -> Prop :=
| A_force v v' : val_ap b v v' -> comp_ap b (Force v) (Force v')
| A_lam a m m' : comp_ap b m m' -> comp_ap b (Lam a m) (Lam a m')
| A_app m m' v v' : comp_ap b m m' -> val_ap b v v' -> comp_ap b (App m v) (App m' v')
| A_tlamV m m' : comp_ap b m m' -> comp_ap b (TLamV m) (TLamV m')
| A_tappV m m' a : comp_ap b m m' -> comp_ap b (TAppV m a) (TAppV m' a)
| A_tlamC m m' : comp_ap b m m' -> comp_ap b (TLamC m) (TLamC m')
| A_tappC m m' a : comp_ap b m m' -> comp_ap b (TAppC m a) (TAppC m' a)
| A_recB v v' m m' n n' : val_ap b v v' -> comp_ap b m m' -> comp_ap b n n' ->
  comp_ap b (RecB v m n) (RecB v' m' n')
| A_recP v v' m m' : val_ap b v v' -> comp_ap b m m' -> comp_ap b (RecProd v m) (RecProd v' m')
| A_halt v v' : val_ap b v v' -> comp_ap b (Halt v) (Halt v')
| A_err : comp_ap b Err Err
| A_fix B m m' : comp_ap b m m' -> comp_ap b (Fix B m) (Fix B m')
| A_new A m m' : comp_ap b m m' -> comp_ap b (New A m) (New A m')
| A_match u u' v v' m m' n n' : val_ap b u u' -> val_ap b v v' -> comp_ap b m m' -> comp_ap b n n' ->
  comp_ap b (RecOSum u v m n) (RecOSum u' v' m' n')
| A_approx B n m m' : b <= n -> comp_ap b m m' -> comp_ap b (Fix B m) (approximate n B m')
| A_bot m C B : b=0 -> comp_ap b (Fix C m) (loop B)
| A_pause m C B : b=0 -> comp_ap b (Fix C m) (Force (VThunk (loop B))).

Scheme val_ap_ind' := Induction for val_ap Sort Prop
  with comp_ap_ind' := Induction for comp_ap Sort Prop.
Combined Scheme ap_ind from val_ap_ind', comp_ap_ind'.

Lemma ap_refl b : (forall v, val_ap b v v) /\ (forall m, comp_ap b m m).
Proof. apply vl_cm_ind; intros; constructor; assumption. Qed.

Lemma ap_mono b :
  (forall v w, val_ap b v w -> forall a, a<=b -> val_ap a v w) /\
  (forall m n, comp_ap b m n -> forall a, a<=b -> comp_ap a m n).
Proof. apply ap_ind; intros; econstructor; eauto; lia. Qed.

Lemma ap_ren b :
  (forall v w, val_ap b v w -> forall tv tc γ, val_ap b (ren_vl tv tc γ v) (ren_vl tv tc γ w)) /\
  (forall m n, comp_ap b m n -> forall tv tc γ, comp_ap b (ren_cm tv tc γ m) (ren_cm tv tc γ n)).
Proof.
  apply ap_ind; intros; cbn [ren_vl ren_cm]; rewrite ?ren_approx;
    try solve [econstructor; eauto].
  all: first [apply A_bot|apply A_pause]; assumption.
Qed.

Definition related_sub b (γ δ : nat -> vl) := forall x, val_ap b (γ x) (δ x).
Lemma up_val b γ δ : related_sub b γ δ -> related_sub b (up_vl_vl γ) (up_vl_vl δ).
Proof. intros H [|x]; [constructor|]. apply (proj1 (ap_ren b)), H. Qed.
Lemma up_typeV b γ δ : related_sub b γ δ -> related_sub b (up_vty_vl γ) (up_vty_vl δ).
Proof. intros H x. apply (proj1 (ap_ren b)), H. Qed.
Lemma up_typeC b γ δ : related_sub b γ δ -> related_sub b (up_cty_vl γ) (up_cty_vl δ).
Proof. intros H x. apply (proj1 (ap_ren b)), H. Qed.

Lemma ap_sub b :
  (forall v w, val_ap b v w -> forall tv tc γ δ, related_sub b γ δ ->
     val_ap b (subst_vl tv tc γ v) (subst_vl tv tc δ w)) /\
  (forall m n, comp_ap b m n -> forall tv tc γ δ, related_sub b γ δ ->
     comp_ap b (subst_cm tv tc γ m) (subst_cm tv tc δ n)).
Proof.
  apply ap_ind; intros; cbn [subst_vl subst_cm]; rewrite ?subst_approx;
    try solve [apply H | econstructor; eauto 8 using up_val,up_typeV,up_typeC].
  all: first [apply A_bot|apply A_pause]; assumption.
Qed.
Lemma ap_beta b m m' v v' : comp_ap b m m' -> val_ap b v v' ->
  comp_ap b (vsubst1 m v) (vsubst1 m' v').
Proof.
  intros M V. apply (proj2 (ap_sub b) _ _ M). intros [|n]; [exact V|constructor].
Qed.
Lemma ap_beta2 b m m' v v' w w' : comp_ap b m m' -> val_ap b v v' -> val_ap b w w' ->
  comp_ap b (vsubst2 m v w) (vsubst2 m' v' w').
Proof.
  intros M V W. apply (proj2 (ap_sub b) _ _ M). intros [|[|n]]; [exact W|exact V|constructor].
Qed.
Lemma ap_betaV b m m' A : comp_ap b m m' -> comp_ap b (tsubstV m A) (tsubstV m' A).
Proof. intros M. apply (proj2 (ap_sub b) _ _ M). intro x; constructor. Qed.
Lemma ap_betaC b m m' B : comp_ap b m m' -> comp_ap b (tsubstC m B) (tsubstC m' B).
Proof. intros M. apply (proj2 (ap_sub b) _ _ M). intro x; constructor. Qed.

Ltac peel_forward :=
  repeat match goal with
  | H : val_ap _ (VThunk _) _ |- _ => inversion H; subst; clear H
  | H : val_ap _ (VPair _ _) _ |- _ => inversion H; subst; clear H
  | H : val_ap _ (VInj _ _) _ |- _ => inversion H; subst; clear H
  | H : val_ap _ (VName _) _ |- _ => inversion H; subst; clear H
  | H : val_ap _ VTru _ |- _ => inversion H; subst; clear H
  | H : val_ap _ VFls _ |- _ => inversion H; subst; clear H
  | H : comp_ap (S _) (Lam _ _) _ |- _ => inversion H; subst; clear H; try discriminate
  | H : comp_ap (S _) (TLamV _) _ |- _ => inversion H; subst; clear H; try discriminate
  | H : comp_ap (S _) (TLamC _) _ |- _ => inversion H; subst; clear H; try discriminate
  | H : comp_ap (S _) Err _ |- _ => inversion H; subst; clear H; try discriminate
  end.
Ltac lower := first [eapply (proj1 (ap_mono _)); [eassumption|lia] |
                     eapply (proj2 (ap_mono _)); [eassumption|lia]].

Lemma match_step_fwd s m h n : step s m h n -> forall b m', comp_ap (S b) m m' ->
  exists n', step s m' h n' /\ comp_ap b n n'.
Proof.
  induction 1; intros budget other Rel; inversion Rel; subst; try discriminate; peel_forward.
  all: try solve [eexists; split; [constructor; eauto|lower]].
  all: try solve [eexists; split; [constructor; eauto|apply ap_beta; [lower|lower || constructor]]].
  all: try solve [eexists; split; [constructor|apply ap_betaV; lower]].
  all: try solve [eexists; split; [constructor|apply ap_betaC; lower]].
  all: try solve [eexists; split; [constructor|apply ap_beta2; lower]].
  all: try solve [eexists; split; [constructor|constructor]].
  all: try solve [eexists; split; [apply S_Fix|]; apply ap_beta; [lower|]; do 2 constructor; lower].
  all: try solve [destruct n as [|n]; [lia|]; eexists; split; [apply S_Force|];
    apply ap_beta; [lower|]; constructor; apply A_approx; [lia|lower]].
  all: try match goal with H : comp_ap (S ?k) ?m ?q,
               IH : forall b m', comp_ap (S b) ?m m' -> exists _, _ |- _ =>
    destruct (IH k q H) as (n' & S & R); eexists; split;
      [constructor; exact S|constructor; first [exact R|lower]] end.
Qed.

Ltac discard_bad_shape :=
  try discriminate;
  repeat match goal with
  | H : approximate ?n _ _ = _ |- _ => destruct n; discriminate
  | H : _ = approximate ?n _ _ |- _ => destruct n; discriminate
  end.
Ltac peel_reverse :=
  repeat match goal with
  | H : val_ap _ _ (VThunk _) |- _ => inversion H; subst; clear H
  | H : val_ap _ _ (VPair _ _) |- _ => inversion H; subst; clear H
  | H : val_ap _ _ (VInj _ _) |- _ => inversion H; subst; clear H
  | H : val_ap _ _ (VName _) |- _ => inversion H; subst; clear H
  | H : val_ap _ _ VTru |- _ => inversion H; subst; clear H
  | H : val_ap _ _ VFls |- _ => inversion H; subst; clear H
  | H : comp_ap _ _ (Lam _ _) |- _ => inversion H; subst; clear H; discard_bad_shape
  | H : comp_ap _ _ (TLamV _) |- _ => inversion H; subst; clear H; discard_bad_shape
  | H : comp_ap _ _ (TLamC _) |- _ => inversion H; subst; clear H; discard_bad_shape
  | H : comp_ap _ _ Err |- _ => inversion H; subst; clear H; discard_bad_shape
  end.

Definition weak_step s m h n := step s m h n \/ (s=h /\ m=n).

Lemma match_step_bwd m m' : comp_ap 0 m m' -> forall s h n', step s m' h n' ->
  exists n, weak_step s m h n /\ comp_ap 0 n n'.
Proof.
  intros R. induction R; intros heap heap' out E;
    try match goal with E : step _ (approximate ?n _ _) _ _ |- _ => destruct n; cbn [approximate] in E end;
    inversion E; subst; peel_reverse.
  all: try solve [eexists; split; [left; constructor; eauto|assumption || constructor]].
  all: try solve [eexists; split; [left; constructor; eauto|apply ap_beta; [assumption|assumption || constructor]]].
  all: try solve [eexists; split; [left; constructor|apply ap_beta2; assumption]].
  all: try solve [eexists; split; [left; constructor|apply ap_betaV; assumption]].
  all: try solve [eexists; split; [left; constructor|apply ap_betaC; assumption]].
  all: try solve [eexists; split; [left; constructor|apply ap_beta; [assumption|do 2 constructor; assumption]]].
  all: try solve [eexists; split; [left; apply S_Fix|apply ap_beta; [assumption|constructor; apply A_approx; [lia|assumption]]]].
  all: try solve [eexists; split; [right; split; reflexivity|apply A_bot; reflexivity]].
  all: try solve [eexists; split; [right; split; reflexivity|apply A_pause; reflexivity]].
  all: match goal with IH : forall _ _ _, step _ ?m _ _ -> _,
                       E : step ?s ?m ?h ?n |- _ =>
    destruct (IH s h n E) as (p & [F|[-> ->]] & Ap);
    [eexists; split; [left; constructor; exact F|constructor; assumption] |
     eexists; split; [right; split; reflexivity|constructor; assumption]] end.
Qed.

Lemma match_path_fwd length s m h o : path length s m h o -> forall m',
  comp_ap length m m' -> exists o', steps s m' h o' /\ comp_ap 0 o o'.
Proof.
  induction 1; intros m' A.
  - exists m'. split; [constructor|exact A].
  - destruct (match_step_fwd _ _ _ _ H _ _ A) as (p & S & P).
    destruct (IHpath _ P) as (r & T & O). exists r. split; [econstructor; eassumption|exact O].
Qed.
Lemma match_path_bwd s m' h o' : steps s m' h o' -> forall m,
  comp_ap 0 m m' -> exists o, steps s m h o /\ comp_ap 0 o o'.
Proof.
  induction 1; intros m A.
  - exists m. split; [constructor|exact A].
  - destruct (match_step_bwd _ _ A _ _ _ H) as (p & [S|[-> ->]] & P).
    + destruct (IHsteps _ P) as (r & T & O). exists r. split; [econstructor; eassumption|exact O].
    + apply IHsteps, P.
Qed.

Inductive event := boolean (b : bool) | error.
Definition final o := match o with boolean true => Halt VTru | boolean false => Halt VFls | error => Err end.
Definition reached s m o := exists h, steps s m h (final o).
Lemma final_fwd o m : comp_ap 0 (final o) m -> m=final o.
Proof. destruct o as [[|]|]; cbn; intros H; inversion H; subst; peel_forward; reflexivity. Qed.
Lemma final_bwd o m : comp_ap 0 m (final o) -> m=final o.
Proof. destruct o as [[|]|]; cbn; intros H; inversion H; subst; discard_bad_shape; peel_reverse; reflexivity. Qed.

(* Syntactic tests may duplicate the recursive thunk as many times as
   their program demands. The evaluation derivation bounds the budget. *)
Definition compatible f := forall b m m', comp_ap b m m' -> comp_ap b (f m) (f m').
Definition limit s (ms : nat -> cm) m := forall f, compatible f -> forall o,
  reached s (f m) o <-> exists i, reached s (f (ms i)) o.

Theorem finite_fix s B body : limit s (fun n => approximate n B body) (Fix B body).
Proof.
  intros f F o; split.
  - intros [h E]. destruct (to_path _ _ _ _ E) as (length & run).
    destruct (match_path_fwd _ _ _ _ _ run (f (approximate length B body))
      (F _ _ _ (A_approx _ _ _ _ _ (Nat.le_refl _) (proj2 (ap_refl _) _)))) as (r & T & A).
    exists length,h. rewrite (final_fwd _ _ A) in T. exact T.
  - intros (n & h & E).
    destruct (match_path_bwd _ _ _ _ E (f (Fix B body))
      (F _ _ _ (A_approx _ _ _ _ _ (Nat.le_0_l _) (proj2 (ap_refl _) _)))) as (r & T & A).
    exists h. rewrite (final_bwd _ _ A) in T. exact T.
Qed.

Lemma composed f g : compatible f -> compatible g -> compatible (fun m => f (g m)).
Proof. intros F G b m n H. apply F,G,H. Qed.
Lemma map_limit s xs x f : compatible f -> limit s xs x -> limit s (fun i => f (xs i)) (f x).
Proof. intros F H g G o. exact (H (fun m => g (f m)) (composed g f G F) o). Qed.

Lemma subst_compatible M : compatible (fun m => vsubst1 M (VThunk m)).
Proof.
  intros b m n A. apply ap_beta; [apply ap_refl|constructor; exact A].
Qed.

Scheme cctx_ind_ap := Induction for cctx Sort Prop with vctx_ind_ap := Induction for vctx Sort Prop.
Combined Scheme ctx_ap_ind from cctx_ind_ap, vctx_ind_ap.

Lemma contexts_compatible :
  (forall C, compatible (cplug C)) /\ (forall C b m n, comp_ap b m n -> val_ap b (vplug C m) (vplug C n)).
Proof.
  apply ctx_ap_ind; unfold compatible; cbn; intros; first [assumption|constructor; first [solve [eauto]|apply ap_refl]].
Qed.

Definition chain_closed s (R : cm->cm->Prop) := forall xs ys x y,
  limit s xs x -> limit s ys y -> (forall i, R (xs i) (ys i)) -> R x y.
Definition observational s m n := forall C o, reached s (cplug C m) o <-> reached s (cplug C n) o.
Lemma equality_chain_closed s : chain_closed s (observational s).
Proof.
  intros xs ys x y L R E C o.
  rewrite (L _ (proj1 contexts_compatible C) o), (R _ (proj1 contexts_compatible C) o).
  split; intros [i H]; exists i; apply (E i C o), H.
Qed.
Theorem binary_composition s R f g : chain_closed s R -> compatible f -> compatible g ->
  chain_closed s (fun m n => R (f m) (g n)).
Proof.
  intros HR F G xs ys x y LX LY E.
  exact (HR _ _ _ _ (map_limit _ _ _ _ F LX) (map_limit _ _ _ _ G LY) E).
Qed.

(* In particular, this is the genuine finite approximation chain of two
   target fixpoints, with arbitrary programs on either thunk. *)
Corollary nonlinear_fix_test s bodyL bodyR B C K L :
  (forall n, observational s (vsubst1 K (VThunk (approximate n B bodyL)))
                              (vsubst1 L (VThunk (approximate n C bodyR)))) ->
  observational s (vsubst1 K (VThunk (Fix B bodyL))) (vsubst1 L (VThunk (Fix C bodyR))).
Proof.
  intros H. exact (binary_composition s _ _ _ (equality_chain_closed s)
    (subst_compatible K) (subst_compatible L) _ _ _ _ (finite_fix s B bodyL) (finite_fix s C bodyR) H).
Qed.
Print Assumptions finite_fix.
Print Assumptions nonlinear_fix_test.

Lemma approximate_typed n L s Γ B m :
  okC L B -> L ∣ s ∣ TU B::Γ ⊢c m : B -> L ∣ s ∣ Γ ⊢c approximate n B m : B.
Proof.
  intros HB HM. induction n.
  - apply T_Fix; [exact HB|apply T_Force,T_Var; reflexivity].
  - apply T_Force,T_Thunk. apply (typed_vsubst1 _ _ _ (TU B)); [exact HM|apply T_Thunk; exact IHn].
Qed.

Lemma halting_boolean M b : [] ∣ [] ⊢FPLc M : TObs -> halts M b -> b=VTru \/ b=VFls.
Proof.
  intros HM (s & S). pose proof (steps_typed _ _ _ _ _ S TObs HM) as T.
  inversion T; subst; eapply canon_bool; eassumption.
Qed.

Definition contextual_observations Γ B m n :=
  forall C, ctx_typed FPL C Γ B -> forall o, reached [] (cplug C m) o <-> reached [] (cplug C n) o.
Lemma contextual_observations_exact Γ B m n :
  [] ∣ Γ ⊢FPLc m : B -> [] ∣ Γ ⊢FPLc n : B ->
  contextual_observations Γ B m n <-> ctx_equiv FPL Γ m n B.
Proof.
  intros T U. split.
  - intros E. split; [exact T|split; [exact U|]]. intros C HC; split.
    + intros b. split; intros H.
      * destruct (halting_boolean _ _ (proj1 (plug_typed _ _ _ _ T) _ _ _ HC) H) as [->| ->];
          [apply (E C HC (boolean true))|apply (E C HC (boolean false))]; exact H.
      * destruct (halting_boolean _ _ (proj1 (plug_typed _ _ _ _ U) _ _ _ HC) H) as [->| ->];
          [apply (E C HC (boolean true))|apply (E C HC (boolean false))]; exact H.
    + exact (E C HC error).
  - intros [_ [_ E]] C HC o. destruct (E C HC) as [Hb He].
    destruct o as [[|]|]; [exact (Hb VTru)|exact (Hb VFls)|exact He].
Qed.

Lemma contextual_chain_closed Γ B : chain_closed [] (contextual_observations Γ B).
Proof.
  intros xs ys x y L R E C HC o.
  rewrite (L _ (proj1 contexts_compatible C) o), (R _ (proj1 contexts_compatible C) o).
  split; intros [i H]; exists i; apply (E i C HC o), H.
Qed.

(* These are the one-run and two-run Church observers used in the archival
   goodness audit. Both enter their argument before returning an observation. *)
Definition token := TCase TBool.
Definition check_same x y := RecOSum x (VInj y VTru) (Halt VTru) (Halt VFls).
Definition once m := bind token TObs (Force (VThunk m)) (check_same (var_vl 0) (var_vl 0)).
Definition twice m := bind token TObs (Force (VThunk m))
  (bind token TObs (Force (ren_vl id id shift (VThunk m))) (check_same (var_vl 1) (var_vl 0))).
Lemma once_compatible : compatible once.
Proof. intros b m n H. unfold once, bind. repeat constructor; first [assumption|apply ap_refl]. Qed.
Lemma twice_compatible : compatible twice.
Proof.
  intros b m n H. unfold twice, bind. cbn [ren_vl].
  repeat constructor; first [assumption|apply (proj2 (ap_ren b)),H|apply ap_refl].
Qed.

Definition audit_relation m n := contextual_observations [] TObs (once m) (twice n).
Theorem audit_relation_chain_closed : chain_closed [] audit_relation.
Proof. apply (binary_composition _ _ _ _ (contextual_chain_closed [] TObs) once_compatible twice_compatible). Qed.
Print Assumptions audit_relation_chain_closed.

From Revive.FreshParam.Codex.Logic Require Import GroundContext.
From Revive.FreshParam Require Import OblTests.

Lemma closed_cycle s p t :
  step s p s t -> step s t s p -> forall s0 m0 h n, steps s0 m0 h n ->
  s0=s -> (m0=p \/ m0=t) -> (n=p \/ n=t).
Proof.
  intros P T s0 m0 h n E. induction E; intros -> D; [exact D|].
  destruct D as [->| ->].
  - destruct (step_det _ _ _ _ H _ _ P) as [-> ->]. apply IHE; auto.
  - destruct (step_det _ _ _ _ H _ _ T) as [-> ->]. apply IHE; auto.
Qed.

Lemma bottom_probe s B k o :
  ~ ground_outcome s (App (TAppC (Force (VThunk (loop B))) TObs) k) o.
Proof.
  intros (h & E).
  set (p := App (TAppC (Force (VThunk (loop B))) TObs) k).
  set (t := App (TAppC (loop B) TObs) k).
  assert (P : step s p s t) by (apply S_App,S_AppC,S_Force).
  assert (T : step s t s p) by (apply S_App,S_AppC; exact (S_Fix s B (Force (var_vl 0)))).
  destruct (closed_cycle _ _ _ P T _ _ _ _ E eq_refl (or_introl eq_refl));
     destruct o; discriminate.
Qed.

Lemma loop_probe_typed :
  [] ∣ [] ⊢FPLc once (loop (FTy token)) : TObs /\ [] ∣ [] ⊢FPLc twice (loop (FTy token)) : TObs.
Proof.
  split; unfold once,twice,check_same,loop; cbn [ren_cm ren_vl]; repeat first
    [reflexivity | exact I | apply T_Bind | apply T_Force | apply T_Thunk | apply T_Fix
    | eapply (T_RecOSum _ _ _ _ _ _ _ TBool) | eapply (T_Inj _ _ _ _ _ TBool)
    | apply T_Var; reflexivity | apply T_Halt | apply T_True | apply T_False].
Qed.

Theorem audit_relation_bottom : audit_relation (loop (FTy token)) (loop (FTy token)).
Proof.
  destruct loop_probe_typed as [L R].
  apply (contextual_observations_exact _ _ _ _ L R), ground_context; [exact L|exact R|].
  intros tv tc g tv' tc' g' s o; split; intros E; exfalso;
    eapply bottom_probe; exact E.
Qed.
Print Assumptions audit_relation_bottom.
