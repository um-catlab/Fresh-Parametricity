(* Any choice of branch annotations has the same operational behavior once
   the single generator has been instantiated by its native implementation. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Erase.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Bridge Require Import Algebra AbstractAlgebra NativeAlgebra.
Import ListNotations.

Inductive valrel : vl -> vl -> Prop :=
| rv_var i : valrel (var_vl i) (var_vl i)
| rv_t : valrel VTru VTru
| rv_f : valrel VFls VFls
| rv_pair v x w y : valrel v x -> valrel w y -> valrel (VPair v w) (VPair x y)
| rv_thunk m n : cmrel m n -> valrel (VThunk m) (VThunk n)
| rv_inj s t v w : valrel s t -> valrel v w -> valrel (VInj s v) (pack t w)
| rv_name X n : valrel (VName n) (key X (VName n))
with cmrel : cm -> cm -> Prop :=
| rc_force v x : valrel v x -> cmrel (Force v) (Force x)
| rc_lam A A' m n : cmrel m n -> cmrel (Lam A m) (Lam A' n)
| rc_app m n v x : cmrel m n -> valrel v x -> cmrel (App m v) (App n x)
| rc_tv m n : cmrel m n -> cmrel (TLamV m) (TLamV n)
| rc_av m n A A' : cmrel m n -> cmrel (TAppV m A) (TAppV n A')
| rc_tc m n : cmrel m n -> cmrel (TLamC m) (TLamC n)
| rc_ac m n B B' : cmrel m n -> cmrel (TAppC m B) (TAppC n B')
| rc_b v w a b c d : valrel v w -> cmrel a b -> cmrel c d -> cmrel (RecB v a c) (RecB w b d)
| rc_pair v x m n : valrel v x -> cmrel m n -> cmrel (RecProd v m) (RecProd x n)
| rc_halt v x : valrel v x -> cmrel (Halt v) (Halt x)
| rc_err : cmrel Err Err
| rc_fix B B' m n : cmrel m n -> cmrel (Fix B m) (Fix B' n)
| rc_new A A' B m n : cmrel m n -> cmrel (New A m) (generate native A' B n)
| rc_case X B s t v w k m a n : valrel s t -> valrel v w -> cmrel k m -> cmrel a n ->
    cmrel (RecOSum s v k a) (dispatch X B t w m n).
Scheme rv_ind := Induction for valrel Sort Prop with rc_ind := Induction for cmrel Sort Prop.
Combined Scheme both_ind from rv_ind,rc_ind.

Lemma related_ren :
 (forall v w, valrel v w -> forall a b a' b' g, valrel (ren_vl a b g v) (ren_vl a' b' g w)) /\
 (forall m n, cmrel m n -> forall a b a' b' g, cmrel (ren_cm a b g m) (ren_cm a' b' g n)).
Proof.
 apply both_ind; intros; cbn [ren_cm ren_vl]; rewrite ?pack_ren,?generate_ren,?native_ren,?dispatch_ren,?key_named_ren;
 constructor;auto.
Qed.
Definition vsub (g h : nat -> vl) := forall i, valrel (g i) (h i).
Lemma vsub_term g h : vsub g h -> vsub (up_vl_vl g) (up_vl_vl h).
Proof. intros H [|i]; [constructor|apply (proj1 related_ren),H]. Qed.
Lemma vsub_TV g h : vsub g h -> vsub (up_vty_vl g) (up_vty_vl h).
Proof. intro H. intro i;apply (proj1 related_ren),H. Qed.
Lemma vsub_TC g h : vsub g h -> vsub (up_cty_vl g) (up_cty_vl h).
Proof. intro H. intro i;apply (proj1 related_ren),H. Qed.
Lemma related_sub :
 (forall v w, valrel v w -> forall a b a' b' g h, vsub g h ->
   valrel (subst_vl a b g v) (subst_vl a' b' h w)) /\
 (forall m n, cmrel m n -> forall a b a' b' g h, vsub g h ->
   cmrel (subst_cm a b g m) (subst_cm a' b' h n)).
Proof.
 apply both_ind; intros; cbn [subst_cm subst_vl]; rewrite ?pack_sub,?generate_sub,?native_sub,?dispatch_sub,?key_named_sub;
  first [apply H|constructor; eauto using vsub_term,vsub_TV,vsub_TC].
Qed.
Lemma one m n v w : cmrel m n -> valrel v w -> cmrel (vsubst1 m v) (vsubst1 n w).
Proof. intros HM Hv. apply (proj2 related_sub); [exact HM|intros [|i]; [exact Hv|constructor]]. Qed.
Lemma two m n v w x y : cmrel m n -> valrel v w -> valrel x y -> cmrel (vsubst2 m v x) (vsubst2 n w y).
Proof. intros HM Hv Hx. apply (proj2 related_sub); [exact HM|intros [|[|i]]; [exact Hx|exact Hv|constructor]]. Qed.
Lemma oneV m n A B : cmrel m n -> cmrel (tsubstV m A) (tsubstV n B).
Proof. intro HM. apply (proj2 related_sub); [exact HM|intros i;constructor]. Qed.
Lemma oneC m n A B : cmrel m n -> cmrel (tsubstC m A) (tsubstC n B).
Proof. intro HM. apply (proj2 related_sub); [exact HM|intros i;constructor]. Qed.

Lemma changed L m K n : steps L m K n -> ((m = n -> False) \/ (L = K -> False)) -> advances L m K n.
Proof.
 intros H Hne. destruct (to_path _ _ _ _ H) as [k Hk]. destruct k as [|k]; [inversion Hk;subst;tauto|exists k;exact Hk].
Qed.
Lemma append_advance L p K q J r : advances L p K q -> steps K q J r -> advances L p J r.
Proof. intros [i Hi] H. destruct (to_path _ _ _ _ H) as [j Hj]. exists (i+j). exact (path_cat _ _ _ _ _ _ _ _ Hi Hj). Qed.
Lemma generate_advance L X B m : advances L (generate native X B m) (L++[X]) (vsubst1 m (key X (VName (length L)))).
Proof. apply changed; [apply allocate|]. right. intro E. apply (f_equal (@length vty)) in E. rewrite length_app in E;cbn in E;lia. Qed.
Lemma hit_advance L X X' Y B i w k no :
 advances L (dispatch X B (key X' (VName i)) (pack (key Y (VName i)) w) k no) L (vsubst1 k w).
Proof.
 unfold dispatch. eapply append_advance; [eapply changed; [apply try_hit|left;discriminate]|].
 eapply St_step; [apply S_App,S_Force|]. eapply St_step; [apply S_Beta|constructor].
Qed.
Lemma miss_advance L X X' Y B i j w k no : i <> j ->
 advances L (dispatch X B (key X' (VName i)) (pack (key Y (VName j)) w) k no) L no.
Proof.
 intro H. unfold dispatch. eapply append_advance; [eapply changed; [apply try_miss,H|left;discriminate]|].
 eapply St_step; [apply S_Force|constructor].
Qed.

Create HintDb algebra_run.
Local Hint Constructors valrel cmrel step : algebra_run.
Local Hint Resolve one two oneV oneC : algebra_run.
Lemma exact_step L M K N : step L M K N -> forall J P,
  length L = length J -> cmrel M P -> exists J' Q, advances J P J' Q /\ length K = length J' /\ cmrel N Q.
Proof.
 induction 1; intros J P Hlen HR; inversion HR; subst.
 all: repeat match goal with
 | H : valrel (VThunk _) _ |- _ => inversion H;subst;clear H
 | H : valrel (VPair _ _) _ |- _ => inversion H;subst;clear H
 | H : valrel VTru _ |- _ => inversion H;subst;clear H
 | H : valrel VFls _ |- _ => inversion H;subst;clear H
 | H : valrel (VInj _ _) _ |- _ => inversion H;subst;clear H
 | H : valrel (VName _) _ |- _ => inversion H;subst;clear H
 | H : cmrel (Lam _ _) _ |- _ => inversion H;subst;clear H
 | H : cmrel (TLamV _) _ |- _ => inversion H;subst;clear H
 | H : cmrel (TLamC _) _ |- _ => inversion H;subst;clear H
 | H : cmrel Err _ |- _ => inversion H;subst;clear H end.
 all: try solve [eexists _,_;split; [exists 0; eapply pathS; [solve [eauto with algebra_run]|constructor]|split; eauto with algebra_run]].
 all: try solve [eexists _,_; split; [apply generate_advance|]; split; [rewrite !length_app,Hlen;reflexivity|rewrite Hlen;apply one; [assumption|constructor]]].
 all: try solve [eexists _,_; split; [apply hit_advance|]; split; eauto with algebra_run].
 all: try solve [eexists _,_; split; [apply miss_advance;assumption|]; split; assumption].
 all: match goal with IH : forall _ _, _ -> cmrel ?M _ -> _, H : cmrel ?M _ |- _ =>
   destruct (IH _ _ Hlen H) as (K' & Q & [k Hk] & Hlen' & HQ) end;
   eexists _,_; split; [exists k; first [exact (path_ctx (fun t => App t x) (fun _ _ _ _ => S_App _ _ _ _ _) _ _ _ _ _ Hk)|exact (path_ctx (fun t => TAppV t A') (fun _ _ _ _ => S_AppV _ _ _ _ _) _ _ _ _ _ Hk)|exact (path_ctx (fun t => TAppC t B') (fun _ _ _ _ => S_AppC _ _ _ _ _) _ _ _ _ _ Hk)]|split; eauto with algebra_run].
Qed.

Lemma output_related o m : cmrel (observation o) m -> m = observation o.
Proof. destruct o; inversion 1; subst; try reflexivity; match goal with H : valrel _ _ |- _ => inversion H;reflexivity end. Qed.
Lemma finite_run L M K N : steps L M K N -> forall J P, length L = length J -> cmrel M P ->
 exists J' Q, steps J P J' Q /\ length K = length J' /\ cmrel N Q.
Proof.
 induction 1; intros J P Hlen HP; [exists J,P; split; [constructor|auto]|].
 destruct (exact_step _ _ _ _ H J P Hlen HP) as (K & Q & [k Hk] & HK & HQ).
 destruct (IHsteps K Q HK HQ) as (J' & R & HR & Hl & HS). exists J',R.
 split; [eapply steps_trans; [apply from_path with (S k),Hk|exact HR]|auto].
Qed.
Lemma observation_terminal o : terminal (observation o).
Proof. destruct o;constructor. Qed.
Lemma reflected k : forall J P J' o, path k J P J' (observation o) -> forall L M,
 FPL ∣ L ∣ [] ⊢c M : TObs -> length L = length J -> cmrel M P -> reaches L M o.
Proof.
 induction k as [k IH] using Wf_nat.lt_wf_ind. intros J P J' o Hk L M HM Hl HR.
 destruct (progress _ _ _ _ HM) as [Ht|(T & N & Hs)].
 - destruct (terminal_obs _ _ _ HM Ht) as [[b ->]| ->].
   + assert (b = VTru \/ b = VFls) as [->| ->] by (inversion HM;subst;eapply canon_bool;eassumption);
      [rewrite (output_related yes _ HR) in Hk|rewrite (output_related no _ HR) in Hk];
      exists L; rewrite <-(terminal_path_eq _ _ _ _ _ (observation_terminal _) Hk);constructor.
   + rewrite (output_related error _ HR) in Hk. exists L; rewrite <-(terminal_path_eq _ _ _ _ _ (observation_terminal _) Hk);constructor.
 - destruct (exact_step _ _ _ _ Hs J P Hl HR) as (K & Q & [i Hi] & HK & HQ).
   destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hk ltac:(destruct o;constructor)) as (j & E & Hj).
   destruct (IH j ltac:(lia) _ _ _ _ Hj T N (preservation _ _ _ _ _ Hs _ _ HM) HK HQ) as (S & Hrun).
   exists S. econstructor;eassumption.
Qed.

Theorem native_adequacy L M K P : FPL ∣ L ∣ [] ⊢c M : TObs -> length L = length K -> cmrel M P ->
  agree_observations L M K P.
Proof.
 intros HM HL HR o. split.
 - intros [T H]. destruct (finite_run _ _ _ _ H K P HL HR) as (J & Q & HQ & _ & R).
   exists J. now rewrite (output_related _ _ R) in HQ.
 - intros [T H]. destruct (to_path _ _ _ _ H) as [k Hk]. exact (reflected k _ _ _ _ Hk _ _ HM HL HR).
Qed.

(* Substituting the one generator and the run's concrete keys into any
   elaboration produces exactly the form simulated above. *)
Definition installed (e : Algebra.env) a b γ :=
 subst_vl a b γ (allocator e) = native /\
 forall i, exists X, subst_vl a b γ (token e i) = key X (VName i).
Lemma installed_wk e a b γ : installed e a b γ ->
 installed (wk e) (up_vl_vty a) (up_vl_cty b) (up_vl_vl γ).
Proof.
 intros [Hg Hk]. split.
 - change (subst_vl (up_vl_vty a) (up_vl_cty b) (up_vl_vl γ) (ren_vl id id shift (allocator e)) = native).
   rewrite renSubst_vl. rewrite <-(native_ren id id shift),<-Hg,substRen_vl.
   apply ext_vl; intro i;simplify_scope.
 - intro i. destruct (Hk i) as (X & Hx). exists X.
   change (subst_vl (up_vl_vty a) (up_vl_cty b) (up_vl_vl γ) (ren_vl id id shift (token e i)) = key X (VName i)).
   rewrite renSubst_vl. replace (key X (VName i)) with (ren_vl id id shift (key X (VName i))) by
     (rewrite key_named_ren,rinstId'_vty;reflexivity).
   rewrite <-Hx,substRen_vl. apply ext_vl; intro j;simplify_scope.
Qed.

Lemma relift_V t a b g :
 subst_vl (up_vty_vty a) (up_vty_cty b) (up_vty_vl g) (ren_vl shift id id t) = ren_vl shift id id (subst_vl a b g t).
Proof. rewrite renSubst_vl,substRen_vl. apply ext_vl; intro i;simplify_scope. Qed.
Lemma relift_C t a b g :
 subst_vl (up_cty_vty a) (up_cty_cty b) (up_cty_vl g) (ren_vl id shift id t) = ren_vl id shift id (subst_vl a b g t).
Proof. rewrite renSubst_vl,substRen_vl. apply ext_vl; intro i;simplify_scope. Qed.
Lemma installed_V e a b g : installed e a b g -> installed (polyV e) (up_vty_vty a) (up_vty_cty b) (up_vty_vl g).
Proof.
 intros [Hg Hk]. unfold installed,polyV,rename_env; cbn [allocator token]. split; [now rewrite relift_V,Hg,native_ren|].
 intro i. destruct (Hk i) as (X & H). rewrite relift_V,H,key_named_ren. eexists; reflexivity.
Qed.
Lemma installed_C e a b g : installed e a b g -> installed (polyC e) (up_cty_vty a) (up_cty_cty b) (up_cty_vl g).
Proof.
 intros [Hg Hk]. unfold installed,polyC,rename_env; cbn [allocator token]. split; [now rewrite relift_C,Hg,native_ren|].
 intro i. destruct (Hk i) as (X & H). rewrite relift_C,H,key_named_ren. eexists; reflexivity.
Qed.

Fixpoint boundedV n x := match x with
 | var_vl i => i < n | VPair v w | VInj v w => boundedV n v /\ boundedV n w | VThunk m => boundedC n m | _ => True
 end
with boundedC n m := match m with
 | Force v | Halt v => boundedV n v | Lam _ m | Fix _ m | New _ m => boundedC (S n) m
 | TLamV m | TLamC m | TAppV m _ | TAppC m _ => boundedC n m
 | App m v => boundedC n m /\ boundedV n v | RecB v m k => boundedV n v /\ boundedC n m /\ boundedC n k
 | RecProd v m => boundedV n v /\ boundedC (S (S n)) m
 | RecOSum s v k a => boundedV n s /\ boundedV n v /\ boundedC (S n) k /\ boundedC n a
 | Err => True end.
Lemma bounded_typing L :
 (forall S Γ x A, L ∣ S ∣ Γ ⊢v x : A -> boundedV (length Γ) x) /\
 (forall S Γ m B, L ∣ S ∣ Γ ⊢c m : B -> boundedC (length Γ) m).
Proof.
 apply typed_ind;cbn;intros;unfold shiftV,shiftC in *; rewrite ?length_map in *;try tauto.
 apply nth_error_Some. congruence.
Qed.
Definition scope_sub n (g h : nat -> vl) := forall i, i < n -> valrel (g i) (h i).
Lemma scope_up n g h : scope_sub n g h -> scope_sub (S n) (up_vl_vl g) (up_vl_vl h).
Proof. intros H [|i] Hi; [constructor|apply (proj1 related_ren),H;lia]. Qed.
Lemma scope_tv n g h : scope_sub n g h -> scope_sub n (up_vty_vl g) (up_vty_vl h).
Proof. intros H i Hi. apply (proj1 related_ren),H,Hi. Qed.
Lemma scope_tc n g h : scope_sub n g h -> scope_sub n (up_cty_vl g) (up_cty_vl h).
Proof. intros H i Hi. apply (proj1 related_ren),H,Hi. Qed.
Local Hint Resolve installed_wk installed_V installed_C scope_up scope_tv scope_tc : algebra_run.
Lemma lower_installed e :
 (forall x y, lowerV e x y -> forall n a b a' b' g h, boundedV n x -> scope_sub n g h -> installed e a' b' h ->
      valrel (subst_vl a b g x) (subst_vl a' b' h y)) /\
 (forall p q, lowerC e p q -> forall n a b a' b' g h, boundedC n p -> scope_sub n g h -> installed e a' b' h ->
      cmrel (subst_cm a b g p) (subst_cm a' b' h q)).
Proof.
 apply (AbstractAlgebra.lowering_ind
  (fun e x y _ => forall n a b a' b' g h, boundedV n x -> scope_sub n g h -> installed e a' b' h ->
      valrel (subst_vl a b g x) (subst_vl a' b' h y))
  (fun e p q _ => forall n a b a' b' g h, boundedC n p -> scope_sub n g h -> installed e a' b' h ->
      cmrel (subst_cm a b g p) (subst_cm a' b' h q)));
 intros; cbn [boundedV boundedC subst_vl subst_cm] in *; 
 repeat match goal with H : _ /\ _ |- _ => destruct H end; rewrite ?pack_sub,?generate_sub,?dispatch_sub.
 all: try solve [constructor; eauto 8 with algebra_run].
 - eauto.
 - match goal with G : installed _ _ _ _ |- _ => destruct (proj2 G n) as (X & ->) end. constructor.
 - match goal with G : installed _ _ _ _ |- _ => rewrite (proj1 G) end. constructor; eauto with algebra_run.
Qed.
