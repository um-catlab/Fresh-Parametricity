(* D is an uninterpreted ground value type in the generated code. We reuse
   the inert type constant TOSum as its sentinel, then abstract it into an
   ordinary PL type variable. None of the generated instructions can inspect
   this type. The one external generator supplies the methods at each X. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived PLRules OblTests Translate.
Import ListNotations.

Definition dynamic := TOSum.
Definition optional X :=
  TAllC (TArr (TU (TArr (ren_vty id shift X) (var_cty 0)))
              (TArr (TU (var_cty 0)) (var_cty 0))).
Definition methods X :=
  TProd (TU (TArr X (FTy dynamic))) (TU (TArr dynamic (optional X))).
Definition generator := TU (TAllV (FTy (methods (var_vty 0)))).
Definition payload := TU (FTy dynamic).

Fixpoint convertV A := match A with
  | var_vty i => var_vty i | TBool => TBool | TProd X Y => TProd (convertV X) (convertV Y)
  | TU C => TU (convertC C) | TOSum => payload | TCase X => methods (convertV X)
  end
with convertC C := match C with
  | var_cty i => var_cty i | TObs => TObs | TArr X D => TArr (convertV X) (convertC D)
  | TAllV D => TAllV (convertC D) | TAllC D => TAllC (convertC D)
  end.

Lemma optional_ren X a b : ren_cty a b (optional X) = optional (ren_vty a b X).
Proof. unfold optional. cbn. f_equal; f_equal; f_equal; f_equal. rewrite !renRen_vty. apply extRen_vty; reflexivity. Qed.
Lemma optional_sub X a b : subst_cty a b (optional X) = optional (subst_vty a b X).
Proof.
  unfold optional. cbn. f_equal; f_equal; f_equal; f_equal. rewrite renSubst_vty, substRen_vty.
  apply ext_vty; reflexivity.
Qed.
Lemma methods_ren X a b : ren_vty a b (methods X) = methods (ren_vty a b X).
Proof. unfold methods. cbn [ren_vty ren_cty]. now rewrite optional_ren. Qed.
Lemma methods_sub X a b : subst_vty a b (methods X) = methods (subst_vty a b X).
Proof. unfold methods. cbn [subst_vty subst_cty]. now rewrite optional_sub. Qed.

Lemma convert_ren :
 (forall A a b, convertV (ren_vty a b A) = ren_vty a b (convertV A)) /\
 (forall C a b, convertC (ren_cty a b C) = ren_cty a b (convertC C)).
Proof. apply vty_cty_ind; intros; cbn [convertV convertC ren_vty ren_cty]; try congruence; try reflexivity. now rewrite methods_ren,H. Qed.
Lemma convert_sub :
 (forall A a b σ τ, (forall i, convertV (a i) = σ i) -> (forall i, convertC (b i) = τ i) ->
    convertV (subst_vty a b A) = subst_vty σ τ (convertV A)) /\
 (forall C a b σ τ, (forall i, convertV (a i) = σ i) -> (forall i, convertC (b i) = τ i) ->
    convertC (subst_cty a b C) = subst_cty σ τ (convertC C)).
Proof.
  apply vty_cty_ind; intros; cbn [convertV convertC subst_vty subst_cty]; try congruence;
    try solve [f_equal; eauto; fail].
  - rewrite methods_sub. f_equal. eauto.
  - f_equal. eapply H; [intros [|i]|intro i]; cbn; unfold up_vty_vty, up_vty_cty,funcomp;
      cbn; rewrite ?(proj1 convert_ren),?(proj2 convert_ren); congruence.
  - f_equal. eapply H; [intro i|intros [|i]]; cbn; unfold up_cty_vty, up_cty_cty,funcomp;
      cbn; rewrite ?(proj1 convert_ren),?(proj2 convert_ren); congruence.
Qed.

Lemma convert_vinst B A : convertC (vinst B A) = vinst (convertC B) (convertV A).
Proof. unfold vinst. apply (proj2 convert_sub); intros [|i]; reflexivity. Qed.
Lemma convert_cinst B C : convertC (cinst B C) = cinst (convertC B) (convertC C).
Proof. unfold cinst. apply (proj2 convert_sub); intros [|i]; reflexivity. Qed.

(* A dynamic value is a suspended injection. Suspending the application of
   the first method keeps the encoding polarity preserving: source values
   are translated to values, even at an open sum. *)
Definition pack s x :=
  VThunk (RecProd s (App (Force (var_vl 1)) (ren_vl id id (fun i => S (S i)) x))).
Definition use_option X B m k no :=
  App (App (TAppC m B) (VThunk (Lam X k))) (VThunk no).
Definition dispatch0 B s p yes no :=
  RecProd s (bind dynamic B (Force (ren_vl id id (fun i => S (S i)) p))
    (App (App (TAppC (App (Force (var_vl 1)) (var_vl 0)) B)
      (ren_vl id id (fun i => S (S (S i))) yes))
      (ren_vl id id (fun i => S (S (S i))) no))).
Definition dispatch X B s p k no := dispatch0 B s p (VThunk (Lam X k)) (VThunk no).
Definition generate g X B body :=
  bind (methods X) B (TAppV (Force g) X) body.

Lemma option_inst X B :
 cinst (TArr (TU (TArr (ren_vty id shift X) (var_cty 0))) (TArr (TU (var_cty 0)) (var_cty 0))) B =
 TArr (TU (TArr X B)) (TArr (TU B) B).
Proof. cbn. rewrite renSubst_vty. f_equal; f_equal; f_equal; apply idSubst_vty; reflexivity. Qed.
Lemma gen_inst X : vinst (FTy (methods (var_vty 0))) X = FTy (methods X).
Proof. unfold vinst,FTy. cbn [subst_cty subst_vty]. rewrite renSubst_vty,methods_sub,methods_ren. reflexivity. Qed.

Lemma wkV L Σ Γ Δ r x A : (forall i, nth_error Δ (r i) = nth_error Γ i) ->
  L ∣ Σ ∣ Γ ⊢v x : A -> L ∣ Σ ∣ Δ ⊢v ren_vl id id r x : A.
Proof.
  intros E HT. pose proof (proj1 (typed_ren L) _ _ _ _ HT id id r Δ) as H.
  rewrite map_ren_id,rinstId'_vty in H. apply H. intros i. rewrite E.
  destruct (nth_error Γ i); cbn; [now rewrite rinstId'_vty|reflexivity].
Qed.
Lemma pack_typed S Γ X s x : FPL ∣ S ∣ Γ ⊢v s : methods X -> FPL ∣ S ∣ Γ ⊢v x : X ->
  FPL ∣ S ∣ Γ ⊢v pack s x : payload.
Proof.
  intros HS HX. apply T_Thunk. eapply T_RecProd; [exact HS|].
  eapply T_App; [eapply T_Force,T_Var;reflexivity|]. eapply wkV; [reflexivity|exact HX].
Qed.
Lemma option_typed S Γ X B m k no : FPL ∣ S ∣ Γ ⊢c m : optional X ->
  FPL ∣ S ∣ X::Γ ⊢c k : B -> FPL ∣ S ∣ Γ ⊢c no : B ->
  FPL ∣ S ∣ Γ ⊢c use_option X B m k no : B.
Proof.
  intros Hm Hk Hn. unfold use_option. eapply T_App; [|apply T_Thunk; exact Hn].
  eapply T_App; [|apply T_Thunk,T_Lam; [exact I|exact Hk]].
  rewrite <-(option_inst X B). eapply T_TAppC; [exact I|exact Hm].
Qed.
Lemma dispatch_typed S Γ X B s p k no : FPL ∣ S ∣ Γ ⊢v s : methods X ->
  FPL ∣ S ∣ Γ ⊢v p : payload -> FPL ∣ S ∣ X::Γ ⊢c k : B -> FPL ∣ S ∣ Γ ⊢c no : B ->
  FPL ∣ S ∣ Γ ⊢c dispatch X B s p k no : B.
Proof.
  intros Hs Hp Hk Hn. eapply T_RecProd; [exact Hs|]. apply T_Bind; [exact I|exact I| |].
  - apply T_Force. eapply wkV; [reflexivity|exact Hp].
  - unfold dispatch0; eapply T_App; [|eapply wkV; [reflexivity|apply T_Thunk,Hn]].
    eapply T_App; [|eapply wkV; [reflexivity|apply T_Thunk,T_Lam; [exact I|exact Hk]]].
    rewrite <-(option_inst X B). apply T_TAppC; [exact I|].
    eapply T_App; [apply T_Force,T_Var; reflexivity|apply T_Var;reflexivity].
Qed.
Lemma generate_typed S Γ X B g body : FPL ∣ S ∣ Γ ⊢v g : generator ->
  FPL ∣ S ∣ methods X :: Γ ⊢c body : B -> FPL ∣ S ∣ Γ ⊢c generate g X B body : B.
Proof.
  intros Hg Hm. apply T_Bind; [exact I|exact I| |exact Hm].
  rewrite <-gen_inst. eapply T_TAppV; [exact I|apply T_Force,Hg].
Qed.

Record env := Env { allocator : vl; token : nat -> vl }.
Definition rename_env e a b c := Env (ren_vl a b c (allocator e)) (fun i => ren_vl a b c (token e i)).
Definition wk e := rename_env e id id shift.
Definition polyV e := rename_env e shift id id.
Definition polyC e := rename_env e id shift id.
Definition env_typed S L Γ (e : env) :=
  FPL ∣ L ∣ Γ ⊢v allocator e : generator /\
  forall i A, nth_error S i = Some A -> FPL ∣ L ∣ Γ ⊢v token e i : methods (convertV A).
Definition scope Γ Δ := forall i A, nth_error Γ i = Some A -> nth_error Δ i = Some (convertV A).
Lemma scope_cons Γ Δ A : scope Γ Δ -> scope (A::Γ) (convertV A :: Δ).
Proof. intros H [|i] T E; [cbn in *; congruence|apply H,E]. Qed.
Lemma scope_V Γ Δ : scope Γ Δ -> scope (shiftV Γ) (shiftV Δ).
Proof.
  intros H i A. unfold shiftV. rewrite !nth_error_map. destruct (nth_error Γ i) eqn:E; inversion 1; subst.
  now rewrite (H _ _ E),(proj1 convert_ren).
Qed.
Lemma scope_C Γ Δ : scope Γ Δ -> scope (shiftC Γ) (shiftC Δ).
Proof.
  intros H i A. unfold shiftC. rewrite !nth_error_map. destruct (nth_error Γ i) eqn:E; inversion 1; subst.
  now rewrite (H _ _ E),(proj1 convert_ren).
Qed.
Lemma env_wk S L Γ e A : env_typed S L Γ e -> env_typed S L (A::Γ) (wk e).
Proof.
  intros [Hg Ht]. split; [eapply wkV; [reflexivity|apply Hg]|].
  intros i X E. eapply wkV; [reflexivity|apply Ht,E].
Qed.
Lemma env_V S L Γ e : env_typed S L Γ e -> env_typed (shiftV S) (shiftV L) (shiftV Γ) (polyV e).
Proof.
  intros [Hg Ht]. split; [apply (typed_shiftV _ _ _ _ _ Hg)|].
  intros i X E. unfold shiftV in E. rewrite nth_error_map in E. destruct (nth_error S i) eqn:H; inversion E; subst.
  pose proof (typed_shiftV _ _ _ _ _ (Ht _ _ H)) as K. now rewrite methods_ren, <-(proj1 convert_ren) in K.
Qed.
Lemma env_C S L Γ e : env_typed S L Γ e -> env_typed (shiftC S) (shiftC L) (shiftC Γ) (polyC e).
Proof.
  intros [Hg Ht]. split; [apply (typed_shiftC _ _ _ _ _ Hg)|].
  intros i X E. unfold shiftC in E. rewrite nth_error_map in E. destruct (nth_error S i) eqn:H; inversion E; subst.
  pose proof (typed_shiftC _ _ _ _ _ (Ht _ _ H)) as K. now rewrite methods_ren, <-(proj1 convert_ren) in K.
Qed.

(* The source syntax omits elimination result annotations. The marking
   relation exposes their choice; typing chooses them from the derivation. *)
Inductive lowerV (e : env) : vl -> vl -> Prop :=
| lv_var i : lowerV e (var_vl i) (var_vl i)
| lv_t : lowerV e VTru VTru
| lv_f : lowerV e VFls VFls
| lv_pair v x w y : lowerV e v x -> lowerV e w y -> lowerV e (VPair v w) (VPair x y)
| lv_thunk m n : lowerC e m n -> lowerV e (VThunk m) (VThunk n)
| lv_inj s t v w : lowerV e s t -> lowerV e v w -> lowerV e (VInj s v) (pack t w)
| lv_name n : lowerV e (VName n) (token e n)
with lowerC (e : env) : cm -> cm -> Prop :=
| lc_force v x : lowerV e v x -> lowerC e (Force v) (Force x)
| lc_lam A m n : lowerC (wk e) m n -> lowerC e (Lam A m) (Lam (convertV A) n)
| lc_app m n v x : lowerC e m n -> lowerV e v x -> lowerC e (App m v) (App n x)
| lc_tv m n : lowerC (polyV e) m n -> lowerC e (TLamV m) (TLamV n)
| lc_av m n A : lowerC e m n -> lowerC e (TAppV m A) (TAppV n (convertV A))
| lc_tc m n : lowerC (polyC e) m n -> lowerC e (TLamC m) (TLamC n)
| lc_ac m n B : lowerC e m n -> lowerC e (TAppC m B) (TAppC n (convertC B))
| lc_b v w a b c d : lowerV e v w -> lowerC e a b -> lowerC e c d ->
   lowerC e (RecB v a c) (RecB w b d)
| lc_pair v x m n : lowerV e v x -> lowerC (wk (wk e)) m n ->
   lowerC e (RecProd v m) (RecProd x n)
| lc_halt v x : lowerV e v x -> lowerC e (Halt v) (Halt x)
| lc_err : lowerC e Err Err
| lc_fix B m n : lowerC (wk e) m n -> lowerC e (Fix B m) (Fix (convertC B) n)
| lc_new A B m n : lowerC (wk e) m n ->
   lowerC e (New A m) (generate (allocator e) (convertV A) B n)
| lc_case X B s t v w k m a n : lowerV e s t -> lowerV e v w ->
   lowerC (wk e) k m -> lowerC e a n -> lowerC e (RecOSum s v k a) (dispatch X B t w m n).

Create HintDb lower.
Local Hint Constructors lowerV lowerC : lower.
Local Hint Resolve scope_cons scope_V scope_C env_wk env_V env_C : lower.

Theorem lower_typed :
 (forall S Γ v A, FPL ∣ S ∣ Γ ⊢v v : A -> forall L Δ e, scope Γ Δ -> env_typed S L Δ e ->
    exists x, lowerV e v x /\ FPL ∣ L ∣ Δ ⊢v x : convertV A) /\
 (forall S Γ m B, FPL ∣ S ∣ Γ ⊢c m : B -> forall L Δ e, scope Γ Δ -> env_typed S L Δ e ->
    exists n, lowerC e m n /\ FPL ∣ L ∣ Δ ⊢c n : convertC B).
Proof.
  apply typed_ind; intros; cbn [convertV convertC].
  - exists (var_vl n); split; [constructor|apply T_Var; eauto].
  - exists VTru; split; constructor.
  - exists VFls; split; constructor.
  - destruct (H _ _ _ H1 H2) as (x & Hx & Tx), (H0 _ _ _ H1 H2) as (y & Hy & Ty).
    eexists; split; constructor; eassumption.
  - destruct (H _ _ _ H0 H1) as (x & HX & TX). eexists; split; constructor; eassumption.
  - destruct (H _ _ _ H1 H2) as (x & Hx & Tx), (H0 _ _ _ H1 H2) as (y & Hy & Ty).
    eexists; split; [apply lv_inj|eapply pack_typed]; eassumption.
  - eexists; split; [constructor|apply H0;assumption].
  - destruct (H _ _ _ H0 H1) as (x & HX & TX). eexists; split; constructor; eassumption.
  - destruct (H _ _ _ (scope_cons _ _ _ H0) (env_wk _ _ _ _ _ H1)) as (x & HX & TX).
    eexists; split; [constructor; exact HX|constructor; [exact I|exact TX]].
  - destruct (H _ _ _ H1 H2) as (x & Hx & Tx), (H0 _ _ _ H1 H2) as (y & Hy & Ty).
    eexists; split; [apply lc_app|eapply T_App]; eassumption.
  - destruct (H _ _ _ (scope_V _ _ H0) (env_V _ _ _ _ H1)) as (x & HX & TX).
    eexists; split; constructor; eassumption.
  - destruct (H _ _ _ H0 H1) as (x & HX & TX). rewrite convert_vinst.
    eexists; split; [constructor;exact HX|eapply T_TAppV; [exact I|exact TX]].
  - destruct (H _ _ _ (scope_C _ _ H0) (env_C _ _ _ _ H1)) as (x & HX & TX).
    eexists; split; constructor; eassumption.
  - destruct (H _ _ _ H0 H1) as (x & HX & TX). rewrite convert_cinst.
    eexists; split; [constructor;exact HX|eapply T_TAppC; [exact I|exact TX]].
  - destruct (H _ _ _ H2 H3) as (x & Hx & Tx), (H0 _ _ _ H2 H3) as (y & Hy & Ty),
      (H1 _ _ _ H2 H3) as (z & Hz & Tz). eexists; split; constructor; eassumption.
  - destruct (H _ _ _ H1 H2) as (xv & Hv & Tv).
    destruct (H0 _ _ _ (scope_cons _ _ _ (scope_cons _ _ _ H1))
                          (env_wk _ _ _ _ _ (env_wk _ _ _ _ _ H2))) as (m & Hm & Tm).
    eexists; split; [apply lc_pair|eapply T_RecProd]; eassumption.
  - destruct (H _ _ _ H0 H1) as (x & HX & TX). eexists; split; constructor; eassumption.
  - exists Err. split; constructor; exact I.
  - destruct (H _ _ _ (scope_cons _ _ _ H0) (env_wk _ _ _ _ _ H1)) as (x & HX & TX).
    eexists; split; [constructor;exact HX|constructor; [exact I|exact TX]].
  - destruct (H _ _ _ (scope_cons _ _ _ H0) (env_wk _ _ _ _ _ H1)) as (x & HX & TX).
    eexists; split; [constructor;exact HX|apply generate_typed;[apply H1|exact TX]].
  - destruct (H _ _ _ H3 H4) as (s' & Hs & Ts), (H0 _ _ _ H3 H4) as (xv & Hv & Tv),
      (H1 _ _ _ (scope_cons _ _ _ H3) (env_wk _ _ _ _ _ H4)) as (m & Hm & Tm),
      (H2 _ _ _ H3 H4) as (n & Hn & Tn).
    eexists; split; [apply lc_case|eapply dispatch_typed]; eassumption.
Qed.
