(* The fixed implementation of the abstract primitive at native D = OSum.
   A new name is captured once by both methods. The injection can be forced
   later, and the projection receives the two branches at its caller's answer. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived Erase FPLSubst OblTests Translate.
From Revive.FreshParam.Codex.Bridge Require Import Algebra.
Import ListNotations.

Definition encoder X s := VThunk (Lam X (ret dynamic (VInj (ren_vl id id shift s) (var_vl 0)))).
Definition decoder X s := VThunk (Lam dynamic (TLamC
  (Lam (TU (TArr (ren_vty id shift X) (var_cty 0))) (Lam (TU (var_cty 0))
    (RecOSum (ren_vl id shift (fun i => S (S (S i))) s) (var_vl 2)
      (App (Force (var_vl 2)) (var_vl 0)) (Force (var_vl 0))))))).
Definition key X s := VPair (encoder X s) (decoder X s).
Definition native := VThunk (TLamV
  (TLamC (Lam (TU (TArr (methods (var_vty 0)) (var_cty 0)))
    (New (var_vty 0) (App (Force (var_vl 1)) (key (var_vty 0) (var_vl 0))))))).

Lemma encoder_typed L Γ X s : FPL ∣ L ∣ Γ ⊢v s : TCase X -> FPL ∣ L ∣ Γ ⊢v encoder X s : TU (TArr X (FTy dynamic)).
Proof.
  intro H. constructor; constructor; [exact I|]. apply T_Ret; [exact I|]. eapply T_Inj; [reflexivity| |constructor;reflexivity].
  eapply wkV; [reflexivity|exact H].
Qed.
Lemma decoder_typed L Γ X s : FPL ∣ L ∣ Γ ⊢v s : TCase X -> FPL ∣ L ∣ Γ ⊢v decoder X s : TU (TArr dynamic (optional X)).
Proof.
  intro H. constructor; constructor; [exact I|]. constructor;constructor; [exact I|]. constructor; [exact I|].
  eapply (T_RecOSum _ _ _ _ _ _ _ (ren_vty id shift X)); [reflexivity| |apply T_Var;reflexivity| |apply T_Force,T_Var;reflexivity].
  - apply (proj1 (typed_ren FPL) _ _ _ _ H id shift (fun i => S (S (S i)))).
    intro i. cbn. unfold shiftC. rewrite nth_error_map. reflexivity.
  - eapply T_App; [apply T_Force,T_Var;reflexivity|apply T_Var;reflexivity].
Qed.
Lemma key_typed L Γ X s : FPL ∣ L ∣ Γ ⊢v s : TCase X -> FPL ∣ L ∣ Γ ⊢v key X s : methods X.
Proof. intros H. constructor; auto using encoder_typed,decoder_typed. Qed.
Lemma native_typed L Γ : FPL ∣ L ∣ Γ ⊢v native : generator.
Proof.
  apply T_Thunk,T_TLamV,T_TLamC. cbn. apply T_Lam; [exact I|]. apply T_New; [reflexivity|].
  eapply T_App; [apply T_Force,T_Var; reflexivity|]. apply key_typed,T_Var;reflexivity.
Qed.

Lemma key_named_ren X i a b c : ren_vl a b c (key X (VName i)) = key (ren_vty a b X) (VName i).
Proof. unfold key,encoder,decoder,ret. cbn. f_equal; f_equal; f_equal; f_equal; f_equal; f_equal; f_equal.
  rewrite !renRen_vty. apply extRen_vty; reflexivity. Qed.
Lemma key_named_sub X i a b g : subst_vl a b g (key X (VName i)) = key (subst_vty a b X) (VName i).
Proof. unfold key,encoder,decoder,ret. cbn. f_equal; f_equal; f_equal; f_equal; f_equal; f_equal; f_equal.
  rewrite renSubst_vty,substRen_vty. apply ext_vty; intro j; unfold up_cty_vty, up_cty_cty, up_vl_vty, up_vl_cty, funcomp, id; cbn; rewrite ?rinstId'_vty,?rinstId'_cty; reflexivity. Qed.
Lemma native_ren a b c : ren_vl a b c native = native.
Proof. reflexivity. Qed.
Lemma native_sub a b g : subst_vl a b g native = native.
Proof. reflexivity. Qed.


Ltac simplify_scope :=
  unfold up_vl_vty,up_vl_cty,up_vl_vl,up_cty_vty,up_cty_cty,up_cty_vl,up_vty_vty,up_vty_cty,up_vty_vl,
         upRen_vl_vty,upRen_vl_cty,upRen_vl_vl,upRen_cty_vty,upRen_cty_cty,upRen_cty_vl,
         upRen_vty_vty,upRen_vty_cty,upRen_vty_vl,up_ren,scons,funcomp,id,shift in *;
  cbn; rewrite ?rinstId'_vty,?rinstId'_cty,?rinstId'_cm,?rinstId'_vl,?renRen_vl,?renRen_vty,?renRen_cty;
  first [reflexivity|apply extRen_vl; reflexivity|apply extRen_vty;reflexivity|apply extRen_cty;reflexivity].
Lemma ret_sub A v a b g : subst_cm a b g (ret A v) = ret (subst_vty a b A) (subst_vl a b g v).
Proof.
  unfold ret. cbn [subst_cm subst_vl subst_vty subst_cty]. rewrite renSubst_vty,substRen_vty,renSubst_vl,substRen_vl.
  repeat first [reflexivity|solve [apply ext_vty;intro i;simplify_scope]|solve [apply ext_vl;intro i;simplify_scope]|f_equal].
Qed.
Lemma key_sub X s a b g :
 subst_vl a b g (key X s) = key (subst_vty a b X) (subst_vl a b g s).
Proof.
  unfold key,encoder,decoder. cbn [subst_vl subst_cm subst_vty subst_cty]. rewrite ret_sub.
  cbn [subst_vty subst_vl]. rewrite !renSubst_vl,!substRen_vl,renSubst_vty,substRen_vty.
  repeat first [reflexivity|solve [apply ext_vty;intro i;simplify_scope]|solve [apply ext_vl;intro i;simplify_scope]|f_equal].
Qed.

Definition create_key X k := New X (App (Force (ren_vl id id shift k)) (key X (var_vl 0))).
Definition factory X := TLamC (Lam (TU (TArr (methods (ren_vty id shift X)) (var_cty 0)))
  (create_key (ren_vty id shift X) (var_vl 0))).
Definition reply (B : cty) X := Lam (TU (TArr (methods X) B)) (create_key X (var_vl 0)).
Lemma create_sub X k a b g : subst_cm a b g (create_key X k) =
  create_key (subst_vty a b X) (subst_vl a b g k).
Proof.
  unfold create_key. cbn [subst_cm subst_vl]. rewrite key_sub,renSubst_vl,substRen_vl.
  repeat first [reflexivity|solve [apply ext_vty;intro i;simplify_scope]|solve [apply ext_vl;intro i;simplify_scope]|f_equal].
Qed.
Lemma factory_sub X a b g : subst_cm a b g (factory X) = factory (subst_vty a b X).
Proof.
  unfold factory. cbn [subst_cm subst_vty subst_cty]. rewrite create_sub,methods_sub.
  rewrite !renSubst_vty,substRen_vty.
  repeat first [reflexivity|solve [apply ext_vty;intro i;simplify_scope]|f_equal].
Qed.
Lemma specialize_factory X B : tsubstC (Lam (TU (TArr (methods (ren_vty id shift X)) (var_cty 0)))
   (create_key (ren_vty id shift X) (var_vl 0))) B = reply B X.
Proof.
 unfold tsubstC,reply. cbn [subst_cm subst_vty subst_cty]. rewrite create_sub,methods_sub,!renSubst_vty.
 repeat first [reflexivity|solve [apply idSubst_vty;intro i;simplify_scope]|f_equal].
Qed.
Lemma open_reply X k : vsubst1 (create_key X (var_vl 0)) k = create_key X k.
Proof. unfold vsubst1. rewrite create_sub,instId'_vty. reflexivity. Qed.
Lemma give_key X k i : vsubst1 (App (Force (ren_vl id id shift k)) (key X (var_vl 0))) (VName i) =
  App (Force k) (key X (VName i)).
Proof. unfold vsubst1. cbn [subst_cm subst_vl]. rewrite key_sub,instId'_vty,renSubst_vl. f_equal. f_equal. apply idSubst_vl;reflexivity. Qed.

Lemma allocate L X B m :
 steps L (generate native X B m) (L ++ [X]) (vsubst1 m (key X (VName (length L)))).
Proof.
  change (steps L (App (TAppC (TAppV (Force (VThunk (TLamV (factory (var_vty 0))))) X) B)
    (VThunk (Lam (methods X) m))) (L ++ [X]) (vsubst1 m (key X (VName (length L))))).
  eapply St_step; [apply S_App,S_AppC,S_AppV,S_Force|].
  eapply St_step; [apply S_App,S_AppC,S_BetaV|]. unfold tsubstV. rewrite factory_sub. cbn [subst_vty].
  eapply St_step; [apply S_App,S_BetaC|]. rewrite specialize_factory.
  eapply St_step; [apply S_Beta|]. rewrite open_reply.
  eapply St_step; [apply S_New|]. rewrite give_key.
  eapply St_step; [apply S_App,S_Force|]. eapply St_step; [apply S_Beta|constructor].
Qed.
Print Assumptions allocate.

From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Lemma steps_grow_by L m S n : steps L m S n -> exists T, S = L ++ T.
Proof.
 induction 1; [exists [];now rewrite app_nil_r|].
 destruct (step_store _ _ _ _ H) as (T & ->),IHsteps as (J & ->). exists (T++J). symmetry;apply app_assoc.
Qed.
Lemma instantiate_steps L m n a b g : steps L m L n ->
 steps L (subst_cm a b g m) L (subst_cm a b g n).
Proof.
 intro H. destruct (to_path _ _ _ _ H) as [k Hk].
 destruct (path_instance a b g _ _ _ _ _ Hk L eq_refl) as (R & Hlen & HR).
 pose proof (from_path _ _ _ _ _ HR) as Hs. destruct (steps_grow_by _ _ _ _ Hs) as (T & ->).
 destruct T; [now rewrite app_nil_r in Hs|]. rewrite length_app in Hlen; cbn in Hlen; lia.
Qed.
Lemma pack_sub s w a b g : subst_vl a b g (pack s w) = pack (subst_vl a b g s) (subst_vl a b g w).
Proof.
 unfold pack. cbn [subst_vl subst_cm]. rewrite renSubst_vl,substRen_vl.
 repeat first [reflexivity|solve [apply ext_vl;intro i;simplify_scope]|f_equal].
Qed.
Lemma dispatch0_sub B s p y n a b g : subst_cm a b g (dispatch0 B s p y n) =
  dispatch0 (subst_cty a b B) (subst_vl a b g s) (subst_vl a b g p) (subst_vl a b g y) (subst_vl a b g n).
Proof.
 unfold dispatch0,bind. cbn [subst_vty subst_cty subst_cm subst_vl]. rewrite !renSubst_vl,!substRen_vl.
 repeat first [reflexivity|solve [apply ext_cty;intro i;simplify_scope]|solve [apply ext_vl;intro i;simplify_scope]|f_equal].
Qed.
Definition query_template i j :=
  dispatch0 (var_cty 0) (key (var_vty 0) (VName i)) (pack (key (var_vty 1) (VName j)) (var_vl 2))
         (var_vl 0) (var_vl 1).
Lemma query_template_hit L i : steps L (query_template i i) L (App (Force (var_vl 0)) (var_vl 2)).
Proof. unfold query_template. run. Qed.
Lemma query_template_miss L i j : i <> j -> steps L (query_template i j) L (Force (var_vl 1)).
Proof.
 intro Hj. unfold query_template.
 repeat (eapply St_step; [solve [repeat econstructor;auto]|cbn]). constructor.
Qed.
Lemma template_instance X Y B i j w y n :
 subst_cm (scons X (scons Y var_vty)) (scons B var_cty) (scons y (scons n (scons w var_vl))) (query_template i j) =
 dispatch0 B (key X (VName i)) (pack (key Y (VName j)) w) y n.
Proof. unfold query_template. rewrite dispatch0_sub,pack_sub,!key_named_sub. reflexivity. Qed.
Lemma try_hit L X Y B i w y n : steps L (dispatch0 B (key X (VName i)) (pack (key Y (VName i)) w) y n)
  L (App (Force y) w).
Proof.
 rewrite <- template_instance. exact (instantiate_steps _ _ _ _ _ _ (query_template_hit L i)).
Qed.
Lemma try_miss L X Y B i j w y n : i <> j -> steps L (dispatch0 B (key X (VName i)) (pack (key Y (VName j)) w) y n)
  L (Force n).
Proof. intro H. rewrite <-template_instance. exact (instantiate_steps _ _ _ _ _ _ (query_template_miss L i j H)). Qed.

Lemma query_hit L X X' Y B i w k no :
 steps L (dispatch X B (key X' (VName i)) (pack (key Y (VName i)) w) k no)
       L (vsubst1 k w).
Proof.
 unfold dispatch. eapply Erase.steps_trans; [apply try_hit|].
 eapply St_step; [apply S_App,S_Force|]. eapply St_step; [apply S_Beta|constructor].
Qed.
Lemma query_miss L X X' Y B i j w k no : i <> j ->
 steps L (dispatch X B (key X' (VName i)) (pack (key Y (VName j)) w) k no)
       L no.
Proof.
 intro H. unfold dispatch. eapply Erase.steps_trans; [apply try_miss,H|].
 eapply St_step; [apply S_Force|constructor].
Qed.
Print Assumptions query_hit.
Print Assumptions query_miss.

Lemma dispatch_sub X B s p k n a b g : subst_cm a b g (dispatch X B s p k n) =
 dispatch (subst_vty a b X) (subst_cty a b B) (subst_vl a b g s) (subst_vl a b g p)
  (subst_cm (up_vl_vty a) (up_vl_cty b) (up_vl_vl g) k) (subst_cm a b g n).
Proof. unfold dispatch. rewrite dispatch0_sub. reflexivity. Qed.
Lemma generate_sub gen X B k a b g : subst_cm a b g (generate gen X B k) =
 generate (subst_vl a b g gen) (subst_vty a b X) (subst_cty a b B)
  (subst_cm (up_vl_vty a) (up_vl_cty b) (up_vl_vl g) k).
Proof. unfold generate,bind. cbn [subst_cm subst_vl]. rewrite methods_sub. reflexivity. Qed.
Lemma pack_ren s w a b g : ren_vl a b g (pack s w) = pack (ren_vl a b g s) (ren_vl a b g w).
Proof. rewrite !rinstInst'_vl,pack_sub. reflexivity. Qed.
Lemma dispatch_ren X B s p k n a b g : ren_cm a b g (dispatch X B s p k n) =
 dispatch (ren_vty a b X) (ren_cty a b B) (ren_vl a b g s) (ren_vl a b g p)
  (ren_cm a b (up_ren g) k) (ren_cm a b g n).
Proof.
 rewrite !rinstInst'_cm,!rinstInst'_vl,!rinstInst'_vty,!rinstInst'_cty,dispatch_sub.
 f_equal; apply ext_cm; intros [|i];reflexivity.
Qed.
Lemma generate_ren gen X B k a b g : ren_cm a b g (generate gen X B k) =
 generate (ren_vl a b g gen) (ren_vty a b X) (ren_cty a b B) (ren_cm a b (up_ren g) k).
Proof.
 rewrite !rinstInst'_cm,!rinstInst'_vl,!rinstInst'_vty,!rinstInst'_cty,generate_sub.
 f_equal; apply ext_cm; intros [|i];reflexivity.
Qed.
