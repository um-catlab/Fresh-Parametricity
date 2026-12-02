(* Source program equations in the concrete Kripke interpretation. The
   value universal quantifies over two representations and two tags. Its
   source elimination always allocates a fresh tag. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Soundness FPLSubst.
From Revive.FreshParam.Codex.Ground Require Import Translation.
From Revive.FreshParam.Codex.Kripke Require Export RelEnv SiteExtensional.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceFundamental.
Import ListNotations.

Lemma supports_origin f :
  (forall v a c g, Replay.atomsV f (subst_vl a c g v) = subst_vl a c g v -> Replay.atomsV f v=v) /\
  (forall m a c g, Replay.atomsC f (subst_cm a c g m) = subst_cm a c g m -> Replay.atomsC f m=m).
Proof.
  apply vl_cm_ind; cbn; intros; try reflexivity.
  all: match goal with E : _ = _ |- _ => first [injection E; clear E; intros | idtac] end.
  all: f_equal; eauto.
Qed.

Section program_rules.
Context (S : site) (HA : allocatable S).
Local Definition FV Γ V A (T : Γ ⊢PLv V : A) := proj1 (SourceFundamental.fundamental S HA) _ _ _ _ T.
Local Definition FC Γ M B (T : Γ ⊢PLc M : B) := proj2 (SourceFundamental.fundamental S HA) _ _ _ _ T.
Local Abbreviation I := (model S).
Local Abbreviation J := (concrete_reindexing S).
Local Abbreviation conjC := (comp S).
Local Abbreviation Veq := (eq_v S).
Local Abbreviation Ceq := (eq_c S).
Local Abbreviation compval := (cc S).
Local Abbreviation valval := (vv S).

Lemma eq_thunks η B w m n :
  Veq η (TU B) w (VThunk m) (VThunk n) <-> Ceq η B w m n.
Proof.
  split.
  - intros [_ [_ (x & y & E & F & H)]]. injection E as <-. injection F as <-. exact H.
  - intro H. destruct (comp_support S _ _ _ _ _ H) as [HL HR]. split; [apply support_thunk,HL|].
    split; [apply support_thunk,HR|]. exists m,n;auto.
Qed.
Lemma eval_peqc η γ δ w B M N : forcing I η γ δ (PEqC B M N) w <->
  Ceq η B w (compval η γ M) (compval η γ N).
Proof. apply eq_thunks. Qed.
Local Abbreviation diagonal_env := (program_bindings S).
Local Abbreviation concrete_extensional := (extensional S HA).
Lemma typed_value Γ V A η w γ γ' : Γ ⊢PLv V : A -> programs I η w Γ γ γ' ->
  Veq η A w (valval η γ V) (valval η γ' V).
Proof. intros T. exact (term_value S HA Γ V A T η w γ γ'). Qed.
Lemma typed_comp Γ M B η w γ γ' : Γ ⊢PLc M : B -> programs I η w Γ γ γ' ->
  Ceq η B w (compval η γ M) (compval η γ' M).
Proof. intros T. exact (term_computation S HA Γ M B T η w γ γ'). Qed.
Lemma compatible η w B m n a b : sc S w m -> sc S w n -> testsame S w m a -> testsame S w n b ->
  Ceq η B w a b -> Ceq η B w m n.
Proof. apply (double_replace S (SourceClosure.comp_object S η B)). Qed.
Lemma silent_eq η w B m n a b : sc S w m -> sc S w n -> silent m a -> silent n b ->
  Ceq η B w a b -> Ceq η B w m n.
Proof. intros Hm Hn H1 H2 R. eapply compatible; try eassumption; apply same_silent; assumption. Qed.
Lemma supported_eq η w B m n : Ceq η B w m n -> sc S w m /\ sc S w n.
Proof. apply comp_support. Qed.

Ltac peqc := intros η w γ δ Hr HG HD HF; apply eval_peqc.

Lemma beta_thunk Γ Δ Φ M B : Γ ⊢PLc M : B -> valid I Γ Δ Φ (PEqC B (Force (VThunk M)) M).
Proof.
  intro T. peqc. pose proof (typed_comp _ _ _ _ _ _ _ T HG) as H. destruct (supported_eq _ _ _ _ _ H) as [Hm _].
  eapply silent_eq; [apply support_force,Hm|exact Hm|apply silent_force|apply silent_done|exact H].
Qed.
Lemma local_support Γ η w γ M B : Γ ⊢PLc M : B -> programs I η w Γ γ γ ->
   sc S w (compval η γ M).
Proof. intros TM HG. apply (proj1 (supported_eq _ _ _ _ _ (typed_comp _ _ _ _ _ _ _ TM HG))). Qed.
Lemma lam_supported Γ η w γ A M B : A::Γ ⊢PLc M : B -> programs I η w Γ γ γ -> sc S w (compval η γ (Lam A M)).
Proof.
  intros T HG f E. cbn [cc trc subst_cm Replay.atomsC]. f_equal.
  eapply source_support_c; [exact T|apply bounded_vl; eapply bound_left,diagonal_env,HG|exact E].
Qed.
Lemma app_supported w m x : sc S w m -> sv S w x -> sc S w (App m x).
Proof. intros H X f F. cbn. now rewrite H,X by exact F. Qed.
Lemma sub_one η γ M V : compval η γ (vsubst1 M V) = compval η (scons (valval η γ V) γ) M.
Proof. unfold cc,vv. rewrite tr_vsub1. unfold vsubst1. rewrite substSubst_cm. apply ext_cm; intros [|i]; reflexivity. Qed.
Lemma sub_two η γ M V W : compval η γ (vsubst2 M V W) =
  compval η (scons (valval η γ W) (scons (valval η γ V) γ)) M.
Proof. unfold cc,vv. rewrite tr_vsub2. unfold vsubst2. rewrite substSubst_cm. apply ext_cm; intros [|[|i]]; reflexivity. Qed.
Lemma sub_type_v η γ M A : compval η γ (tsubstV M A) =
  compval (add_v S (SourceClosure.value_object S η A) η) γ M.
Proof. unfold cc. rewrite tr_tsubV. unfold tsubstV. rewrite substSubst_cm. apply ext_cm; intros [|i]; reflexivity. Qed.
Lemma sub_type_c η γ M B : compval η γ (tsubstC M B) =
  compval (add_c S (SourceClosure.comp_object S η B) η) γ M.
Proof. unfold cc. rewrite tr_tsubC. unfold tsubstC. rewrite substSubst_cm. apply ext_cm; intros [|i]; reflexivity. Qed.

Lemma beta_arrow Γ Δ Φ A M V B : A::Γ ⊢PLc M:B -> Γ ⊢PLv V:A ->
 valid I Γ Δ Φ (PEqC B (App (Lam A M) V) (vsubst1 M V)).
Proof.
 intros TM TV. peqc. pose proof (typed_comp _ _ _ _ _ _ _ (typed_vsubst1 _ _ _ _ _ _ _ TM TV) HG) as H.
 pose proof (typed_value _ _ _ _ _ _ _ TV HG) as Hv.
 rewrite sub_one in H |- *. eapply silent_eq; [|eapply supported_eq,H|apply beta_lam|apply silent_done|exact H].
 apply app_supported; [eapply lam_supported; eassumption|eapply value_support,Hv].
Qed.
Lemma beta_boolean Γ Δ Φ M N B (b : bool) : Γ ⊢PLc M:B -> Γ ⊢PLc N:B ->
 valid I Γ Δ Φ (PEqC B (RecB (if b then VTru else VFls) M N) (if b then M else N)).
Proof.
 intros TM TN. peqc. destruct b.
 - pose proof (typed_comp _ _ _ _ _ _ _ TM HG) as H. eapply silent_eq; [exact (local_support _ _ _ _ _ _ (T_RecB _ _ _ _ _ _ _ (T_True _ _ _) TM TN) HG)|eapply supported_eq,H|apply silent_once;[intro;apply S_RecTrue|reflexivity]|apply silent_done|exact H].
 - pose proof (typed_comp _ _ _ _ _ _ _ TN HG) as H. eapply silent_eq; [exact (local_support _ _ _ _ _ _ (T_RecB _ _ _ _ _ _ _ (T_False _ _ _) TM TN) HG)|eapply supported_eq,H|apply silent_once;[intro;apply S_RecFalse|reflexivity]|apply silent_done|exact H].
Qed.
Lemma beta_pair Γ Δ Φ V W M A A' B : Γ ⊢PLv V:A -> Γ ⊢PLv W:A' -> A'::A::Γ ⊢PLc M:B ->
 valid I Γ Δ Φ (PEqC B (RecProd (VPair V W) M) (vsubst2 M V W)).
Proof.
 intros TV TW TM. peqc. pose proof (typed_comp _ _ _ _ _ _ _ (typed_vsubst2 _ _ _ _ _ _ _ _ _ TM TV TW) HG) as H.
 rewrite sub_two in H |- *. eapply silent_eq; [eapply local_support; [eapply T_RecProd; [eapply T_Pair;eassumption|exact TM]|exact HG]|
 eapply supported_eq,H|apply beta_prod;reflexivity|apply silent_done|exact H].
Qed.
Lemma beta_fixpoint Γ Δ Φ B M : plC B=true -> TU B::Γ ⊢PLc M:B ->
 valid I Γ Δ Φ (PEqC B (Fix B M) (vsubst1 M (VThunk (Fix B M)))).
Proof.
 intros HB TM. peqc. assert (TF:Γ ⊢PLc Fix B M:B) by (apply T_Fix;assumption).
 pose proof (typed_comp _ _ _ _ _ _ _ (typed_vsubst1 _ _ _ _ _ _ _ TM (T_Thunk _ _ _ _ _ TF)) HG) as H.
 rewrite sub_one in H |- *. eapply silent_eq; [eapply local_support; eassumption|eapply supported_eq,H| |apply silent_done|exact H].
 change (silent (compval η γ (Fix B M)) (compval η (scons (VThunk (compval η γ (Fix B M))) γ) M)). rewrite <- beta_fix. apply silent_fix.
Qed.
Lemma beta_computation_type Γ Δ Φ M B B' : shiftC Γ ⊢PLc M:B -> plC B'=true ->
 valid I Γ Δ Φ (PEqC (cinst B B') (TAppC (TLamC M) B') (tsubstC M B')).
Proof.
 intros TM TB. peqc. pose proof (typed_comp _ _ _ _ _ _ _ (typed_tsubstC PL [] Γ M B B' TM TB) HG) as H.
 rewrite sub_type_c in H |- *. eapply silent_eq; [eapply local_support; [eapply T_TAppC; [exact TB|eapply T_TLamC,TM]|exact HG]|
 eapply supported_eq,H|exact (beta_allc S η γ M (SourceClosure.comp_object S η B'))|apply silent_done|exact H].
Qed.
Lemma private_beta η γ w M A : sc S w (compval η γ (tsubstV M A)) ->
 testsame S w (compval η γ (TAppV (TLamV M) A)) (compval η γ (tsubstV M A)).
Proof.
 intros H u E s L. destruct (HA u) as (v & U & Er & Es). rewrite special_v.
 eapply compare_trans; [apply (fresh_steps_observe S u v _ _ s L Es)|]. rewrite sub_type_v.
 pose (P:=SourceClosure.value_object S η A). eapply compare_trans with (K:=store S v) (N:=execute s (compval (add_v S P η) γ M)).
 - intros c _ o. apply silent_prefix, under_strict; [apply L|exact (beta_allv S η γ M P _ (store S v))].
 - apply compare_sym,silent_garbage; [lia|apply support_execute; [apply L|unfold P; rewrite <- sub_type_v; eapply sc_next; eassumption]].
Qed.
Lemma beta_value_type Γ Δ Φ M B A : shiftV Γ ⊢PLc M:B -> plV A=true ->
 valid I Γ Δ Φ (PEqC (vinst B A) (TAppV (TLamV M) A) (tsubstV M A)).
Proof.
 intros TM TA. peqc. pose proof (typed_comp _ _ _ _ _ _ _ (typed_tsubstV PL [] Γ M B A TM TA) HG) as H.
 eapply compatible; [eapply local_support; [eapply T_TAppV; [exact TA|eapply T_TLamV,TM]|exact HG]|
 eapply supported_eq,H|apply private_beta; eapply supported_eq,H|apply same_run|exact H].
Qed.

Lemma cong_argument Γ Δ Φ A B M N V : valid I Γ Δ Φ (PEqC (TArr A B) M N) -> Γ ⊢PLv V:A ->
 valid I Γ Δ Φ (PEqC B (App M V) (App N V)).
Proof.
 intros H TV. peqc. pose proof (proj1 (eval_peqc _ _ _ _ _ _ _) (H η w γ δ Hr HG HD HF)) as Ha.
 pose proof (typed_value _ _ _ _ _ _ _ TV HG) as X.
 apply (proj2 (proj2 Ha) w (stay w) _ _ X X X).
Qed.
Lemma cong_value_type Γ Δ Φ B M N A : valid I Γ Δ Φ (PEqC (TAllV B) M N) -> plV A=true ->
 valid I Γ Δ Φ (PEqC (vinst B A) (TAppV M A) (TAppV N A)).
Proof.
 intros D _. peqc. pose proof (proj1 (eval_peqc _ _ _ _ _ _ _) (D η w γ δ Hr HG HD HF)) as H.
 rewrite !special_v. apply (vinst_sem S B A (diagonal S η)).
 pose (P:=SourceClosure.value_object S η A).
 exact (raw_to_fresh S HA B (diagonal S η) w _ _ P P _ (lawful_diag S η) (span_v S (diagonal S η) A (lawful_diag S η))
   (defined_left S _ _ _ _ _ H) (defined_right S _ _ _ _ _ H) H).
Qed.
Lemma cong_comp_type Γ Δ Φ B M N D : valid I Γ Δ Φ (PEqC (TAllC B) M N) -> plC D=true ->
 valid I Γ Δ Φ (PEqC (cinst B D) (TAppC M D) (TAppC N D)).
Proof.
 intros K _. peqc. pose proof (proj1 (eval_peqc _ _ _ _ _ _ _) (K η w γ δ Hr HG HD HF)) as H.
 apply (cinst_sem S B D (diagonal S η)).
 exact (proj2 (proj2 H) w (stay w) _ _ _ (span_c S (diagonal S η) D (lawful_diag S η))).
Qed.

Lemma cong_boolean Γ Δ Φ V M M' N N' B : Γ ⊢PLv V:TBool ->
 valid I Γ Δ Φ (PEqC B M M') -> valid I Γ Δ Φ (PEqC B N N') ->
 valid I Γ Δ Φ (PEqC B (RecB V M N) (RecB V M' N')).
Proof.
 intros TV D E. peqc.
 pose proof (proj1 (eval_peqc _ _ _ _ _ _ _) (D η w γ δ Hr HG HD HF)) as Hm.
 pose proof (proj1 (eval_peqc _ _ _ _ _ _ _) (E η w γ δ Hr HG HD HF)) as Hn.
 destruct (supported_eq _ _ _ _ _ Hm) as [M1 M2]. destruct (supported_eq _ _ _ _ _ Hn) as [N1 N2].
 destruct (typed_value _ _ _ _ _ _ _ TV HG) as [Hv [_ [[Ev _]|[Ev _]]]].
 all: change (Ceq η B w (RecB (valval η γ V) (compval η γ M) (compval η γ N)) (RecB (valval η γ V) (compval η γ M') (compval η γ N'))); rewrite Ev.
 all: eapply silent_eq; [intros f F;cbn;now rewrite M1,N1 by exact F|intros f F;cbn;now rewrite M2,N2 by exact F|
 apply silent_once; [intro;first [apply S_RecTrue|apply S_RecFalse]|reflexivity]|
 apply silent_once; [intro;first [apply S_RecTrue|apply S_RecFalse]|reflexivity]|assumption].
Qed.
Lemma true_false Γ Δ Φ : valid I Γ Δ Φ (PImp (PEq TBool VTru VFls) PFalse).
Proof. intros η w γ δ Hr HG HD HF u E [_ [_ [[_ C]|[C _]]]]; discriminate. Qed.
Lemma boolean_induction Γ Δ Φ φ : valid I Γ Δ Φ (instP_vl φ VTru) -> valid I Γ Δ Φ (instP_vl φ VFls) ->
 valid I Γ Δ Φ (PAllV TBool φ).
Proof.
 intros T F η w γ δ Hr HG HD HΦ u E x [_ [_ [[-> _]|[-> _]]]].
 - apply (instantiate_value I J φ VTru η γ δ KProp Hr u).
   exact (persists _ _ _ E (T η w γ δ Hr HG HD HΦ)).
 - apply (instantiate_value I J φ VFls η γ δ KProp Hr u).
   exact (persists _ _ _ E (F η w γ δ Hr HG HD HΦ)).
Qed.

Lemma adm_equality Γ Δ Φ B : plC B=true -> valid I Γ Δ Φ (PAdm B B (eqR (TU B))).
Proof.
 intros _ η w γ δ Hr HG HD HF u E m n Hp Hq HT.
 set (P:=SourceClosure.comp_object S η B). split; [exact Hp|split; [exact Hq|]]. apply eq_thunks.
 apply (cself_closed S P u m n Hp Hq).
 intros v F s t Hs Ht [Hl [Hq' Kr]]. apply (HT v F s t Hs Ht).
 split; [exact Hl|split; [exact Hq'|]]. intros z G a b [Ha [Hb HE]].
 apply (Kr z G), eq_thunks, HE.
Qed.

Lemma body_arguments Γ Δ Φ A B M N : A::Γ ⊢PLc N:B ->
 valid I (A::Γ) Δ (map lift_vl Φ) (PEqC B M N) ->
 forall η w γ δ, regular δ -> programs I η w Γ γ γ -> logicals I η w Δ δ δ ->
 (forall ψ, In ψ Φ -> forcing I η γ δ ψ w) -> forall u, next w u -> forall x y,
 Veq η A u x x -> Veq η A u x y ->
 Ceq η B u (compval η (scons x γ) M) (compval η (scons y γ) N).
Proof.
 intros TN D η w γ δ Hr HG HD HF u E x y Hx Hxy.
 pose proof (all_values_intro I J _ _ _ _ _ D η w γ δ Hr HG HD HF u E x Hx) as H.
 pose proof (proj1 (eval_peqc η (scons x γ) δ u B M N) H) as Hbody. eapply (ctrans S (SourceClosure.comp_object S η B) u); [exact Hbody|].
 eapply (typed_comp _ _ _ _ _ _ _ TN). apply programs_add; [eapply programs_future; eassumption|exact Hxy].
Qed.
Lemma xi_arrow Γ Δ Φ A B M N : A::Γ ⨾ Δ ⊢ₗ PEqC B M N:LProp ->
 valid I (A::Γ) Δ (map lift_vl Φ) (PEqC B M N) ->
 valid I Γ Δ Φ (PEqC (TArr A B) (Lam A M) (Lam A N)).
Proof.
 intros HT D. peqc. destruct (PEqC_typed _ _ _ _ _ HT) as [TM TN].
 pose proof (lam_supported _ _ _ _ _ _ _ TM HG) as HM.
 pose proof (lam_supported _ _ _ _ _ _ _ TN HG) as HN.
 split; [exact HM|split; [exact HN|]]. intros u E x y HX HY Hxy.
 eapply silent_eq; [apply app_supported; [eapply sc_next; eassumption|eapply value_support,HX]|
 apply app_supported;[eapply sc_next; eassumption|eapply value_support,HY]|
 apply beta_lam|apply beta_lam|exact (body_arguments _ _ _ _ _ _ _ TN D _ _ _ _ Hr HG HD HF u E x y HX Hxy)].
Qed.

Lemma body_representations_v Γ Δ Φ B M N : shiftV Γ ⊢PLc M:B -> shiftV Γ ⊢PLc N:B ->
 valid I (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) (PEqC B M N) ->
 forall η w γ δ, regular δ -> programs I η w Γ γ γ -> logicals I η w Δ δ δ ->
 (forall ψ, In ψ Φ -> forcing I η γ δ ψ w) -> forall u, next w u -> forall P Q R, value_span S P Q R ->
 complete S (bind_v S P Q R (diagonal S η)) u B (compval (add_v S P η) γ M) (compval (add_v S Q η) γ N).
Proof.
 intros TM TN D η w γ δ Hr HG HD HF u E P Q R HR.
 pose (e:=bind_v S P Q R (diagonal S η)).
 assert (HG' : bindings S (shiftV Γ) e u γ γ).
 { apply bounds_shift_v,diagonal_env; eapply programs_future; eassumption. }
 assert (HE : lawful S e) by (apply lawful_v; [apply lawful_diag|exact HR]).
 pose proof (good_complete S _ _ _ _ _ _ _ (FC _ _ _ TM) HE HG') as [Hm _].
 pose proof (good_complete S _ _ _ _ _ _ _ (FC _ _ _ TN) HE HG') as [_ [Hn Hnr]].
 split; [exact Hm|split; [exact Hn|]].
 eapply (proj1 (proj2 (interpretation_saturated S) B e HE u)); [|exact Hnr].
 apply (proj1 (eval_peqc _ γ δ u B M N)).
 exact (all_vtypes_intro I concrete_extensional J (concrete_specialization S) _ _ _ _ D η w γ δ Hr HG HD HF u E P Corelib.Init.Logic.I).
Qed.
Lemma xi_value_type Γ Δ Φ B M N : shiftV Γ ⨾ shiftLV Δ ⊢ₗ PEqC B M N:LProp ->
 valid I (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) (PEqC B M N) ->
 valid I Γ Δ Φ (PEqC (TAllV B) (TLamV M) (TLamV N)).
Proof.
 intros HT D. peqc. destruct (PEqC_typed _ _ _ _ _ HT) as [TM TN].
 pose proof (local_support _ _ _ _ _ _ (T_TLamV PL [] Γ _ _ TM) HG) as HM.
 pose proof (local_support _ _ _ _ _ _ (T_TLamV PL [] Γ _ _ TN) HG) as HN.
 split; [exact HM|split; [exact HN|]]. intros u E P Q R HR i j Hi Hj.
 eapply (expand S (bind_v S P Q R (diagonal S η))); [apply lawful_v;[apply lawful_diag|exact HR]|
 apply supported_name; [eapply sc_next; eassumption|exact Hi]|apply supported_name; [eapply sc_next; eassumption|exact Hj]|
 apply beta_allv|apply beta_allv|eapply body_representations_v; eassumption].
Qed.
Lemma xi_comp_type Γ Δ Φ B M N : shiftC Γ ⨾ shiftLC Δ ⊢ₗ PEqC B M N:LProp ->
 valid I (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) (PEqC B M N) ->
 valid I Γ Δ Φ (PEqC (TAllC B) (TLamC M) (TLamC N)).
Proof.
 intros HT D. peqc. destruct (PEqC_typed _ _ _ _ _ HT) as [TM TN].
 pose proof (local_support _ _ _ _ _ _ (T_TLamC PL [] Γ _ _ TM) HG) as HM.
 pose proof (local_support _ _ _ _ _ _ (T_TLamC PL [] Γ _ _ TN) HG) as HN.
 split; [exact HM|split; [exact HN|]]. intros u E P Q R HR.
 pose (e:=bind_c S P Q R (diagonal S η)).
 assert (HE : lawful S e) by (apply lawful_c; [apply lawful_diag|exact HR]).
 assert (HG' : bindings S (shiftC Γ) e u γ γ).
 { apply bounds_shift_c,diagonal_env; eapply programs_future; eassumption. }
 pose proof (good_complete S _ _ _ _ _ _ _ (FC _ _ _ TM) HE HG') as [Hm _].
 pose proof (good_complete S _ _ _ _ _ _ _ (FC _ _ _ TN) HE HG') as [_ [Hn Hnr]].
 eapply (expand S e); [exact HE|apply typed_sub_tc; eapply sc_next; eassumption|
 apply typed_sub_tc; eapply sc_next; eassumption|apply beta_allc|apply beta_allc|].
 split; [exact Hm|split; [exact Hn|]].
 eapply (proj1 (proj2 (interpretation_saturated S) B e HE u)); [|exact Hnr].
 apply (proj1 (eval_peqc _ γ δ u B M N)).
 exact (all_ctypes_intro I concrete_extensional J (concrete_specialization S) _ _ _ _ D η w γ δ Hr HG HD HF u E P Corelib.Init.Logic.I).
Qed.

Lemma body2_supported η γ w M x y : sc S w (compval η (scons y (scons x γ)) M) ->
 sc S w (subst_cm (up_vl_vty (up_vl_vty (tv S η))) (up_vl_cty (up_vl_cty (tc S η)))
    (up_vl_vl (up_vl_vl γ)) (trc M)).
Proof.
 intros H f E. specialize (H f E). unfold cc in H. rewrite <- (sub_vl2 (tv S η) (tc S η) γ (trc M) x y) in H.
 exact (proj2 (supports_origin f) _ _ _ _ H).
Qed.
Lemma xi_pair Γ Δ Φ V M N A A' B : Γ ⊢PLv V:TProd A A' ->
 valid I (A'::A::Γ) Δ (map (fun φ=>lift_vl (lift_vl φ)) Φ) (PEqC B M N) ->
 valid I Γ Δ Φ (PEqC B (RecProd V M) (RecProd V N)).
Proof.
 intros TV D. peqc. pose proof (typed_value _ _ _ _ _ _ _ TV HG) as [Hv [_ (x & y & x' & y' & EX & EX' & Hx & Hy)]].
 rewrite EX in EX'. injection EX' as <- <-.
 assert (K : valid I Γ Δ Φ (PAllV A (PAllV A' (PEqC B M N)))).
 { apply (all_values_intro I J), (all_values_intro I J). rewrite map_map. exact D. }
 pose proof (proj1 (eval_peqc η (scons y (scons x γ)) δ w B M N) (K η w γ δ Hr HG HD HF w (stay w) x Hx w (stay w) y Hy)) as H.
 destruct (supported_eq _ _ _ _ _ H) as [Hm Hn].
 eapply silent_eq; [| |apply beta_prod,EX|apply beta_prod,EX|exact H].
 - intros f E. cbn [cc trc subst_cm Replay.atomsC]. rewrite (body2_supported _ _ _ _ _ _ Hm f E). unfold vv in Hv. rewrite (Hv f E). reflexivity.
 - intros f E. cbn [cc trc subst_cm Replay.atomsC]. rewrite (body2_supported _ _ _ _ _ _ Hn f E). unfold vv in Hv. rewrite (Hv f E). reflexivity.
Qed.

Lemma fix_supported Γ η w γ B M : TU B::Γ ⊢PLc M:B -> programs I η w Γ γ γ ->
 sc S w (compval η γ (Fix B M)).
Proof.
 intros TM HG f E. cbn [cc trc subst_cm Replay.atomsC]. f_equal.
 eapply source_support_c; [exact TM|apply bounded_vl; eapply bound_left,diagonal_env,HG|exact E].
Qed.
Lemma xi_fix Γ Δ Φ B M N : TU B::Γ ⨾ Δ ⊢ₗ PEqC B M N:LProp ->
 valid I (TU B::Γ) Δ (map lift_vl Φ) (PEqC B M N) -> valid I Γ Δ Φ (PEqC B (Fix B M) (Fix B N)).
Proof.
 intros HT D. peqc. destruct (PEqC_typed _ _ _ _ _ HT) as [TM TN].
 pose (P:=SourceClosure.comp_object S η B).
 apply (fun H : triple S P P (ceq P) w (compval η γ (Fix B M)) (compval η γ (Fix B N))=>proj2 (proj2 H)).
 eapply fix_induction; [eapply fix_supported; eassumption|eapply fix_supported; eassumption|apply cmono|
 intros u E; apply cself_closed|].
 intros u E a b [HL [HR HE]]. rewrite !beta_fix.
 pose proof (body_arguments _ _ _ _ _ _ _ TN D η w γ δ Hr HG HD HF u E _ _
    (proj2 (eq_thunks _ _ _ _ _) HL) (proj2 (eq_thunks _ _ _ _ _) HE)) as H.
 exact (conj (defined_left S _ _ _ _ _ H) (conj (defined_right S _ _ _ _ _ H) H)).
Qed.

Lemma shifted_relation η γ δ R xs x y w : regular δ ->
 (denote I η (added γ xs) δ (lift_vln (length xs) R) K2 x y w <-> denote I η γ δ R K2 x y w).
Proof.
 intro Hr. exact (rename I J R id id (fun n=>length xs+n) id
    (Traversal.Env I η (added γ xs) δ) (Traversal.Env I η γ δ) (ident I J η)
    (skip_added γ xs) (fun i=>aligned_refl δ i Hr) K2 x y w).
Qed.

Definition recursive_body f := App (Force (ren_vl id id shift f)) (var_vl 0).
Lemma recursive_substitution f m : vsubst1 (recursive_body f) (VThunk m) = App (Force f) (VThunk m).
Proof. unfold recursive_body,vsubst1; cbn. rewrite renSubst_vl. f_equal. f_equal. apply idSubst_vl; reflexivity. Qed.
Lemma recursive_support w f B : sv S w f -> sc S w (Fix B (recursive_body f)).
Proof. intros H g G. unfold recursive_body; cbn; rewrite (proj1 (Replay.atoms_ren g)), H by exact G; reflexivity. Qed.
Lemma function_result η w B f x : Veq η (TU (TArr (TU B) B)) w f f -> Ceq η B w x x ->
 Ceq η B w (App (Force f) (VThunk x)) (App (Force f) (VThunk x)).
Proof.
 intros [_ [_ (m & n & -> & E & F)]] Hx. injection E as <-. pose proof (proj2 (eq_thunks _ _ _ _ _) Hx) as Vx.
 pose proof (proj2 (proj2 F) w (stay w) _ _ Vx Vx Vx) as H.
 eapply silent_eq; [| |apply silent_once; [intro;apply S_App,S_Force|reflexivity]|
 apply silent_once; [intro;apply S_App,S_Force|reflexivity]|exact H].
 all: apply app_supported; [apply support_force;apply F|apply support_thunk;eapply supported_eq,Hx].
Qed.

Lemma relation_fix Γ Δ Φ B B' R : valid I Γ Δ Φ (PAdm B B' R) ->
 valid I Γ Δ Φ (FixClosed B B' R).
Proof.
 intros D η w γ δ Hr HG HD HF. pose proof (D η w γ δ Hr HG HD HF) as Hclosed.
 intros u Eu f Hf v Ev g Hg t Et Hstep.
 pose (P:=SourceClosure.comp_object S η B). pose (Q:=SourceClosure.comp_object S η B').
 pose (K:=restrict_pred S η B B' (denote I η γ δ R K2)).
 pose (body_f:=recursive_body f). pose (body_g:=recursive_body g).
 pose (mf:=Fix (actual_c S η B) body_f). pose (mg:=Fix (actual_c S η B') body_g).
 change (denote I η (added γ [g;f]) δ (lift_vln (length [g;f]) R) K2 (VThunk mf) (VThunk mg) t).
 apply (shifted_relation _ _ _ _ _ _ _ _ Hr).
 assert (Hf' : Veq η (TU (TArr (TU B) B)) t f f) by (eapply (proj1 (interpretation_future S)); [apply future_diag|apply (follow _ _ _ Ev Et)|exact Hf]).
 assert (Hg' : Veq η (TU (TArr (TU B') B')) t g g) by (eapply (proj1 (interpretation_future S)); [apply future_diag|exact Et|exact Hg]).
 assert (H : triple S P Q K t mf mg).
 { apply fix_induction; [apply recursive_support; exact (proj1 Hf')|apply recursive_support;exact (proj1 Hg')|
   apply restrict_mono|intros j Ej;apply (Hclosed j (follow _ _ _ Eu (follow _ _ _ Ev (follow _ _ _ Et Ej))))|].
   intros j Ej a b [Ha [Hb [_ [_ Hrel]]]]. unfold body_f,body_g; rewrite !recursive_substitution.
   pose proof (function_result _ _ _ _ _ (persists (equality S η (TU (TArr (TU B) B)) f f) _ _ Ej Hf') Ha) as A.
   pose proof (function_result _ _ _ _ _ (persists (equality S η (TU (TArr (TU B') B')) g g) _ _ Ej Hg') Hb) as C.
   split; [exact A|split;[exact C|split;[exact A|split;[exact C|]]]].
   set (xs := [VThunk b; VThunk a;g;f]).
   apply (proj1 (shifted_relation η γ δ R xs _ _ j Hr)).
   exact (Hstep j Ej (VThunk a) (proj2 (eq_thunks _ _ _ _ _) Ha) j (stay j) (VThunk b) (proj2 (eq_thunks _ _ _ _ _) Hb)
    j (stay j) (proj2 (shifted_relation η γ δ R xs _ _ j Hr) Hrel)). }
 exact (proj2 (proj2 (proj2 (proj2 H)))).
Qed.


Lemma eta_thunk Γ Δ Φ V B : Γ ⊢PLv V:TU B ->
 valid I Γ Δ Φ (PEq (TU B) (VThunk (Force V)) V).
Proof.
 intros TV η w γ δ Hr HG HD HF. pose proof (typed_value _ _ _ _ _ _ _ TV HG) as [HL [_ (m & n & E & F & H)]].
 rewrite E in F. injection F as <-.
 change (Veq η (TU B) w (VThunk (Force (valval η γ V))) (valval η γ V)).
 rewrite E. apply eq_thunks. pose proof (proj1 (supported_eq _ _ _ _ _ H)) as HS.
 eapply silent_eq; [apply support_force,HS|exact HS|apply silent_force|apply silent_done|exact H].
Qed.

Lemma eta_arr_body Γ M A B : Γ ⊢PLc M:TArr A B ->
 A::Γ ⊢PLc App (ren_cm id id shift M) (var_vl 0):B.
Proof.
 intro T. eapply T_App with (A:=A); [|apply T_Var; reflexivity].
 assert (K : ren_ok id id shift Γ (A::Γ)).
 { intro i. cbn. destruct (nth_error Γ i); [cbn;rewrite rinstId'_vty|]; reflexivity. }
 pose proof (proj2 (typed_ren PL) _ _ _ _ T id id shift _ K) as H. rewrite rinstId'_cty in H. exact H.
Qed.
Lemma eta_v_body Γ M B : Γ ⊢PLc M:TAllV B ->
 shiftV Γ ⊢PLc TAppV (ren_cm shift id id M) (var_vty 0):B.
Proof.
 intro T. set (D:=ren_cty (up_ren shift) id B).
 assert (E : vinst D (var_vty 0)=B).
 { unfold vinst,D. rewrite renSubst_cty. apply idSubst_cty; intros [|i]; reflexivity. }
 rewrite <- E. apply T_TAppV; [reflexivity|].
 exact (proj2 (typed_ren PL) _ _ _ _ T shift id id (shiftV Γ) (fun i=>nth_error_map _ i Γ)).
Qed.
Lemma eta_c_body Γ M B : Γ ⊢PLc M:TAllC B ->
 shiftC Γ ⊢PLc TAppC (ren_cm id shift id M) (var_cty 0):B.
Proof.
 intro T. set (D:=ren_cty id (up_ren shift) B).
 assert (E : cinst D (var_cty 0)=B).
 { unfold cinst,D. rewrite renSubst_cty. apply idSubst_cty; intros [|i]; reflexivity. }
 rewrite <- E. apply T_TAppC; [reflexivity|].
 exact (proj2 (typed_ren PL) _ _ _ _ T id shift id (shiftC Γ) (fun i=>nth_error_map _ i Γ)).
Qed.
Lemma drop_term η γ x M : compval η (scons x γ) (ren_cm id id shift M) = compval η γ M.
Proof. unfold cc. rewrite (proj2 trt_ren),renSubst_cm. reflexivity. Qed.
Lemma drop_vtype η γ P M : compval (add_v S P η) γ (ren_cm shift id id M) = compval η γ M.
Proof. unfold cc. rewrite (proj2 trt_ren),renSubst_cm. reflexivity. Qed.
Lemma drop_ctype η γ P M : compval (add_c S P η) γ (ren_cm id shift id M) = compval η γ M.
Proof. unfold cc. rewrite (proj2 trt_ren),renSubst_cm. reflexivity. Qed.

Lemma eta_arrow Γ Δ Φ M A B : Γ ⊢PLc M:TArr A B ->
 valid I Γ Δ Φ (PEqC (TArr A B) M (Lam A (App (ren_cm id id shift M) (var_vl 0)))).
Proof.
 intros T. peqc. pose proof (typed_comp _ _ _ _ _ _ _ T HG) as HM.
 pose proof (lam_supported _ _ _ _ _ _ _ (eta_arr_body _ _ _ _ T) HG) as HN.
 split; [apply HM|split; [exact HN|]]. intros u E x y HX HY Hxy.
 pose proof (proj2 (proj2 HM) u E x y HX HY Hxy) as H.
 eapply silent_eq; [exact (proj1 (supported_eq η u B _ _ H))|apply app_supported;[eapply sc_next; eassumption|eapply value_support,HY]|apply silent_done| |exact H].
 eapply silent_join; [apply beta_lam|].
 change (silent (App (compval η (scons y γ) (ren_cm id id shift M)) y) (App (compval η γ M) y)).
 rewrite drop_term. apply silent_done.
Qed.

Lemma eta_comp_type Γ Δ Φ M B : Γ ⊢PLc M:TAllC B ->
 valid I Γ Δ Φ (PEqC (TAllC B) M (TLamC (TAppC (ren_cm id shift id M) (var_cty 0)))).
Proof.
 intros T. peqc. pose proof (typed_comp _ _ _ _ _ _ _ T HG) as HM.
 pose proof (local_support _ _ _ _ _ _ (T_TLamC PL [] Γ _ _ (eta_c_body _ _ _ T)) HG) as HN.
 split; [apply HM|split;[exact HN|]]. intros u E P Q R HR.
 pose (e:=bind_c S P Q R (diagonal S η)). pose proof (lawful_c S _ _ _ _ (lawful_diag S η) HR) as HE.
 eapply (expand S e); [exact HE|apply typed_sub_tc; eapply sc_next;[exact E|apply HM]|
 apply typed_sub_tc;eapply sc_next; eassumption|apply silent_done| |].
 - eapply silent_join; [apply beta_allc|]. rewrite special_c,drop_ctype. apply silent_done.
 - split; [eapply specialize_c; eassumption|split;[eapply specialize_c;eassumption|apply (proj2 (proj2 HM) u E P Q R HR)]].
Qed.

Lemma raw_fresh_eq B η w m P i : Ceq η (TAllV B) w m m -> i<length (store S w) ->
 Ceq (add_v S P η) B w (at_name m (vrepr P) i) (perform (fresh_instance (vrepr P)) m).
Proof.
 intros Hm Hi. apply (proj1 (all_closure S B)); [apply supported_name; [apply Hm|exact Hi]|apply support_fresh,Hm|].
 intros u E s t L K Hst.
 pose (T:=SourceClosure.comp_object S (add_v S P η) B).
 destruct (double_refl_tests S (ceq T) (csym S T) (ctrans S T) u s t Hst) as [_ Htt].
 eapply compare_trans; [apply (Hst u (stay u));eapply specialize_v; [exact E|pose proof (store_grows S _ _ E);lia|exact Hm]|].
 eapply change_name; [exact HA|exact Hm|exact E|pose proof (store_grows S _ _ E);lia|exact K|exact Htt].
Qed.
Lemma eta_value_type Γ Δ Φ M B : Γ ⊢PLc M:TAllV B ->
 valid I Γ Δ Φ (PEqC (TAllV B) M (TLamV (TAppV (ren_cm shift id id M) (var_vty 0)))).
Proof.
 intros T. peqc. pose proof (typed_comp _ _ _ _ _ _ _ T HG) as HM.
 pose proof (local_support _ _ _ _ _ _ (T_TLamV PL [] Γ _ _ (eta_v_body _ _ _ T)) HG) as HN.
 split; [apply HM|split; [exact HN|]]. intros u E P Q R HR i j Hi Hj.
 pose (e:=bind_v S P Q R (diagonal S η)). pose proof (lawful_v S _ _ _ _ (lawful_diag S η) HR) as HE.
 eapply (proj2 (proj2 (interpretation_saturated S) B e HE u)); [exact (proj2 (proj2 HM) u E P Q R HR i j Hi Hj)|].
 eapply silent_eq; [apply supported_name; [eapply sc_next; [exact E|apply HM]|exact Hj]|
 apply supported_name; [eapply sc_next; eassumption|exact Hj]|apply silent_done| |].
 - eapply silent_join; [apply beta_allv|]. rewrite special_v, drop_vtype. apply silent_done.
 - apply raw_fresh_eq; [eapply (proj2 (interpretation_future S)); [apply future_diag|exact E|exact HM]|exact Hj].
Qed.

Lemma pair_surjective Γ Δ Φ V A A' : Γ ⊢PLv V:TProd A A' ->
 valid I Γ Δ Φ (PExV A (PExV A' (PEq (TProd A A') (ren_vl id id sh2 V) (VPair (var_vl 1) (var_vl 0))))).
Proof.
 intros TV η w γ δ Hr HG HD HF. pose proof (typed_value _ _ _ _ _ _ _ TV HG) as H.
 destruct H as [Hv [_ (x & y & x' & y' & EX & EX' & Hx & Hy)]]. rewrite EX in EX'; injection EX' as <- <-.
 apply (existential I J _ _ _ _ _ _ Hr). exists x; split; [exact Hx|].
 apply (existential I J _ _ _ _ _ _ Hr). exists y; split; [exact Hy|].
 change (Veq η (TProd A A') w (valval η (scons y (scons x γ)) (ren_vl id id sh2 V)) (VPair x y)).
 replace (valval η (scons y (scons x γ)) (ren_vl id id sh2 V)) with (valval η γ V) by
  (unfold vv; rewrite (proj1 trt_ren),renSubst_vl; reflexivity).
 rewrite EX in Hv |- *. split; [exact Hv|split;[exact Hv|]]. exists x,y,x,y; auto.
Qed.

Lemma error_domain η w B : Ceq η B w Err Err.
Proof.
 pose (P:=SourceClosure.comp_object S η B).
 apply (proj1 (triple_err S P P (ceq P) w (fun u _=>cself_closed S P u))).
Qed.
Lemma error_arrow Γ Δ Φ V A B : plC (TArr A B)=true -> Γ ⊢PLv V:A ->
 valid I Γ Δ Φ (PEqC B (App Err V) Err).
Proof.
 intros _ TV. peqc. eapply silent_eq; [apply app_supported;[apply support_error|eapply value_support,typed_value; eassumption]|
 apply support_error|apply silent_once; [intro;apply S_ErrApp|reflexivity]|apply silent_done|apply error_domain].
Qed.
Lemma error_comp_type Γ Δ Φ D B : plC (TAllC B)=true -> plC D=true ->
 valid I Γ Δ Φ (PEqC (cinst B D) (TAppC Err D) Err).
Proof.
 intros _ _. peqc. eapply silent_eq; [apply typed_sub_tc,support_error|
 apply support_error|apply silent_once; [intro;apply S_ErrAppC|reflexivity]|apply silent_done|apply error_domain].
Qed.
Lemma error_value_type Γ Δ Φ A B : plC (TAllV B)=true -> plV A=true ->
 valid I Γ Δ Φ (PEqC (vinst B A) (TAppV Err A) Err).
Proof.
 intros _ _. peqc. rewrite special_v. eapply compatible; [apply support_fresh,support_error|apply support_error|
 |apply same_run|apply error_domain].
 intros u E s L. destruct (HA u) as (v & U & Er & Es).
 eapply compare_trans; [apply (fresh_steps_observe S u v Err _ s L Es)|].
 eapply compare_trans with (K:=store S v) (N:=execute s Err).
 - intros c _ o. apply silent_prefix,under_strict; [apply L|].
   eapply (silent_join _ (App Err (VName (length (store S u))))); [apply silent_once;[intro;apply S_App,S_ErrAppV|reflexivity]|apply silent_once;[intro;apply S_ErrApp|reflexivity]].
 - apply compare_sym,silent_garbage; [lia|apply support_execute;[apply L|apply support_error]].
Qed.

End program_rules.
Print Assumptions eta_value_type.
Print Assumptions xi_value_type.
Print Assumptions relation_fix.
