(* Soundness of the PL logic in the realizer model: a derivable judgment holds at every
   environment that gives the value variables values in their PERs, the logical variables
   meanings respecting theirs, and makes the hypotheses true. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam Require Export LogicModel.
Import ListNotations.

Definition valid Γ Δ Φ φ : Prop :=
  forall η γ δ, Dwf δ -> GrelP η Γ γ γ -> DrelP η Δ δ δ ->
    (forall ψ, In ψ Φ -> holds η γ δ ψ) -> holds η γ δ φ.

(* ---------- Instantiation ---------- *)

Lemma serel_var η γ δ i : Dwf δ -> serel η γ δ (var_ltm i) (δ i).
Proof.
  intros Hw. unfold serel, sorts. cbn [skof den]. exists (projT2 (δ i)).
  split; [destruct (δ i); reflexivity | rewrite cast_id; apply Hw].
Qed.

Lemma den_inst_vl η γ δ φ V s : Dwf δ ->
  resp s (den η γ δ (instP_vl φ V) s) (den η (scons (subst_uv γ (erv V)) γ) δ φ s).
Proof.
  intros Hw. unfold instP_vl. apply (den_subst φ _ _ _ _ η η γ _ δ δ); [| | intros i; apply serel_var, Hw | exact Hw].
  - split; intros n a b; reflexivity.
  - intros [|n]; reflexivity.
Qed.

Lemma den_inst_vty η γ δ φ A s : Dwf δ ->
  resp s (den η γ δ (instP_vty φ A) s) (den (pconsV (tPV (semV A) η) η) γ δ φ s).
Proof.
  intros Hw. unfold instP_vty. apply (den_subst φ _ _ _ _ η _ γ γ δ δ); [| | intros i; apply serel_var, Hw | exact Hw].
  - split; intros [|n] a b; reflexivity.
  - intros n. cbn. reflexivity.
Qed.

Lemma den_inst_cty η γ δ φ B s : Dwf δ ->
  resp s (den η γ δ (instP_cty φ B) s) (den (pconsC (tPC (semC B) η) η) γ δ φ s).
Proof.
  intros Hw. unfold instP_cty. apply (den_subst φ _ _ _ _ η _ γ γ δ δ); [| | intros i; apply serel_var, Hw | exact Hw].
  - split; intros [|n] a b; reflexivity.
  - intros n. cbn. reflexivity.
Qed.

Lemma den_inst_ltm η γ δ φ e s : Dwf δ ->
  resp s (den η γ δ (instP_ltm φ e) s)
         (den η γ (dcons (skof (sorts δ) e) (den η γ δ e (skof (sorts δ) e)) δ) φ s).
Proof.
  intros Hw. unfold instP_ltm. apply (den_subst φ _ _ _ _ η η γ γ δ); [split; intros n a b; reflexivity | intros n; reflexivity | | exact Hw].
  intros [|i]; [| exact (serel_var η γ δ i Hw)].
  exists (den η γ δ e (skof (sorts δ) e)). split; [reflexivity | apply den_W, Hw].
Qed.

(* ---------- Hypotheses under binders ---------- *)

Lemma holds_lift_vl η γ u δ ψ : Dwf δ -> (holds η (scons u γ) δ (lift_vl ψ) <-> holds η γ δ ψ).
Proof.
  intros Hw. exact (den_ren ψ id id shift id η η (scons u γ) γ δ δ (peq_refl η) (fun n => eq_refl) (Dwf_erel _ Hw) KProp).
Qed.

Lemma holds_lift_vty η (P : VPER) γ δ ψ : Dwf δ -> (holds (pconsV P η) γ δ (lift_vty ψ) <-> holds η γ δ ψ).
Proof.
  intros Hw. exact (den_ren ψ shift id id id (pconsV P η) η γ γ δ δ (peq_refl η) (fun n => eq_refl) (Dwf_erel _ Hw) KProp).
Qed.

Lemma holds_lift_cty η (P : CPER) γ δ ψ : Dwf δ -> (holds (pconsC P η) γ δ (lift_cty ψ) <-> holds η γ δ ψ).
Proof.
  intros Hw. exact (den_ren ψ id shift id id (pconsC P η) η γ γ δ δ (peq_refl η) (fun n => eq_refl) (Dwf_erel _ Hw) KProp).
Qed.

Lemma hyps_map (f : ltm -> ltm) (Φ : list ltm) (H1 H2 : ltm -> Prop) :
  (forall ψ, H2 (f ψ) <-> H1 ψ) -> (forall ψ, In ψ Φ -> H1 ψ) -> forall ψ, In ψ (map f Φ) -> H2 ψ.
Proof. intros E H ψ Hψ. apply in_map_iff in Hψ as (ψ0 & <- & Hin). apply E, H, Hin. Qed.

(* ---------- Equality of computations ---------- *)

Lemma holds_PEqC η γ δ B M N :
  holds η γ δ (PEqC B M N) <-> tPC (semC B) η (subst_uc γ (erc M)) (subst_uc γ (erc N)).
Proof.
  unfold holds, PEqC. cbn [den erv subst_uv]. cbn.
  split; [intros (c & d & E1 & E2 & H); injection E1 as <-; injection E2 as <-; exact H | intros H; do 2 eexists; eauto].
Qed.

(* ---------- Conversion ---------- *)

Lemma skof_lstep e e' : lstep e e' -> forall ks, skof ks e = skof ks e'.
Proof.
  induction 1; intros ks; cbn; try reflexivity.
  - unfold instP_vl. rewrite skof_subst. apply skof_ext. reflexivity.
  - rewrite IHlstep. reflexivity.
  - rewrite IHlstep. reflexivity.
  - rewrite IHlstep. reflexivity.
  - rewrite IHlstep. reflexivity.
Qed.

Lemma den_lstep e e' : lstep e e' -> forall η γ δ s, Dwf δ -> resp s (den η γ δ e s) (den η γ δ e' s).
Proof.
  induction 1; intros η γ δ s Hw; cbn [den].
  - (* β *) apply resp_sym. exact (den_inst_vl η γ δ e V s Hw).
  - destruct s; try exact (dflt_resp _). intros u. apply IHlstep, Hw.
  - exact (IHlstep η γ δ (KArrV s) Hw _).
  - destruct s as [| s | t u]; try exact (dflt_resp _).
    destruct (lsk_eq_dec t (sk τ)); [| intros; apply dflt_resp]. intros x y Hxy.
    eapply resp_trans; [apply IHlstep, Dwf_dcons; [apply (resp_refl_l _ _ _ Hxy) | exact Hw] |].
    apply den_cong; [apply peq_refl | reflexivity |]. intros [|i]; [exists t, x, y; auto | exact (Dwf_erel _ Hw i)].
  - exact (IHlstep η γ δ (KArrL _ s) Hw _ _ (den_W _ _ _ _ _ Hw)).
  - rewrite <- (skof_lstep _ _ H (sorts δ)). exact (den_W e1 η γ δ (KArrL _ s) Hw _ _ (IHlstep η γ δ _ Hw)).
  - destruct s; try exact (dflt_resp _). pose proof (IHlstep η γ δ KProp Hw). cbn in *. tauto.
  - destruct s; try exact (dflt_resp _). pose proof (IHlstep η γ δ KProp Hw). cbn in *. tauto.
  - destruct s; try exact (dflt_resp _).
    split; intros Hφ u Hu; apply (IHlstep η (scons u γ) δ KProp Hw); apply Hφ, Hu.
  - destruct s; try exact (dflt_resp _).
    split; intros Hφ t x Ht Hx Hl; apply (IHlstep η γ (dcons t x δ) KProp (Dwf_dcons _ _ _ Hx Hw)); apply Hφ; assumption.
  - destruct s; try exact (dflt_resp _). split; intros Hφ P; apply (IHlstep _ γ δ KProp Hw); apply Hφ.
  - destruct s; try exact (dflt_resp _). split; intros Hφ P; apply (IHlstep _ γ δ KProp Hw); apply Hφ.
  - destruct s; try exact (dflt_resp _). cbn.
    pose proof (IHlstep η γ δ K2 Hw) as HR. cbn in HR.
    apply closedR_iff; [intros ? ?; reflexivity | intros ? ?; reflexivity |].
    apply restrict_iff; [intros ? ?; reflexivity | intros ? ?; reflexivity | intros c d; apply HR].
Qed.

Lemma lconv_holds φ ψ : lconv φ ψ -> forall η γ δ, Dwf δ -> (holds η γ δ φ <-> holds η γ δ ψ).
Proof.
  induction 1; intros η γ δ Hw.
  - exact (den_lstep _ _ H η γ δ KProp Hw).
  - reflexivity.
  - symmetry. apply IHlconv, Hw.
  - rewrite (IHlconv1 _ _ _ Hw). apply IHlconv2, Hw.
Qed.

(* ---------- Structural rules ---------- *)

Lemma sound_Conv Γ Δ Φ φ ψ : valid Γ Δ Φ φ -> lconv φ ψ -> valid Γ Δ Φ ψ.
Proof. intros H Hc η γ δ Hw HG HD HΦ. apply (lconv_holds _ _ Hc _ _ _ Hw), H; assumption. Qed.

Lemma sound_ImpI Γ Δ Φ φ ψ : valid Γ Δ (φ :: Φ) ψ -> valid Γ Δ Φ (φ ⇒ ψ).
Proof.
  intros H η γ δ Hw HG HD HΦ Hφ. apply H; [assumption | assumption | assumption |].
  intros χ [<- | Hin]; [exact Hφ | apply HΦ, Hin].
Qed.

Lemma sound_ImpE Γ Δ Φ φ ψ : valid Γ Δ Φ (φ ⇒ ψ) -> valid Γ Δ Φ φ -> valid Γ Δ Φ ψ.
Proof. intros H1 H2 η γ δ Hw HG HD HΦ. exact (H1 η γ δ Hw HG HD HΦ (H2 η γ δ Hw HG HD HΦ)). Qed.

Lemma sound_AllVI Γ Δ Φ A φ : valid (A :: Γ) Δ (map lift_vl Φ) φ -> valid Γ Δ Φ (∀ᵥ A, φ).
Proof.
  intros H η γ δ Hw HG HD HΦ u Hu. apply H; [exact Hw | apply GrelP_cons; assumption | exact HD |].
  apply (hyps_map lift_vl Φ (holds η γ δ)); [intros ψ; apply holds_lift_vl, Hw | exact HΦ].
Qed.

Lemma sound_AllVE Γ Δ Φ A φ V : valid Γ Δ Φ (∀ᵥ A, φ) -> Γ ⊢PLv V : A -> valid Γ Δ Φ (instP_vl φ V).
Proof.
  intros H HV η γ δ Hw HG HD HΦ. apply (den_inst_vl η γ δ φ V KProp Hw).
  exact (H η γ δ Hw HG HD HΦ _ (fund_val _ _ _ _ _ _ HV HG)).
Qed.

Lemma sound_AllLI Γ Δ Φ τ φ : valid Γ (τ :: Δ) (map lift_ltm Φ) φ -> valid Γ Δ Φ (∀ₗ τ, φ).
Proof.
  intros H η γ δ Hw HG HD HΦ t x Ht Hx Hl. subst t.
  apply H; [apply Dwf_dcons; assumption | exact HG | apply DrelP_cons; assumption |].
  apply (hyps_map lift_ltm Φ (holds η γ δ)); [intros ψ; apply holds_lift, Hw | exact HΦ].
Qed.

Lemma sound_AllLE Γ Δ Φ τ φ e : valid Γ Δ Φ (∀ₗ τ, φ) -> Γ ⨾ Δ ⊢ₗ e : τ -> valid Γ Δ Φ (instP_ltm φ e).
Proof.
  intros H He η γ δ Hw HG HD HΦ. apply (den_inst_ltm η γ δ φ e KProp Hw).
  rewrite (skof_typed _ _ _ _ He _ (proj1 (DrelP_sorts _ _ _ _ HD))).
  apply (H η γ δ Hw HG HD HΦ); [reflexivity | apply den_W, Hw | exact (den_lper _ _ _ _ He _ _ _ _ _ HG HD)].
Qed.

Lemma sound_AllTVI Γ Δ Φ φ : valid (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) φ -> valid Γ Δ Φ (PAllTV φ).
Proof.
  intros H η γ δ Hw HG HD HΦ P. apply H; [exact Hw | apply GrelP_shiftV, HG | apply DrelP_shiftV, HD |].
  apply (hyps_map lift_vty Φ (holds η γ δ)); [intros ψ; apply holds_lift_vty, Hw | exact HΦ].
Qed.

Lemma sound_AllTVE Γ Δ Φ φ A : valid Γ Δ Φ (PAllTV φ) -> valid Γ Δ Φ (instP_vty φ A).
Proof.
  intros H η γ δ Hw HG HD HΦ. apply (den_inst_vty η γ δ φ A KProp Hw).
  exact (H η γ δ Hw HG HD HΦ (tPV (semV A) η)).
Qed.

Lemma sound_AllTCI Γ Δ Φ φ : valid (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) φ -> valid Γ Δ Φ (PAllTC φ).
Proof.
  intros H η γ δ Hw HG HD HΦ P. apply H; [exact Hw | apply GrelP_shiftC, HG | apply DrelP_shiftC, HD |].
  apply (hyps_map lift_cty Φ (holds η γ δ)); [intros ψ; apply holds_lift_cty, Hw | exact HΦ].
Qed.

Lemma sound_AllTCE Γ Δ Φ φ B : valid Γ Δ Φ (PAllTC φ) -> valid Γ Δ Φ (instP_cty φ B).
Proof.
  intros H η γ δ Hw HG HD HΦ. apply (den_inst_cty η γ δ φ B KProp Hw).
  exact (H η γ δ Hw HG HD HΦ (tPC (semC B) η)).
Qed.

Lemma sound_Refl Γ Δ Φ A V : Γ ⊢PLv V : A -> valid Γ Δ Φ (V =[A] V).
Proof. intros HV η γ δ Hw HG HD HΦ. exact (fund_val _ _ _ _ _ _ HV HG). Qed.

Lemma sound_Subst Γ Δ Φ A V W φ :
  A :: Γ ⨾ Δ ⊢ₗ φ : LProp -> valid Γ Δ Φ (V =[A] W) -> valid Γ Δ Φ (instP_vl φ V) -> valid Γ Δ Φ (instP_vl φ W).
Proof.
  intros Hφ H1 H2 η γ δ Hw HG HD HΦ.
  pose proof (H1 η γ δ Hw HG HD HΦ) as HVW. pose proof (H2 η γ δ Hw HG HD HΦ) as HV.
  apply (den_inst_vl η γ δ φ V KProp Hw) in HV. apply (den_inst_vl η γ δ φ W KProp Hw).
  exact (proj1 (den_lper _ _ _ _ Hφ η _ _ δ δ (GrelP_cons _ _ _ _ _ _ _ HG HVW) HD) HV).
Qed.

(* ---------- Equational rules ---------- *)

Lemma sub1 γ M v : subst_uc γ (usubst1 M v) = subst_uc (scons (subst_uv γ v) γ) M.
Proof. unfold usubst1. rewrite substSubst_uc. apply ext_uc. intros [|n]; reflexivity. Qed.

Lemma sub2 γ M v w : subst_uc γ (usubst2 M v w) = subst_uc (scons (subst_uv γ w) (scons (subst_uv γ v) γ)) M.
Proof. unfold usubst2. rewrite substSubst_uc. apply ext_uc. intros [|[|n]]; reflexivity. Qed.

Lemma beta_step γ M v : UApp (ULam (subst_uc (up_uv_uv γ) M)) v ⤳* subst_uc (scons v γ) M.
Proof. rewrite <- usubst1_up. apply ustep1, US_Beta. Qed.

Lemma per_step (P : CPER) M N M' N' : M ⤳ N -> M' ⤳ N' -> P N N' -> P M M'.
Proof. intros H H'. apply per_expand; apply ustep1; assumption. Qed.

Lemma PEqC_typed Γ Δ B M N : Γ ⨾ Δ ⊢ₗ PEqC B M N : LProp -> Γ ⊢PLc M : B /\ Γ ⊢PLc N : B.
Proof.
  intros H. inversion H; subst.
  match goal with H1 : vtyped _ _ _ (VThunk M) _, H2 : vtyped _ _ _ (VThunk N) _ |- _ =>
    inversion H1; inversion H2; subst; auto end.
Qed.

Lemma req_rconsV_rel P Q R R' ρ : vrel_iff R R' -> req (rconsV P Q R ρ) (rconsV P Q R' ρ).
Proof. intros E. split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]]; [intros [|n]; [exact E | intros ? ?; reflexivity] | intros n ? ?; reflexivity]. Qed.

Lemma req_rconsC_rel P Q R R' ρ : crel_iff R R' -> req (rconsC P Q R ρ) (rconsC P Q R' ρ).
Proof. intros E. split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]]; [intros n ? ?; reflexivity | intros [|n]; [exact E | intros ? ?; reflexivity]]. Qed.

Ltac peqc := intros η γ δ Hw HG HD HΦ; apply holds_PEqC.

Lemma sound_BetaU Γ Δ Φ M B : Γ ⊢PLc M : B -> valid Γ Δ Φ (PEqC B (Force (VThunk M)) M).
Proof. intros HM. peqc. apply (per_expand _ _ _ _ _ (force_step _) (USt_refl _)), (fund_comp _ _ _ _ _ _ HM HG). Qed.

Lemma sound_BetaLam Γ Δ Φ A M V B :
  A :: Γ ⊢PLc M : B -> Γ ⊢PLv V : A -> valid Γ Δ Φ (PEqC B (App (Lam A M) V) (vsubst1 M V)).
Proof.
  intros HM HV. peqc. rewrite erase_vsubst1, sub1. cbn [erc subst_uc].
  apply (per_expand _ _ _ _ _ (beta_step _ _ _) (USt_refl _)).
  apply (fund_comp _ _ _ _ _ _ HM). apply GrelP_cons; [exact HG | exact (fund_val _ _ _ _ _ _ HV HG)].
Qed.

Lemma sound_BetaTV Γ Δ Φ M B A :
  shiftV Γ ⊢PLc M : B -> plV A = true -> valid Γ Δ Φ (PEqC (vinst B A) (TAppV (TLamV M) A) (tsubstV M A)).
Proof.
  intros HM HA. peqc. rewrite erase_tsubstV. cbn [erc].
  exact (fund_comp _ (TAppV (TLamV M) A) _ _ _ _ (T_TAppV PL [] Γ (TLamV M) B A HA (T_TLamV PL [] Γ M B HM)) HG).
Qed.

Lemma sound_BetaTC Γ Δ Φ M B B' :
  shiftC Γ ⊢PLc M : B -> plC B' = true -> valid Γ Δ Φ (PEqC (cinst B B') (TAppC (TLamC M) B') (tsubstC M B')).
Proof.
  intros HM HB. peqc. rewrite erase_tsubstC. cbn [erc].
  exact (fund_comp _ (TAppC (TLamC M) B') _ _ _ _ (T_TAppC PL [] Γ (TLamC M) B B' HB (T_TLamC PL [] Γ M B HM)) HG).
Qed.

Lemma sound_BetaTrue Γ Δ Φ M N B : Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> valid Γ Δ Φ (PEqC B (RecB VTru M N) M).
Proof.
  intros HM HN. peqc. cbn [erc erv subst_uc subst_uv].
  apply (per_expand _ _ _ _ _ (ustep1 _ _ (US_RecT _ _)) (USt_refl _)), (fund_comp _ _ _ _ _ _ HM HG).
Qed.

Lemma sound_BetaFalse Γ Δ Φ M N B : Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> valid Γ Δ Φ (PEqC B (RecB VFls M N) N).
Proof.
  intros HM HN. peqc. cbn [erc erv subst_uc subst_uv].
  apply (per_expand _ _ _ _ _ (ustep1 _ _ (US_RecF _ _)) (USt_refl _)), (fund_comp _ _ _ _ _ _ HN HG).
Qed.

Lemma sound_BetaProd Γ Δ Φ V W M A A' B :
  Γ ⊢PLv V : A -> Γ ⊢PLv W : A' -> A' :: A :: Γ ⊢PLc M : B ->
  valid Γ Δ Φ (PEqC B (RecProd (VPair V W) M) (vsubst2 M V W)).
Proof.
  intros HV HW HM. peqc. rewrite erase_vsubst2, sub2. cbn [erc erv subst_uc subst_uv].
  apply (per_expand _ _ _ _ _ (ustep1 _ _ (US_RecProd _ _ _)) (USt_refl _)). rewrite usubst2_up.
  apply (fund_comp _ _ _ _ _ _ HM). apply GrelP_cons; [apply GrelP_cons; [exact HG |] |];
    [exact (fund_val _ _ _ _ _ _ HV HG) | exact (fund_val _ _ _ _ _ _ HW HG)].
Qed.

Lemma sound_Fix Γ Δ Φ B M :
  plC B = true -> TU B :: Γ ⊢PLc M : B -> valid Γ Δ Φ (PEqC B (Fix B M) (vsubst1 M (VThunk (Fix B M)))).
Proof.
  intros HB HM. peqc. rewrite erase_vsubst1, sub1. cbn [erc erv subst_uc subst_uv].
  apply (per_expand _ _ _ _ _ (ustep1 _ _ (US_Fix _)) (USt_refl _)). rewrite usubst1_up.
  apply (fund_comp _ _ _ _ _ _ HM). apply GrelP_cons; [exact HG |].
  exact (fund_val _ (VThunk (Fix B M)) _ _ _ _ (T_Thunk PL [] Γ (Fix B M) B (T_Fix PL [] Γ B M HB HM)) HG).
Qed.

Lemma sound_EtaU Γ Δ Φ V B : Γ ⊢PLv V : TU B -> valid Γ Δ Φ (VThunk (Force V) =[TU B] V).
Proof.
  intros HV η γ δ Hw HG HD HΦ. pose proof (fund_val _ _ _ _ _ _ HV HG) as (c & c' & E1 & E2 & Hc).
  rewrite E1 in E2. injection E2 as <-.
  unfold holds. cbn [den erv erc subst_uv subst_uc]. rewrite E1. exists (UForce (UThunk c)), c.
  split; [reflexivity | split; [reflexivity |]].
  exact (per_expand _ _ _ _ _ (force_step c) (USt_refl _) Hc).
Qed.

Lemma eta_body γ X w :
  usubst1 (UApp (subst_uc (up_uv_uv γ) (ren_uc shift X)) (var_uv 0)) w = UApp (subst_uc γ X) w.
Proof.
  unfold usubst1. cbn [subst_uc subst_uv scons]. f_equal.
  rewrite substSubst_uc, renSubst_uc. apply ext_uc. intros n. unfold funcomp, up_uv_uv, funcomp. cbn.
  rewrite renSubst_uv. apply instId'_uv.
Qed.

Lemma sound_EtaArr Γ Δ Φ M A B :
  Γ ⊢PLc M : TArr A B -> valid Γ Δ Φ (PEqC (TArr A B) M (Lam A (App (ren_cm id id shift M) (var_vl 0)))).
Proof.
  intros HM. peqc. pose proof (fund_comp _ _ _ _ _ _ HM HG) as Hm.
  cbn [erc erv subst_uc subst_uv]. rewrite (proj2 erase_ren).
  intros v w Hv Hw' Hvw. apply (per_expand _ _ _ _ _ (USt_refl _) (ustep1 _ _ (US_Beta _ _))).
  rewrite eta_body. exact (Hm v w Hv Hw' Hvw).
Qed.

Lemma sound_EtaTV Γ Δ Φ M B :
  Γ ⊢PLc M : TAllV B -> valid Γ Δ Φ (PEqC (TAllV B) M (TLamV (TAppV (ren_cm shift id id M) (var_vty 0)))).
Proof.
  intros HM. peqc. cbn [erc]. rewrite (proj2 erase_ren), rinstId'_uc. exact (fund_comp _ _ _ _ _ _ HM HG).
Qed.

Lemma sound_EtaTC Γ Δ Φ M B :
  Γ ⊢PLc M : TAllC B -> valid Γ Δ Φ (PEqC (TAllC B) M (TLamC (TAppC (ren_cm id shift id M) (var_cty 0)))).
Proof.
  intros HM. peqc. cbn [erc]. rewrite (proj2 erase_ren), rinstId'_uc. exact (fund_comp _ _ _ _ _ _ HM HG).
Qed.

Lemma sound_SurjPair Γ Δ Φ V A A' :
  Γ ⊢PLv V : TProd A A' ->
  valid Γ Δ Φ (∃ᵥ A, ∃ᵥ A', (ren_vl id id sh2 V =[TProd A A'] VPair (var_vl 1) (var_vl 0))).
Proof.
  intros HV η γ δ Hw HG HD HΦ. pose proof (fund_val _ _ _ _ _ _ HV HG) as Hp.
  pose proof Hp as (a & b & a' & b' & E1 & E2 & Ha & Hb). rewrite E1 in E2. injection E2 as <- <-.
  apply (holds_PExV _ _ _ _ _ Hw). exists a. split; [exact (vdom_l _ _ _ Ha) |].
  apply (holds_PExV _ _ _ _ _ Hw). exists b. split; [exact (vdom_l _ _ _ Hb) |].
  unfold holds. cbn [den erv subst_uv]. rewrite (proj1 erase_ren), renSubst_uv.
  change (tPV (semV (TProd A A')) η (subst_uv γ (erv V)) (UPair a b)).
  rewrite E1 in Hp |- *. exact Hp.
Qed.

(* ---------- Congruence ---------- *)

Lemma sound_CongApp Γ Δ Φ A B M N V :
  valid Γ Δ Φ (PEqC (TArr A B) M N) -> Γ ⊢PLv V : A -> valid Γ Δ Φ (PEqC B (App M V) (App N V)).
Proof.
  intros H HV η γ δ Hw HG HD HΦ. apply holds_PEqC. pose proof (proj1 (holds_PEqC _ _ _ _ _ _) (H η γ δ Hw HG HD HΦ)) as Hmn.
  pose proof (fund_val _ _ _ _ _ _ HV HG) as Hv. exact (Hmn _ _ Hv Hv Hv).
Qed.

Lemma sound_CongTAppV Γ Δ Φ B M N A :
  valid Γ Δ Φ (PEqC (TAllV B) M N) -> plV A = true -> valid Γ Δ Φ (PEqC (vinst B A) (TAppV M A) (TAppV N A)).
Proof.
  intros H _ η γ δ Hw HG HD HΦ. apply holds_PEqC. pose proof (proj1 (holds_PEqC _ _ _ _ _ _) (H η γ δ Hw HG HD HΦ)) as Hmn.
  cbn [erc]. set (PA := tPV (semV A) η).
  pose proof (Hmn PA PA PA (vsat_per PA)) as H1.
  apply (tRC_id (semC (vinst B A))), (sem_vinst B A (diag η)).
  apply (tRC_ext _ _ _ (req_rconsV_rel _ _ _ _ _ (fun v w => iff_sym (tRV_id (semV A) η v w)))). exact H1.
Qed.

Lemma sound_CongTAppC Γ Δ Φ B M N B' :
  valid Γ Δ Φ (PEqC (TAllC B) M N) -> plC B' = true -> valid Γ Δ Φ (PEqC (cinst B B') (TAppC M B') (TAppC N B')).
Proof.
  intros H _ η γ δ Hw HG HD HΦ. apply holds_PEqC. pose proof (proj1 (holds_PEqC _ _ _ _ _ _) (H η γ δ Hw HG HD HΦ)) as Hmn.
  cbn [erc]. set (PB := tPC (semC B') η).
  pose proof (Hmn PB PB PB (csat_per PB) (closedR_per PB)) as H1.
  apply (tRC_id (semC (cinst B B'))), (sem_cinst B B' (diag η)).
  apply (tRC_ext _ _ _ (req_rconsC_rel _ _ _ _ _ (fun c d => iff_sym (tRC_id (semC B') η c d)))). exact H1.
Qed.

Lemma sound_CongRecB Γ Δ Φ V M M' N N' B :
  Γ ⊢PLv V : TBool -> valid Γ Δ Φ (PEqC B M M') -> valid Γ Δ Φ (PEqC B N N') ->
  valid Γ Δ Φ (PEqC B (RecB V M N) (RecB V M' N')).
Proof.
  intros HV H1 H2 η γ δ Hw HG HD HΦ. apply holds_PEqC.
  pose proof (proj1 (holds_PEqC _ _ _ _ _ _) (H1 η γ δ Hw HG HD HΦ)) as HM.
  pose proof (proj1 (holds_PEqC _ _ _ _ _ _) (H2 η γ δ Hw HG HD HΦ)) as HN.
  pose proof (fund_val _ _ _ _ _ _ HV HG) as Hv. cbn [erc subst_uc].
  destruct Hv as [[-> _] | [-> _]].
  - exact (per_step _ _ _ _ _ (US_RecT _ _) (US_RecT _ _) HM).
  - exact (per_step _ _ _ _ _ (US_RecF _ _) (US_RecF _ _) HN).
Qed.

(* ---------- Congruence under binders ---------- *)

Lemma sound_XiLam Γ Δ Φ A B M N :
  A :: Γ ⨾ Δ ⊢ₗ PEqC B M N : LProp -> valid (A :: Γ) Δ (map lift_vl Φ) (PEqC B M N) ->
  valid Γ Δ Φ (PEqC (TArr A B) (Lam A M) (Lam A N)).
Proof.
  intros HT H η γ δ Hw HG HD HΦ. destruct (PEqC_typed _ _ _ _ _ HT) as [_ HN].
  apply holds_PEqC. cbn [erc subst_uc]. intros v w Hv Hw' Hvw.
  apply (per_expand _ _ _ _ _ (beta_step _ _ _) (beta_step _ _ _)).
  assert (HM : tPC (semC B) η (subst_uc (scons v γ) (erc M)) (subst_uc (scons v γ) (erc N))).
  { apply (proj1 (holds_PEqC η (scons v γ) δ B M N)), H; [exact Hw | apply GrelP_cons; assumption | exact HD |].
    apply (hyps_map lift_vl Φ (holds η γ δ)); [intros ψ; apply holds_lift_vl, Hw | exact HΦ]. }
  exact (cper_trans _ _ _ _ HM (fund_comp _ _ _ _ _ _ HN (GrelP_cons _ _ _ _ _ _ _ HG Hvw))).
Qed.

Lemma sound_XiTLamV Γ Δ Φ B M N :
  shiftV Γ ⨾ shiftLV Δ ⊢ₗ PEqC B M N : LProp -> valid (shiftV Γ) (shiftLV Δ) (map lift_vty Φ) (PEqC B M N) ->
  valid Γ Δ Φ (PEqC (TAllV B) (TLamV M) (TLamV N)).
Proof.
  intros HT H η γ δ Hw HG HD HΦ. destruct (PEqC_typed _ _ _ _ _ HT) as [_ HN].
  apply holds_PEqC. cbn [erc]. intros P Q R HR.
  assert (HM : tPC (semC B) (pconsV P η) (subst_uc γ (erc M)) (subst_uc γ (erc N))).
  { apply (proj1 (holds_PEqC (pconsV P η) γ δ B M N)), H; [exact Hw | apply GrelP_shiftV, HG | apply DrelP_shiftV, HD |].
    apply (hyps_map lift_vty Φ (holds η γ δ)); [intros ψ; apply holds_lift_vty, Hw | exact HΦ]. }
  set (ρ := rconsV P Q R (diag η)).
  assert (Hρ : wf ρ) by (apply wf_rconsV; [exact HR | apply wf_diag]).
  pose proof (proj2 fundamental _ _ _ _ HN ρ γ γ Hρ (Grel_shiftV _ _ _ _ _ _ _ (GrelP_Grel _ _ _ _ HG))) as Hn.
  destruct (tRC_sat (semC B) ρ Hρ) as [Hl _]. exact (Hl _ _ _ HM Hn).
Qed.

Lemma sound_XiTLamC Γ Δ Φ B M N :
  shiftC Γ ⨾ shiftLC Δ ⊢ₗ PEqC B M N : LProp -> valid (shiftC Γ) (shiftLC Δ) (map lift_cty Φ) (PEqC B M N) ->
  valid Γ Δ Φ (PEqC (TAllC B) (TLamC M) (TLamC N)).
Proof.
  intros HT H η γ δ Hw HG HD HΦ. destruct (PEqC_typed _ _ _ _ _ HT) as [_ HN].
  apply holds_PEqC. cbn [erc]. intros P Q R HR HC.
  assert (HM : tPC (semC B) (pconsC P η) (subst_uc γ (erc M)) (subst_uc γ (erc N))).
  { apply (proj1 (holds_PEqC (pconsC P η) γ δ B M N)), H; [exact Hw | apply GrelP_shiftC, HG | apply DrelP_shiftC, HD |].
    apply (hyps_map lift_cty Φ (holds η γ δ)); [intros ψ; apply holds_lift_cty, Hw | exact HΦ]. }
  set (ρ := rconsC P Q R (diag η)).
  assert (Hρ : wf ρ) by (apply wf_rconsC; [exact HR | exact HC | apply wf_diag]).
  pose proof (proj2 fundamental _ _ _ _ HN ρ γ γ Hρ (Grel_shiftC _ _ _ _ _ _ _ (GrelP_Grel _ _ _ _ HG))) as Hn.
  destruct (tRC_sat (semC B) ρ Hρ) as [Hl _]. exact (Hl _ _ _ HM Hn).
Qed.

Lemma sound_XiProd Γ Δ Φ V M N A A' B :
  Γ ⊢PLv V : TProd A A' -> valid (A' :: A :: Γ) Δ (map (fun φ => lift_vl (lift_vl φ)) Φ) (PEqC B M N) ->
  valid Γ Δ Φ (PEqC B (RecProd V M) (RecProd V N)).
Proof.
  intros HV H η γ δ Hw HG HD HΦ. apply holds_PEqC.
  pose proof (fund_val _ _ _ _ _ _ HV HG) as Hv.
  pose proof Hv as (a & b & a' & b' & E1 & E2 & Ha & Hb). rewrite E1 in E2. injection E2 as <- <-.
  cbn [erc subst_uc]. rewrite E1.
  apply (per_step _ _ _ _ _ (US_RecProd _ _ _) (US_RecProd _ _ _)). rewrite !usubst2_up.
  apply (proj1 (holds_PEqC η (scons b (scons a γ)) δ B M N)), H; [exact Hw | apply GrelP_cons; [apply GrelP_cons |]; assumption | exact HD |].
  apply (hyps_map (fun φ => lift_vl (lift_vl φ)) Φ (holds η γ δ)); [| exact HΦ].
  intros ψ. rewrite (holds_lift_vl _ _ _ _ _ Hw). apply holds_lift_vl, Hw.
Qed.

Lemma sound_XiFix Γ Δ Φ B M N :
  TU B :: Γ ⨾ Δ ⊢ₗ PEqC B M N : LProp -> valid (TU B :: Γ) Δ (map lift_vl Φ) (PEqC B M N) ->
  valid Γ Δ Φ (PEqC B (Fix B M) (Fix B N)).
Proof.
  intros HT H η γ δ Hw HG HD HΦ. destruct (PEqC_typed _ _ _ _ _ HT) as [_ HN].
  apply holds_PEqC. cbn [erc subst_uc].
  set (M1 := subst_uc (up_uv_uv γ) (erc M)). set (N1 := subst_uc (up_uv_uv γ) (erc N)).
  apply per_fix_approx. intros n. induction n as [| n IH]; [apply per_fix0 |].
  apply (per_expand _ _ _ _ _ (fixN_step n M1) (fixN_step n N1)). unfold M1, N1. rewrite !usubst1_up.
  assert (Hu : tPV (semV (TU B)) η (UThunk (UFixN n M1)) (UThunk (UFixN n M1)))
    by (exact (thunk_dom _ _ _ (cdom_l _ _ _ IH))).
  assert (HM : tPC (semC B) η (subst_uc (scons (UThunk (UFixN n M1)) γ) (erc M))
                               (subst_uc (scons (UThunk (UFixN n M1)) γ) (erc N))).
  { apply (proj1 (holds_PEqC η (scons (UThunk (UFixN n M1)) γ) δ B M N)), H; [exact Hw | apply GrelP_cons; assumption | exact HD |].
    apply (hyps_map lift_vl Φ (holds η γ δ)); [intros ψ; apply holds_lift_vl, Hw | exact HΦ]. }
  refine (cper_trans _ _ _ _ HM (fund_comp _ _ _ _ _ _ HN (GrelP_cons _ _ _ _ _ _ _ HG _))).
  exists (UFixN n M1), (UFixN n N1). auto.
Qed.

(* ---------- ℧ and booleans ---------- *)

Lemma sound_ErrApp Γ Δ Φ V A B :
  plC (TArr A B) = true -> Γ ⊢PLv V : A -> valid Γ Δ Φ (PEqC B (App Err V) Err).
Proof. intros _ _. peqc. cbn [erc subst_uc]. apply (per_expand _ _ _ _ _ (ustep1 _ _ (US_ErrApp _)) (USt_refl _)), per_err. Qed.

Lemma sound_ErrAppV Γ Δ Φ A B :
  plC (TAllV B) = true -> plV A = true -> valid Γ Δ Φ (PEqC (vinst B A) (TAppV Err A) Err).
Proof. intros _ _. peqc. apply per_err. Qed.

Lemma sound_ErrAppC Γ Δ Φ B B' :
  plC (TAllC B) = true -> plC B' = true -> valid Γ Δ Φ (PEqC (cinst B B') (TAppC Err B') Err).
Proof. intros _ _. peqc. apply per_err. Qed.

Lemma sound_IndB Γ Δ Φ φ :
  valid Γ Δ Φ (instP_vl φ VTru) -> valid Γ Δ Φ (instP_vl φ VFls) -> valid Γ Δ Φ (∀ᵥ TBool, φ).
Proof.
  intros H1 H2 η γ δ Hw HG HD HΦ u [[-> _] | [-> _]].
  - exact (proj1 (den_inst_vl η γ δ φ VTru KProp Hw) (H1 η γ δ Hw HG HD HΦ)).
  - exact (proj1 (den_inst_vl η γ δ φ VFls KProp Hw) (H2 η γ δ Hw HG HD HΦ)).
Qed.

Lemma sound_TrueNeFalse Γ Δ Φ : valid Γ Δ Φ (¬ (VTru =[TBool] VFls)).
Proof. intros η γ δ Hw HG HD HΦ H. exfalso. destruct H as [[_ E] | [E _]]; discriminate. Qed.

(* ---------- Parametricity: identity extension ---------- *)

Lemma srenv_eq_wf η γ δ : wf (srenv η γ δ eqEnv).
Proof. exact (wf_req _ _ (req_sym _ _ (srenv_eqEnv η γ δ)) (wf_diag η)). Qed.

Lemma sound_IdExtV Γ Δ Φ A V W :
  Γ ⊢PLv V : A -> Γ ⊢PLv W : A -> valid Γ Δ Φ (app2 (relV A eqEnv) V W ⟺ V =[A] W).
Proof.
  intros HV HW η γ δ Hw HG HD HΦ. apply (holds_PIff _ _ _ _ _ Hw).
  pose proof (srenv_eqEnv η γ δ) as (EL & ER & _).
  pose proof (fund_val _ _ _ _ _ _ HV HG) as Hv. pose proof (fund_val _ _ _ _ _ _ HW HG) as Hw2.
  change (den η γ δ (relV A eqEnv) K2 (subst_uv γ (erv V)) (subst_uv γ (erv W)) <->
          tPV (semV A) η (subst_uv γ (erv V)) (subst_uv γ (erv W))).
  rewrite (proj1 agree A eqEnv η γ δ _ _ Hw (srenv_eq_wf η γ δ)
             (proj2 (tPV_ext _ _ _ EL _ _) Hv) (proj2 (tPV_ext _ _ _ ER _ _) Hw2)).
  rewrite (tRV_ext _ _ _ (srenv_eqEnv η γ δ) (subst_uv γ (erv V)) (subst_uv γ (erv W))). apply (tRV_id (semV A) η).
Qed.

Lemma sound_IdExtC Γ Δ Φ B M N :
  Γ ⊢PLc M : B -> Γ ⊢PLc N : B -> valid Γ Δ Φ (appC (relC B eqEnv) M N ⟺ PEqC B M N).
Proof.
  intros HM HN η γ δ Hw HG HD HΦ. apply (holds_PIff _ _ _ _ _ Hw). rewrite holds_PEqC.
  pose proof (srenv_eqEnv η γ δ) as (EL & ER & _).
  pose proof (fund_comp _ _ _ _ _ _ HM HG) as Hm. pose proof (fund_comp _ _ _ _ _ _ HN HG) as Hn.
  change (den η γ δ (relC B eqEnv) K2 (UThunk (subst_uc γ (erc M))) (UThunk (subst_uc γ (erc N))) <->
          tPC (semC B) η (subst_uc γ (erc M)) (subst_uc γ (erc N))).
  rewrite (proj2 agree B eqEnv η γ δ _ _ Hw (srenv_eq_wf η γ δ)
             (proj2 (tPC_ext _ _ _ EL _ _) Hm) (proj2 (tPC_ext _ _ _ ER _ _) Hn)).
  rewrite (tRC_ext _ _ _ (srenv_eqEnv η γ δ) (subst_uc γ (erc M)) (subst_uc γ (erc N))). apply (tRC_id (semC B) η).
Qed.

(* ---------- Admissibility ---------- *)

Lemma sound_AdmEq Γ Δ Φ B : plC B = true -> valid Γ Δ Φ (PAdm B B (eqR (TU B))).
Proof.
  intros _ η γ δ Hw HG HD HΦ. unfold holds. cbn [den].
  refine (proj2 (closedR_iff _ _ _ _ _ _ (fun _ _ => iff_refl _) (fun _ _ => iff_refl _) _) (closedR_per (tPC (semC B) η))).
  intros c d. unfold restrict. cbn. split.
  - intros (_ & _ & c1 & d1 & E1 & E2 & H). injection E1 as <-. injection E2 as <-. exact H.
  - intros H. split; [exact (cdom_l _ _ _ H) | split; [exact (cdom_r _ _ _ H) |]]. exists c, d. auto.
Qed.

Lemma lift_den η γ γ' δ R k : Dwf δ -> (forall n, γ' (k + n) = γ n) ->
  forall v w, den η γ' δ (lift_vln k R) K2 v w <-> den η γ δ R K2 v w.
Proof.
  intros Hw Hγ. exact (den_ren R id id (fun m => k + m) id η η γ' γ δ δ (peq_refl η) (fun m => eq_sym (Hγ m)) (Dwf_erel _ Hw) K2).
Qed.

Lemma usubst1_shift (f v : uv) : usubst1 (UApp (UForce (ren_uv shift f)) (var_uv 0)) v = UApp (UForce f) v.
Proof. unfold usubst1. cbn. rewrite renSubst_uv. f_equal. f_equal. apply instId'_uv. Qed.

Lemma sound_FixInd Γ Δ Φ B B' R : valid Γ Δ Φ (PAdm B B' R) -> valid Γ Δ Φ (FixClosed B B' R).
Proof.
  intros H η γ δ Hw HG HD HΦ. pose proof (H η γ δ Hw HG HD HΦ) as HA. unfold holds in HA. cbn [den] in HA.
  set (P := tPC (semC B) η) in HA. set (Q := tPC (semC B') η) in HA.
  set (r := den η γ δ R K2) in HA.
  set (S := restrict P Q (fun c d => r (UThunk c) (UThunk d))) in HA.
  intros f Hf g Hg Hstep.
  destruct Hf as (φf & φf' & -> & E & Hφf). injection E as <-.
  destruct Hg as (φg & φg' & -> & E & Hφg). injection E as <-.
  set (MF := UApp (UForce (ren_uv shift (UThunk φf))) (var_uv 0)).
  set (MG := UApp (UForce (ren_uv shift (UThunk φg))) (var_uv 0)).
  assert (Happ : forall n, S (UFixN n MF) (UFixN n MG)).
  { induction n as [| n IH].
    - apply (closedR_fix0 _ _ _ _ _ HA); apply per_fix0.
    - destruct IH as (D1 & D2 & Hr).
      assert (Dx : tPV (semV (TU B)) η (UThunk (UFixN n MF)) (UThunk (UFixN n MF))) by (exact (thunk_dom _ _ _ D1)).
      assert (Dy : tPV (semV (TU B')) η (UThunk (UFixN n MG)) (UThunk (UFixN n MG))) by (exact (thunk_dom _ _ _ D2)).
      assert (E1 : P (UApp (UForce (UThunk φf)) (UThunk (UFixN n MF))) (UApp (UForce (UThunk φf)) (UThunk (UFixN n MF))))
        by (exact (per_expand _ _ _ _ _ (app_force_step _ _) (app_force_step _ _) (Hφf _ _ Dx Dx Dx))).
      assert (E2 : Q (UApp (UForce (UThunk φg)) (UThunk (UFixN n MG))) (UApp (UForce (UThunk φg)) (UThunk (UFixN n MG))))
        by (exact (per_expand _ _ _ _ _ (app_force_step _ _) (app_force_step _ _) (Hφg _ _ Dy Dy Dy))).
      apply (closedR_expand _ _ _ _ (usubst1 MF (UThunk (UFixN n MF))) _ (usubst1 MG (UThunk (UFixN n MG))) HA);
        [exact (per_expand _ _ _ _ _ (fixN_step n MF) (fixN_step n MF) ltac:(unfold MF; rewrite usubst1_shift; exact E1)) |
         exact (per_expand _ _ _ _ _ (fixN_step n MG) (fixN_step n MG) ltac:(unfold MG; rewrite usubst1_shift; exact E2)) |
         apply fixN_step | apply fixN_step |].
      unfold MF, MG. rewrite !usubst1_shift. split; [exact E1 | split; [exact E2 |]].
      pose proof (Hstep _ Dx _ Dy) as H1.
      assert (Hr' : den η (fold_right scons γ [UThunk (UFixN n MG); UThunk (UFixN n MF); UThunk φg; UThunk φf]) δ (lift_vln 4 R) K2
                     (UThunk (UFixN n MF)) (UThunk (UFixN n MG)))
        by (apply (lift_den η γ _ δ R 4 Hw); [intros m; reflexivity | exact Hr]).
      pose proof (H1 Hr') as H2.
      exact (proj1 (lift_den η γ _ δ R 4 Hw (fun m => eq_refl) _ _) H2). }
  assert (Hlim : S (UFix MF) (UFix MG)).
  { apply (closedR_fix_approx _ _ _ _ _ HA); [apply per_fix_approx | apply per_fix_approx | exact Happ];
      intros n; destruct (Happ n) as (D1 & D2 & _); assumption. }
  destruct Hlim as (_ & _ & Hr).
  change (den η (fold_right scons γ [UThunk φg; UThunk φf]) δ (lift_vln 2 R) K2 (UThunk (UFix MF)) (UThunk (UFix MG))).
  exact (proj2 (lift_den η γ _ δ R 2 Hw (fun m => eq_refl) _ _) Hr).
Qed.

(* ---------- Computation types are algebras ---------- *)

Lemma sound_CompRel Γ Δ Φ B ρ :
  plC B = true ->
  (forall X, Γ ⨾ Δ ⊢ₗ vRel ρ X : Rel (vL ρ X) (vR ρ X)) ->
  (forall X, Γ ⨾ Δ ⊢ₗ cRel ρ X : CRel (cL ρ X) (cR ρ X)) ->
  (forall X, valid Γ Δ Φ (CompRel (cL ρ X) (cR ρ X) (cRel ρ X))) ->
  valid Γ Δ Φ (CompRel (tLC ρ B) (PLLogic.tRC ρ B) (relC B ρ)).
Proof.
  intros _ HV HC H η γ δ Hw HG HD HΦ.
  set (σ := srenv η γ δ ρ).
  assert (Hσ : wf σ).
  { split.
    - intros X. apply restrictV_vsat. intros v v' w w' Hv Hw'.
      exact (den_lper _ _ _ _ (HV X) η γ γ δ δ HG HD v v' Hv w w' Hw').
    - intros X. split.
      + apply restrict_csat. intros c c' d d' Hc Hd.
        apply (den_lper _ _ _ _ (HC X) η γ γ δ δ HG HD); [exists c, c'; auto | exists d, d'; auto].
      + pose proof (H X η γ δ Hw HG HD HΦ) as HX. unfold CompRel in HX.
        apply (holds_PAnd _ _ _ _ _ Hw) in HX. destruct HX as [_ HX]. exact HX. }
  unfold CompRel. apply (holds_PAnd _ _ _ _ _ Hw). split.
  - change (den η γ δ (relC B ρ) K2 (UThunk UErr) (UThunk UErr)).
    apply (proj2 agree B ρ η γ δ _ _ Hw Hσ (per_err _) (per_err _)).
    exact (closedR_err _ _ _ (tRC_closed _ σ Hσ) (per_err _) (per_err _)).
  - unfold holds. cbn [den].
    refine (proj2 (closedR_iff _ _ _ _ _ _ (sem_substP_C B (vL ρ) (cL ρ) η) (sem_substP_C B (vR ρ) (cR ρ) η) _)
              (restrict_closed _ _ _ (tRC_closed _ σ Hσ))).
    intros c d. unfold restrict. split; intros (Hc & Hd & Hr).
    + apply (sem_substP_C B (vL ρ) (cL ρ) η) in Hc. apply (sem_substP_C B (vR ρ) (cR ρ) η) in Hd.
      split; [exact Hc | split; [exact Hd |]]. exact (proj1 (proj2 agree B ρ η γ δ _ _ Hw Hσ Hc Hd) Hr).
    + split; [apply (sem_substP_C B (vL ρ) (cL ρ) η), Hc | split; [apply (sem_substP_C B (vR ρ) (cR ρ) η), Hd |]].
      exact (proj2 (proj2 agree B ρ η γ δ _ _ Hw Hσ Hc Hd) Hr).
Qed.

(* ---------- Soundness ---------- *)

Theorem soundness Γ Δ Φ φ : Γ ⨾ Δ ⨾ Φ ⊩ φ -> valid Γ Δ Φ φ.
Proof.
  induction 1.
  - intros η γ δ _ _ _ HΦ. apply HΦ, H.
  - eapply sound_Conv; eassumption.
  - apply sound_ImpI; assumption.
  - eapply sound_ImpE; eassumption.
  - apply sound_AllVI; assumption.
  - eapply sound_AllVE; eassumption.
  - apply sound_AllLI; assumption.
  - eapply sound_AllLE; eassumption.
  - apply sound_AllTVI; assumption.
  - apply sound_AllTVE; assumption.
  - apply sound_AllTCI; assumption.
  - apply sound_AllTCE; assumption.
  - apply sound_Refl; assumption.
  - eapply sound_Subst; eassumption.
  - apply sound_BetaU; assumption.
  - eapply sound_BetaLam; eassumption.
  - eapply sound_BetaTV; eassumption.
  - eapply sound_BetaTC; eassumption.
  - apply sound_BetaTrue; assumption.
  - apply sound_BetaFalse; assumption.
  - eapply sound_BetaProd; eassumption.
  - apply sound_Fix; assumption.
  - apply sound_EtaU; assumption.
  - apply sound_EtaArr; assumption.
  - apply sound_EtaTV; assumption.
  - apply sound_EtaTC; assumption.
  - apply sound_SurjPair; assumption.
  - eapply sound_CongApp; eassumption.
  - eapply sound_CongTAppV; eassumption.
  - eapply sound_CongTAppC; eassumption.
  - eapply sound_CongRecB; eassumption.
  - apply sound_XiLam; assumption.
  - apply sound_XiTLamV; assumption.
  - apply sound_XiTLamC; assumption.
  - eapply sound_XiProd; eassumption.
  - apply sound_XiFix; assumption.
  - eapply sound_ErrApp; eassumption.
  - eapply sound_ErrAppV; eassumption.
  - eapply sound_ErrAppC; eassumption.
  - apply sound_IndB; assumption.
  - apply sound_TrueNeFalse.
  - apply sound_IdExtV; assumption.
  - apply sound_IdExtC; assumption.
  - apply sound_AdmEq; assumption.
  - apply sound_FixInd; assumption.
  - apply sound_CompRel; assumption.
Qed.
