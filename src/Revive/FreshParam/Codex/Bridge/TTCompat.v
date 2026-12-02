(* Compatibility of the stack relation. The ordinary negative constructs
   have the same proof on both sides of the translation. *)
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Export TTSubst.
From Revive.FreshParam.Codex.Bridge Require Import Boundary WrapperSubst.

Section compat.
Context `{fplG Σ}.
Definition present_G d Γ δ γ γ' : iProp Σ :=
  □ ∀ x A, ⌜nth_error Γ x = Some A⌝ → presentV d A δ (γ x,γ' x).
Definition present_qV d Γ V W A : iProp Σ :=
  □ ∀ δ ζ ξ, present_G d Γ δ (val ζ) (val ξ) -∗ presentV d A δ (value ζ V,value ξ W).
Definition present_qC d Γ M N B : iProp Σ :=
  □ ∀ δ ζ ξ, present_G d Γ δ (val ζ) (val ξ) -∗ presentC d B δ (comp ζ M) (comp ξ N).
Global Instance present_G_persist d Γ δ γ γ' : Persistent (present_G d Γ δ γ γ').
Proof. apply _. Qed.

Lemma present_G_cons d Γ δ γ γ' A v w :
  present_G d Γ δ γ γ' -∗ presentV d A δ (v,w) -∗ present_G d (A :: Γ) δ (scons v γ) (scons w γ').
Proof.
  iIntros "#present_G #H !>" ([|i] B Hi); cbn in Hi; [injection Hi as <-; done|iApply "present_G"; done].
Qed.
Lemma present_G_shiftV d Γ δ γ γ' R :
  present_G d Γ δ γ γ' -∗ present_G d (shiftV Γ) (kconsV R δ) γ γ'.
Proof.
  iIntros "#present_G !>" (x A' Hx). unfold shiftV in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [A|] eqn:Hx'; [|discriminate]. injection Hx as <-.
  rewrite present_kshift_V. iApply "present_G"; done.
Qed.
Lemma present_G_shiftC d Γ δ γ γ' R :
  present_G d Γ δ γ γ' -∗ present_G d (shiftC Γ) (kconsC R δ) γ γ'.
Proof.
  iIntros "#present_G !>" (x A' Hx). unfold shiftC in Hx. rewrite nth_error_map in Hx.
  destruct (nth_error Γ x) as [A|] eqn:Hx'; [|discriminate]. injection Hx as <-.
  rewrite present_kshiftc_V. iApply "present_G"; done.
Qed.

Lemma present_q_var d Γ x A :
  nth_error Γ x = Some A → ⊢ present_qV d Γ (var_vl x) (var_vl x) A.
Proof. intros Hx. iIntros "!>" (δ ζ ξ) "#present_G". iApply "present_G"; done. Qed.
Lemma present_q_true d Γ : ⊢ present_qV d Γ VTru VTru TBool.
Proof. iIntros "!>" (δ ζ ξ) "#present_G". cbn. iPureIntro. auto. Qed.
Lemma present_q_false d Γ : ⊢ present_qV d Γ VFls VFls TBool.
Proof. iIntros "!>" (δ ζ ξ) "#present_G". cbn. iPureIntro. auto. Qed.
Lemma present_q_pair d Γ A B V W X Y :
  present_qV d Γ V W A -∗ present_qV d Γ X Y B -∗ present_qV d Γ (VPair V X) (VPair W Y) (TProd A B).
Proof.
  iIntros "#H #H' !>" (δ ζ ξ) "#present_G". iExists _,_,_,_. iSplit; [done|].
  iSplit; [iApply ("H" with "present_G")|iApply ("H'" with "present_G")].
Qed.
Lemma present_q_thunk d Γ M N B :
  present_qC d Γ M N B -∗ present_qV d Γ (VThunk M) (VThunk N) (TU B).
Proof. iIntros "#H !>" (δ ζ ξ) "#present_G". iExists _,_. iSplit; [done|iApply ("H" with "present_G")]. Qed.
Lemma present_q_force d Γ V W B :
  present_qV d Γ V W (TU B) -∗ present_qC d Γ (Force V) (Force W) B.
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iDestruct ("H" with "present_G") as (M N Eq) "#H'".
  injection Eq as HV HW. change (comp ζ (Force V)) with (Force (value ζ V)).
  change (comp ξ (Force W)) with (Force (value ξ W)). rewrite HV HW.
  iApply (TT_expand _ _ _ M N); [econstructor; [intros; constructor|constructor]..|done].
Qed.
Lemma present_q_lam d Γ A B A1 A2 M N :
  present_qC d (A :: Γ) M N B -∗ present_qC d Γ (Lam A1 M) (Lam A2 N) (TArr A B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_arr. iIntros "!>" (v w) "#Hv".
  iApply TT_expand; [econstructor; [intros; apply S_Beta|constructor]..|].
  rewrite !sub_vl1. iApply ("H" $! δ (push ζ v) (push ξ w)).
  iApply (present_G_cons with "present_G Hv").
Qed.
Lemma present_q_app d Γ A B M N V W :
  present_qC d Γ M N (TArr A B) -∗ present_qV d Γ V W A -∗ present_qC d Γ (App M V) (App N W) B.
Proof.
  iIntros "#H #Hv !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
  iEval (rewrite present_arr) in "Hf". iApply "Hf". iApply ("Hv" with "present_G").
Qed.

Lemma present_q_tlamC d Γ B M N : present_qC d (shiftC Γ) M N B -∗ present_qC d Γ (TLamC M) (TLamC N) (TAllC B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_allC. iIntros "!>" (A A' R).
  iApply TT_expand; [econstructor; [intros; apply S_BetaC|constructor]..|].
  rewrite !sub_tyC. iApply ("H" $! _ (typeC ζ A) (typeC ξ A')). iApply (present_G_shiftC with "present_G").
Qed.
Lemma present_q_tappC d Γ B M N A1 A2 A :
  present_qC d Γ M N (TAllC B) -∗ present_qC d Γ (TAppC M A1) (TAppC N A2) (cinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
  iEval (rewrite present_allC) in "Hf". rewrite /presentC (TT_proper _ _ _ _ (present_kcinst d B A δ)).
  iApply "Hf".
Qed.

Lemma present_q_tlamV Γ B M N : present_qC true (shiftV Γ) M N B -∗ present_qC true Γ (TLamV M) (TLamV N) (TAllV B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_tC_allV_raw. iIntros "!>" (A A' R).
  iApply TT_expand; [econstructor; [intros; apply S_BetaV|constructor]..|].
  rewrite !sub_tyV. iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma present_q_tappV Γ B M N A1 A2 A :
  present_qC true Γ M N (TAllV B) -∗ present_qC true Γ (TAppV M A1) (TAppV N A2) (vinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf".
  iEval (rewrite present_tC_allV_raw) in "Hf". rewrite /presentC (TT_proper _ _ _ _ (present_kvinst true B A δ)).
  iApply "Hf".
Qed.

Lemma present_q_recB d Γ V W M M' N N' B :
  present_qV d Γ V W TBool -∗ present_qC d Γ M M' B -∗ present_qC d Γ N N' B -∗
  present_qC d Γ (RecB V M N) (RecB W M' N') B.
Proof.
  iIntros "#Hv #Hm #Hn !>" (δ ζ ξ) "#present_G". iDestruct ("Hv" with "present_G") as %[[Hl Hr]|[Hl Hr]]; cbn [fst snd] in Hl, Hr;
    change (comp ζ (RecB V M N)) with (RecB (value ζ V) (comp ζ M) (comp ζ N));
    change (comp ξ (RecB W M' N')) with (RecB (value ξ W) (comp ξ M') (comp ξ N')); rewrite Hl Hr.
  - iApply (TT_expand _ _ _ (comp ζ M) (comp ξ M')); [econstructor; [intros; apply S_RecTrue|constructor]..|iApply ("Hm" with "present_G")].
  - iApply (TT_expand _ _ _ (comp ζ N) (comp ξ N')); [econstructor; [intros; apply S_RecFalse|constructor]..|iApply ("Hn" with "present_G")].
Qed.
Lemma comp_recprod ζ V M : comp ζ (RecProd V M) =
  RecProd (value ζ V) (subst_cm (up_vl_vty (up_vl_vty (tv ζ))) (up_vl_cty (up_vl_cty (tc ζ)))
                               (up_vl_vl (up_vl_vl (val ζ))) M).
Proof. reflexivity. Qed.
Lemma present_q_recPair d Γ V W M N A B C :
  present_qV d Γ V W (TProd A B) -∗ present_qC d (B :: A :: Γ) M N C -∗ present_qC d Γ (RecProd V M) (RecProd W N) C.
Proof.
  iIntros "#Hv #H !>" (δ ζ ξ) "#present_G". iDestruct ("Hv" with "present_G") as (a b a' b' Eq) "[#Ha #Hb]".
  injection Eq as Hl Hr. rewrite !comp_recprod Hl Hr.
  iApply TT_expand; [econstructor; [intros; apply S_RecProd|constructor]..|].
  rewrite !sub_vl2. iApply ("H" $! _ (push (push ζ a) b) (push (push ξ a') b')).
  iApply (present_G_cons with "[] Hb"). iApply (present_G_cons with "present_G Ha").
Qed.
Lemma present_q_halt d Γ V W : present_qV d Γ V W TBool -∗ present_qC d Γ (Halt V) (Halt W) TObs.
Proof.
  iIntros "#Hv !>" (δ ζ ξ) "#present_G". iIntros "!>" (s t) "%Eq". injection Eq as -> ->.
  iDestruct ("Hv" with "present_G") as %[[Hl Hr]|[Hl Hr]]; cbn [fst snd] in Hl, Hr;
    change (comp ζ (Halt V)) with (Halt (value ζ V)); change (comp ξ (Halt W)) with (Halt (value ξ W)); rewrite Hl Hr;
    iApply (OE_term (TVHalt _) (TVHalt _)); right; eexists; eauto.
Qed.
Lemma run_err s : pure_steps (run s Err) Err.
Proof.
  induction s; [constructor|]. cbn. eapply pure_comp; [apply run_pure|apply IHs].
  destruct a; cbn; apply (PS_cons _ Err Err); solve [intros; constructor | constructor].
Qed.
Lemma present_q_err d Γ B : ⊢ present_qC d Γ Err Err B.
Proof.
  iIntros "!>" (δ ζ ξ) "#present_G". iIntros "!>" (s t) "_".
  iApply (OE_expand _ _ _ _ (run_err s) (run_err t)). iApply OE_err.
Qed.

Lemma present_q_fix d Γ B1 B2 M N B :
  present_qC d (TU B :: Γ) M N B -∗ present_qC d Γ (Fix B1 M) (Fix B2 N) B.
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iLöb as "IH". iIntros "!>" (s t) "#Ht".
  iApply OE_expand_step; [intros; apply run_step, S_Fix|]. iNext.
  iApply OE_steps_r; [intros; apply step1, run_step, S_Fix|].
  rewrite !sub_vl1. iApply ("H" $! δ (push ζ (VThunk (comp ζ (Fix B1 M))))
                                   (push ξ (VThunk (comp ξ (Fix B2 N)))) with "[] Ht").
  iApply (present_G_cons with "present_G []"). iExists _,_. iSplit; [done|done].
Qed.

Lemma present_q_inj Γ s s' V V' A :
  present_qV true Γ s s' (TCase A) -∗ present_qV true Γ V V' A -∗ present_qV true Γ (VInj s V) (VInj s' V') TOSum.
Proof.
  iIntros "#Hs #Hv !>" (δ ζ ξ) "#present_G".
  iDestruct ("Hs" with "present_G") as (n m Eq) "#Hnm". injection Eq as Hl Hr.
  iExists n,m,(presentV true A δ),(value ζ V),(value ξ V'). iSplit.
  { iPureIntro. change ((VInj (value ζ s) (value ζ V),VInj (value ξ s') (value ξ V')) = (VInj (VName n) (value ζ V),VInj (VName m) (value ξ V'))). by rewrite Hl Hr. }
  iFrame "Hnm". iNext. iModIntro. iApply ("Hv" with "present_G").
Qed.

Lemma present_q_new Γ A1 A2 A M N B :
  present_qC true (TCase A :: Γ) M N B -∗ present_qC true Γ (New A1 M) (New A2 N) B.
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iApply (TT_new _ (presentV true A δ)). iIntros "!>" (n m) "#Hnm".
  rewrite !sub_vl1. iApply ("H" $! δ (push ζ (VName n)) (push ξ (VName m))).
  iApply (present_G_cons with "present_G []"). iExists n,m. iFrame "Hnm". done.
Qed.

Lemma present_q_recOSum Γ s s' V V' M M' N N' A B :
  present_qV true Γ s s' (TCase A) -∗ present_qV true Γ V V' TOSum -∗ present_qC true (A :: Γ) M M' B -∗ present_qC true Γ N N' B -∗
  present_qC true Γ (RecOSum s V M N) (RecOSum s' V' M' N') B.
Proof.
  iIntros "#Hs #HV #HM #HN !>" (δ ζ ξ) "#present_G". iIntros "!>" (k k') "#Ht".
  iDestruct ("Hs" with "present_G") as (n m Eq) "#Hn". injection Eq as Hsl Hsr.
  iDestruct ("HV" with "present_G") as (n' m' R v v' Eq) "[#Hn' #HR]". injection Eq as Hvl Hvr.
  iDestruct "Hn" as (g1) "(#B1 & #P1 & #S1)". iDestruct "Hn'" as (g2) "(#B2 & #P2 & #S2)".
  iDestruct (gset_bij_own_elem_agree with "B1 B2") as %Hagree.
  rewrite /comp /=. unfold value in Hsl,Hsr,Hvl,Hvr. rewrite Hsl Hsr Hvl Hvr.
  destruct (decide (n = n')) as [<-|Hne].
  - assert (m = m') as <- by (apply Hagree; reflexivity).
    iDestruct (ghost_map_elem_agree with "P1 P2") as %<-.
    iDestruct (saved_pred_agree _ _ _ (presentV true A δ) R (v,v') with "S1 S2") as "#Heq".
    iApply OE_expand_step; [intros; apply run_step, S_Match|]. iNext.
    iApply OE_steps_r; [intros; apply step1,run_step,S_Match|]. rewrite !sub_vl1.
    iApply ("HM" $! _ (push ζ v) (push ξ v') with "[] Ht").
    iApply (present_G_cons with "present_G []"). iRewrite "Heq". done.
  - assert (m ≠ m') as Hmne by (intros Eq; apply Hne,Hagree,Eq).
    iApply OE_expand_step; [intros; apply run_step, S_NoMatch,Hne|]. iNext.
    iApply OE_steps_r; [intros; apply step1,run_step,S_NoMatch,Hmne|].
    iApply ("HN" with "present_G Ht").
Qed.

(* The PL abstraction ignores its public case argument; PL application
   generates a private case with the caller's chosen relation. *)
Lemma present_q_tr_tlamV Γ B M N :
  present_qC false (shiftV Γ) M N B -∗
  present_qC false Γ (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift M)))
             (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift N))) (TAllV B).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". rewrite present_tC_allV_fresh. iIntros "!>" (A A' n m R).
  iApply TT_expand;
    [econstructor; [intros; apply S_App, S_BetaV|]; rewrite tsubstV_lam;
      econstructor; [intros; apply S_Beta|constructor]..|].
  rewrite !subst_under_lamV.
  assert (∀ e v X, comp (push e v) (ren_cm id id unscoped.shift X) = comp e X) as Hdrop.
  { intros. unfold comp,push. cbn [tv tc val]. rewrite renSubst_cm. apply ext_cm; reflexivity. }
  rewrite !Hdrop. iApply ("H" $! _ (typeV ζ A) (typeV ξ A')). iApply (present_G_shiftV with "present_G").
Qed.
Lemma present_q_tr_tappV Γ B M N A :
  present_qC false Γ M N (TAllV B) -∗ present_qC false Γ (fresh_app M (trV A)) (fresh_app N (trV A)) (vinst B A).
Proof.
  iIntros "#H !>" (δ ζ ξ) "#present_G". iPoseProof ("H" with "present_G") as "Hf". iEval (rewrite present_tC_allV_fresh) in "Hf".
  rewrite /presentC (TT_proper _ _ _ _ (present_kvinst false B A δ)). unfold comp. rewrite !subst_fresh_app.
  iApply (TT_new _ (presentV false A δ)). iIntros "!>" (n m) "#Hnm". rewrite !fresh_step.
  iApply "Hf".
Qed.

Ltac use_ih := match goal with IH : _ = _ → bi_emp_valid _ |- _ => iApply (IH eq_refl) end.

Theorem present_raw_fundamental :
  (∀ S Γ V A, FPL ∣ S ∣ Γ ⊢v V : A → S = [] → ⊢ present_qV true Γ V V A) ∧
  (∀ S Γ M B, FPL ∣ S ∣ Γ ⊢c M : B → S = [] → ⊢ present_qC true Γ M M B).
Proof.
  apply (typed_ind FPL); intros; subst.
  - iApply present_q_var; done.
  - iApply present_q_true.
  - iApply present_q_false.
  - iApply present_q_pair; use_ih.
  - iApply present_q_thunk; use_ih.
  - iApply present_q_inj; use_ih.
  - destruct n; discriminate.
  - iApply present_q_force; use_ih.
  - iApply present_q_lam; use_ih.
  - iApply present_q_app; use_ih.
  - iApply present_q_tlamV; use_ih.
  - iApply present_q_tappV; use_ih.
  - iApply present_q_tlamC; use_ih.
  - iApply present_q_tappC; use_ih.
  - iApply present_q_recB; use_ih.
  - iApply present_q_recPair; use_ih.
  - iApply present_q_halt; use_ih.
  - iApply present_q_err.
  - iApply present_q_fix; use_ih.
  - iApply present_q_new; use_ih.
  - iApply present_q_recOSum; use_ih.
Qed.

Theorem present_translated_fundamental :
  (∀ S Γ V A, PL ∣ S ∣ Γ ⊢v V : A → ⊢ present_qV false Γ (trv V) (trv V) A) ∧
  (∀ S Γ M B, PL ∣ S ∣ Γ ⊢c M : B → ⊢ present_qC false Γ (trc M) (trc M) B).
Proof.
  apply (typed_ind PL); intros; try discriminate; cbn [trv trc].
  - iApply present_q_var; done.
  - iApply present_q_true.
  - iApply present_q_false.
  - iApply present_q_pair; done.
  - iApply present_q_thunk; done.
  - iApply present_q_force; done.
  - iApply present_q_lam; done.
  - iApply present_q_app; done.
  - iApply present_q_tr_tlamV; done.
  - iApply present_q_tr_tappV; done.
  - iApply present_q_tlamC; done.
  - iApply present_q_tappC; done.
  - iApply present_q_recB; done.
  - iApply present_q_recPair; done.
  - iApply present_q_halt; done.
  - iApply present_q_err.
  - iApply present_q_fix; done.
Qed.

(* The binary convention above permits a different universal interface on
   each side. These specializations preserve the homogeneous proof API. *)
Definition G d Γ δ γ γ' : iProp Σ :=
  □ ∀ x A, ⌜nth_error Γ x = Some A⌝ → tV d A δ (γ x,γ' x).
Definition qV d Γ V W A : iProp Σ :=
  □ ∀ δ ζ ξ, G d Γ δ (val ζ) (val ξ) -∗ tV d A δ (value ζ V,value ξ W).
Definition qC d Γ M N B : iProp Σ :=
  □ ∀ δ ζ ξ, G d Γ δ (val ζ) (val ξ) -∗ tC d B δ (comp ζ M) (comp ξ N).
Lemma G_cons d Γ δ γ γ' A v w :
  G d Γ δ γ γ' -∗ tV d A δ (v,w) -∗ G d (A :: Γ) δ (scons v γ) (scons w γ').
Proof. exact (present_G_cons (aligned d) Γ δ γ γ' A v w). Qed.
Lemma G_shiftV d Γ δ γ γ' R :
  G d Γ δ γ γ' -∗ G d (shiftV Γ) (kconsV R δ) γ γ'.
Proof. exact (present_G_shiftV (aligned d) Γ δ γ γ' R). Qed.
Lemma G_shiftC d Γ δ γ γ' R :
  G d Γ δ γ γ' -∗ G d (shiftC Γ) (kconsC R δ) γ γ'.
Proof. exact (present_G_shiftC (aligned d) Γ δ γ γ' R). Qed.
Lemma q_var d Γ x A :
  nth_error Γ x = Some A → ⊢ qV d Γ (var_vl x) (var_vl x) A.
Proof. exact (present_q_var (aligned d) Γ x A). Qed.
Lemma q_true d Γ : ⊢ qV d Γ VTru VTru TBool.
Proof. exact (present_q_true (aligned d) Γ). Qed.
Lemma q_false d Γ : ⊢ qV d Γ VFls VFls TBool.
Proof. exact (present_q_false (aligned d) Γ). Qed.
Lemma q_pair d Γ A B V W X Y :
  qV d Γ V W A -∗ qV d Γ X Y B -∗ qV d Γ (VPair V X) (VPair W Y) (TProd A B).
Proof. exact (present_q_pair (aligned d) Γ A B V W X Y). Qed.
Lemma q_thunk d Γ M N B :
  qC d Γ M N B -∗ qV d Γ (VThunk M) (VThunk N) (TU B).
Proof. exact (present_q_thunk (aligned d) Γ M N B). Qed.
Lemma q_force d Γ V W B :
  qV d Γ V W (TU B) -∗ qC d Γ (Force V) (Force W) B.
Proof. exact (present_q_force (aligned d) Γ V W B). Qed.
Lemma q_lam d Γ A B A1 A2 M N :
  qC d (A :: Γ) M N B -∗ qC d Γ (Lam A1 M) (Lam A2 N) (TArr A B).
Proof. exact (present_q_lam (aligned d) Γ A B A1 A2 M N). Qed.
Lemma q_app d Γ A B M N V W :
  qC d Γ M N (TArr A B) -∗ qV d Γ V W A -∗ qC d Γ (App M V) (App N W) B.
Proof. exact (present_q_app (aligned d) Γ A B M N V W). Qed.
Lemma q_tlamC d Γ B M N : qC d (shiftC Γ) M N B -∗ qC d Γ (TLamC M) (TLamC N) (TAllC B).
Proof. exact (present_q_tlamC (aligned d) Γ B M N). Qed.
Lemma q_tappC d Γ B M N A1 A2 A :
  qC d Γ M N (TAllC B) -∗ qC d Γ (TAppC M A1) (TAppC N A2) (cinst B A).
Proof. exact (present_q_tappC (aligned d) Γ B M N A1 A2 A). Qed.
Lemma q_recB d Γ V W M M' N N' B :
  qV d Γ V W TBool -∗ qC d Γ M M' B -∗ qC d Γ N N' B -∗
  qC d Γ (RecB V M N) (RecB W M' N') B.
Proof. exact (present_q_recB (aligned d) Γ V W M M' N N' B). Qed.
Lemma q_recPair d Γ V W M N A B C :
  qV d Γ V W (TProd A B) -∗ qC d (B :: A :: Γ) M N C -∗ qC d Γ (RecProd V M) (RecProd W N) C.
Proof. exact (present_q_recPair (aligned d) Γ V W M N A B C). Qed.
Lemma q_halt d Γ V W : qV d Γ V W TBool -∗ qC d Γ (Halt V) (Halt W) TObs.
Proof. exact (present_q_halt (aligned d) Γ V W). Qed.
Lemma q_err d Γ B : ⊢ qC d Γ Err Err B.
Proof. exact (present_q_err (aligned d) Γ B). Qed.
Lemma q_fix d Γ B1 B2 M N B :
  qC d (TU B :: Γ) M N B -∗ qC d Γ (Fix B1 M) (Fix B2 N) B.
Proof. exact (present_q_fix (aligned d) Γ B1 B2 M N B). Qed.
Global Instance G_persist (d : bool) Γ δ γ γ' : Persistent (G d Γ δ γ γ') :=
 present_G_persist (aligned d) Γ δ γ γ'.
Lemma q_tlamV Γ B M N : qC true (shiftV Γ) M N B -∗ qC true Γ (TLamV M) (TLamV N) (TAllV B).
Proof. exact (present_q_tlamV Γ B M N). Qed.
Lemma q_tappV Γ B M N A1 A2 A :
  qC true Γ M N (TAllV B) -∗ qC true Γ (TAppV M A1) (TAppV N A2) (vinst B A).
Proof. exact (present_q_tappV Γ B M N A1 A2 A). Qed.
Lemma q_inj Γ s s' V V' A :
  qV true Γ s s' (TCase A) -∗ qV true Γ V V' A -∗ qV true Γ (VInj s V) (VInj s' V') TOSum.
Proof. exact (present_q_inj Γ s s' V V' A). Qed.
Lemma q_new Γ A1 A2 A M N B :
  qC true (TCase A :: Γ) M N B -∗ qC true Γ (New A1 M) (New A2 N) B.
Proof. exact (present_q_new Γ A1 A2 A M N B). Qed.
Lemma q_recOSum Γ s s' V V' M M' N N' A B :
  qV true Γ s s' (TCase A) -∗ qV true Γ V V' TOSum -∗ qC true (A :: Γ) M M' B -∗ qC true Γ N N' B -∗
  qC true Γ (RecOSum s V M N) (RecOSum s' V' M' N') B.
Proof. exact (present_q_recOSum Γ s s' V V' M M' N N' A B). Qed.
Lemma q_tr_tlamV Γ B M N :
  qC false (shiftV Γ) M N B -∗
  qC false Γ (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift M)))
             (TLamV (Lam (TCase (var_vty 0)) (ren_cm id id unscoped.shift N))) (TAllV B).
Proof. exact (present_q_tr_tlamV Γ B M N). Qed.
Lemma q_tr_tappV Γ B M N A :
  qC false Γ M N (TAllV B) -∗ qC false Γ (fresh_app M (trV A)) (fresh_app N (trV A)) (vinst B A).
Proof. exact (present_q_tr_tappV Γ B M N A). Qed.
Theorem raw_fundamental :
  (∀ S Γ V A, FPL ∣ S ∣ Γ ⊢v V : A → S = [] → ⊢ qV true Γ V V A) ∧
  (∀ S Γ M B, FPL ∣ S ∣ Γ ⊢c M : B → S = [] → ⊢ qC true Γ M M B).
Proof. exact present_raw_fundamental. Qed.
Theorem translated_fundamental :
  (∀ S Γ V A, PL ∣ S ∣ Γ ⊢v V : A → ⊢ qV false Γ (trv V) (trv V) A) ∧
  (∀ S Γ M B, PL ∣ S ∣ Γ ⊢c M : B → ⊢ qC false Γ (trc M) (trc M) B).
Proof. exact present_translated_fundamental. Qed.
End compat.
Print Assumptions present_raw_fundamental.
Print Assumptions present_translated_fundamental.
