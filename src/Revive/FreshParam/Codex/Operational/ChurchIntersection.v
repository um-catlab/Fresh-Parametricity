(* The actual Church F lifting in the Iris target model does not preserve binary
   intersections. A fresh name can be registered separately under the total or
   the empty relation. It cannot be registered simultaneously under both. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Derived FPLSound OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Fresh.
Import ListNotations.

Section model.
Context `{fplG Σ}.

Definition name_relation (R : @VR Σ) : @VR Σ := λ p,
  (∃ n m, ⌜p = (VName n, VName m)⌝ ∗ named n m R)%I.
Definition total : @VR Σ := λ _, True%I.
Definition empty : @VR Σ := λ _, False%I.
Definition meet (P Q : @VR Σ) : @VR Σ := λ p, (P p ∧ Q p)%I.
Definition church (P : VR) (M N : cm) : iProp Σ :=
  E (iC (FTy (var_vty 0)) (iconsV P δ0)) M N.

Lemma new_church (R : VR) :
  ⊢ church (name_relation R) (newF TBool) (newF TBool).
Proof.
  unfold church, newF. iApply (E_term _ (TVTLamC _) (TVTLamC _)).
  cbn. iExists _, _. iSplit; first done.
  iIntros "!>" (B C T). cbn.
  iApply (E_term _ (TVLam _ _) (TVLam _ _)).
  cbn. iExists _,_,_,_. iSplit; first done. iIntros "!>" (v w) "#K".
  cbn. iDestruct "K" as (Ml Mr) "[%Eq #K]". injection Eq as -> ->.
  iApply (E_new_rel _ R). iIntros (n m) "#N".
  cbn. set (δ := iconsC T (iconsV (name_relation R) δ0)).
  iApply (E_app_rel (var_vty 0) (var_cty 0) δ).
  - iApply E_force_l. iNext. iApply E_steps_r; [intros; apply step1; constructor|].
    (* Autosubst's identity renaming was left under the fresh binder. *)
    asimpl. iExact "K".
  - cbn. iModIntro. iExists n,m. by iFrame "N".
Qed.

Lemma names_agree n m (P Q : VR) p :
  named n m P -∗ named n m Q -∗ ▷ (P p ≡ Q p).
Proof.
  iIntros "(%g & _ & #Mg & #Pg) (%h & _ & #Mh & #Qh)".
  iDestruct (ghost_map_elem_agree with "Mg Mh") as %<-.
  iApply (saved_pred_agree g DfracDiscarded DfracDiscarded P Q p with "Pg Qh").
Qed.

Lemma meet_impossible p : meet (name_relation total) (name_relation empty) p ⊢ ▷ False.
Proof.
  iIntros "#H". iDestruct "H" as "[HL HR]".
  iDestruct "HL" as (n m) "[-> #L]". iDestruct "HR" as (n' m') "[%Eq #R]".
  injection Eq as <- <-.
  iPoseProof (names_agree n m total empty (VTru,VTru) with "L R") as "E".
  iNext. iAssert (total (VTru,VTru)) as "Tr"; [done|].
  iRewrite "E" in "Tr". iExact "Tr".
Qed.

Lemma specialize_result δ B M N B1 B2 T :
  E (iC (TAllC B) δ) M N -∗
  E (iC B (iconsC T δ)) (TAppC M B1) (TAppC N B2).
Proof.
  iIntros "H". iApply (E_bind_tappC with "H"). iIntros "!>" (t t') "Ht".
  iDestruct "Ht" as (Ml Mr) "[%Eq #K]". injection Eq as -> ->.
  iApply E_betaC_l. iNext. iApply E_steps_r; [intros; apply step1; constructor|].
  iApply "K".
Qed.

Definition answer b := VThunk (Lam (TCase TBool) (Force (VThunk (Halt b)))).
Definition test b := App (TAppC (newF TBool) TObs) (answer b).

Lemma meet_outcome :
  church (meet (name_relation total) (name_relation empty)) (newF TBool) (newF TBool) -∗
  E (iC TObs δ0) (test VTru) (test VFls).
Proof.
  iIntros "H".
  set (P := meet (name_relation total) (name_relation empty)).
  set (T := iC TObs δ0).
  set (δ := iconsC T (iconsV P δ0)).
  assert (HT : forall p, iC (var_cty 0) δ p ⊣⊢ iC TObs δ0 p).
  { intros p. change ((□ T p) ⊣⊢ T p)%I. iSplit; iIntros "#H"; done. }
  iApply (bi.equiv_entails_1_1 _ _ (E_proper _ _ HT _ _)). unfold test.
  iApply (E_app_rel (TU (TArr (var_vty 0) (var_cty 0))) (var_cty 0) δ with "[H] []").
  - iApply (specialize_result (iconsV P δ0) _ _ _ _ _ T). iExact "H".
  - unfold answer. cbn. iExists _,_. iSplit; first done. iModIntro.
    iApply (E_term _ (TVLam _ _) (TVLam _ _)). cbn. iExists _,_,_,_. iSplit; first done.
    iIntros "!>" (v w) "#P". cbn. iApply E_force_l.
    iPoseProof (meet_impossible (v,w) with "P") as "bad". iNext. done.
Qed.
End model.

Theorem church_not_intersection_preserving :
  ~ (forall Σ `{fplG Σ}, ⊢ church (meet (name_relation total) (name_relation empty))
                              (newF TBool) (newF TBool)).
Proof.
  intros HX.
  assert (HO : forall Σ `{fplG Σ}, ⊢ E (iC TObs δ0) (test VTru) (test VFls)).
  { intros Σ HG. iApply meet_outcome. iApply HX. }
  destruct (M_outcome _ _ HO) as [outcomes _].
  assert (Ht : halts (test VTru) VTru) by (eexists; run).
  assert (Hf : halts (test VFls) VFls) by (eexists; run).
  discriminate (halts_det _ _ _ (outcomes VTru Ht) Hf).
Qed.

Print Assumptions new_church.
Print Assumptions church_not_intersection_preserving.
