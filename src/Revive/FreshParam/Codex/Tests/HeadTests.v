(* Terminal tests at a computation variable admit a semantic coercion
   unavailable in the syntax. It can demand a head normal form at a negative
   type. PL's own eta law is already enough to refute soundness in Jopen. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre adequacy.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules CtxEquiv Translate FPLSound OblTests.
From Revive.FreshParam.Codex.Bridge Require Import Fresh Stacks Extensional Boundary WrapperSubst Open.
Import ListNotations.

Definition B := TArr TBool TObs.
Definition D := var_cty 0.
Definition poly := TAllC (TArr (TU (var_cty 0)) (var_cty 1)).
Definition G := [TU poly].
Definition loop := Fix B (Force (var_vl 0)).
Definition eta := Lam TBool (App (ren_cm id id unscoped.shift loop) (var_vl 0)).
Definition invoke k := App (TAppC (Force (var_vl 0)) B) (VThunk k).

Lemma source_eta : G ⨾ [] ⨾ [] ⊩ PEqC D (invoke eta) (invoke loop).
Proof.
  pose proof (D_EtaArr G [] [] loop TBool TObs ltac:(tc)) as H.
  pose proof (eq_cong G [] [] (TU B) (TU D)
    (VThunk (App (TAppC (Force (var_vl 1)) B) (var_vl 0)))
    (VThunk loop) (VThunk eta) ltac:(tc) ltac:(tc) H) as H1.
  apply eq_sym; [tc|exact H1].
Qed.

(* This target realizer ignores the type argument and forces its input.
   At D := the indiscrete terminal relation, any E R entails E D. *)
Definition coerce := VThunk (TLamC (Lam (TU (var_cty 0)) (Force (var_vl 0)))).
Definition at_coerce := Close var_vty var_cty (fun _ => coerce).

Section model.
Context `{fplG Σ}.
Definition any_term : @TR Σ := fun _ => True%I.
Definition any_env : @ienv Σ := IEnv (fun _ _ => True%I) (fun _ => any_term).

Lemma E_any (T : TR) A C : E T A C ⊢ E (iC D any_env) A C.
Proof.
  iIntros "H" (S) "Hs". iApply (wp_wand with "(H Hs)").
  iIntros (t) "H". iDestruct "H" as (L t') "(% & Hs & _)". iExists L,t'. iFrame "Hs". iSplit; [done|].
  iRight. done.
Qed.

Lemma J_atomic δ i M N : Jc (var_cty i) δ M N ⊣⊢ □ E (iC (var_cty i) δ) M N.
Proof.
  iSplit.
  - iIntros "#J !>". iApply ("J" $! [] [] _ with "[]"). done.
  - iIntros "#H !>" (s s' T) "(% & % & %)"; subst; done.
Qed.

Lemma coerce_valid : ⊢ Jv (TU poly) any_env (coerce,coerce).
Proof.
  iExists _, _. iSplit; [done|].
  iApply (rc_tlamC false (TArr (TU (var_cty 0)) (var_cty 1)) any_env
     (Lam (TU (var_cty 0)) (Force (var_vl 0))) (Lam (TU (var_cty 0)) (Force (var_vl 0)))). iIntros "!>" (A A' R).
  cbn [tsubstC subst_cm]. iApply (rc_lam false (TU (var_cty 0)) (var_cty 1) (iconsC R any_env)
    _ _ (Force (var_vl 0)) (Force (var_vl 0))).
  iIntros "!>" (v w) "#Hv".
  iPoseProof (rv_force false (var_cty 0) (iconsC R any_env) v w with "Hv") as "#H".
  iPoseProof (bi.equiv_entails_1_1 _ _ (J_atomic (iconsC R any_env) 0 (Force v) (Force w)) with "H") as "#E".
  iApply (bi.equiv_entails_1_2 _ _ (J_atomic (iconsC R any_env) 1 (Force v) (Force w))). iModIntro. iApply (E_any (iC (var_cty 0) (iconsC R any_env))). iExact "E".
Qed.

Lemma coerce_environment : ⊢ env_rel false 0 G any_env (val at_coerce) (val at_coerce).
Proof.
  iIntros "!>" ([|i] A Hi); cbn in Hi; [injection Hi as <-|destruct i; discriminate].
  iApply coerce_valid.
Qed.
End model.

Definition terminates P := exists (L : list vty) (t : tval), steps [] P L (of_tval t).

(* The adequacy argument of FPLSound.M_outcome, with only the fact that the
   right evaluation reaches a terminal retained from its postcondition. *)
Lemma terminal_test_adequate P Q :
  (forall Σ `{fplG Σ}, ⊢ E any_term P Q) -> terminates P -> terminates Q.
Proof.
  intros HE (L & t & Ht).
  assert (Had : adequate NotStuck P [] (fun _ _ => terminates Q)).
  { apply (wp_adequacy_gen HasLc fplΣ fpl_lang NotStuck P [] (fun _ => terminates Q)).
    intros Hinv κs.
    iMod (ghost_var_alloc ([] : list vty)) as (γS0) "[Hs1 Hs2]".
    iMod (gset_bij_own_alloc_empty (A := nat) (B := nat)) as (γB0) "Hb".
    iMod (ghost_map_alloc_empty (K := nat * nat) (V := gname)) as (γP0) "Hp".
    pose (HG := FplG fplΣ Hinv _ _ _ _ γS0 γB0 γP0).
    iModIntro. iExists (λ σ _, @sinterp fplΣ HG σ), (λ _, True%I).
    iSplitL "Hs2 Hb Hp".
    { iExists [], ∅, ∅. iFrame. iPureIntro. split; [set_solver| intros nm [x Hx]; rewrite lookup_empty in Hx; discriminate]. }
    iPoseProof (HE fplΣ HG $! [] with "Hs1") as "Hwp".
    iApply (wp_wand with "Hwp"). iIntros (v) "H".
    iDestruct "H" as (S t') "(%Hr & _)". iPureIntro. exists S, t'. assumption. }
  exact (adequate_result _ _ _ _ Had [] L t (steps_erased _ _ _ _ Ht)).
Qed.

Definition instrument M := comp at_coerce (trc (invoke M)).

Lemma lhs_terminates : terminates (instrument eta).
Proof. exists [], (TVLam TBool (App loop (var_vl 0))). unfold instrument, comp, at_coerce, invoke, coerce, eta, loop, B. cbn. OblTests.run. Qed.

Lemma extract_prefix L M L1 N Lf O :
  steps L M L1 N -> steps L M Lf O -> terminal O -> steps L1 N Lf O.
Proof.
  intros Hp. induction Hp; [auto|]. intros Ho Ht. inversion Ho; subst.
  - inversion Ht; subst; inversion H.
  - match goal with h : step _ _ _ _ |- _ => first [constr_eq h H; fail 1 | destruct (step_det _ _ _ _ H _ _ h) as [-> ->]] end.
    apply IHHp; assumption.
Qed.

Lemma cycle_no_result L M L' O : steps L M L' O -> M = loop \/ M = Force (VThunk loop) ->
  ~terminal O.
Proof.
  intros Hr. induction Hr; intros [-> | ->].
  - inversion 1.
  - inversion 1.
  - destruct (step_det _ _ _ _ H _ _ (S_Fix _ B (Force (var_vl 0)))) as [-> ->]. apply IHHr. by right.
  - destruct (step_det _ _ _ _ H _ _ (S_Force _ loop)) as [-> ->]. apply IHHr. by left.
Qed.
Lemma rhs_diverges : ~terminates (instrument loop).
Proof.
  intros (L & t & H).
  assert (Hp : steps [] (instrument loop) [] loop).
  { unfold instrument, comp, at_coerce, invoke, coerce. cbn. do 4 (econstructor 2; [repeat constructor|cbn]). constructor. }
  assert (Ht : terminal (of_tval t)) by (destruct t; constructor).
  eapply cycle_no_result; [eapply extract_prefix; [exact Hp|exact H|exact Ht]|by left|exact Ht].
Qed.

Theorem semantic_eta_fails :
  ~ (forall Σ `{fplG Σ}, ⊢ Jopen G (trc (invoke eta)) (trc (invoke loop)) D).
Proof.
  intros Hopen. apply rhs_diverges. eapply terminal_test_adequate; [|exact lhs_terminates].
  intros Σ HG. iPoseProof (Hopen Σ HG $! any_env at_coerce at_coerce with "[]") as "#HJ"; first iApply coerce_environment.
  iPoseProof (bi.equiv_entails_1_1 _ _ (J_atomic any_env 0 _ _) with "HJ") as "#HE".
  iIntros (L) "Hs". iApply (wp_wand with "(HE Hs)").
  iIntros (t) "H". iDestruct "H" as (L' t') "(%Hr & Hs & _)". iExists L',t'. iFrame. iSplit; [done|by iRight].
Qed.

Print Assumptions source_eta.
Print Assumptions semantic_eta_fails.
