(* A closed package with a private state and a public observer. The test in
   the premise is a PL program: no target relation on states must be supplied.
   The state types and observer implementations are arbitrary PL types/terms. *)
From Stdlib Require Import List.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy PLRules CtxEquiv Translate OblTests.
From Revive.FreshParam.Codex Require Import Representation.
From Revive.FreshParam.Codex.Bridge Require Import TTOpen TTBoundary TTCompat WrapperSubst.
From Revive.FreshParam.Codex.Abstraction Require Import Observation.
Import ListNotations.

Definition state := var_vty 0.
Definition observer A := TU (TArr A TObs).
Definition fields := TProd state (observer state).
Definition object A a f := package fields A (VPair a f).
Definition send f a := App (Force f) a.
Definition inspect := VThunk (TLamV (Lam fields (RecProd (var_vl 0) (send (var_vl 0) (var_vl 1))))).
Definition examine := CAppL (CTAppC CHole TObs) inspect.

Lemma examine_typed : ctx_typed PL examine [] (existential fields).
Proof.
  eapply (CT_AppL _ _ _ _ _ _ (TU (TAllV (TArr fields TObs)))); [|tc].
  change (PL ∣ [] ⊢ existential fields ⇝c CTAppC CHole TObs : [] ⊢
    cinst (TArr (consumer fields) (var_cty 0)) TObs).
  apply CT_TAppC; [reflexivity|constructor].
Qed.

Lemma open_package S D A V C k : ⟨S ∣ App (TAppC (package D A V) C) k⟩ ↦*
  ⟨S ∣ App (TAppV (Force k) A) V⟩.
Proof.
  eapply St_step; [apply S_App,S_BetaC|]. eapply St_step; [apply S_Beta|].
  change (steps S (App (TAppV (Force k)
      (subst_vty var_vty var_cty (subst_vty (up_vl_vty var_vty) (up_vl_cty (scons C var_cty))
                                      (ren_vty id unscoped.shift A))))
    (subst_vl var_vty var_cty (scons k var_vl)
         (subst_vl (up_vl_vty var_vty) (up_vl_cty (scons C var_cty)) (up_vl_vl var_vl)
                   (ren_vl id unscoped.shift unscoped.shift V)))) S (App (TAppV (Force k) A) V)).
  rewrite renSubst_vl substSubst_vl renSubst_vty substSubst_vty.
  match goal with |- steps _ (App (TAppV (Force _) ?T) ?w) _ _ =>
    replace T with A; [replace w with V|] end.
  - apply St_refl.
  - symmetry. apply idSubst_vl; intros; reflexivity.
  - symmetry. apply idSubst_vty; intros; reflexivity.
Qed.

Lemma expose_object S A a f : ⟨S ∣ cplug examine (object A a f)⟩ ↦* ⟨S ∣ send f a⟩.
Proof.
  unfold object,examine. cbn [cplug]. eapply steps_trans; [apply open_package|].
  eapply St_step; [apply S_App,S_AppV,S_Force|].
  eapply St_step; [apply S_App,S_BetaV|].
  eapply St_step; [apply S_Beta|]. eapply St_step; [apply S_RecProd|].
  reflexivity || apply St_refl.
Qed.
Lemma after_object A a f A' a' f' :
  same_outcome (cplug examine (object A a f)) (cplug examine (object A' a' f')) ->
  same_outcome (send f a) (send f' a').
Proof.
  intro H. eapply compare_after; [exact H|apply expose_object..].
Qed.

Lemma body_typed Γ A f a : Γ ⊢PLv f : observer A -> Γ ⊢PLv a : A -> Γ ⊢PLc send f a : TObs.
Proof. intros Hf Ha. eapply T_App; [apply T_Force,Hf|apply Ha]. Qed.

Section invariants.
Context `{fplG Σ}.
Lemma fields_related A A' f g a b :
  [] ⊢PLv f : observer A -> [] ⊢PLv g : observer A' -> [] ⊢PLv a : A -> [] ⊢PLv b : A' ->
  same_outcome (send f a) (send g b) -> ⊢ invariant_for [] fields (VPair a f) (VPair b g).
Proof.
  intros Hf Hg Ha Hb Hobs. destruct (canon_U _ _ _ _ Hf) as [m ->].
  destruct (canon_U _ _ _ _ Hg) as [n ->].
  iIntros "!>" (δ ζ ξ) "_".
  set (R := (fun p : vl*vl => ⌜p = (value ζ (trv a),value ξ (trv b))⌝%I) : @VR Σ).
  iExists R. simpl. iExists _,_,_,_. iSplit; [done|]. iSplit; [done|].
  iExists _,_. iSplit; [done|]. iIntros "!>" (s t) "Ht".
  iDestruct "Ht" as (u v r r' E) "[#HR %Er]".
  injection E as -> ->. injection Er as -> ->. cbn [run fill_citem].
  iDestruct "HR" as %E. injection E as -> ->.
  assert ([] ⊢PLc App m a : TObs) as Hl by (eapply T_App; [inversion Hf;subst;eassumption|exact Ha]).
  assert ([] ⊢PLc App n b : TObs) as Hr by (eapply T_App; [inversion Hg;subst;eassumption|exact Hb]).
  assert (same_outcome (App m a) (App n b)) as Hab.
  { eapply compare_after; [exact Hobs|econstructor; [apply S_App,S_Force|constructor]..]. }
  iPoseProof (ground_related _ _ (kconsV R δ) ζ ξ Hl Hr Hab) as "#Hrun".
  iApply ("Hrun" $! [] [] with "[]"); done.
Qed.
End invariants.

Theorem object_transfer A A' a b f g :
  plV A = true -> plV A' = true ->
  [] ⊢PLv a : A -> [] ⊢PLv b : A' -> [] ⊢PLv f : observer A -> [] ⊢PLv g : observer A' ->
  [] ⨾ [] ⨾ [] ⊩ PEqC (existential fields) (object A a f) (object A' b g) ->
  [] ⊢FPL WG [] (existential fields) (trc (object A a f)) ≅
            WG [] (existential fields) (trc (object A' b g)) : trC (existential fields).
Proof.
  intros HA HA' Ha Hb Hf Hg Hproof.
  assert ([] ⊢PLv VPair a f : fields_at fields A) as Hleft by (constructor;assumption).
  assert ([] ⊢PLv VPair b g : fields_at fields A') as Hright by (constructor;assumption).
  destruct (adequacy _ _ _ _ (package_typed [] fields A _ eq_refl HA Hleft)
              (package_typed [] fields A' _ eq_refl HA' Hright) Hproof) as [_ [_ Hctx]].
  pose proof (after_object _ _ _ _ _ _ (Hctx _ examine_typed)) as Hobs.
  apply (representation_independence [] fields A A' (VPair a f) (VPair b g)); try assumption; try constructor.
  - intros. eapply fields_related; eassumption.
  - intros. eapply fields_related; try eassumption. destruct Hobs as [Hhalt Herr].
    split; [intro k; symmetry; apply Hhalt|symmetry; assumption].
Qed.
Print Assumptions object_transfer.
