(* Reentering the ordinary language. A same-presentation conversion inserts
   W on the explicit-case side and ordinary eta on the literal side. A second
   conversion to the literal presentation removes the extra case arguments. *)
From Stdlib Require Import Lia.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import OpenAdapters PlainEta TTOpen TTBoundary TTSound MixedConversion WrapperSubst.
Require Revive.FreshParam.Codex.Bridge.AlgebraAdequacy.

Definition cross_program src dst Γ B M := adapt_vars dst src 0 Γ (adaptC src dst B M).
Definition plain_eta := cross_program false false.
Definition reenter := cross_program true false.
Lemma cross_typed src dst Γ B M :
 Forall (fun A => plV A=true) Γ -> plC B=true ->
 [] ∣ map (viewV src) Γ ⊢FPLc M : viewC src B ->
 [] ∣ map (viewV dst) Γ ⊢FPLc cross_program src dst Γ B M : viewC dst B.
Proof.
 intros HG HB HM. pose proof (proj2 adapters_typed B src dst _ _ _ HB HM) as Hout.
 pose proof (adapted_variables_typed Γ src dst [] [] [] (adaptC src dst B M) (viewC dst B)) as K.
 cbn [length app] in K. rewrite !app_nil_r in K. apply (K Hout HG).
Qed.
Lemma plain_map Γ : map (viewV false) Γ = Γ.
Proof. apply map_id. Qed.
Lemma eta_typed Γ B M :
 Forall (fun A => plV A=true) Γ -> plC B=true -> [] ∣ Γ ⊢FPLc M : B ->
 [] ∣ Γ ⊢FPLc plain_eta Γ B M : B.
Proof.
 intros HG HB HM. pose proof (cross_typed false false Γ B M HG HB) as K. rewrite !plain_map in K; auto.
Qed.
Lemma reenter_typed Γ B M :
 Forall (fun A => plV A=true) Γ -> plC B=true -> [] ∣ map trV Γ ⊢FPLc M : trC B ->
 [] ∣ Γ ⊢FPLc reenter Γ B M : B.
Proof.
 intros HG HB HM. pose proof (cross_typed true false Γ B M HG HB HM) as K. rewrite !plain_map in K; auto.
Qed.

Section sem.
Context `{fplG Σ}.
Definition endpoint f Γ B M N : iProp Σ :=
 □ ∀ δ ζ ξ, bindings f 0 Γ δ (val ζ) (val ξ) -∗ bc f B δ (comp ζ M) (comp ξ N).
Lemma ordinary_endpoint f Γ B M N : published f = false ->
 endpoint f Γ B M N ⊣⊢ present_qC (mode f) Γ M N B.
Proof.
 intro Hp. unfold endpoint,bindings,bc,bv,viewC,viewV,present_qC,present_G. rewrite Hp. reflexivity.
Qed.
Lemma cross_related src dst Γ B M N :
 Forall (fun A => plV A=true) Γ -> plC B=true ->
 endpoint src Γ B M N -∗ endpoint dst Γ B
  (cross_program (left_case src) (left_case dst) Γ B M)
  (cross_program (right_case src) (right_case dst) Γ B N).
Proof.
 intros HG HB. iIntros "#H !>" (δ ζ ξ) "#G".
 iDestruct (converted_bindings dst src Γ 0 δ ζ ξ HG with "G") as (α β) "(#Gs & _ & %Hred)".
 destruct Hred as [Hl Hr]. unfold cross_program.
 iApply (TT_expand _ _ _ _ _ (Hl _) (Hr _)).
 iApply (proj2 adapter_conversion B HB src dst δ (setval ζ α) (setval ξ β)).
 iApply ("H" $! δ (setval ζ α) (setval ξ β) with "Gs").
Qed.

Definition one_env l k Γ δ α β : iProp Σ :=
 □ ∀ i A, ⌜nth_error Γ i = Some A⌝ → oneV l A δ (α (k+i)) (β (k+i)).
Lemma eta_env l Γ k δ ζ β : Forall (fun A => plV A=true) Γ ->
 one_env l k Γ δ (val ζ) β -∗
 ∃ α, one_env l k Γ δ α β ∗ ⌜∀ i, i<k -> α i=val ζ i⌝ ∗
     ⌜∀ M, pure_steps (comp ζ (adapt_vars false false k Γ M)) (comp (setval ζ α) M)⌝.
Proof.
 intro HG. revert k. induction HG as [|A Γ HA HG IH]; iIntros (k) "#G".
 - iExists (val ζ). iSplit; [iIntros "!>" ([|i] X E);discriminate|].
   iSplit;iPureIntro;intros;[reflexivity|constructor].
 - iDestruct (IH (S k) with "[]") as (α) "(#Gtail & %HP & %Hsteps)".
   { iIntros "!>" (i X E). replace (S k+i) with (k+S i) by lia. iApply ("G" $! (S i) X);done. }
   iAssert (oneV l A δ (α k) (β k))%I as "#HA".
   { rewrite (HP k ltac:(lia)). replace k with (k+0) at 1 2 by lia. iApply ("G" $! 0 A);done. }
   iDestruct (proj1 ordinary_eta A HA l δ (setval ζ α) (var_vl k) (β k) with "HA") as (a) "[#Ha %HS]".
   iExists (replace_at k a α). iSplit.
   { iIntros "!>" ([|i] X E).
     - injection E as <-. rewrite Nat.add_0_r /replace_at Nat.eqb_refl;done.
     - unfold replace_at. assert (Nat.eqb (k+S i) k = false) as -> by (apply Nat.eqb_neq;lia).
       replace (k+S i) with (S k+i) by lia. iApply ("Gtail" $! i X);done. }
   iSplit;iPureIntro.
   + intros i Hi;unfold replace_at;assert (Nat.eqb i k = false) as -> by (apply Nat.eqb_neq;lia);auto.
   + intro M;cbn [adapt_vars]. eapply pure_comp;[apply Hsteps|]. unfold adapt_var.
     eapply pure_comp;[apply HS|]. rewrite comp_swap;constructor.
Qed.
Lemma eta_open (l : bool) Γ B M N :
 Forall (fun A => plV A=true) Γ -> plC B=true ->
 (if l then qC true Γ M N B else qC true Γ N M B) -∗
 (if l then qC true Γ (plain_eta Γ B M) N B else qC true Γ N (plain_eta Γ B M) B).
Proof.
 intros HG HB. destruct l;iIntros "#H !>" (δ ζ ξ) "#G".
 - iDestruct (eta_env true Γ 0 δ ζ (val ξ) HG with "G") as (α) "(#Gs & _ & %HS)".
   iApply (one_expand true _ _ _ _ _ (HS _)).
   iApply (proj2 ordinary_eta _ HB true δ (setval ζ α)). iApply ("H" $! δ (setval ζ α) ξ with "Gs").
 - iDestruct (eta_env false Γ 0 δ ξ (val ζ) HG with "G") as (β) "(#Gs & _ & %HS)".
   iApply (one_expand false _ _ _ _ _ (HS _)).
   iApply (proj2 ordinary_eta _ HB false δ (setval ξ β)). iApply ("H" $! δ ζ (setval ξ β) with "Gs").
Qed.
Lemma reentry_left Γ B M : Forall (fun A => plV A=true) Γ -> plC B=true -> Γ ⊢PLc M : B ->
 ⊢ qC true Γ (plain_eta Γ B (plain_eta Γ B M)) (reenter Γ B (WG Γ B (trc M))) B.
Proof.
 intros HG HB HM. rewrite -public_program. change (⊢ present_qC (mode literal) Γ (plain_eta Γ B (plain_eta Γ B M)) (reenter Γ B (boundary_program true Γ B (trc M))) B).
 rewrite -(ordinary_endpoint literal _ _ _ _ eq_refl).
 iApply (cross_related left_literal literal _ _ _ _ HG HB).
 iApply (cross_related left_literal left_literal _ _ _ _ HG HB).
 rewrite (ordinary_endpoint left_literal _ _ _ _ eq_refl). iApply (proj1 (proj2 raw_translated _ _ _ _ HM)).
Qed.
Lemma reentry_right Γ B M : Forall (fun A => plV A=true) Γ -> plC B=true -> Γ ⊢PLc M : B ->
 ⊢ qC true Γ (reenter Γ B (WG Γ B (trc M))) (plain_eta Γ B (plain_eta Γ B M)) B.
Proof.
 intros HG HB HM. rewrite -public_program. change (⊢ present_qC (mode literal) Γ (reenter Γ B (boundary_program true Γ B (trc M))) (plain_eta Γ B (plain_eta Γ B M)) B).
 rewrite -(ordinary_endpoint literal _ _ _ _ eq_refl).
 iApply (cross_related right_literal literal _ _ _ _ HG HB).
 iApply (cross_related right_literal right_literal _ _ _ _ HG HB).
 rewrite (ordinary_endpoint right_literal _ _ _ _ eq_refl). iApply (proj2 (proj2 raw_translated _ _ _ _ HM)).
Qed.
End sem.

Lemma plain_eta_contextual Γ B M : Forall (fun A => plV A=true) Γ -> plC B=true -> [] ∣ Γ ⊢FPLc M : B ->
 Γ ⊢FPL plain_eta Γ B M ≅ M : B.
Proof.
 intros HG HB HM. apply native_sound;[apply eta_typed;assumption|exact HM| |].
 - intros. iApply (eta_open true _ _ _ _ HG HB). iApply (ttfund_c _ _ _ HM).
 - intros. iApply (eta_open false _ _ _ _ HG HB). iApply (ttfund_c _ _ _ HM).
Qed.
Theorem ordinary_reentry Γ B M : Forall (fun A => plV A=true) Γ -> plC B=true -> Γ ⊢PLc M : B ->
 Γ ⊢FPL reenter Γ B (WG Γ B (trc M)) ≅ M : B.
Proof.
 intros HG HB HM. pose proof (proj2 AlgebraAdequacy.embed_typed _ _ _ _ HM) as HT.
 assert (Heta := eta_typed _ _ _ HG HB HT).
 eapply ctx_equiv_trans;[|eapply ctx_equiv_trans;[exact (plain_eta_contextual _ _ _ HG HB Heta)|exact (plain_eta_contextual _ _ _ HG HB HT)]].
 apply native_sound;[apply reenter_typed;[exact HG|exact HB|apply trW_typed,HM]|apply eta_typed;assumption| |].
 - intros;apply reentry_right;assumption.
 - intros;apply reentry_left;assumption.
Qed.
Print Assumptions ordinary_reentry.
