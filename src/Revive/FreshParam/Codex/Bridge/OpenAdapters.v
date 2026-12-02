(* The open boundary converts each free value in the opposite direction to
   the result. Free-variable order is exactly the order used by WG. *)
From Stdlib Require Import List Lia.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv.
From Revive.FreshParam.Codex.Bridge Require Import MixedConversion TTOpen TTSound WrapperSubst.
Require Revive.FreshParam.Codex.Bridge.AlgebraAdequacy.

Definition adapt_var src dst k A M :=
 adaptV src dst A (var_vl k) (ren_cm id id (swap0 k) M).
Fixpoint adapt_vars src dst k Γ M :=
 match Γ with [] => M | A :: Γ => adapt_vars src dst (S k) Γ (adapt_var src dst k A M) end.
Definition boundary_program tag Γ B M := adapt_vars true tag 0 Γ (adaptC tag true B M).

Lemma public_vars k Γ M : adapt_vars true true k Γ M = Wvars k Γ M.
Proof.
 revert k M. induction Γ;intros;cbn [adapt_vars Wvars]; [reflexivity|].
 rewrite IHΓ. unfold adapt_var,Wvar. now rewrite (proj1 old_wrapper).
Qed.
Lemma public_program Γ B M : boundary_program true Γ B M = WG Γ B M.
Proof. unfold boundary_program,WG. now rewrite public_vars (proj2 old_wrapper). Qed.

Lemma lookup_spot {X} (pre tail : list X) (x : X) : nth_error (pre ++ x :: tail) (length pre) = Some x.
Proof. rewrite nth_error_app2; last lia. now rewrite PeanoNat.Nat.sub_diag. Qed.
Lemma lookup_replaced {X} (pre tail : list X) (x y : X) i : i ≠ length pre ->
 nth_error (pre ++ x :: tail) i = nth_error (pre ++ y :: tail) i.
Proof.
 intro H. destruct (PeanoNat.Nat.lt_ge_cases i (length pre)) as [Hlt|Hge].
 - rewrite !nth_error_app1;auto.
 - rewrite !nth_error_app2;try lia. destruct (i-length pre) eqn:E;[lia|reflexivity].
Qed.
Lemma adapted_variables_typed Γ src dst S :
 forall pre tail M B,
 FPL ∣ S ∣ pre ++ map (viewV src) Γ ++ tail ⊢c M : B ->
 Forall (fun A => plV A = true) Γ ->
 FPL ∣ S ∣ pre ++ map (viewV dst) Γ ++ tail ⊢c adapt_vars dst src (length pre) Γ M : B.
Proof.
 induction Γ as [|A Γ IH];intros pre tail M B HM HΓ;[exact HM|]. inversion HΓ as [|? ? HA HG];subst.
 cbn [adapt_vars List.map] in *. 
 change (FPL ∣ S ∣ pre ++ ([viewV dst A] ++ (map (viewV dst) Γ ++ tail)) ⊢c
   adapt_vars dst src (Datatypes.S (length pre)) Γ (adapt_var dst src (length pre) A M) : B).
 rewrite app_assoc. replace (Datatypes.S (length pre)) with (length (pre ++ [viewV dst A])) by (rewrite length_app;cbn;lia).
 apply IH; [|exact HG]. rewrite -app_assoc;cbn [app]. unfold adapt_var.
 eapply (proj1 adapters_typed); [exact HA|apply T_Var;apply lookup_spot|].
 eapply typed_cren; [|exact HM]. intros i. unfold swap0.
 destruct (PeanoNat.Nat.eqb_spec i (length pre)) as [->|Hn].
 - cbn. symmetry. apply lookup_spot.
 - cbn. apply lookup_replaced,Hn.
Qed.
Lemma boundary_program_typed Γ B tag M :
 Forall (fun A => plV A = true) Γ -> plC B = true ->
 [] ∣ map (viewV tag) Γ ⊢FPLc M : viewC tag B ->
 [] ∣ map trV Γ ⊢FPLc boundary_program tag Γ B M : trC B.
Proof.
 intros HG HB HM. pose proof (proj2 adapters_typed B tag true _ _ _ HB HM) as Hout.
 pose proof (adapted_variables_typed Γ tag true [] [] [] (adaptC tag true B M) (trC B)) as K.
 cbn [length app] in K. rewrite !app_nil_r in K. apply (K Hout HG).
Qed.

Section semantic.
Context `{fplG Σ}.
Definition bindings f k Γ δ α β : iProp Σ :=
 □ ∀ i A, ⌜nth_error Γ i = Some A⌝ → bv f A δ (α (k+i), β (k+i)).
Lemma converted_bindings src dst Γ k δ ζ ξ : Forall (fun A => plV A = true) Γ ->
 bindings src k Γ δ (val ζ) (val ξ) -∗
 ∃ α β, bindings dst k Γ δ α β ∗
   ⌜(∀ i, i < k → α i = val ζ i) ∧ (∀ i, i < k → β i = val ξ i)⌝ ∗
   ⌜(∀ M, pure_steps (comp ζ (adapt_vars (left_case src) (left_case dst) k Γ M)) (comp (setval ζ α) M)) ∧
     (∀ N, pure_steps (comp ξ (adapt_vars (right_case src) (right_case dst) k Γ N)) (comp (setval ξ β) N))⌝.
Proof.
 intros HG. revert k. induction HG as [|A Γ HA HG IH];iIntros (k) "#G".
 - iExists (val ζ),(val ξ). iSplit; [iIntros "!>" ([|i] B Hi);discriminate|].
   iSplit;iPureIntro;split;intros;try reflexivity;constructor.
 - iDestruct (IH (S k) with "[]") as (α β) "(#Gtail & %Hpre & %Hrest)".
   { iIntros "!>" (i B Hi). replace (S k+i) with (k+S i) by lia. iApply ("G" $! (S i) B);done. }
   destruct Hpre as [HL HR]. destruct Hrest as [Hml Hmr].
   iAssert (bv src A δ (α k,β k))%I as "#Ha".
   { rewrite (HL k ltac:(lia)) (HR k ltac:(lia)). replace k with (k+0) at 1 2 by lia.
     iApply ("G" $! 0 A);done. }
   iDestruct (proj1 adapter_conversion A HA src dst δ (setval ζ α) (setval ξ β)
       (var_vl k) (var_vl k) with "Ha") as (a b) "(#Hab & %Hal & %Har)".
   iExists (replace_at k a α),(replace_at k b β). iSplit.
   { iIntros "!>" ([|i] B Hnth).
     - injection Hnth as <-. rewrite Nat.add_0_r /replace_at Nat.eqb_refl. done.
     - unfold replace_at. assert (Nat.eqb (k+S i) k = false) as -> by (apply Nat.eqb_neq;lia).
       replace (k+S i) with (S k+i) by lia. iApply ("Gtail" $! i B);done. }
   iSplit;iPureIntro.
   + split; intros i Hi;unfold replace_at;assert (Nat.eqb i k = false) as -> by (apply Nat.eqb_neq;lia);auto with arith.
   + split;intro M;cbn [adapt_vars].
     * eapply pure_comp;[apply Hml|]. unfold adapt_var. eapply pure_comp;[apply Hal|]. rewrite comp_swap;constructor.
     * eapply pure_comp;[apply Hmr|]. unfold adapt_var. eapply pure_comp;[apply Har|]. rewrite comp_swap;constructor.
Qed.

Lemma open_conversion f Γ B M N : published f = false -> Forall (fun A => plV A = true) Γ -> plC B = true ->
 present_qC (mode f) Γ M N B -∗ qC true (map trV Γ)
 (boundary_program (left_case f) Γ B M) (boundary_program (right_case f) Γ B N) (trC B).
Proof.
 intros Hf HG HB. iIntros "#H !>" (δ ζ ξ) "#G".
 iDestruct (converted_bindings public f Γ 0 δ ζ ξ HG with "[]") as (α β) "(#Gs & _ & %Hred)".
 { iIntros "!>" (i A Hi). iApply ("G" $! i (trV A)). iPureIntro. rewrite nth_error_map Hi. done. }
 destruct Hred as [Hl Hr]. unfold boundary_program.
 iApply (TT_expand _ _ _ _ _ (Hl _) (Hr _)).
 iApply (proj2 adapter_conversion B HB f public δ (setval ζ α) (setval ξ β)).
 rewrite /bc /viewC Hf. iApply ("H" $! δ (setval ζ α) (setval ξ β) with "[]").
 iIntros "!>" (i A Hi). iPoseProof ("Gs" $! i A Hi) as "Hval". iEval (rewrite /bv /viewV Hf) in "Hval". done.
Qed.
End semantic.

Lemma raw_boundary_typed Γ B M :
 Forall (fun A => plV A = true) Γ -> plC B = true -> Γ ⊢PLc M : B ->
 [] ∣ map trV Γ ⊢FPLc boundary_program false Γ B M : trC B.
Proof.
 intros HG HB HM. apply boundary_program_typed;[exact HG|exact HB|].
 change (FPL ∣ [] ∣ map id Γ ⊢c M : B). rewrite map_id.
 exact (proj2 AlgebraAdequacy.embed_typed _ _ _ _ HM).
Qed.

Theorem wrapped_is_open_boundary Γ B M :
 Forall (fun A => plV A = true) Γ -> plC B = true -> Γ ⊢PLc M : B ->
 map trV Γ ⊢FPL boundary_program false Γ B M ≅ WG Γ B (trc M) : trC B.
Proof.
 intros HG HB HM. apply native_sound;[apply raw_boundary_typed;assumption|apply trW_typed,HM| |].
 - intros Σ HΣ. rewrite -public_program. iApply (open_conversion left_literal _ _ _ _ eq_refl HG HB).
   iApply (proj1 (proj2 raw_translated _ _ _ _ HM)).
 - intros Σ HΣ. rewrite -public_program. iApply (open_conversion right_literal _ _ _ _ eq_refl HG HB).
   iApply (proj2 (proj2 raw_translated _ _ _ _ HM)).
Qed.

Theorem native_relation_suffices Γ B M N :
 Forall (fun A => plV A = true) Γ -> plC B = true -> Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
 (forall Σ `{fplG Σ}, ⊢ qC true Γ M N B) -> (forall Σ `{fplG Σ}, ⊢ qC true Γ N M B) ->
 map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B.
Proof.
 intros HG HB HM HN Hmn Hnm. eapply ctx_equiv_trans;[apply ctx_equiv_sym,wrapped_is_open_boundary;eassumption|].
 eapply ctx_equiv_trans;[|apply wrapped_is_open_boundary;eassumption].
 apply native_sound;[apply raw_boundary_typed;assumption|apply raw_boundary_typed;assumption| |].
 - intros Σ HΣ. iApply (open_conversion literal _ _ _ _ eq_refl HG HB). iApply Hmn.
 - intros Σ HΣ. iApply (open_conversion literal _ _ _ _ eq_refl HG HB). iApply Hnm.
Qed.
Print Assumptions wrapped_is_open_boundary.
Print Assumptions native_relation_suffices.
