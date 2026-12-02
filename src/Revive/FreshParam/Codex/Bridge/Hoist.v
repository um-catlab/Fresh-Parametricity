(* A closure may be installed once, outside an arbitrary FPL context. A
   type-closed slot at the end of the term environment stays at the end
   when the context introduces either kind of type variable. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate PLRules.
From Revive.FreshParam.Codex.Bridge Require Import AlgebraSimulation RealizerTest.
Import ListNotations.

Definition stable X := ren_vty shift id X = X /\ ren_vty id shift X = X.
Lemma frame_value L S Γ Δ v A : L ∣ S ∣ Γ ⊢v v : A -> L ∣ S ∣ Γ ++ Δ ⊢v v : A.
Proof.
 intros H. pose proof (proj1 (typed_subst L) _ _ _ _ H var_vty var_cty var_vl (Γ ++ Δ) (okS_id L)) as T.
 rewrite map_subst_id,instId'_vl,subst_id_vty in T. apply T. intros i X E.
 rewrite subst_id_vty. apply T_Var. rewrite nth_error_app1; [assumption|apply nth_error_Some;congruence].
Qed.
Lemma frame_comp L S Γ Δ m B : L ∣ S ∣ Γ ⊢c m : B -> L ∣ S ∣ Γ ++ Δ ⊢c m : B.
Proof.
 intros H. rewrite <-(instId'_cm m). eapply typed_csubst;[|exact H]. intros i X E.
 apply T_Var. rewrite nth_error_app1; [assumption|apply nth_error_Some;congruence].
Qed.
Lemma frame_shiftV Γ X : stable X -> shiftV (Γ ++ [X]) = shiftV Γ ++ [X].
Proof. intros [HV _]. unfold shiftV;rewrite map_app;cbn;now rewrite HV. Qed.
Lemma frame_shiftC Γ X : stable X -> shiftC (Γ ++ [X]) = shiftC Γ ++ [X].
Proof. intros [_ HC]. unfold shiftC;rewrite map_app;cbn;now rewrite HC. Qed.
Local Hint Constructors cctx_typed vctx_typed : hoist.
Local Hint Resolve frame_value frame_comp : hoist.
Lemma frame_context L Γ B X : stable X ->
 (forall C Δ D, L ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> L ∣ Γ ++ [X] ⊢ B ⇝c C : Δ ++ [X] ⊢ D) /\
 (forall C Δ A, L ∣ Γ ⊢ B ⇝v C : Δ ⊢ A -> L ∣ Γ ++ [X] ⊢ B ⇝v C : Δ ++ [X] ⊢ A).
Proof.
 intro Hs. apply ctx_typed_ind;intros.
 all: repeat match goal with
 | H : _ ∣ _ ∣ _ ⊢c _ : _ |- _ => let T := fresh in pose proof (frame_comp _ _ _ [X] _ _ H) as T;clear H;revert T
 | H : _ ∣ _ ∣ _ ⊢v _ : _ |- _ => let T := fresh in pose proof (frame_value _ _ _ [X] _ _ H) as T;clear H;revert T
 end; intros;try solve [econstructor;eassumption].
 - apply CT_TLamV. rewrite frame_shiftV;assumption.
 - apply CT_TLamC. rewrite frame_shiftC;assumption.
Qed.

Fixpoint curry_context Γ := match Γ with
 | [] => CHole | A::Γ => ccomp (curry_context Γ) (CLam A CHole) end.
Lemma curry_context_typed L Γ B : Forall (okV L) Γ ->
 L ∣ Γ ⊢ B ⇝c curry_context Γ : [] ⊢ abstract_type Γ B.
Proof.
 revert B. induction Γ as [|A Γ IH];intros B HG; [constructor|]. inversion HG;subst.
 cbn [curry_context abstract_type].
 assert (HD : L ∣ A::Γ ⊢ B ⇝c CLam A CHole : Γ ⊢ TArr A B) by (eapply CT_Lam; [assumption|constructor]).
 eapply (proj1 (comp_typed _ _ _ _ _ _ HD)),IH; assumption.
Qed.
Lemma curry_plug Γ m : cplug (curry_context Γ) m = abstract Γ m.
Proof.
 revert m. induction Γ; intros;[reflexivity|]. cbn [curry_context abstract].
 rewrite (proj1 (plug_comp _ _)),IHΓ. reflexivity.
Qed.

Definition vars_upto {X} (n : nat) (f g : nat -> X) := forall i, i < n -> f i = g i.

