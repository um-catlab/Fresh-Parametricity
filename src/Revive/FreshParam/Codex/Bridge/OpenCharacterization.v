(* Hoist one literal test closure outside the target context. Its type binds
   exactly the type variables captured by that context. The native boundary
   then preserves contextual equivalence at open interfaces in both directions. *)
From Stdlib Require Import List Lia.
From iris.proofmode Require Import proofmode.
From iris.program_logic Require Import weakestpre.
From iris.base_logic.lib Require Import ghost_var gset_bij ghost_map saved_prop.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate CtxEquiv Erase.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Bridge Require Import ContextPath PathAbstraction FreeSlots Reentry Characterization
  OpenAdapters TTSound MixedConversion WrapperSubst CloseApply Hoist RealizerTest TTBoundary.
From Revive.FreshParam.Codex.Logic Require Import GroundContext.

Section morphism.
Context `{fplG Σ}.
Lemma native_endpoint tag Γ B M N : endpoint (signature tag) Γ B M N ⊣⊢
 qC true (map (viewV tag) Γ) M N (viewC tag B).
Proof.
 rewrite /endpoint. iSplit;iIntros "#H !>" (δ ζ ξ) "#G".
 - rewrite -(native_face tag). iApply ("H" with "[]"). iIntros "!>" (i A Hi).
   iPoseProof ("G" $! i (viewV tag A) with "[]") as "Hv".
   { iPureIntro. rewrite nth_error_map Hi. reflexivity. }
   destruct tag;iExact "Hv".
 - rewrite native_face. iApply ("H" with "[]"). iIntros "!>" (i A Hi).
   rewrite nth_error_map in Hi. destruct (nth_error Γ i) as [X|] eqn:Ex;[|discriminate]. injection Hi as <-.
   iPoseProof ("G" $! i X Ex) as "Hv". destruct tag;iExact "Hv".
Qed.
Lemma cross_open_rule s d Γ B M N : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 qC true (map (viewV s) Γ) M N (viewC s B) -∗ qC true (map (viewV d) Γ)
  (cross_program s d Γ B M) (cross_program s d Γ B N) (viewC d B).
Proof.
 intros HG HB. rewrite -(native_endpoint s) -(native_endpoint d).
 pose proof (cross_related (signature s) (signature d) Γ B M N HG HB) as Hx.
 rewrite (proj1(sides s)) (proj2(sides s)) (proj1(sides d)) (proj2(sides d)) in Hx. iApply Hx.
Qed.
End morphism.

Definition test_body C s d Γ B := cross_program s d Γ B
 (open_term (cpath C) (map (viewV s) Γ) (Force (var_vl 0))).
Definition hoisted C s d Γ B :=
 let O := map (viewV s) Γ in let R := viewC s B in
 CAppR (Lam (closure_kind (cpath C) O R) (cplug C (test_body C s d Γ B)))
       (VCThunk (close_hole (cpath C) O)).
Lemma open_typed_root bs Γ M B : [] ∣ Γ ⊢FPLc M : B ->
 [] ∣ Γ ⊢FPLc open_term bs Γ (Force (VThunk (close_term bs Γ M))) : B.
Proof.
 intro H. assert (Hg : Forall (okV FPL) Γ) by (apply Forall_forall;intros;exact I).
 pose proof (proj1 (plug_typed _ _ _ _ H) _ _ _ (close_hole_typed _ bs _ _ Hg)) as Hclose.
 rewrite close_hole_plug in Hclose. unfold open_term. rewrite -{1}(app_nil_r Γ).
 apply apply_args_typed. assert (Hwide : [] ∣ [] ⊢FPLc Force (VThunk (close_term bs Γ M)) : quantify bs (abstract_type Γ B)) by (apply T_Force,T_Thunk,Hclose).
 clear Hclose. revert Hwide. generalize (Force (VThunk (close_term bs Γ M))). induction bs as [|[] bs IH];intros;cbn in *;
 [assumption|apply IH;assumption|apply IH, (open_typevar_v []);assumption|apply IH, (open_typevar_c []);assumption].
Qed.
Lemma hoisted_typed C s d Γ B :
 Forall (fun A=>plV A=true) Γ -> plC B=true -> ctx_typed FPL C (map (viewV d) Γ) (viewC d B) ->
 ctx_typed FPL (hoisted C s d Γ B) (map (viewV s) Γ) (viewC s B).
Proof.
 intros HG HB HC. unfold ctx_typed,hoisted. eapply CT_AppR.
 - eapply T_Lam;[exact I|].
   set (X:=closure_kind (cpath C) (map (viewV s) Γ) (viewC s B)).
   pose proof (proj1 (framed FPL _ _) _ _ _ HC X) as Hframe.
   eapply (proj1 (plug_typed FPL _ _ _ _) _ _ _ Hframe).
   Unshelve.
   unfold test_body,cross_program. 
   eapply (adapted_variables_typed Γ s d [] [] [frame_type (cpath C) X]);[|exact HG].
   eapply (proj2 adapters_typed);[exact HB|]. apply external_application_typed.
 - eapply VCT_Thunk,close_hole_typed. apply Forall_forall;intros;exact I.
Qed.

Lemma pure_outcome P Q : pure_steps P Q -> same_outcome P Q.
Proof.
 intro H. pose proof (pure_steps_state [] _ _ H) as Hsteps.
 destruct (to_path _ _ _ _ Hsteps) as [i Hi].
 assert (HT : forall O, terminal O -> ((exists S,steps [] P S O) <-> (exists S,steps [] Q S O))).
 { intros O HO;split;intros [S HS];exists S; [|eapply steps_trans;eassumption].
   destruct (to_path _ _ _ _ HS) as [j Hj]. destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hj HO) as (k&_&Hk).
   apply (from_path _ _ _ _ _ Hk). }
 split;[intros b;apply HT;constructor|apply HT;constructor].
Qed.
Lemma outcome_trans p q r : same_outcome p q -> same_outcome q r -> same_outcome p r.
Proof. intros [H E] [H' E'];split;[intro b;rewrite H;apply H'|tauto]. Qed.
Lemma outcome_sym p q : same_outcome p q -> same_outcome q p.
Proof. intros [H E];split;[intro b;symmetry;apply H|symmetry;exact E]. Qed.

Lemma hoisted_beta C s d Γ B M : ctx_typed FPL C (map (viewV d) Γ) (viewC d B) ->
 pure_steps (cplug (hoisted C s d Γ B) M)
  (cplug C (cross_program s d Γ B
    (open_term (cpath C) (map (viewV s) Γ) (Force (VThunk (close_term (cpath C) (map (viewV s) Γ) M)))))).
Proof.
 intro HC. set (bs:=cpath C). set (V:=VThunk (close_term bs (map (viewV s) Γ) M)).
 assert (Hdepth : term_depth bs=length Γ).
 { pose proof (proj1 (context_depth FPL _ _) _ _ _ HC) as Ee. rewrite length_map in Ee. cbn in Ee. unfold bs. symmetry. exact Ee. }
 cbn [hoisted cplug vplug]. rewrite close_hole_plug. econstructor; [intros;apply S_Beta|].
 change (pure_steps (comp (install V) (cplug C (test_body C s d Γ B))) (cplug C (cross_program s d Γ B (open_term bs (map (viewV s) Γ) (Force V))))).
 pose proof (proj1 (plugging FPL _ _ (test_body C s d Γ B)) _ _ _ HC (install V) (proj1 (install_framed V))) as E.
 rewrite E. unfold test_body. fold bs.
 pose proof (path_framed bs 0 _ (install_framed V)) as HF. cbn [Nat.add] in HF.
 rewrite (crossed_sub (term_depth bs) Γ s d B _ _ ltac:(lia) HF).
 rewrite (open_term_sub bs (map (viewV s) Γ) (install V) (Force (var_vl 0)) ltac:(now rewrite length_map)). constructor.
Qed.
Lemma reopened_client C s d Γ B M : Forall (fun A=>plV A=true) Γ -> plC B=true ->
 [] ∣ map (viewV s) Γ ⊢FPLc M : viewC s B -> ctx_typed FPL C (map (viewV d) Γ) (viewC d B) ->
 same_outcome (cplug (hoisted C s d Γ B) M) (cplug C (cross_program s d Γ B M)).
Proof.
 intros HG HB HM HC. eapply outcome_trans;[apply pure_outcome,hoisted_beta,HC|].
 set (P:=open_term (cpath C) (map (viewV s) Γ) (Force (VThunk (close_term (cpath C) (map (viewV s) Γ) M)))).
 pose proof (opened_closure (cpath C) (map (viewV s) Γ) M) as HR.
 assert (HP:=open_typed_root (cpath C) _ _ _ HM).
 enough (He : map (viewV d) Γ ⊢FPL cross_program s d Γ B P ≅ cross_program s d Γ B M : viewC d B) by exact (proj2 (proj2 He) _ HC).
 apply native_sound;[apply cross_typed;assumption|apply cross_typed;assumption| |].
 - intros Σ HΣ. iApply (cross_open_rule _ _ _ _ _ _ HG HB). iIntros "!>" (δ ζ ξ) "#G".
   iApply (TT_expand _ _ _ (comp ζ M) (comp ξ M));[apply pure_subst, HR|constructor|]. 
   iApply (ttfund_c _ _ _ HM $! δ ζ ξ with "G").
 - intros Σ HΣ. iApply (cross_open_rule _ _ _ _ _ _ HG HB). iIntros "!>" (δ ζ ξ) "#G".
   iApply (TT_expand _ _ _ (comp ζ M) (comp ξ M));[constructor|apply pure_subst, HR|].
   iApply (ttfund_c _ _ _ HM $! δ ζ ξ with "G").
Qed.

Theorem cross_congruence s d Γ B M N :
 Forall (fun A=>plV A=true) Γ -> plC B=true ->
 map (viewV s) Γ ⊢FPL M ≅ N : viewC s B ->
 map (viewV d) Γ ⊢FPL cross_program s d Γ B M ≅ cross_program s d Γ B N : viewC d B.
Proof.
 intros HG HB [HM [HN He]]. split;[apply cross_typed;assumption|split;[apply cross_typed;assumption|]].
 intros C HC. eapply outcome_trans;[apply outcome_sym,(reopened_client _ _ _ _ _ _ HG HB HM HC)|].
 eapply outcome_trans;[apply He,hoisted_typed;assumption|exact (reopened_client _ _ _ _ _ _ HG HB HN HC)].
Qed.

Theorem wrapped_iff_literal Γ B M N :
 Forall (fun A=>plV A=true) Γ -> plC B=true -> Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
 (map trV Γ ⊢FPL WG Γ B (trc M) ≅ WG Γ B (trc N) : trC B <-> Γ ⊢FPL M ≅ N : B).
Proof.
 intros HG HB HM HN. split;intro He.
 - eapply ctx_equiv_trans;[apply ctx_equiv_sym,ordinary_reentry;eassumption|].
   eapply ctx_equiv_trans;[|apply ordinary_reentry;eassumption].
   pose proof (cross_congruence true false Γ B _ _ HG HB He) as Hx. now rewrite plain_map in Hx.
 - eapply ctx_equiv_trans;[apply ctx_equiv_sym,wrapped_is_open_boundary;eassumption|].
   eapply ctx_equiv_trans;[|apply wrapped_is_open_boundary;eassumption].
   pose proof (cross_congruence false true Γ B M N HG HB) as Hx. rewrite plain_map in Hx. apply Hx,He.
Qed.
Print Assumptions wrapped_iff_literal.
