(* Contextual equivalence transfers across a closed first-order interface.
   Only the interface is restricted. Operational adequacy handles arbitrary
   PL computation inside it, including impredicative polymorphism and fix. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy CtxEquiv Translate PLLogic.
From Revive.FreshParam.Codex.Logic Require Import FirstOrder GroundContext.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
Import ListNotations.

Lemma strip_ground_prefix S M T o :
  steps S M S T -> ground_outcome S M o <-> ground_outcome S T o.
Proof.
  intros Hp. split.
  - intros [Sf Hrun]. destruct (to_path _ _ _ _ Hp) as [i Hi].
    destruct (to_path _ _ _ _ Hrun) as [k Hk].
    destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hk (result_terminal o))
      as [j [_ Hj]].
    exists Sf. eapply from_path; eassumption.
  - intros [Sf H]. exists Sf. eapply steps_append; eassumption.
Qed.

Fixpoint app_context C vs :=
  match vs with
  | [] => C
  | v :: vs' => app_context (CAppL C v) vs'
  end.
Lemma app_context_plug C vs M : cplug (app_context C vs) M = apps (cplug C M) vs.
Proof. revert C; induction vs; intros; cbn; [reflexivity | apply IHvs]. Qed.
Lemma app_context_typed ds vs : arguments ds vs -> forall Γ B C,
  PL ∣ Γ ⊢ B ⇝c C : [] ⊢ iface ds -> ctx_typed PL (app_context C vs) Γ B.
Proof.
  induction 1; intros; [assumption |].
  apply IHForall2. econstructor; [eassumption | eapply datum_typed; eassumption].
Qed.

Theorem closed_first_order_from_context ds M N :
  [] ⊢PL M ≅ N : iface ds ->
  [] ⊢FPL WG [] (iface ds) (trc M) ≅ WG [] (iface ds) (trc N) : trC (iface ds).
Proof.
  intros [HM [HN HC]]. rewrite iface_tr. apply first_order_context.
  - pose proof (trW_typed _ _ _ HM) as H. rewrite iface_tr in H. exact H.
  - pose proof (trW_typed _ _ _ HN) as H. rewrite iface_tr in H. exact H.
  - intros vs Hvs tv tc g tv' tc' g' S o. cbn [WG Wvars].
    rewrite (strip_ground_prefix _ _ _ _ (reduce_wrapping _ _ Hvs S tv tc g (trc M))),
            (strip_ground_prefix _ _ _ _ (reduce_wrapping _ _ Hvs S tv' tc' g' (trc N))).
    rewrite <- (apps_sub _ _ Hvs M), <- (apps_sub _ _ Hvs N).
    rewrite (translated_ground_outcome _ _ _ _ _ _ (apps_source _ _ Hvs M HM)),
            (translated_ground_outcome _ _ _ _ _ _ (apps_source _ _ Hvs N HN)).
    pose proof (HC _ (app_context_typed _ _ Hvs _ _ _ (CT_Hole _ [] _))) as Hobs.
    rewrite !app_context_plug in Hobs. destruct Hobs as [Hb He].
    destruct o; [apply Hb | exact He].
Qed.

Theorem closed_first_order_transfer ds M N :
  [] ⊢PLc M : iface ds -> [] ⊢PLc N : iface ds ->
  [] ⨾ [] ⨾ [] ⊩ PEqC (iface ds) M N ->
  [] ⊢FPL WG [] (iface ds) (trc M) ≅ WG [] (iface ds) (trc N) : trC (iface ds).
Proof.
  intros HM HN HPL. apply closed_first_order_from_context.
  apply adequacy; assumption.
Qed.

Print Assumptions closed_first_order_from_context.
Print Assumptions closed_first_order_transfer.
