(* A concrete interpretation of PL propositions on the program model. Logical
   variables range over predicates at all worlds, with the actual target
   representations substituted into every translated source value. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Kripke Require Export Admissibility Instantiation.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceSite SourceTypes.

Section site_model.
Context (S : site).
Definition eq_v η A := SourceTypes.value S A (diagonal S η).
Definition eq_c η B := SourceTypes.comp S B (diagonal S η).
Definition equality η A x y : truth (order S) :=
  Truth (fun w => eq_v η A w x y)
    (fun w u Hu => proj1 (interpretation_future S) A _ (future_diag S η) w u x y Hu).
Definition reps_v η i := vrepr (vobj S η i).
Definition reps_c η i := crepr (cobj S η i).
Definition program_value η γ V := subst_vl (reps_v η) (reps_c η) γ (trv V).
Definition restrict_pred η B B' (R : vl -> vl -> truth (order S)) : property S cm :=
  fun w m n => eq_c η B w m m /\ eq_c η B' w n n /\ R (VThunk m) (VThunk n) w.
Lemma restrict_mono η B B' R : monotone (restrict_pred η B B' R).
Proof.
  intros w u m n Hu [Hm [Hn HR]]. split; [eapply (proj2 (interpretation_future S)); [apply future_diag|exact Hu|exact Hm]|].
  split; [eapply (proj2 (interpretation_future S)); [apply future_diag|exact Hu|exact Hn]|]. eapply persists; eassumption.
Qed.
Definition guarded η B B' R : truth (order S) :=
  Truth (locally_closed S (eq_c η B) (eq_c η B') (restrict_pred η B B' R))
     (fun w u Hu H v Hv => H v (follow _ _ _ Hu Hv)).
Definition model : basis (order S) :=
  Basis _ (assignment S) (vobject S) (cobject S) (fun P η => add_v S P η) (fun P η => add_c S P η)
          equality program_value guarded.
Lemma domain_thunk η B w m : eq_c η B w m m -> eq_v η (TU B) w (VThunk m) (VThunk m).
Proof.
  intro H. destruct (comp_support S _ _ _ _ _ H) as [Hs _]. cbn. split; [|split]; try assumption.
  - intros f Hf. cbn. f_equal. apply Hs,Hf.
  - intros f Hf. cbn. f_equal. apply Hs,Hf.
  - exists m,m. auto.
Qed.
Lemma guarded_respects η B B' (R T : vl -> vl -> truth (order S)) w :
  (forall u, next w u -> forall x y, equality η (TU B) x x u -> equality η (TU B') y y u -> (R x y u <-> T x y u)) ->
  (guarded η B B' R w <-> guarded η B B' T w).
Proof.
  intro H. apply local_closed_iff; try (intros u Hu x y; reflexivity). intros u Hu m n.
  unfold restrict_pred. split; intros [Hm [Hn HR]]; split; try exact Hm; split; try exact Hn;
    apply (H u Hu _ _ (domain_thunk _ _ _ _ Hm) (domain_thunk _ _ _ _ Hn)),HR.
Qed.
End site_model.
