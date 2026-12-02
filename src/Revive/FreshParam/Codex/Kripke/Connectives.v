(* The second-order encodings have their intuitionistic Kripke meanings.
   In particular, the existential witness is available at the current world. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Kripke Require Export Rules.

Section encoded.
Context {F : frame} (I : basis F) (J : reindexing I).
Local Notation force := (forcing I).
Local Notation evalp η γ δ φ := (denote I η γ δ φ KProp) (only parsing).
Lemma good_truth η w (p : truth F) :
  good_logical I LProp η w (existT _ KProp p).
Proof. split; [reflexivity|]. split; [intro;reflexivity|intros u _;reflexivity]. Qed.
Lemma top_prop p δ : forall w, denote I (p.(types _)) (p.(vals _)) (add_logical KProp δ (p.(logs _))) (var_ltm 0) KProp w <-> δ w.
Proof. intro w. cbn [denote add_logical scons projT1 projT2]. rewrite transport_id. reflexivity. Qed.
Lemma weak_log φ η γ δ k x w : regular δ ->
  (force η γ (add_logical k x δ) (lift_ltm φ) w <-> force η γ δ φ w).
Proof. intro Hr. exact (eval_weak_l I J φ (Env I η γ δ) k x KProp Hr w). Qed.
Definition meet (p q : truth F) := Truth (fun w => p w /\ q w)
  (fun w u E h => conj (persists p w u E (proj1 h)) (persists q w u E (proj2 h))).
Lemma conjunction η γ δ φ ψ w : regular δ ->
  (force η γ δ (PAnd φ ψ) w <-> force η γ δ φ w /\ force η γ δ ψ w).
Proof.
  intro Hr. set (p := meet (evalp η γ δ φ) (evalp η γ δ ψ)). split.
  - intro H. specialize (H w (stay w) (existT _ KProp p) (good_truth η w p) w (stay w)).
    cbn [denote add_logical projT1 projT2 scons] in H. rewrite transport_id in H.
    apply H. intros u Hu Hφ v Hv Hψ. split.
    + eapply persists; [exact Hv|]. apply (weak_log φ η γ δ KProp p u Hr),Hφ.
    + apply (weak_log ψ η γ δ KProp p v Hr),Hψ.
  - intros [Hφ Hψ] u Hu [k p'] [Hk _]. cbn in Hk; subst k.
    intros v Hv HK. apply (HK v (stay v)).
    + apply (weak_log φ η γ δ KProp p' v Hr). exact (persists _ w v (follow _ _ _ Hu Hv) Hφ).
    + apply stay.
    + apply (weak_log ψ η γ δ KProp p' v Hr). exact (persists _ w v (follow _ _ _ Hu Hv) Hψ).
Qed.
Lemma biconditional η γ δ φ ψ w : regular δ ->
  (force η γ δ (PIff φ ψ) w <-> forall u, next w u -> (force η γ δ φ u <-> force η γ δ ψ u)).
Proof.
  intros Hr. unfold PIff. rewrite conjunction by exact Hr. split.
  - intros [H K] u E. split; [apply H|apply K]; exact E.
  - intros H; split; intros u E; apply H,E.
Qed.
Lemma falsehood η γ δ w : ~ force η γ δ PFalse w.
Proof.
  intro H. specialize (H w (stay w) (existT _ KProp absurd) (good_truth η w absurd)).
  cbn [denote add_logical projT1 projT2 scons] in H. rewrite transport_id in H. exact H.
Qed.
Definition witness η γ δ A φ : truth F :=
  Truth (fun w => exists x, vequal I η A x x w /\ force η (scons x γ) δ φ w)
    (fun w u E H => match H with ex_intro _ x (conj Hx Hp) =>
       ex_intro _ x (conj (persists _ w u E Hx) (persists _ w u E Hp)) end).
Lemma existential η γ δ A φ w : regular δ ->
  (force η γ δ (PExV A φ) w <-> exists x, vequal I η A x x w /\ force η (scons x γ) δ φ w).
Proof.
  intros Hr. split.
  - intro H. set (p := witness η γ δ A φ). specialize (H w (stay w) (existT _ KProp p) (good_truth η w p) w (stay w)).
    cbn [denote projT1 projT2 add_logical scons] in H. rewrite transport_id in H.
    apply H. intros u Hu x Hx v Hv Hp. exists x; split.
    + eapply persists; eassumption.
    + apply (weak_log φ η (scons x γ) δ KProp p v Hr), Hp.
  - intros (x & Hx & Hp) u Hu [k p] [Hk _]. cbn in Hk. subst k.
    intros v Hv HK. apply (HK v (stay v) x).
    + exact (persists _ w v (follow _ _ _ Hu Hv) Hx).
    + apply stay.
    + apply (weak_log φ η (scons x γ) δ KProp p v Hr). exact (persists _ w v (follow _ _ _ Hu Hv) Hp).
Qed.
End encoded.
Print Assumptions existential.
