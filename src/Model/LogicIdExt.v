(* Identity extension for the logic. The relational interpretation of a type, written in the
   logic (relV A ρ, Logic/Derivations.v), means the model's relation at the environment of
   relations that ρ denotes:
     ⟦relV A ρ⟧ v w  ⟺  ⟦A⟧ (semR ρ) v w        for v, w in the domains of the two sides
   semR ρ reads each relation of ρ as its meaning, restricted to the domains of its sides
   (Model/Domains.v): the logic's relations respect the PERs, the model's satisfy vsat, and
   the two agree after restriction. A logic quantifier ∀R : Rel Y Z then ranges over the
   same relations as the model's ∀X, and ∀R : CRel Y̲ Z̲ guarded by CompRel R over the same
   relations as ∀X̲ (closed ones: CompRel R gives Adm, which is closedness of the
   restriction).
   The proof is by induction on the type, at the derivation of relV A ρ built by
   RelFormation.v, whose meaning computes; one lemma per type former, named corr_ and the former.
   Consequences: identity extension (at the identity environment, ⟦relV A eqEnv⟧ is the PER
   of A) and the semantic content of D_CompRel. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Logic Require Export RelFormation.
From Revive.FreshParam.Model Require Export LogicConnectives.
Import ListNotations.

(* the model's environments of relations; Logic/Derivations.v uses the name REnv for the
   constructor of renv *)
Local Notation REnv := Revive.FreshParam.Model.Model.REnv.

(* ---------- PEnv and REnv facts ---------- *)

Lemma peq_pointwise η η' :
  (forall n, perVar η n = perVar η' n) -> (forall n, perCVar η n = perCVar η' n) -> peq η η'.
Proof. intros E1 E2. split; intros n x y; [rewrite E1 | rewrite E2]; reflexivity. Qed.

Lemma closedR_resp (P P' Q Q' S S' : crel) :
  crel_iff P P' -> crel_iff Q Q' -> crel_iff S S' -> closedR P Q S -> closedR P' Q' S'.
Proof.
  intros E1 E2 E3 H c d Hc Hd HT. apply E3, H; [apply E1, Hc | apply E2, Hd |].
  apply (proj2 (TTr_iff _ _ _ _ _ _ E1 E2 E3 c d)), HT.
Qed.

(* every relation for a computation type variable is closed *)
Definition closedC (ρ : REnv) : Prop :=
  forall X, closedR (perCVar (envL ρ) X) (perCVar (envR ρ) X) (relCVar ρ X).

Lemma closedC_req ρ σ : req ρ σ -> closedC ρ -> closedC σ.
Proof. intros ([_ L2] & [_ R2] & _ & EC) H X. exact (closedR_resp _ _ _ _ _ _ (L2 X) (R2 X) (EC X) (H X)). Qed.

Lemma closedC_extV P Q R ρ : closedC ρ -> closedC (ρ ,ᵛ (P, Q, R)).
Proof. intros H X. exact (H X). Qed.

Lemma closedC_extC (P Q : CPER) R ρ : closedC ρ -> closedR P Q R -> closedC (ρ ,ᶜ (P, Q, R)).
Proof. intros H HR [|X]; [exact HR | exact (H X)]. Qed.

Lemma closedC_diag η : closedC (diag η).
Proof. intros X. apply closedR_per. Qed.

Lemma extV_rel_resp P Q R R' ρ : vrel_iff R R' -> req (ρ ,ᵛ (P, Q, R)) (ρ ,ᵛ (P, Q, R')).
Proof.
  intros E. split; [apply peq_refl |]. split; [apply peq_refl |].
  split; [intros [|n]; [exact E | apply vrel_iff_refl] | intros n; apply crel_iff_refl].
Qed.

Lemma extC_rel_resp P Q R R' ρ : crel_iff R R' -> req (ρ ,ᶜ (P, Q, R)) (ρ ,ᶜ (P, Q, R')).
Proof.
  intros E. split; [apply peq_refl |]. split; [apply peq_refl |].
  split; [intros n; apply vrel_iff_refl | intros [|n]; [exact E | apply crel_iff_refl]].
Qed.

(* ---------- Restriction and respect ---------- *)

Lemma vsat_restr_resp (P Q : VPER) (R : vrel) :
  (forall v v' w w', P v v' -> Q w w' -> (R v w <-> R v' w')) -> vsat P Q (vrestr P Q R).
Proof.
  intros HR. split.
  - intros v v' w H1 (H2 & H3 & H4). split; [exact (vdom_l _ _ _ H1) | split; [exact H3 |]].
    apply (HR v v' w w H1 H3), H4.
  - intros v w w' (H2 & H3 & H4) H1. split; [exact H2 | split; [exact (vdom_r _ _ _ H1) |]].
    apply (HR v v w' w H2 H1), H4.
Qed.

Lemma csat_restr_resp (P Q : CPER) (R : crel) :
  (forall c c' d d', P c c' -> Q d d' -> (R c d <-> R c' d')) -> csat P Q (crestr P Q R).
Proof.
  intros HR. split.
  - intros c c' d H1 (H2 & H3 & H4). split; [exact (cdom_l _ _ _ H1) | split; [exact H3 |]].
    apply (HR c c' d d H1 H3), H4.
  - intros c d d' (H2 & H3 & H4) H1. split; [exact H2 | split; [exact (cdom_r _ _ _ H1) |]].
    apply (HR c c d' d H2 H1), H4.
Qed.

Lemma vsat_resp (P Q : VPER) (R : vrel) :
  vsat P Q R -> forall v v' w w', P v v' -> Q w w' -> (R v w <-> R v' w').
Proof.
  intros [Hl Hr] v v' w w' Hv Hw. split; intros K.
  - apply (Hr _ _ _ (Hl _ _ _ (vper_sym _ _ _ Hv) K) Hw).
  - apply (Hr _ _ _ (Hl _ _ _ Hv K) (vper_sym _ _ _ Hw)).
Qed.

Lemma csat_resp (P Q : CPER) (R : crel) :
  csat P Q R -> forall c c' d d', P c c' -> Q d d' -> (R c d <-> R c' d').
Proof.
  intros [Hl Hr] c c' d d' Hc Hd. split; intros K.
  - apply (Hr _ _ _ (Hl _ _ _ (cper_sym _ _ _ Hc) K) Hd).
  - apply (Hr _ _ _ (Hl _ _ _ Hc K) (cper_sym _ _ _ Hd)).
Qed.

Lemma uthunk_rel (P : crel) c c' : P c c' -> uR P (UThunk c) (UThunk c').
Proof. intros H. exists c, c'. split; [reflexivity | split; [reflexivity | exact H]]. Qed.

Lemma thunkR_uR R : crel_iff (thunkR (uR R)) R.
Proof.
  intros c d. unfold thunkR. split; [intros (c' & d' & Ec & Ed & H); injection Ec as <-; injection Ed as <-; exact H |].
  apply uthunk_rel.
Qed.

(* a relation of the logic respects the PERs of its sides *)
Lemma lper_rel_resp A A' η (r : carrier (Rel A A')) :
  lper (Rel A A') η r r -> forall v v' w w', ⟦ A ⟧ᵛᵖ η v v' -> ⟦ A' ⟧ᵛᵖ η w w' -> (r v w <-> r v' w').
Proof. intros H v v' w w' Hv Hw. exact (H v v' Hv w w' Hw). Qed.

Lemma lper_crel_resp B B' η (r : carrier (CRel B B')) :
  lper (CRel B B') η r r -> forall c c' d d', ⟦ B ⟧ᶜᵖ η c c' -> ⟦ B' ⟧ᶜᵖ η d d' -> (thunkR r c d <-> thunkR r c' d').
Proof. intros H c c' d d' Hc Hd. exact (H _ _ (uthunk_rel _ _ _ Hc) _ _ (uthunk_rel _ _ _ Hd)). Qed.

(* restricting the new relation first changes nothing after restriction *)
Lemma restrict_ext_vrestr P Q R ρ :
  req (restrict (ρ ,ᵛ (P, Q, vrestr P Q R))) (restrict (ρ ,ᵛ (P, Q, R))).
Proof.
  split; [apply peq_refl |]. split; [apply peq_refl |]. split.
  - intros [|n] v w; cbn; unfold vrestr; tauto.
  - intros n c d; cbn; unfold crestr; tauto.
Qed.

Lemma restrict_ext_crestr P Q R ρ :
  req (restrict (ρ ,ᶜ (P, Q, crestr P Q R))) (restrict (ρ ,ᶜ (P, Q, R))).
Proof.
  split; [apply peq_refl |]. split; [apply peq_refl |]. split.
  - intros n v w; cbn; unfold vrestr; tauto.
  - intros [|n] c d; cbn; unfold crestr; tauto.
Qed.

Lemma relC_vrestr B ρ P Q R c d :
  ⟦ B ⟧ᶜᵖ (extPerV P (envL ρ)) c c -> ⟦ B ⟧ᶜᵖ (extPerV Q (envR ρ)) d d ->
  ⟦ B ⟧ᶜ (ρ ,ᵛ (P, Q, vrestr P Q R)) c d <-> ⟦ B ⟧ᶜ (ρ ,ᵛ (P, Q, R)) c d.
Proof.
  intros Hc Hd. rewrite (proj2 den_restrict B (ρ ,ᵛ (P, Q, vrestr P Q R)) c d Hc Hd), (proj2 den_restrict B (ρ ,ᵛ (P, Q, R)) c d Hc Hd).
  apply (relC_resp (denC B)), restrict_ext_vrestr.
Qed.

Lemma relC_crestr B ρ P Q R c d :
  ⟦ B ⟧ᶜᵖ (extPerC P (envL ρ)) c c -> ⟦ B ⟧ᶜᵖ (extPerC Q (envR ρ)) d d ->
  ⟦ B ⟧ᶜ (ρ ,ᶜ (P, Q, crestr P Q R)) c d <-> ⟦ B ⟧ᶜ (ρ ,ᶜ (P, Q, R)) c d.
Proof.
  intros Hc Hd. rewrite (proj2 den_restrict B (ρ ,ᶜ (P, Q, crestr P Q R)) c d Hc Hd), (proj2 den_restrict B (ρ ,ᶜ (P, Q, R)) c d Hc Hd).
  apply (relC_resp (denC B)), restrict_ext_crestr.
Qed.

(* ---------- Reduction ---------- *)

Lemma ft_steps c : UForce (UThunk c) ⤳* c.
Proof. apply usteps_one, US_Force. Qed.

Lemma app_ft_steps c v : UApp (UForce (UThunk c)) v ⤳* UApp c v.
Proof. apply usteps_app, ft_steps. Qed.

Lemma rc_steps_iff B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> ⟦ B ⟧ᶜᵖ (envL ρ) N N -> ⟦ B ⟧ᶜᵖ (envR ρ) N' N' ->
  ⟦ B ⟧ᶜ ρ M M' <-> ⟦ B ⟧ᶜ ρ N N'.
Proof.
  intros Hρ H H' HN HN'. split.
  - apply rc_red; [exact Hρ | exact H | exact H' | |]; eapply per_antired; eassumption.
  - apply rc_antired; assumption.
Qed.

(* ---------- The environment of relations that ρ denotes ---------- *)

Definition semR {Γ Δ ρ} (T : renv_typed Γ Δ ρ) (η : PEnv) (γ : nat -> uv) (δ : lenv) : REnv :=
  mkREnv (subst_PEnv (vL ρ) (cL ρ) η) (subst_PEnv (vR ρ) (cR ρ) η)
    (fun X => vrestr (⟦ vL ρ X ⟧ᵛᵖ η) (⟦ vR ρ X ⟧ᵛᵖ η) (den (fst T X) η γ δ))
    (fun X => crestr (⟦ cL ρ X ⟧ᶜᵖ η) (⟦ cR ρ X ⟧ᶜᵖ η) (thunkR (den (snd T X) η γ δ))).

(* the environments of the logic are well formed, and each computation relation of ρ is
   admissible (closedness of semR at X̲ is Adm of cRel ρ X̲) *)
Definition semOK {Γ Δ ρ} (T : renv_typed Γ Δ ρ) η γ δ : Prop :=
  ⟦ Γ ⟧ (diag η) γ γ /\ lenv_rel η Δ δ δ /\ closedC (semR T η γ δ).

Lemma semR_wf Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ : semOK T η γ δ -> wf (semR T η γ δ).
Proof.
  intros (Hγ & Hδ & HC). split.
  - intros X. exact (vsat_restr_resp _ _ _ (lper_rel_resp _ _ _ _ (den_self _ _ _ _ (fst T X) η γ δ Hγ Hδ))).
  - intros X. split; [| apply HC].
    exact (csat_restr_resp _ _ _ (lper_crel_resp _ _ _ _ (den_self _ _ _ _ (snd T X) η γ δ Hγ Hδ))).
Qed.

(* the domains of the two sides *)
Lemma semR_domV Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ A :
  vrel_iff (⟦ A ⟧ᵛᵖ (envL (semR T η γ δ))) (⟦ tLV ρ A ⟧ᵛᵖ η) /\
  vrel_iff (⟦ A ⟧ᵛᵖ (envR (semR T η γ δ))) (⟦ tRV ρ A ⟧ᵛᵖ η).
Proof. split; intros v w; symmetry; apply den_subst_perV. Qed.

Lemma semR_domC Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ B :
  crel_iff (⟦ B ⟧ᶜᵖ (envL (semR T η γ δ))) (⟦ tLC ρ B ⟧ᶜᵖ η) /\
  crel_iff (⟦ B ⟧ᶜᵖ (envR (semR T η γ δ))) (⟦ tRC ρ B ⟧ᶜᵖ η).
Proof. split; intros v w; symmetry; apply den_subst_perC. Qed.

(* ---------- One relation, renamed ---------- *)

Lemma vrestr_ren Γ Δ e A A' (H : Γ ⨾ Δ ⊢ₗ e : Rel A A') ξv ξc ξx ξl Γ' Δ' B B'
    (H' : Γ' ⨾ Δ' ⊢ₗ ren_ltm ξv ξc ξx ξl e : Rel B B') η η' γ γ' δ δ' :
  B = ren_vty ξv ξc A -> B' = ren_vty ξv ξc A' -> lren_ok ξv ξc ξl Δ Δ' -> peq η (ren_PEnv ξv ξc η') ->
  ⟦ Γ ⟧ (diag η) γ (funcomp γ' ξx) ->
  (forall n τ0, nth_error Δ n = Some τ0 -> lper τ0 η (lookupK (δ n) (skof τ0)) (lookupK (δ' (ξl n)) (skof τ0))) ->
  ⟦ Γ' ⟧ (diag η') γ' γ' -> lenv_rel η' Δ' δ' δ' ->
  vrel_iff (vrestr (⟦ A ⟧ᵛᵖ η) (⟦ A' ⟧ᵛᵖ η) (den H η γ δ)) (vrestr (⟦ B ⟧ᵛᵖ η') (⟦ B' ⟧ᵛᵖ η') (den H' η' γ' δ')).
Proof.
  intros -> -> Hr Eη Hγ Hδ Hγ' Hδ'.
  pose proof (lren_sem _ _ _ _ H ξv ξc ξx ξl _ _ _ H' eq_refl η η' γ γ' δ δ' eq_refl Hr Eη Hγ Hδ Hγ' Hδ') as K.
  assert (EA : forall A0, vrel_iff (⟦ ren_vty ξv ξc A0 ⟧ᵛᵖ η') (⟦ A0 ⟧ᵛᵖ η)).
  { intros A0 x y. rewrite (den_ren_perV A0 ξv ξc η' x y). apply perV_resp, peq_sym, Eη. }
  intros v w. unfold vrestr. split.
  - intros (Hv & Hw & K1). split; [apply EA, Hv | split; [apply EA, Hw |]]. exact (proj1 (K v v Hv w w Hw) K1).
  - intros (Hv & Hw & K1). apply EA in Hv. apply EA in Hw.
    split; [exact Hv | split; [exact Hw |]]. exact (proj2 (K v v Hv w w Hw) K1).
Qed.

Lemma crestr_ren Γ Δ e A A' (H : Γ ⨾ Δ ⊢ₗ e : CRel A A') ξv ξc ξx ξl Γ' Δ' B B'
    (H' : Γ' ⨾ Δ' ⊢ₗ ren_ltm ξv ξc ξx ξl e : CRel B B') η η' γ γ' δ δ' :
  B = ren_cty ξv ξc A -> B' = ren_cty ξv ξc A' -> lren_ok ξv ξc ξl Δ Δ' -> peq η (ren_PEnv ξv ξc η') ->
  ⟦ Γ ⟧ (diag η) γ (funcomp γ' ξx) ->
  (forall n τ0, nth_error Δ n = Some τ0 -> lper τ0 η (lookupK (δ n) (skof τ0)) (lookupK (δ' (ξl n)) (skof τ0))) ->
  ⟦ Γ' ⟧ (diag η') γ' γ' -> lenv_rel η' Δ' δ' δ' ->
  crel_iff (crestr (⟦ A ⟧ᶜᵖ η) (⟦ A' ⟧ᶜᵖ η) (thunkR (den H η γ δ)))
           (crestr (⟦ B ⟧ᶜᵖ η') (⟦ B' ⟧ᶜᵖ η') (thunkR (den H' η' γ' δ'))).
Proof.
  intros -> -> Hr Eη Hγ Hδ Hγ' Hδ'.
  pose proof (lren_sem _ _ _ _ H ξv ξc ξx ξl _ _ _ H' eq_refl η η' γ γ' δ δ' eq_refl Hr Eη Hγ Hδ Hγ' Hδ') as K.
  assert (EA : forall A0, crel_iff (⟦ ren_cty ξv ξc A0 ⟧ᶜᵖ η') (⟦ A0 ⟧ᶜᵖ η)).
  { intros A0 x y. rewrite (den_ren_perC A0 ξv ξc η' x y). apply perC_resp, peq_sym, Eη. }
  intros c d. unfold crestr, thunkR. split.
  - intros (Hc & Hd & K1). split; [apply EA, Hc | split; [apply EA, Hd |]].
    exact (proj1 (K _ _ (uthunk_rel _ _ _ Hc) _ _ (uthunk_rel _ _ _ Hd)) K1).
  - intros (Hc & Hd & K1). apply EA in Hc. apply EA in Hd. split; [exact Hc | split; [exact Hd |]].
    exact (proj2 (K _ _ (uthunk_rel _ _ _ Hc) _ _ (uthunk_rel _ _ _ Hd)) K1).
Qed.

(* ---------- semR under binders ---------- *)

(* under k new value variables, the relations are weakened *)
Lemma semR_envV Γ0 Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ γ' δ :
  ⟦ Γ ⟧ (diag η) γ (funcomp γ' (fun n => length Γ0 + n)) -> ⟦ Γ0 ++ Γ ⟧ (diag η) γ' γ' -> lenv_rel η Δ δ δ ->
  req (semR T η γ δ) (semR (renv_typed_envV Γ0 Γ Δ ρ T) η γ' δ).
Proof.
  intros Hγ Hγ' Hδ. split; [apply peq_refl |]. split; [apply peq_refl |]. split; intros X.
  - exact (vrestr_ren _ _ _ _ _ (fst T X) id id (fun n => length Γ0 + n) id _ _ _ _
             (fst (renv_typed_envV Γ0 Γ Δ ρ T) X) η η γ γ' δ δ
             (eq_sym (rinstId'_vty _)) (eq_sym (rinstId'_vty _)) (lren_ok_id Δ)
             (peq_pointwise _ _ (fun _ => eq_refl) (fun _ => eq_refl)) Hγ Hδ Hγ' Hδ).
  - exact (crestr_ren _ _ _ _ _ (snd T X) id id (fun n => length Γ0 + n) id _ _ _ _
             (snd (renv_typed_envV Γ0 Γ Δ ρ T) X) η η γ γ' δ δ
             (eq_sym (rinstId'_cty _)) (eq_sym (rinstId'_cty _)) (lren_ok_id Δ)
             (peq_pointwise _ _ (fun _ => eq_refl) (fun _ => eq_refl)) Hγ Hδ Hγ' Hδ).
Qed.

Lemma semOK_envV Γ0 Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ γ' δ :
  semOK T η γ δ -> ⟦ Γ ⟧ (diag η) γ (funcomp γ' (fun n => length Γ0 + n)) -> ⟦ Γ0 ++ Γ ⟧ (diag η) γ' γ' ->
  semOK (renv_typed_envV Γ0 Γ Δ ρ T) η γ' δ /\ req (semR T η γ δ) (semR (renv_typed_envV Γ0 Γ Δ ρ T) η γ' δ).
Proof.
  intros (Hγ0 & Hδ & HC) Hγ Hγ'. pose proof (semR_envV Γ0 Γ Δ ρ T η γ γ' δ Hγ Hγ' Hδ) as E.
  split; [| exact E]. split; [exact Hγ' | split; [exact Hδ | exact (closedC_req _ _ E HC)]].
Qed.

(* under ∀Y. ∀Z. ∀R : Rel Y Z, the new variable is related by (the restriction of) R *)
Lemma semR_extV Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ (P Q : VPER) (R : carrier (Rel (#ᵛ 1) (#ᵛ 0))) :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> lper (Rel (#ᵛ 1) (#ᵛ 0)) (extPerV Q (extPerV P η)) R R ->
  req (semR T η γ δ ,ᵛ (P, Q, vrestr P Q R))
      (semR (renv_typed_extV Γ Δ ρ T) (extPerV Q (extPerV P η)) γ (@lext (Rel (#ᵛ 1) (#ᵛ 0)) R δ)).
Proof.
  intros Hγ Hδ HR.
  assert (Hγ' : ⟦ shiftV (shiftV Γ) ⟧ (diag (extPerV Q (extPerV P η))) γ γ)
    by exact (ctxRel_diag_shiftV _ _ _ _ _ (ctxRel_diag_shiftV _ _ _ _ _ Hγ)).
  assert (Hδ' : lenv_rel (extPerV Q (extPerV P η)) (Rel (#ᵛ 1) (#ᵛ 0) :: shiftLV (shiftLV Δ)) (lext R δ) (lext R δ))
    by exact (lenv_rel_cons _ _ _ _ _ _ _ (lenv_rel_shiftV _ _ _ _ _ (lenv_rel_shiftV _ _ _ _ _ Hδ)) HR).
  assert (Eη : peq η (ren_PEnv sh2 id (extPerV Q (extPerV P η)))) by (apply peq_pointwise; reflexivity).
  split; [| split; [| split]].
  - split; [intros [|n] x y; [reflexivity |] | intros n x y].
    + cbn. symmetry. rewrite (den_ren_perV _ sh2 id _ x y). apply perV_resp, peq_sym, Eη.
    + cbn. symmetry. rewrite (den_ren_perC _ sh2 id _ x y). apply perC_resp, peq_sym, Eη.
  - split; [intros [|n] x y; [reflexivity |] | intros n x y].
    + cbn. symmetry. rewrite (den_ren_perV _ sh2 id _ x y). apply perV_resp, peq_sym, Eη.
    + cbn. symmetry. rewrite (den_ren_perC _ sh2 id _ x y). apply perC_resp, peq_sym, Eη.
  - intros [|X].
    + intros v w. reflexivity.
    + exact (vrestr_ren _ _ _ _ _ (fst T X) sh2 id id shift _ _ _ _
               (fst (renv_typed_extV Γ Δ ρ T) (S X)) η _ γ γ δ _
               eq_refl eq_refl (lren_ok_sh2V Δ _) Eη Hγ (fun n τ0 Hn => Hδ n τ0 Hn) Hγ' Hδ').
  - intros X.
    exact (crestr_ren _ _ _ _ _ (snd T X) sh2 id id shift _ _ _ _
             (snd (renv_typed_extV Γ Δ ρ T) X) η _ γ γ δ _
             eq_refl eq_refl (lren_ok_sh2V Δ _) Eη Hγ (fun n τ0 Hn => Hδ n τ0 Hn) Hγ' Hδ').
Qed.

Lemma semR_extC Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ (P Q : CPER) (R : carrier (CRel (#ᶜ 1) (#ᶜ 0))) :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> lper (CRel (#ᶜ 1) (#ᶜ 0)) (extPerC Q (extPerC P η)) R R ->
  req (semR T η γ δ ,ᶜ (P, Q, crestr P Q (thunkR R)))
      (semR (renv_typed_extC Γ Δ ρ T) (extPerC Q (extPerC P η)) γ (@lext (CRel (#ᶜ 1) (#ᶜ 0)) R δ)).
Proof.
  intros Hγ Hδ HR.
  assert (Hγ' : ⟦ shiftC (shiftC Γ) ⟧ (diag (extPerC Q (extPerC P η))) γ γ)
    by exact (ctxRel_diag_shiftC _ _ _ _ _ (ctxRel_diag_shiftC _ _ _ _ _ Hγ)).
  assert (Hδ' : lenv_rel (extPerC Q (extPerC P η)) (CRel (#ᶜ 1) (#ᶜ 0) :: shiftLC (shiftLC Δ)) (lext R δ) (lext R δ))
    by exact (lenv_rel_cons _ _ _ _ _ _ _ (lenv_rel_shiftC _ _ _ _ _ (lenv_rel_shiftC _ _ _ _ _ Hδ)) HR).
  assert (Eη : peq η (ren_PEnv id sh2 (extPerC Q (extPerC P η)))) by (apply peq_pointwise; reflexivity).
  split; [| split; [| split]].
  - split; [intros n x y | intros [|n] x y; [reflexivity |]].
    + cbn. symmetry. rewrite (den_ren_perV _ id sh2 _ x y). apply perV_resp, peq_sym, Eη.
    + cbn. symmetry. rewrite (den_ren_perC _ id sh2 _ x y). apply perC_resp, peq_sym, Eη.
  - split; [intros n x y | intros [|n] x y; [reflexivity |]].
    + cbn. symmetry. rewrite (den_ren_perV _ id sh2 _ x y). apply perV_resp, peq_sym, Eη.
    + cbn. symmetry. rewrite (den_ren_perC _ id sh2 _ x y). apply perC_resp, peq_sym, Eη.
  - intros X.
    exact (vrestr_ren _ _ _ _ _ (fst T X) id sh2 id shift _ _ _ _
             (fst (renv_typed_extC Γ Δ ρ T) X) η _ γ γ δ _
             eq_refl eq_refl (lren_ok_sh2C Δ _) Eη Hγ (fun n τ0 Hn => Hδ n τ0 Hn) Hγ' Hδ').
  - intros [|X].
    + intros c d. reflexivity.
    + exact (crestr_ren _ _ _ _ _ (snd T X) id sh2 id shift _ _ _ _
               (snd (renv_typed_extC Γ Δ ρ T) (S X)) η _ γ γ δ _
               eq_refl eq_refl (lren_ok_sh2C Δ _) Eη Hγ (fun n τ0 Hn => Hδ n τ0 Hn) Hγ' Hδ').
Qed.

Lemma semOK_extV Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ (P Q : VPER) (R : carrier (Rel (#ᵛ 1) (#ᵛ 0))) :
  semOK T η γ δ -> lper (Rel (#ᵛ 1) (#ᵛ 0)) (extPerV Q (extPerV P η)) R R ->
  semOK (renv_typed_extV Γ Δ ρ T) (extPerV Q (extPerV P η)) γ (@lext (Rel (#ᵛ 1) (#ᵛ 0)) R δ).
Proof.
  intros (Hγ & Hδ & HC) HR. split; [exact (ctxRel_diag_shiftV _ _ _ _ _ (ctxRel_diag_shiftV _ _ _ _ _ Hγ)) |].
  split; [exact (lenv_rel_cons _ _ _ _ _ _ _ (lenv_rel_shiftV _ _ _ _ _ (lenv_rel_shiftV _ _ _ _ _ Hδ)) HR) |].
  exact (closedC_req _ _ (semR_extV _ _ _ T η γ δ P Q R Hγ Hδ HR) (closedC_extV _ _ _ _ HC)).
Qed.

Lemma semOK_extC Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ (P Q : CPER) (R : carrier (CRel (#ᶜ 1) (#ᶜ 0))) :
  semOK T η γ δ -> lper (CRel (#ᶜ 1) (#ᶜ 0)) (extPerC Q (extPerC P η)) R R -> adm P Q R ->
  semOK (renv_typed_extC Γ Δ ρ T) (extPerC Q (extPerC P η)) γ (@lext (CRel (#ᶜ 1) (#ᶜ 0)) R δ).
Proof.
  intros (Hγ & Hδ & HC) HR HA. split; [exact (ctxRel_diag_shiftC _ _ _ _ _ (ctxRel_diag_shiftC _ _ _ _ _ Hγ)) |].
  split; [exact (lenv_rel_cons _ _ _ _ _ _ _ (lenv_rel_shiftC _ _ _ _ _ (lenv_rel_shiftC _ _ _ _ _ Hδ)) HR) |].
  exact (closedC_req _ _ (semR_extC _ _ _ T η γ δ P Q R Hγ Hδ HR) (closedC_extC _ _ _ _ HC HA)).
Qed.

Lemma semOK_of_adm Γ Δ ρ (T : renv_typed Γ Δ ρ) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ ->
  (forall X, adm (⟦ cL ρ X ⟧ᶜᵖ η) (⟦ cR ρ X ⟧ᶜᵖ η) (den (snd T X) η γ δ)) -> semOK T η γ δ.
Proof. intros Hγ Hδ HA. split; [exact Hγ | split; [exact Hδ | exact HA]]. Qed.

(* ---------- The canonical connectives ---------- *)

Lemma den_exV_intro Γ Δ A φ ok (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ v :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> ⟦ A ⟧ᵛᵖ η v v -> den Hφ η (scons v γ) δ ->
  den (exV_der Γ Δ A φ ok Hφ) η γ δ.
Proof. intros Hγ Hδ Hv H. apply (den_exV _ _ _ _ _ Hφ η γ δ Hγ Hδ). exists v. split; assumption. Qed.

Lemma den_exV_elim Γ Δ A φ ok (Hφ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den (exV_der Γ Δ A φ ok Hφ) η γ δ ->
  exists v, ⟦ A ⟧ᵛᵖ η v v /\ den Hφ η (scons v γ) δ.
Proof. intros Hγ Hδ. apply (den_exV _ _ _ _ _ Hφ η γ δ Hγ Hδ). Qed.

Lemma den_and_intro Γ Δ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den Hφ η γ δ -> den Hψ η γ δ -> den (and_der Γ Δ φ ψ Hφ Hψ) η γ δ.
Proof. intros Hγ Hδ H1 H2. apply (den_and _ _ _ _ _ Hφ Hψ η γ δ Hγ Hδ). split; assumption. Qed.

Lemma den_and_elim Γ Δ φ ψ (Hφ : Γ ⨾ Δ ⊢ₗ φ : LProp) (Hψ : Γ ⨾ Δ ⊢ₗ ψ : LProp) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> den (and_der Γ Δ φ ψ Hφ Hψ) η γ δ -> den Hφ η γ δ /\ den Hψ η γ δ.
Proof. intros Hγ Hδ. apply (den_and _ _ _ _ _ Hφ Hψ η γ δ Hγ Hδ). Qed.

(* a relation of the logic, moved along the PERs of its sides *)
Lemma den_rel_move Γ Δ e A A' (H : Γ ⨾ Δ ⊢ₗ e : Rel A A') η γ δ v v' w w' :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> ⟦ A ⟧ᵛᵖ η v v' -> ⟦ A' ⟧ᵛᵖ η w w' ->
  den H η γ δ v w -> den H η γ δ v' w'.
Proof. intros Hγ Hδ Hv Hw. apply (lper_rel_resp _ _ _ _ (den_self _ _ _ _ H η γ δ Hγ Hδ) v v' w w' Hv Hw). Qed.

Lemma pR_pair R S a b c d : pR R S (UPair a b) (UPair c d) <-> R a c /\ S b d.
Proof.
  split; [intros (a' & b' & c' & d' & E1 & E2 & H1 & H2); injection E1 as <- <-; injection E2 as <- <-; split; assumption |].
  intros [H1 H2]. exists a, b, c, d. repeat split; assumption.
Qed.

(* ---------- The correspondence ---------- *)

Definition CorrV (A : vty) : Prop :=
  forall ρ Γ Δ (T : renv_typed Γ Δ ρ) (ok : okRV A ρ) η γ δ, semOK T η γ δ ->
  forall v w, ⟦ A ⟧ᵛᵖ (envL (semR T η γ δ)) v v -> ⟦ A ⟧ᵛᵖ (envR (semR T η γ δ)) w w ->
  den (relV_der A ρ Γ Δ T ok) η γ δ v w <-> ⟦ A ⟧ᵛ (semR T η γ δ) v w.

Definition CorrC (B : cty) : Prop :=
  forall ρ Γ Δ (T : renv_typed Γ Δ ρ) (ok : okRC B ρ) η γ δ, semOK T η γ δ ->
  forall c d, ⟦ B ⟧ᶜᵖ (envL (semR T η γ δ)) c c -> ⟦ B ⟧ᶜᵖ (envR (semR T η γ δ)) d d ->
  den (relC_der B ρ Γ Δ T ok) η γ δ (UThunk c) (UThunk d) <-> ⟦ B ⟧ᶜ (semR T η γ δ) c d.

Local Ltac ctx Hγ := repeat (apply ctxRel_diag_cons; [| eassumption]); exact Hγ.
Local Tactic Notation "evals" := cbn [den app2_der evl erv erc subst_uv subst_uc scons].
Local Tactic Notation "evals" "in" hyp_list(Hs) := cbn [den app2_der evl erv erc subst_uv subst_uc scons] in Hs.

Lemma corr_var X : CorrV (#ᵛ X).
Proof. intros ρ Γ Δ T ok η γ δ HS v w Hv Hw. cbn. unfold vrestr. tauto. Qed.

Lemma corr_bool : CorrV 𝔹.
Proof. intros ρ Γ Δ T ok η γ δ HS v w Hv Hw. reflexivity. Qed.

Lemma corr_prod A1 A2 : CorrV A1 -> CorrV A2 -> CorrV (A1 × A2).
Proof.
  intros IH1 IH2 ρ Γ Δ T ok η γ δ HS p q Hp Hq. pose proof HS as (Hγ & Hδ & _).
  set (S := semR T η γ δ) in *. pose proof (semR_domV Γ Δ ρ T η γ δ A1) as [DL1 DR1].
  pose proof (semR_domV Γ Δ ρ T η γ δ A2) as [DL2 DR2].
  pose proof (proj1 (proj1 (semR_domV Γ Δ ρ T η γ δ (A1 × A2)) p p) Hp) as Hp'.
  pose proof (proj1 (proj2 (semR_domV Γ Δ ρ T η γ δ (A1 × A2)) q q) Hq) as Hq'.
  destruct Hp as (p1 & p2 & p1' & p2' & -> & E & Hp1 & Hp2). injection E as <- <-.
  destruct Hq as (q1 & q2 & q1' & q2' & -> & E & Hq1 & Hq2). injection E as <- <-.
  cbn [relV_der den denV Model.relV tprod]. rewrite pR_pair. split.
  - intros H.
    apply den_exV_elim in H as (x1 & Hx1 & H); [| ctx Hγ | exact Hδ].
    apply den_exV_elim in H as (x2 & Hx2 & H); [| ctx Hγ | exact Hδ].
    apply den_exV_elim in H as (y1 & Hy1 & H); [| ctx Hγ | exact Hδ].
    apply den_exV_elim in H as (y2 & Hy2 & H); [| ctx Hγ | exact Hδ].
    assert (Hγ6 : ⟦ [tRV ρ A2; tRV ρ A1; tLV ρ A2; tLV ρ A1; tRV ρ (A1 × A2); tLV ρ (A1 × A2)] ++ Γ ⟧ (diag η)
                    (scons y2 (scons y1 (scons x2 (scons x1 (scons (UPair q1 q2) (scons (UPair p1 p2) γ))))))
                    (scons y2 (scons y1 (scons x2 (scons x1 (scons (UPair q1 q2) (scons (UPair p1 p2) γ))))))) by ctx Hγ.
    apply den_and_elim in H as (E1 & H); [| exact Hγ6 | exact Hδ].
    apply den_and_elim in H as (E2 & H); [| exact Hγ6 | exact Hδ].
    apply den_and_elim in H as (K1 & K2); [| exact Hγ6 | exact Hδ].
    evals in E1 E2 K1 K2.
    pose proof (semOK_envV _ _ _ _ T η γ _ δ HS Hγ Hγ6) as [HS6 E6].
    apply (proj2 (proj1 (semR_domV Γ Δ ρ T η γ δ (A1 × A2)) _ _)) in E1.
    apply (proj2 (proj2 (semR_domV Γ Δ ρ T η γ δ (A1 × A2)) _ _)) in E2.
    apply pR_pair in E1 as [E11 E12]. apply pR_pair in E2 as [E21 E22].
    apply (den_rel_move _ _ _ _ _ _ η _ δ x1 p1 y1 q1 Hγ6 Hδ) in K1;
      [| apply DL1, vper_sym, E11 | apply DR1, vper_sym, E21].
    apply (den_rel_move _ _ _ _ _ _ η _ δ x2 p2 y2 q2 Hγ6 Hδ) in K2;
      [| apply DL2, vper_sym, E12 | apply DR2, vper_sym, E22].
    apply (IH1 _ _ _ _ _ η _ δ HS6 p1 q1 Hp1 Hq1) in K1. apply (IH2 _ _ _ _ _ η _ δ HS6 p2 q2 Hp2 Hq2) in K2.
    split; [apply (relV_resp _ _ _ E6), K1 | apply (relV_resp _ _ _ E6), K2].
  - intros [K1 K2].
    apply DL1 in Hp1. apply DL2 in Hp2. apply DR1 in Hq1. apply DR2 in Hq2.
    assert (Hγ6 : ⟦ [tRV ρ A2; tRV ρ A1; tLV ρ A2; tLV ρ A1; tRV ρ (A1 × A2); tLV ρ (A1 × A2)] ++ Γ ⟧ (diag η)
                    (scons q2 (scons q1 (scons p2 (scons p1 (scons (UPair q1 q2) (scons (UPair p1 p2) γ))))))
                    (scons q2 (scons q1 (scons p2 (scons p1 (scons (UPair q1 q2) (scons (UPair p1 p2) γ))))))) by ctx Hγ.
    pose proof (semOK_envV _ _ _ _ T η γ _ δ HS Hγ Hγ6) as [HS6 E6].
    apply (den_exV_intro _ _ _ _ _ _ η _ δ p1); [ctx Hγ | exact Hδ | exact Hp1 |].
    apply (den_exV_intro _ _ _ _ _ _ η _ δ p2); [ctx Hγ | exact Hδ | exact Hp2 |].
    apply (den_exV_intro _ _ _ _ _ _ η _ δ q1); [ctx Hγ | exact Hδ | exact Hq1 |].
    apply (den_exV_intro _ _ _ _ _ _ η _ δ q2); [ctx Hγ | exact Hδ | exact Hq2 |].
    apply den_and_intro; [exact Hγ6 | exact Hδ | exact Hp' |].
    apply den_and_intro; [exact Hγ6 | exact Hδ | exact Hq' |].
    apply den_and_intro; [exact Hγ6 | exact Hδ | |]; evals.
    + eapply (IH1 _ _ _ _ _ η _ δ HS6 p1 q1); [apply DL1, Hp1 | apply DR1, Hq1 |]. apply (relV_resp _ _ _ E6), K1.
    + eapply (IH2 _ _ _ _ _ η _ δ HS6 p2 q2); [apply DL2, Hp2 | apply DR2, Hq2 |]. apply (relV_resp _ _ _ E6), K2.
Qed.

Lemma corr_U B : CorrC B -> CorrV (TU B).
Proof.
  intros IH ρ Γ Δ T ok η γ δ HS v w Hv Hw.
  destruct Hv as (c & c' & -> & E & Hc). injection E as <-.
  destruct Hw as (d & d' & -> & E & Hd). injection E as <-.
  etransitivity; [exact (IH ρ Γ Δ T ok η γ δ HS c d Hc Hd) |].
  split; [apply uthunk_rel | intros (c' & d' & Ec & Ed & H); injection Ec as <-; injection Ed as <-; exact H].
Qed.

(* TCase and TOSum are not types of L: relV at them has no formation derivation *)
Lemma corr_case A : CorrV A -> CorrV (TCase A).
Proof. intros _ ρ Γ Δ T ok. exfalso. destruct ok as [ok _]. discriminate ok. Qed.

Lemma corr_osum : CorrV TOSum.
Proof. intros ρ Γ Δ T ok. exfalso. destruct ok as [ok _]. discriminate ok. Qed.

Lemma corr_cvar X : CorrC (#ᶜ X).
Proof. intros ρ Γ Δ T ok η γ δ HS c d Hc Hd. cbn. unfold crestr, thunkR. tauto. Qed.

Lemma corr_obs : CorrC Obs.
Proof.
  intros ρ Γ Δ T ok η γ δ HS c d Hc Hd.
  split; [intros (c' & d' & Ec & Ed & H); injection Ec as <-; injection Ed as <-; exact H | apply uthunk_rel].
Qed.

Lemma corr_arr A B1 : CorrV A -> CorrC B1 -> CorrC (A → B1).
Proof.
  intros IHA IHB ρ Γ Δ T ok η γ δ HS c d Hc Hd. pose proof HS as (Hγ & Hδ & _).
  pose proof (semR_wf _ _ _ T η γ δ HS) as Hwf. set (S := semR T η γ δ) in *.
  pose proof (semR_domV Γ Δ ρ T η γ δ A) as [DL DR].
  pose proof (per_thunk _ _ _ (proj1 (proj1 (semR_domC Γ Δ ρ T η γ δ (A → B1)) c c) Hc)) as Hf.
  pose proof (per_thunk _ _ _ (proj1 (proj2 (semR_domC Γ Δ ρ T η γ δ (A → B1)) d d) Hd)) as Hg.
  cbn [relC_der den]. split.
  - intros H v w Hv Hw Hvw.
    pose proof (proj1 (DL v v) Hv) as Hv'. pose proof (proj1 (DR w w) Hw) as Hw'.
    specialize (H v Hv' w Hw').
    assert (Hγ4 : ⟦ [tRV ρ A; tLV ρ A; TU (tRC ρ (A → B1)); TU (tLC ρ (A → B1))] ++ Γ ⟧ (diag η)
                    (scons w (scons v (scons (UThunk d) (scons (UThunk c) γ))))
                    (scons w (scons v (scons (UThunk d) (scons (UThunk c) γ))))) by ctx Hγ.
    pose proof (semOK_envV _ _ _ _ T η γ _ δ HS Hγ Hγ4) as [HS4 E4].
    evals in H.
    apply (rc_steps_iff _ _ _ _ _ _ Hwf (app_ft_steps c v) (app_ft_steps d w) (Hc v v Hv Hv Hv) (Hd w w Hw Hw Hw)).
    apply (relC_resp _ _ _ E4).
    eapply (IHB _ _ _ _ _ η _ δ HS4);
      [apply (per_antired _ _ _ _ _ (app_ft_steps c v) (app_ft_steps c v) (Hc v v Hv Hv Hv))
      | apply (per_antired _ _ _ _ _ (app_ft_steps d w) (app_ft_steps d w) (Hd w w Hw Hw Hw)) |].
    apply H. eapply (IHA _ _ _ _ _ η _ δ HS4 v w Hv Hw). apply (relV_resp _ _ _ (req_sym _ _ E4)), Hvw.
  - intros H v Hv' w Hw' K.
    pose proof (proj2 (DL v v) Hv') as Hv. pose proof (proj2 (DR w w) Hw') as Hw.
    assert (Hγ4 : ⟦ [tRV ρ A; tLV ρ A; TU (tRC ρ (A → B1)); TU (tLC ρ (A → B1))] ++ Γ ⟧ (diag η)
                    (scons w (scons v (scons (UThunk d) (scons (UThunk c) γ))))
                    (scons w (scons v (scons (UThunk d) (scons (UThunk c) γ))))) by ctx Hγ.
    pose proof (semOK_envV _ _ _ _ T η γ _ δ HS Hγ Hγ4) as [HS4 E4].
    evals in K. evals.
    eapply (IHB _ _ _ _ _ η _ δ HS4);
      [apply (per_antired _ _ _ _ _ (app_ft_steps c v) (app_ft_steps c v) (Hc v v Hv Hv Hv))
      | apply (per_antired _ _ _ _ _ (app_ft_steps d w) (app_ft_steps d w) (Hd w w Hw Hw Hw)) |].
    apply (relC_resp _ _ _ E4).
    apply (rc_steps_iff _ _ _ _ _ _ Hwf (app_ft_steps c v) (app_ft_steps d w) (Hc v v Hv Hv Hv) (Hd w w Hw Hw Hw)).
    apply H; [exact Hv | exact Hw |].
    apply (IHA _ _ _ _ _ η _ δ HS4 v w Hv Hw) in K. apply (relV_resp _ _ _ (req_sym _ _ E4)), K.
Qed.

(* a closed relation between computations, as a relation between thunks *)
Lemma lper_uR (P Q : CPER) (R : crel) η :
  csat P Q R -> lper (CRel (#ᶜ 1) (#ᶜ 0)) (extPerC Q (extPerC P η)) (uR R) (uR R).
Proof.
  intros Hs v v' (c & c' & -> & -> & Hc) w w' (d & d' & -> & -> & Hd).
  split; intros (a & b & Ea & Eb & K); injection Ea as <-; injection Eb as <-.
  - exists c', d'. split; [reflexivity | split; [reflexivity |]]. apply (csat_resp _ _ _ Hs c c' d d' Hc Hd), K.
  - exists c, d. split; [reflexivity | split; [reflexivity |]]. apply (csat_resp _ _ _ Hs c c' d d' Hc Hd), K.
Qed.

Lemma adm_uR (P Q : CPER) (R : crel) : closedR P Q R -> adm P Q (uR R).
Proof.
  intros HC. apply (closedR_resp _ _ _ _ _ _ (crel_iff_refl P) (crel_iff_refl Q)
                      (fun c d => iff_sym (and_iff_compat_l _ (and_iff_compat_l _ (thunkR_uR R c d))))).
  apply closedR_restr, HC.
Qed.

Lemma corr_allV B1 : CorrC B1 -> CorrC (∀ᵛ B1).
Proof.
  intros IHB ρ Γ Δ T ok η γ δ HS c d Hc Hd. pose proof HS as (Hγ & Hδ & _).
  pose proof (semR_wf _ _ _ T η γ δ HS) as Hwf. set (S := semR T η γ δ) in *.
  pose proof (per_thunk _ _ _ (proj1 (proj1 (semR_domC Γ Δ ρ T η γ δ (∀ᵛ B1)) c c) Hc)) as Hf.
  pose proof (per_thunk _ _ _ (proj1 (proj2 (semR_domC Γ Δ ρ T η γ δ (∀ᵛ B1)) d d) Hd)) as Hg.
  assert (Hγ2 : ⟦ [TU (tRC ρ (∀ᵛ B1)); TU (tLC ρ (∀ᵛ B1))] ++ Γ ⟧ (diag η)
                  (scons (UThunk d) (scons (UThunk c) γ)) (scons (UThunk d) (scons (UThunk c) γ))) by ctx Hγ.
  pose proof (semOK_envV _ _ _ _ T η γ _ δ HS Hγ Hγ2) as [HS2 E2].
  (* the environment under ∀Y Z R, and the domains of the body there *)
  assert (EX : forall (P Q : VPER) R, lper (Rel (#ᵛ 1) (#ᵛ 0)) (extPerV Q (extPerV P η)) R R ->
             req (S ,ᵛ (P, Q, vrestr P Q R))
                 (semR (renv_typed_extV _ _ _ (renv_typed_envV [TU (tRC ρ (∀ᵛ B1)); TU (tLC ρ (∀ᵛ B1))] Γ Δ ρ T)) (extPerV Q (extPerV P η))
                    (scons (UThunk d) (scons (UThunk c) γ)) (@lext (Rel (#ᵛ 1) (#ᵛ 0)) R δ))).
  { intros P Q R HR. eapply req_trans; [apply extV_resp, E2 |]. apply semR_extV; [exact Hγ2 | exact Hδ | exact HR]. }
  cbn [relC_der den]. split.
  - intros H P Q R HR.
    assert (HR' : lper (Rel (#ᵛ 1) (#ᵛ 0)) (extPerV Q (extPerV P η)) R R)
      by exact (fun v v' Hv w w' Hw => vsat_resp _ _ _ HR v v' w w' Hv Hw).
    specialize (H P Q R HR'). evals in H.
    pose proof (allV_dom _ _ P c Hc) as Dc. pose proof (allV_dom _ _ Q d Hd) as Dd.
    pose proof (proj1 (EX P Q R HR')) as EL. pose proof (proj1 (proj2 (EX P Q R HR'))) as ER.
    apply (IHB _ _ _ _ _ _ _ _ (semOK_extV _ _ _ _ _ _ _ P Q R HS2 HR') (UForce (UThunk c)) (UForce (UThunk d))) in H;
      [| apply (perC_resp _ _ _ EL), (per_antired _ _ _ _ _ (ft_steps c) (ft_steps c) Dc)
       | apply (perC_resp _ _ _ ER), (per_antired _ _ _ _ _ (ft_steps d) (ft_steps d) Dd)].
    apply (relC_resp _ _ _ (req_sym _ _ (EX P Q R HR'))) in H.
    apply (rc_steps_iff _ _ _ _ _ _ (wf_extV _ _ _ _ (vsat_restr_resp _ _ _ (vsat_resp _ _ _ HR)) Hwf)
             (ft_steps c) (ft_steps d) Dc Dd) in H.
    apply (relC_vrestr _ _ _ _ _ _ _ Dc Dd), H.
  - intros H P Q R HR.
    assert (HS' : vsat P Q (vrestr P Q R)) by exact (vsat_restr_resp _ _ _ (fun v v' w w' Hv Hw => HR v v' Hv w w' Hw)).
    specialize (H P Q (vrestr P Q R) HS'). evals.
    pose proof (allV_dom _ _ P c Hc) as Dc. pose proof (allV_dom _ _ Q d Hd) as Dd.
    pose proof (proj1 (EX P Q R HR)) as EL. pose proof (proj1 (proj2 (EX P Q R HR))) as ER.
    eapply (IHB _ _ _ _ _ _ _ _ (semOK_extV _ _ _ _ _ _ _ P Q R HS2 HR) (UForce (UThunk c)) (UForce (UThunk d)));
      [apply (perC_resp _ _ _ EL), (per_antired _ _ _ _ _ (ft_steps c) (ft_steps c) Dc)
      | apply (perC_resp _ _ _ ER), (per_antired _ _ _ _ _ (ft_steps d) (ft_steps d) Dd) |].
    apply (relC_resp _ _ _ (EX P Q R HR)).
    apply (rc_steps_iff _ _ _ _ _ _ (wf_extV _ _ _ _ HS' Hwf) (ft_steps c) (ft_steps d) Dc Dd), H.
Qed.

Lemma corr_allC B1 : CorrC B1 -> CorrC (∀ᶜ B1).
Proof.
  intros IHB ρ Γ Δ T ok η γ δ HS c d Hc Hd. pose proof HS as (Hγ & Hδ & _).
  pose proof (semR_wf _ _ _ T η γ δ HS) as Hwf. set (S := semR T η γ δ) in *.
  pose proof (per_thunk _ _ _ (proj1 (proj1 (semR_domC Γ Δ ρ T η γ δ (∀ᶜ B1)) c c) Hc)) as Hf.
  pose proof (per_thunk _ _ _ (proj1 (proj2 (semR_domC Γ Δ ρ T η γ δ (∀ᶜ B1)) d d) Hd)) as Hg.
  assert (Hγ2 : ⟦ [TU (tRC ρ (∀ᶜ B1)); TU (tLC ρ (∀ᶜ B1))] ++ Γ ⟧ (diag η)
                  (scons (UThunk d) (scons (UThunk c) γ)) (scons (UThunk d) (scons (UThunk c) γ))) by ctx Hγ.
  pose proof (semOK_envV _ _ _ _ T η γ _ δ HS Hγ Hγ2) as [HS2 E2].
  assert (EX : forall (P Q : CPER) R, lper (CRel (#ᶜ 1) (#ᶜ 0)) (extPerC Q (extPerC P η)) R R ->
             req (S ,ᶜ (P, Q, crestr P Q (thunkR R)))
                 (semR (renv_typed_extC _ _ _ (renv_typed_envV [TU (tRC ρ (∀ᶜ B1)); TU (tLC ρ (∀ᶜ B1))] Γ Δ ρ T)) (extPerC Q (extPerC P η))
                    (scons (UThunk d) (scons (UThunk c) γ)) (@lext (CRel (#ᶜ 1) (#ᶜ 0)) R δ))).
  { intros P Q R HR. eapply req_trans; [apply extC_resp, E2 |]. apply semR_extC; [exact Hγ2 | exact Hδ | exact HR]. }
  (* the context and logical environment under ∀Y̲ Z̲ R, where CompRel R is read *)
  assert (Hγ2' : forall P Q, ⟦ shiftC (shiftC ([TU (tRC ρ (∀ᶜ B1)); TU (tLC ρ (∀ᶜ B1))] ++ Γ)) ⟧
                   (diag (extPerC Q (extPerC P η))) (scons (UThunk d) (scons (UThunk c) γ)) (scons (UThunk d) (scons (UThunk c) γ)))
    by (intros P Q; exact (ctxRel_diag_shiftC _ _ _ _ _ (ctxRel_diag_shiftC _ _ _ _ _ Hγ2))).
  assert (Hδ2 : forall P Q R, lper (CRel (#ᶜ 1) (#ᶜ 0)) (extPerC Q (extPerC P η)) R R ->
                  lenv_rel (extPerC Q (extPerC P η)) (CRel (#ᶜ 1) (#ᶜ 0) :: shiftLC (shiftLC Δ))
                    (@lext (CRel (#ᶜ 1) (#ᶜ 0)) R δ) (@lext (CRel (#ᶜ 1) (#ᶜ 0)) R δ))
    by (intros P Q R HR; exact (lenv_rel_cons _ _ _ _ _ _ _ (lenv_rel_shiftC _ _ _ _ _ (lenv_rel_shiftC _ _ _ _ _ Hδ)) HR)).
  cbn [relC_der den]. split.
  - intros H P Q R Hs Hcl.
    pose proof (lper_uR P Q R η Hs) as HR'. pose proof (adm_uR P Q R Hcl) as HA.
    specialize (H P Q (uR R) HR').
    lazymatch type of H with
    | den ?HC _ _ _ -> _ =>
        specialize (H (proj2 (den_compRel _ _ _ _ _ HC (L_Var _ (CRel (#ᶜ 1) (#ᶜ 0) :: _) 0 (CRel (#ᶜ 1) (#ᶜ 0)) eq_refl)
                                 _ _ _ (Hγ2' P Q) (Hδ2 P Q (uR R) HR'))
                         (conj (uthunk_rel _ _ _ (closedR_err _ _ _ Hcl (per_err P) (per_err Q))) HA)))
    end.
    evals in H.
    pose proof (allC_dom _ _ P c Hc) as Dc. pose proof (allC_dom _ _ Q d Hd) as Dd.
    pose proof (proj1 (EX P Q (uR R) HR')) as EL. pose proof (proj1 (proj2 (EX P Q (uR R) HR'))) as ER.
    apply (IHB _ _ _ _ _ _ _ _ (semOK_extC _ _ _ _ _ _ _ P Q (uR R) HS2 HR' HA) (UForce (UThunk c)) (UForce (UThunk d))) in H;
      [| apply (perC_resp _ _ _ EL), (per_antired _ _ _ _ _ (ft_steps c) (ft_steps c) Dc)
       | apply (perC_resp _ _ _ ER), (per_antired _ _ _ _ _ (ft_steps d) (ft_steps d) Dd)].
    apply (relC_resp _ _ _ (req_sym _ _ (EX P Q (uR R) HR'))) in H.
    assert (Hs' : csat P Q (crestr P Q (thunkR (uR R))))
      by exact (csat_restr_resp _ _ _ (lper_crel_resp _ _ _ _ HR')).
    apply (rc_steps_iff _ _ _ _ _ _ (wf_extC _ _ _ _ Hs' HA Hwf) (ft_steps c) (ft_steps d) Dc Dd) in H.
    apply (relC_resp _ _ _ (extC_rel_resp _ _ _ _ _ (fun c0 d0 => and_iff_compat_l _ (and_iff_compat_l _ (thunkR_uR R c0 d0))))) in H.
    apply (relC_crestr _ _ _ _ _ _ _ Dc Dd), H.
  - intros H P Q R HR HCR.
    apply (den_compRel _ _ _ _ _ _ (L_Var _ (CRel (#ᶜ 1) (#ᶜ 0) :: _) 0 (CRel (#ᶜ 1) (#ᶜ 0)) eq_refl) _ _ _
             (Hγ2' P Q) (Hδ2 P Q R HR)) in HCR as [_ HA].
    assert (Hs' : csat P Q (crestr P Q (thunkR R))) by exact (csat_restr_resp _ _ _ (lper_crel_resp _ _ _ _ HR)).
    specialize (H P Q (crestr P Q (thunkR R)) Hs' HA). evals.
    pose proof (allC_dom _ _ P c Hc) as Dc. pose proof (allC_dom _ _ Q d Hd) as Dd.
    pose proof (proj1 (EX P Q R HR)) as EL. pose proof (proj1 (proj2 (EX P Q R HR))) as ER.
    eapply (IHB _ _ _ _ _ _ _ _ (semOK_extC _ _ _ _ _ _ _ P Q R HS2 HR HA) (UForce (UThunk c)) (UForce (UThunk d)));
      [apply (perC_resp _ _ _ EL), (per_antired _ _ _ _ _ (ft_steps c) (ft_steps c) Dc)
      | apply (perC_resp _ _ _ ER), (per_antired _ _ _ _ _ (ft_steps d) (ft_steps d) Dd) |].
    apply (relC_resp _ _ _ (EX P Q R HR)).
    apply (rc_steps_iff _ _ _ _ _ _ (wf_extC _ _ _ _ Hs' HA Hwf) (ft_steps c) (ft_steps d) Dc Dd), H.
Qed.

(* ---------- The theorem ---------- *)

Theorem rel_corr : (forall A, CorrV A) /\ (forall B, CorrC B).
Proof.
  apply vty_cty_ind.
  - exact corr_var.
  - exact corr_bool.
  - intros A1 IH1 A2 IH2. exact (corr_prod A1 A2 IH1 IH2).
  - exact corr_U.
  - exact corr_case.
  - exact corr_osum.
  - exact corr_cvar.
  - exact corr_obs.
  - intros A IHA B1 IHB. exact (corr_arr A B1 IHA IHB).
  - exact corr_allV.
  - exact corr_allC.
Qed.

(* ---------- Any derivation of relV A ρ ---------- *)

Corollary relV_meaning Γ Δ ρ (T : renv_typed Γ Δ ρ) A (H : Γ ⨾ Δ ⊢ₗ relV A ρ : Rel (tLV ρ A) (tRV ρ A)) η γ δ :
  semOK T η γ δ -> forall v w, ⟦ tLV ρ A ⟧ᵛᵖ η v v -> ⟦ tRV ρ A ⟧ᵛᵖ η w w ->
  den H η γ δ v w <-> ⟦ A ⟧ᵛ (semR T η γ δ) v w.
Proof.
  intros HS v w Hv Hw. pose proof HS as (Hγ & Hδ & _).
  pose proof (okRV_typed _ _ _ _ _ H) as ok.
  pose proof (lcoherence_cast _ _ _ _ _ H (relV_der A ρ Γ Δ T ok) eq_refl η γ γ δ δ Hγ Hδ) as K.
  rewrite (K v v Hv w w Hw). apply (proj1 rel_corr A ρ Γ Δ T ok η γ δ HS v w);
    [apply (proj1 (semR_domV Γ Δ ρ T η γ δ A)), Hv | apply (proj2 (semR_domV Γ Δ ρ T η γ δ A)), Hw].
Qed.

Corollary relC_meaning Γ Δ ρ (T : renv_typed Γ Δ ρ) B (H : Γ ⨾ Δ ⊢ₗ relC B ρ : CRel (tLC ρ B) (tRC ρ B)) η γ δ :
  semOK T η γ δ -> forall c d, ⟦ tLC ρ B ⟧ᶜᵖ η c c -> ⟦ tRC ρ B ⟧ᶜᵖ η d d ->
  den H η γ δ (UThunk c) (UThunk d) <-> ⟦ B ⟧ᶜ (semR T η γ δ) c d.
Proof.
  intros HS c d Hc Hd. pose proof HS as (Hγ & Hδ & _).
  pose proof (okRC_typed _ _ _ _ _ H) as ok.
  pose proof (lcoherence_cast _ _ _ _ _ H (relC_der B ρ Γ Δ T ok) eq_refl η γ γ δ δ Hγ Hδ) as K.
  rewrite (K _ _ (uthunk_rel _ _ _ Hc) _ _ (uthunk_rel _ _ _ Hd)).
  apply (proj2 rel_corr B ρ Γ Δ T ok η γ δ HS c d);
    [apply (proj1 (semR_domC Γ Δ ρ T η γ δ B)), Hc | apply (proj2 (semR_domC Γ Δ ρ T η γ δ B)), Hd].
Qed.

(* ---------- Identity extension ---------- *)

(* at the identity environment, semR is the diagonal *)
Lemma semR_eqEnv Γ Δ η γ δ : req (semR (eqEnv_typed Γ Δ) η γ δ) (diag η).
Proof.
  split; [apply peq_pointwise; reflexivity |]. split; [apply peq_pointwise; reflexivity |]. split.
  - intros X v w. cbn. unfold vrestr. split; [intros (_ & _ & H); exact H |].
    intros H. split; [exact (vdom_l _ _ _ H) | split; [exact (vdom_r _ _ _ H) | exact H]].
  - intros X c d. cbn. unfold crestr, thunkR. split.
    + intros (_ & _ & (c' & d' & Ec & Ed & H)). injection Ec as <-. injection Ed as <-. exact H.
    + intros H. split; [exact (cdom_l _ _ _ H) | split; [exact (cdom_r _ _ _ H) | exact (uthunk_rel _ _ _ H)]].
Qed.

Lemma semOK_eqEnv Γ Δ η γ δ : ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ -> semOK (eqEnv_typed Γ Δ) η γ δ.
Proof.
  intros Hγ Hδ. split; [exact Hγ | split; [exact Hδ |]].
  exact (closedC_req _ _ (req_sym _ _ (semR_eqEnv Γ Δ η γ δ)) (closedC_diag η)).
Qed.

Theorem idext_V Γ Δ A (H : Γ ⨾ Δ ⊢ₗ relV A eqEnv : Rel (tLV eqEnv A) (tRV eqEnv A)) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ ->
  forall v w, ⟦ A ⟧ᵛᵖ η v v -> ⟦ A ⟧ᵛᵖ η w w -> den H η γ δ v w <-> ⟦ A ⟧ᵛᵖ η v w.
Proof.
  intros Hγ Hδ v w Hv Hw. pose proof (semR_eqEnv Γ Δ η γ δ) as E.
  assert (D : forall u, ⟦ A ⟧ᵛᵖ η u u -> ⟦ tLV eqEnv A ⟧ᵛᵖ η u u).
  { intros u Hu. apply (proj1 (semR_domV Γ Δ eqEnv (eqEnv_typed Γ Δ) η γ δ A)).
    apply (perV_resp (denV A) _ _ (proj1 E)), Hu. }
  rewrite (relV_meaning _ _ _ (eqEnv_typed Γ Δ) A H η γ δ (semOK_eqEnv Γ Δ η γ δ Hγ Hδ) v w (D v Hv) (D w Hw)).
  rewrite (relV_resp _ _ _ E v w). apply (relV_diag (denV A)).
Qed.

Theorem idext_C Γ Δ B (H : Γ ⨾ Δ ⊢ₗ relC B eqEnv : CRel (tLC eqEnv B) (tRC eqEnv B)) η γ δ :
  ⟦ Γ ⟧ (diag η) γ γ -> lenv_rel η Δ δ δ ->
  forall c d, ⟦ B ⟧ᶜᵖ η c c -> ⟦ B ⟧ᶜᵖ η d d -> den H η γ δ (UThunk c) (UThunk d) <-> ⟦ B ⟧ᶜᵖ η c d.
Proof.
  intros Hγ Hδ c d Hc Hd. pose proof (semR_eqEnv Γ Δ η γ δ) as E.
  assert (D : forall u, ⟦ B ⟧ᶜᵖ η u u -> ⟦ tLC eqEnv B ⟧ᶜᵖ η u u).
  { intros u Hu. apply (proj1 (semR_domC Γ Δ eqEnv (eqEnv_typed Γ Δ) η γ δ B)).
    apply (perC_resp (denC B) _ _ (proj1 E)), Hu. }
  rewrite (relC_meaning _ _ _ (eqEnv_typed Γ Δ) B H η γ δ (semOK_eqEnv Γ Δ η γ δ Hγ Hδ) c d (D c Hc) (D d Hd)).
  rewrite (relC_resp _ _ _ E c d). apply (relC_diag (denC B)).
Qed.

(* ---------- Computation types are algebras ---------- *)

(* relC B̲ ρ relates thunk ℧ to itself and is admissible, when each relation of ρ for a
   computation type variable is admissible *)
Theorem compRel_relC Γ Δ ρ (T : renv_typed Γ Δ ρ) B (H : Γ ⨾ Δ ⊢ₗ relC B ρ : CRel (tLC ρ B) (tRC ρ B)) η γ δ :
  semOK T η γ δ ->
  den H η γ δ (UThunk UErr) (UThunk UErr) /\ adm (⟦ tLC ρ B ⟧ᶜᵖ η) (⟦ tRC ρ B ⟧ᶜᵖ η) (den H η γ δ).
Proof.
  intros HS. pose proof (semR_wf _ _ _ T η γ δ HS) as Hwf. set (S := semR T η γ δ) in *.
  pose proof (semR_domC Γ Δ ρ T η γ δ B) as [DL DR].
  pose proof (relC_closed (denC B) S Hwf) as HC. split.
  - apply (relC_meaning _ _ _ T B H η γ δ HS _ _ (per_err _) (per_err _)).
    exact (closedR_err _ _ _ HC (per_err _) (per_err _)).
  - refine (closedR_resp _ _ _ _ _ _ DL DR _ (closedR_restr _ _ _ HC)).
    intros c d. unfold crestr, thunkR. split.
    + intros (Hc & Hd & K). split; [apply DL, Hc | split; [apply DR, Hd |]].
      apply (relC_meaning _ _ _ T B H η γ δ HS c d (proj1 (DL c c) Hc) (proj1 (DR d d) Hd)), K.
    + intros (Hc & Hd & K). split; [apply DL, Hc | split; [apply DR, Hd |]].
      apply (relC_meaning _ _ _ T B H η γ δ HS c d Hc Hd), K.
Qed.
