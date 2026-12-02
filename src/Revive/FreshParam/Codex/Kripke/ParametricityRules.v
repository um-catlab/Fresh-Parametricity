(* PL's impredicative identity-extension and computation-relation rules
   hold for the translated programs on every allocatable source site. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Kripke Require Export RelUniversalComp SiteExtensional.
Section parametricity.
Context (S : site) (HA : allocatable S).
Local Notation I := (model S).
Local Notation J := (concrete_reindexing S).
Local Notation E := (extensional S HA).
Local Notation TRUE := (forcing I).
Local Notation pred := (@carrier (order S) K2).
Lemma idext_value Γ Δ Φ A V W : Γ ⊢PLv V : A -> Γ ⊢PLv W : A ->
 valid I Γ Δ Φ (PIff (app2 (relV A eqEnv) V W) (PEq A V W)).
Proof.
 intros HV HW η w γ δ Hr HG HD HF. apply (biconditional I J); [exact Hr|]. intros u Hu.
 pose proof (programs_future I _ _ _ _ _ _ Hu HG) as HG'.
 exact (proj1 (agreement S HA) A eqEnv η γ δ (diagonal S η) u _ _ Hr (lawful_diag S η)
   (tracks_diag S η γ δ u) (term_value S HA _ _ _ HV _ _ _ _ HG') (term_value S HA _ _ _ HW _ _ _ _ HG')).
Qed.
Lemma idext_comp Γ Δ Φ B M N : Γ ⊢PLc M : B -> Γ ⊢PLc N : B ->
 valid I Γ Δ Φ (PIff (appC (relC B eqEnv) M N) (PEqC B M N)).
Proof.
 intros HM HN η w γ δ Hr HG HD HF. apply (biconditional I J); [exact Hr|]. intros u Hu.
 pose proof (programs_future I _ _ _ _ _ _ Hu HG) as HG'. eapply iff_trans; [|symmetry; apply thunk_iff].
 exact (proj2 (agreement S HA) B eqEnv η γ δ (diagonal S η) u _ _ Hr (lawful_diag S η)
   (tracks_diag S η γ δ u) (term_computation S HA _ _ _ HM _ _ _ _ HG') (term_computation S HA _ _ _ HN _ _ _ _ HG')).
Qed.

Definition lifted_comp (P Q : cobject S) (p : pred) := SourceSite.relative (ceq P) (ceq Q) (bound_relation S P Q p).
Lemma lifted_comp_span P Q p : comp_span S P Q (lifted_comp P Q p).
Proof.
 split; [apply tests_mono|split; [intro; apply rel_tests_sat;apply cmono|]].
 intros w m n _ _ H; eapply relative_idempotent,H.
Qed.
Lemma lifted_comp_local P Q p w : locally_closed S (ceq P) (ceq Q) (bound_relation S P Q p) w ->
 forall u, next w u -> forall m n, ceq P u m m -> ceq Q u n n ->
 (p (VThunk m) (VThunk n) u <-> lifted_comp P Q p u m n).
Proof.
 intros HC u Hu m n L D. split.
 - intro H. eapply relative_intro; [apply bound_mono|exact (conj L (conj D H))].
 - intro H. exact (proj2 (proj2 (HC u Hu m n L D H))).
Qed.
Definition realizes_renv (ρ : PLLogic.renv) η γ δ : SourceTypes.env S :=
 let a := substitute_assignment S (vL ρ) (cL ρ) η in
 let b := substitute_assignment S (vR ρ) (cR ρ) η in
 SourceTypes.Env S a b
  (fun i=>sat_value S (vobj S a i) (vobj S b i) (denote I η γ δ (vRel ρ i) K2))
  (fun i=>lifted_comp (cobj S a i) (cobj S b i) (denote I η γ δ (cRel ρ i) K2)).
Lemma realize_variables Γ Δ Φ (ρ : PLLogic.renv) η w γ δ : regular δ ->
 programs I η w Γ γ γ -> logicals I η w Δ δ δ -> (forall ψ, In ψ Φ -> TRUE η γ δ ψ w) ->
 (forall i, Γ ⨾ Δ ⊢ₗ vRel ρ i : Rel (vL ρ i) (vR ρ i)) ->
 (forall i, valid I Γ Δ Φ (CompRel (cL ρ i) (cR ρ i) (cRel ρ i))) ->
 lawful S (realizes_renv ρ η γ δ) /\ tracks S ρ η γ δ (realizes_renv ρ η γ δ) w.
Proof.
 intros Hr HG HD HF Hv HC.
 set (a:=substitute_assignment S (vL ρ) (cL ρ) η).
 set (b:=substitute_assignment S (vR ρ) (cR ρ) η).
 assert (Hvals : forall i, at_values S (vobj S a i) (vobj S b i) w (denote I η γ δ (vRel ρ i) K2)).
 { intros i u Hu x x' y y' Hx Hy. apply (logical_fundamental I E _ _ _ _ (Hv i) η w γ γ δ δ HG HD
      u Hu x x' Hx u (stay u) y y' Hy u (stay u)). }
 assert (Hcomps : forall i, locally_closed S (ceq (cobj S a i)) (ceq (cobj S b i))
       (bound_relation S (cobj S a i) (cobj S b i) (denote I η γ δ (cRel ρ i) K2)) w).
 { intro i. pose proof (HC i η w γ δ Hr HG HD HF) as H. apply (conjunction I J _ _ _ _ _ _ Hr) in H as [_ H]. exact H. }
 split.
 - split; intro i; [apply (proj1 (extend_value S _ _ _ _ (Hvals i)))|apply lifted_comp_span].
 - constructor.
   + split; [apply substitute_side|apply substitute_repr].
   + split; [apply substitute_side|apply substitute_repr].
   + intros u Hu i. apply (proj2 (extend_value S _ _ _ _ (Hvals i)) u Hu).
   + intros u Hu i. apply (lifted_comp_local _ _ _ w (Hcomps i) u Hu).
Qed.
Lemma restricted_closed (P Q R : property S cm) w :
 locally_closed S P Q R w ->
 locally_closed S P Q (fun u m n=>P u m m /\ Q u n n /\ R u m n) w.
Proof.
 intros HC u Hu m n L D H. split; [exact L|split; [exact D|]]. apply (HC u Hu m n L D).
 intros v Hv s t Hs Ht [EL [ER K]]. apply H; [exact Hv|exact Hs|exact Ht|].
 split; [exact EL|split;[exact ER|]]. intros z Hz x y [_ [_ T]]. apply (K z Hz x y),T.
Qed.
Lemma computation_relation Γ Δ Φ B ρ : plC B = true ->
 (forall i, Γ ⨾ Δ ⊢ₗ vRel ρ i : Rel (vL ρ i) (vR ρ i)) ->
 (forall i, Γ ⨾ Δ ⊢ₗ cRel ρ i : CRel (cL ρ i) (cR ρ i)) ->
 (forall i, valid I Γ Δ Φ (CompRel (cL ρ i) (cR ρ i) (cRel ρ i))) ->
 valid I Γ Δ Φ (CompRel (tLC ρ B) (PLLogic.tRC ρ B) (relC B ρ)).
Proof.
 intros HB HV _ HC η w γ δ Hr HG HD HF. set (e:=realizes_renv ρ η γ δ).
 destruct (realize_variables _ _ _ ρ η w γ δ Hr HG HD HF HV HC) as [He K].
 pose (P:=SourceClosure.comp_object S (left S e) B). pose (Q:=SourceClosure.comp_object S (right S e) B).
 pose (R:=SourceTypes.comp S B e). pose (p:=denote I η γ δ (relC B ρ) K2).
 assert (Hag : forall u, next w u -> forall m n, ceq P u m m -> ceq Q u n n -> (p (VThunk m) (VThunk n) u <-> R u m n)).
 { intros u Hu m n L D. apply (proj2 (agreement S HA) B ρ η γ δ e u m n Hr He (tracks_later S _ _ _ _ _ _ _ Hu K) L D). }
 pose proof (local_type S e B w He) as Hcl.
 pose proof (tracks_typec S _ _ _ _ _ _ B K) as [DL DR].
 unfold CompRel. apply (conjunction I J); [exact Hr|]. split.
 - destruct (triple_err S P Q R w Hcl) as [L [D H]]. apply (Hag w (stay w) Err Err L D),H.
 - change (locally_closed S (eq_c S η (tLC ρ B)) (eq_c S η (PLLogic.tRC ρ B))
                 (restrict_pred S η (tLC ρ B) (PLLogic.tRC ρ B) p) w).
   assert (Erel : locally_agree S (restrict_pred S η (tLC ρ B) (PLLogic.tRC ρ B) p)
           (fun u m n=>ceq P u m m /\ ceq Q u n n /\ R u m n) w).
   { intros u Hu m n. unfold restrict_pred. rewrite (DL u m m),(DR u n n).
     split; intros [L [D H]]; split; [exact L|split;[exact D|apply (Hag u Hu m n L D),H]|exact L|split;[exact D|apply (Hag u Hu m n L D),H]]. }
   apply (proj2 (local_closed_iff S _ (ceq P) _ (ceq Q) _ _ w (fun u _=>DL u) (fun u _=>DR u) Erel)),
     restricted_closed,Hcl.
Qed.
End parametricity.
Print Assumptions idext_value.
Print Assumptions computation_relation.
