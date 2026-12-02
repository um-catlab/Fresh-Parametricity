(* The closure environment seen at a captured hole is the initial
   substitution lifted through exactly the binders on the context path. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import AlgebraSimulation Hoist WrapperSubst.
Import ListNotations.
Inductive binder := term | valtype | comptype.
Fixpoint cpath C : list binder := match C with
 | CHole => [] | CForce V | CHalt V | CAppR _ V | CRecB0 V _ _ | CRecProd0 V _
   | CRecOSum0 V _ _ _ | CRecOSum1 _ V _ _ => vpath V
 | CLam _ K | CFix _ K | CNew _ K | CRecOSum2 _ _ K _ => term :: cpath K
 | CAppL K _ | CTAppV K _ | CTAppC K _ | CRecB1 _ K _ | CRecB2 _ _ K | CRecOSum3 _ _ _ K => cpath K
 | CTLamV K => valtype :: cpath K | CTLamC K => comptype :: cpath K
 | CRecProd1 _ K => term :: term :: cpath K
 end
with vpath V : list binder := match V with
 | VCPairL V _ |VCPairR _ V |VCInjL V _ |VCInjR _ V => vpath V
 | VCThunk K => cpath K end.

Definition lift_slot b ζ := match b with
 | term => Close (up_vl_vty (tv ζ)) (up_vl_cty (tc ζ)) (up_vl_vl (val ζ))
 | valtype => Close (up_vty_vty (tv ζ)) (up_vty_cty (tc ζ)) (up_vty_vl (val ζ))
 | comptype => Close (up_cty_vty (tv ζ)) (up_cty_cty (tc ζ)) (up_cty_vl (val ζ))
 end.
Fixpoint lift_path bs ζ := match bs with []=>ζ|b::bs=>lift_path bs (lift_slot b ζ) end.
Definition under_type b X := match b with
 | term=>X|valtype=>ren_vty unscoped.shift id X|comptype=>ren_vty id unscoped.shift X end.
Fixpoint frame_type bs X := match bs with []=>X|b::bs=>frame_type bs (under_type b X) end.
Definition slot_scope b n := match b with term=>S n|_=>n end.

Lemma framed L Γ B :
 (forall C Δ D, L ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall X,
   L ∣ Γ++[frame_type (cpath C) X] ⊢ B ⇝c C : Δ++[X] ⊢ D) /\
 (forall V Δ A, L ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall X,
   L ∣ Γ++[frame_type (vpath V) X] ⊢ B ⇝v V : Δ++[X] ⊢ A).
Proof.
 apply ctx_typed_ind;intros;cbn [vpath cpath frame_type under_type].
 all: repeat match goal with
 | H : _ ∣ _ ∣ _ ⊢c _ : _ |- _ => let T := fresh in pose proof (frame_comp _ _ _ [X] _ _ H) as T;clear H; revert T
 | H : _ ∣ _ ∣ _ ⊢v _ : _ |- _ => let T := fresh in pose proof (frame_value _ _ _ [X] _ _ H) as T;clear H; revert T
 end;intros;try solve [constructor|econstructor; first [eassumption|eauto]].
 - apply CT_TLamV. unfold shiftV;rewrite map_app;apply H.
 - apply CT_TLamC. unfold shiftC;rewrite map_app;apply H.
Qed.

Definition fixes_types ζ := (forall i,tv ζ i=var_vty i) /\ (forall i,tc ζ i=var_cty i).
Definition neutral n ζ := fixes_types ζ /\ (forall i,i<n -> val ζ i=var_vl i).
Lemma neutral_lift n b ζ : neutral n ζ -> neutral (slot_scope b n) (lift_slot b ζ).
Proof.
 intros ([HT HC] & HV). destruct b;unfold neutral,fixes_types,lift_slot,slot_scope;cbn;repeat split.
 all: intros [|i];intros;unfold up_vl_vty,up_vl_cty,up_vl_vl,up_vty_vty,up_vty_cty,up_vty_vl,up_cty_vty,up_cty_cty,up_cty_vl,funcomp,scons;cbn;
   first [reflexivity|rewrite HT;reflexivity|rewrite HC;reflexivity|match goal with |- context[val ?z ?x] => rewrite (HV x ltac:(lia));reflexivity end].
Qed.
Lemma fixed_vty ζ A : fixes_types ζ -> subst_vty (tv ζ) (tc ζ) A = A.
Proof. intros [H K];apply idSubst_vty;assumption. Qed.
Lemma fixed_cty ζ B : fixes_types ζ -> subst_cty (tv ζ) (tc ζ) B = B.
Proof. intros [H K];apply idSubst_cty;assumption. Qed.
Lemma fixed_term :
 (forall v n ζ, boundedV n v -> neutral n ζ -> value ζ v = v) /\
 (forall m n ζ, boundedC n m -> neutral n ζ -> comp ζ m = m).
Proof.
 apply AbstractAlgebra.ord_ind;intros;cbn [boundedV boundedC] in *;
 repeat match goal with H : _ /\ _ |- _ => destruct H as [? ?] end.
 all: try solve [match goal with H : neutral _ _ |- _ => apply (proj2 H);assumption end].
 all: unfold value,comp in *;cbn [subst_cm subst_vl];f_equal;
    first [eapply fixed_vty; eassumption|eapply fixed_cty;eassumption|reflexivity|
    eauto 6 using neutral_lift].
 all: match goal with G : neutral ?k ?z |- _ => 
   first [apply fixed_vty;exact (proj1 G)|apply fixed_cty;exact (proj1 G)|
    match goal with IH : forall n ζ, _ -> _ -> _ = _ |- _ =>
     first [ eapply (IH (S k) (lift_slot term z));[eassumption|exact (neutral_lift _ term _ G)]
           | eapply (IH k (lift_slot valtype z));[eassumption|exact (neutral_lift _ valtype _ G)]
           | eapply (IH k (lift_slot comptype z));[eassumption|exact (neutral_lift _ comptype _ G)]
           | eapply (IH (S (S k)) (lift_slot term (lift_slot term z)));[eassumption|exact (neutral_lift _ term _ (neutral_lift _ term _ G))] ] end] end.
Qed.
Lemma typed_neutral L S Γ ζ :
 neutral (length Γ) ζ ->
 (forall v A, L ∣ S ∣ Γ ⊢v v : A -> value ζ v=v) /\
 (forall m B, L ∣ S ∣ Γ ⊢c m : B -> comp ζ m=m).
Proof.
 intros H. split;intros;[eapply (proj1 fixed_term);[eapply (proj1 (bounded_typing L));eassumption|exact H]|
 eapply (proj2 fixed_term);[eapply (proj2 (bounded_typing L));eassumption|exact H]].
Qed.

Lemma plugging L Γ B M :
 (forall C Δ D, L ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall ζ, neutral (length Δ) ζ ->
   comp ζ (cplug C M) = cplug C (comp (lift_path (cpath C) ζ) M)) /\
 (forall V Δ A, L ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall ζ, neutral (length Δ) ζ ->
   value ζ (vplug V M) = vplug V (comp (lift_path (vpath V) ζ) M)).
Proof.
 apply ctx_typed_ind;intros; cbn [cplug vplug cpath vpath lift_path].
 all: unfold comp,value in *;cbn [subst_cm subst_vl];f_equal;try solve [reflexivity].
 all: unfold shiftV,shiftC in *; repeat match goal with H : context[length (List.map _ _)] |- _ => rewrite length_map in H end.
 all: match goal with G : neutral ?n ?z |- _ =>
   first [apply fixed_vty;exact (proj1 G) | apply fixed_cty;exact (proj1 G) |
    match goal with IH : forall z, neutral _ z -> _ = _ |- _ =>
      first [exact (IH z G)|exact (IH (lift_slot term z) (neutral_lift _ term _ G))|
       exact (IH (lift_slot valtype z) (neutral_lift _ valtype _ G))|
       exact (IH (lift_slot comptype z) (neutral_lift _ comptype _ G))|
       exact (IH (lift_slot term (lift_slot term z)) (neutral_lift _ term _ (neutral_lift _ term _ G)))] end |
    match goal with HT : ?L ∣ ?S ∣ ?Δ ⊢v ?v : ?A |- _ => exact (proj1 (typed_neutral L S Δ z G) v A HT) end |
    match goal with HT : ?L ∣ ?S ∣ ?Δ ⊢c ?m : ?B |- _ =>
      first [exact (proj2 (typed_neutral L S Δ z G) m B HT)|
             exact (proj2 (typed_neutral L S Δ _ (neutral_lift _ term _ G)) m B HT)|
             exact (proj2 (typed_neutral L S Δ _ (neutral_lift _ term _ (neutral_lift _ term _ G))) m B HT)] end] end.
Qed.
Print Assumptions plugging.
