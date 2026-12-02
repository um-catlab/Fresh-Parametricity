(* A captured source closure quantifies over just the type binders between
   the context root and its hole. Free types outside the context stay free. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv Translate.
From Revive.FreshParam.Codex.Bridge Require Import ContextPath CloseApply Hoist Stacks RealizerTest WrapperSubst.
Import ListNotations.

Fixpoint type_close bs m := match bs with
 | []=>m | term::bs=>type_close bs m
 | valtype::bs=>TLamV (type_close bs m) | comptype::bs=>TLamC (type_close bs m) end.
Fixpoint quantify bs B := match bs with
 | []=>B | term::bs=>quantify bs B
 | valtype::bs=>TAllV (quantify bs B) | comptype::bs=>TAllC (quantify bs B) end.
Fixpoint type_open bs m := match bs with
 | []=>m | term::bs=>type_open bs m
 | valtype::bs=>type_open bs (atV m) | comptype::bs=>type_open bs (atC m) end.
Fixpoint type_context bs := match bs with
 | []=>CHole |term::bs=>type_context bs
 |valtype::bs=>CTLamV(type_context bs)|comptype::bs=>CTLamC(type_context bs) end.
Definition close_hole bs Γ := ccomp (type_context bs) (curry_context Γ).
Definition closure_kind bs Γ B := TU (quantify bs (abstract_type Γ B)).
Definition close_term bs Γ m := type_close bs (RealizerTest.abstract Γ m).
Definition open_term bs Γ m := apply_args Γ (type_open bs m).
Lemma type_close_typed L bs B : L ∣ [] ⊢ B ⇝c type_context bs : [] ⊢ quantify bs B.
Proof. induction bs as [|[] bs IH];cbn;[constructor|exact IH|constructor;exact IH|constructor;exact IH]. Qed.
Lemma type_context_plug bs m : cplug (type_context bs) m = type_close bs m.
Proof. induction bs as [|[] bs IH];cbn;congruence. Qed.
Lemma close_hole_typed L bs Γ B : Forall (okV L) Γ ->
 L ∣ Γ ⊢ B ⇝c close_hole bs Γ : [] ⊢ quantify bs (abstract_type Γ B).
Proof.
 intros HG. eapply (proj1 (comp_typed _ _ _ _ _ _ (curry_context_typed _ _ _ HG))). apply type_close_typed.
Qed.
Lemma close_hole_plug bs Γ m : cplug (close_hole bs Γ) m = close_term bs Γ m.
Proof. unfold close_hole,close_term. rewrite (proj1 (plug_comp _ _)) type_context_plug curry_plug;reflexivity. Qed.
Lemma type_open_pure bs m n : pure_steps m n -> pure_steps (type_open bs m) (type_open bs n).
Proof. revert m n;induction bs as [|[] bs IH];intros;cbn;[assumption|apply IH|apply IH,atV_steps|apply IH,atC_steps];assumption. Qed.
Lemma type_inverse bs m : pure_steps (type_open bs (type_close bs m)) m.
Proof.
 induction bs as [|[] bs IH];cbn;[constructor|exact IH| |].
 - eapply pure_comp;[apply type_open_pure,betaV|exact IH].
 - eapply pure_comp;[apply type_open_pure,betaC|exact IH].
Qed.
Lemma opened_closure bs Γ M : pure_steps (open_term bs Γ (Force (VThunk (close_term bs Γ M)))) M.
Proof.
 unfold open_term,close_term. eapply pure_comp;[apply args_steps,type_open_pure;econstructor;[intros;apply S_Force|constructor]|].
 eapply pure_comp;[apply args_steps,type_inverse|apply opened_term].
Qed.
Lemma apply_args_typed Γ Δ B M :
 [] ∣ Δ ⊢FPLc M : abstract_type Γ B -> [] ∣ Γ++Δ ⊢FPLc apply_args Γ M : B.
Proof.
 revert B M. induction Γ;intros B M HM;[exact HM|]. cbn [apply_args app].
 eapply T_App;[apply typed_cwk,IHΓ,HM|apply T_Var;reflexivity].
Qed.
Lemma open_typevar_v Γ M B : [] ∣ Γ ⊢FPLc M : TAllV B -> [] ∣ shiftV Γ ⊢FPLc atV M : B.
Proof.
 intros HM. rewrite -(vinst_ren_up B). eapply T_TAppV;[exact I|].
 eapply (proj2 (typed_ren FPL) _ _ _ _ HM unscoped.shift id id);intros i;apply nth_error_map.
Qed.
Lemma open_typevar_c Γ M B : [] ∣ Γ ⊢FPLc M : TAllC B -> [] ∣ shiftC Γ ⊢FPLc atC M : B.
Proof.
 intros HM. rewrite -(cinst_ren_up B). eapply T_TAppC;[exact I|].
 eapply (proj2 (typed_ren FPL) _ _ _ _ HM id unscoped.shift id);intros i;apply nth_error_map.
Qed.
Lemma open_types_typed bs X M B :
 [] ∣ [X] ⊢FPLc M : quantify bs B -> [] ∣ [frame_type bs X] ⊢FPLc type_open bs M : B.
Proof.
 revert X M. induction bs as [|[] bs IH];intros X M HM;cbn in *; [exact HM|apply IH,HM| |].
 - apply IH. apply (open_typevar_v [X]),HM.
 - apply IH. apply (open_typevar_c [X]),HM.
Qed.
Lemma external_application_typed bs Γ B :
 [] ∣ Γ ++ [frame_type bs (closure_kind bs Γ B)] ⊢FPLc open_term bs Γ (Force (var_vl 0)) : B.
Proof. apply apply_args_typed,open_types_typed,T_Force,T_Var;reflexivity. Qed.

Fixpoint term_depth bs : nat := match bs with []=>0 |term::bs=>S(term_depth bs)|_::bs=>term_depth bs end.
Lemma context_depth L Γ B :
 (forall C Δ D, L ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> length Γ = length Δ + term_depth (cpath C)) /\
 (forall V Δ A, L ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> length Γ = length Δ + term_depth (vpath V)).
Proof. apply ctx_typed_ind;intros;cbn in *;unfold shiftV,shiftC in *;repeat match goal with H:context[length (List.map _ _)] |- _ => rewrite length_map in H end;lia. Qed.

Definition equivalent ζ ξ := (forall i,tv ζ i=tv ξ i) /\ (forall i,tc ζ i=tc ξ i) /\ (forall i,val ζ i=val ξ i).
Lemma equivalent_refl ζ : equivalent ζ ζ.
Proof. repeat split;reflexivity. Qed.
Lemma equivalent_trans α β γ : equivalent α β -> equivalent β γ -> equivalent α γ.
Proof. intros (HV & HC & HT) (HV' & HC' & HT'). repeat split;intro i;congruence. Qed.
Lemma equivalent_comp ζ ξ m : equivalent ζ ξ -> comp ζ m=comp ξ m.
Proof. intros (HV & HC & HT);apply ext_cm;assumption. Qed.
Ltac unfold_sub_lifts := unfold up_vl_vty,up_vl_cty,up_vl_vl,up_vty_vty,up_vty_cty,up_vty_vl,up_cty_vty,up_cty_cty,up_cty_vl,funcomp,scons.
Lemma equivalent_lift b ζ ξ : equivalent ζ ξ -> equivalent (lift_slot b ζ) (lift_slot b ξ).
Proof.
 intros (HV & HC & HX). destruct b;unfold equivalent,lift_slot;cbn;repeat split;intros [|i];unfold_sub_lifts;cbn;congruence.
Qed.
Lemma type_term_commute b ζ : equivalent (lift_slot b (lift_slot term ζ)) (lift_slot term (lift_slot b ζ)).
Proof.
 destruct b;[apply equivalent_refl| |];unfold equivalent,lift_slot;cbn;repeat split;intros [|i];unfold_sub_lifts;cbn;
 try reflexivity; rewrite !renRen_vty || rewrite !renRen_cty || rewrite !renRen_vl;
 first [apply extRen_vty|apply extRen_cty|apply extRen_vl];reflexivity.
Qed.
Fixpoint terms_under n ζ := match n with 0=>ζ|S n=>lift_slot term (terms_under n ζ) end.
Fixpoint types_under bs ζ := match bs with
 | []=>ζ |term::bs => types_under bs ζ | b::bs => types_under bs (lift_slot b ζ) end.
Lemma terms_respect n ζ ξ : equivalent ζ ξ -> equivalent (terms_under n ζ) (terms_under n ξ).
Proof. induction n;cbn [terms_under];auto using equivalent_lift. Qed.
Lemma types_respect bs ζ ξ : equivalent ζ ξ -> equivalent (types_under bs ζ) (types_under bs ξ).
Proof. revert ζ ξ;induction bs as [|[] bs IH];cbn [types_under];intros;auto using equivalent_lift. Qed.
Lemma types_term bs ζ : equivalent (types_under bs (lift_slot term ζ)) (lift_slot term (types_under bs ζ)).
Proof.
 revert ζ;induction bs as [|[] bs IH];intros;cbn [types_under]; [apply equivalent_refl|apply IH| |].
 all: eapply equivalent_trans;[apply types_respect,type_term_commute|apply IH].
Qed.
Lemma terms_succ n ζ : terms_under n (lift_slot term ζ) = lift_slot term (terms_under n ζ).
Proof. induction n;[reflexivity|cbn;now rewrite IHn]. Qed.
Lemma order_lifts bs ζ : equivalent (lift_path bs ζ) (terms_under (term_depth bs) (types_under bs ζ)).
Proof.
 revert ζ;induction bs as [|[] bs IH];intros;cbn [lift_path terms_under term_depth types_under];
 [apply equivalent_refl| |apply IH|apply IH].
 eapply equivalent_trans;[apply IH|]. rewrite -terms_succ. apply terms_respect,types_term.
Qed.
Lemma atArg_sub ζ m : comp (lift_slot term ζ) (atArg m)=atArg(comp ζ m).
Proof.
 unfold atArg,comp,lift_slot;cbn [tv tc val subst_cm subst_vl]. f_equal.
 rewrite renSubst_cm substRen_cm. apply ext_cm;intro i;unfold_sub_lifts;cbn;asimpl;reflexivity.
Qed.
Lemma atV_sub ζ m : comp (lift_slot valtype ζ) (atV m)=atV(comp ζ m).
Proof.
 unfold atV,comp,lift_slot;cbn [tv tc val subst_cm subst_vty]. f_equal.
 rewrite renSubst_cm substRen_cm. apply ext_cm;intro i;unfold_sub_lifts;cbn;asimpl;reflexivity.
Qed.
Lemma atC_sub ζ m : comp (lift_slot comptype ζ) (atC m)=atC(comp ζ m).
Proof.
 unfold atC,comp,lift_slot;cbn [tv tc val subst_cm subst_cty]. f_equal.
 rewrite renSubst_cm substRen_cm. apply ext_cm;intro i;unfold_sub_lifts;cbn;asimpl;reflexivity.
Qed.
Lemma args_sub Γ ζ m : comp (terms_under (length Γ) ζ) (apply_args Γ m) = apply_args Γ (comp ζ m).
Proof.
 induction Γ;[reflexivity|]. cbn [terms_under length apply_args]. rewrite atArg_sub IHΓ;reflexivity.
Qed.
Lemma reopen_types_sub bs ζ m : comp (types_under bs ζ) (type_open bs m)=type_open bs (comp ζ m).
Proof.
 revert ζ m. induction bs as [|[] bs IH];intros;cbn [types_under type_open];[reflexivity|apply IH| |];
 rewrite IH; [now rewrite atV_sub|now rewrite atC_sub].
Qed.
Lemma open_term_sub bs Γ ζ m : term_depth bs=length Γ ->
 comp (lift_path bs ζ) (open_term bs Γ m)=open_term bs Γ (comp ζ m).
Proof.
 intro H. rewrite (equivalent_comp _ _ _ (order_lifts bs ζ)) H. unfold open_term.
 now rewrite args_sub reopen_types_sub.
Qed.
Print Assumptions open_term_sub.
