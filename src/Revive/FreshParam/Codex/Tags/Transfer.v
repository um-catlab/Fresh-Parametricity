(* Uniform closure of PL equality under the CBPV constructors and native
   generation, injection and tag inspection. Distinct payloads may accompany
   a related pair of dynamic tags. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Translate OblTests.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Sound.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Tags Require Export Principles.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
Import ListNotations.

Local Abbreviation S := finite_heaps.
Definition project_v := proj1 typed.
Definition project_c := proj2 typed.
Ltac project_child :=
 match goal with
 | F : family_c _ ?m _ |- _ ∣ _ ∣ _ ⊢c ?m ?b : _ => exact (project_c _ _ _ F b)
 | F : family_v _ ?v _ |- _ ∣ _ ∣ _ ⊢v ?v ?b : _ => exact (project_v _ _ _ F b)
 end.
Ltac get_typed :=
 first [solve [eapply T_RecB; project_child]|solve [eapply T_RecProd;project_child]|solve [econstructor; first [project_child|exact I|reflexivity]]|solve [eauto 5 using project_v,project_c,T_Lam,T_Pair,T_Thunk,T_Force,T_TLamV,T_TLamC,
   T_RecB,T_RecProd,T_Halt,T_Err,T_Fix,T_Inj,I]|
  solve [eapply (proj1 typed);econstructor;eassumption]|
  solve [eapply (proj2 typed);econstructor;eassumption]].
Ltac get_scoped :=
 match goal with HG : bindings _ ?G _ _ _ _ |- _ => first [eapply (scoped_c G)|eapply (scoped_v G)] end;[get_typed|
    first [eapply bound_left;eassumption|eapply bound_right;eassumption]].
Lemma pointwise_c G B m n : uniform_c G m B -> (forall b, m b=n b) -> uniform_c G n B.
Proof. intros H E l r e w γ δ HE HG;rewrite <-(E l),<-(E r);apply H;assumption. Qed.
Theorem family_compatibility :
 (forall G v A, family_v G v A -> uniform_v G v A) /\
 (forall G m B, family_c G m B -> uniform_c G m B).
Proof.
 apply families.
 all: intros; try solve [eapply new_related; eassumption|eapply test_related; eassumption|eapply pointwise_c;eassumption|eapply substituted_family;eassumption|eapply source_leaf;eassumption].
 all: intros l r η w γ δ HE HG;cbn beta.
 - exact (proj2 (proj2 (HG i A ltac:(assumption)))).
 - split;[intros f E;reflexivity|split;[intros f E;reflexivity|left;auto]].
 - split;[intros f E;reflexivity|split;[intros f E;reflexivity|right;auto]].
 - split;[get_scoped|split;[get_scoped|]]. do 4 eexists;split;[reflexivity|split;[reflexivity|]];split;[apply H|apply H0];assumption.
 - split;[get_scoped|split;[get_scoped|]]. do 2 eexists;split;[reflexivity|split;[reflexivity|]]. apply H;assumption.
 - split;[get_scoped|split;[get_scoped|]]. exact (proj2 (proj2 (H l r η w γ δ HE HG))).
 - destruct (val_force S _ _ _ _ _ (inputs _ _ _ l r _ _ _ _ H HE HG)) as (p & q & Hp & Hq & HB).
   eapply expand; [exact HE|get_scoped|get_scoped| | |exact HB].
   + change (silent (Force (vv S (left S η) γ (v l))) p). rewrite Hp;apply silent_force.
   + change (silent (Force (vv S (right S η) δ (v r))) q). rewrite Hq;apply silent_force.
 - assert (Sl : sc S w (cc S (left S η) γ (Lam A (m l)))) by get_scoped.
   assert (Sr : sc S w (cc S (right S η) δ (Lam A (m r)))) by get_scoped.
   split; [exact Sl|split;[exact Sr|]]. intros u E x y Hx Hy Hr.
   eapply expand; [exact HE| | |apply beta_lam|apply beta_lam|].
   + apply named_app_support; [eapply sc_next; eassumption|eapply value_support,Hx].
   + apply named_app_support; [eapply sc_next; eassumption|eapply value_support,Hy].
   + eapply outputs; [exact H|exact HE|]. apply bounds_push; [exact (conj Hx (conj Hy Hr))|eapply bindings_future; eassumption].
 - destruct (inputs _ _ _ l r _ _ _ _ H0 HE HG) as [Hx [Hy Hr]].
   exact (proj2 (proj2 (H l r η w γ δ HE HG)) w (stay w) _ _ Hx Hy Hr).
 - assert (Sl : sc S w (cc S (left S η) γ (TLamV (m l)))) by get_scoped.
   assert (Sr : sc S w (cc S (right S η) δ (TLamV (m r)))) by get_scoped.
   split; [exact Sl|split;[exact Sr|]]. intros u E P Q R HS i j Hi Hj.
   eapply expand; [apply lawful_v;eassumption| | |apply beta_allv|apply beta_allv|].
   + apply supported_name; [eapply sc_next;eassumption|exact Hi].
   + apply supported_name; [eapply sc_next;eassumption|exact Hj].
   + eapply outputs; [exact H|apply lawful_v;eassumption|]. apply bounds_shift_v. eapply bindings_future;eassumption.
 - rewrite !special_v. apply (proj2 (vinst_sem S B A η w _ _)).
   destruct (outputs _ _ _ l r _ _ _ _ H HE HG) as [HL [HR HM]].
   apply (raw_to_fresh S allocate B η); [exact HE|apply span_v,HE|exact HL|exact HR|exact HM].
 - assert (Sl : sc S w (cc S (left S η) γ (TLamC (m l)))) by get_scoped.
   assert (Sr : sc S w (cc S (right S η) δ (TLamC (m r)))) by get_scoped.
   split; [exact Sl|split;[exact Sr|]]. intros u E P Q R HS.
   eapply expand; [apply lawful_c;eassumption| | |apply beta_allc|apply beta_allc|].
   + apply typed_sub_tc;eapply sc_next;eassumption.
   + apply typed_sub_tc;eapply sc_next;eassumption.
   + eapply outputs;[exact H|apply lawful_c;eassumption|]. apply bounds_shift_c. eapply bindings_future;eassumption.
 - rewrite !special_c;apply (proj2 (cinst_sem S B D η w _ _)).
   apply (proj2 (proj2 (H l r η w γ δ HE HG)) w (stay w) _ _ _ (span_c S η D HE)).
 - destruct (proj2 (proj2 (H l r η w γ δ HE HG))) as [[HL HR]|[HL HR]].
   + eapply expand; [exact HE|get_scoped|get_scoped|apply (bool_beta S _ _ _ _ _ true),HL|apply (bool_beta S _ _ _ _ _ true),HR|].
     eapply outputs; eassumption.
   + eapply expand; [exact HE|get_scoped|get_scoped|apply (bool_beta S _ _ _ _ _ false),HL|apply (bool_beta S _ _ _ _ _ false),HR|].
     eapply outputs; eassumption.
 - destruct (val_prod S _ _ _ _ _ _ (inputs _ _ _ l r _ _ _ _ H HE HG)) as (a & b & c & d & El & Er & HP & HQ).
   eapply expand;[exact HE|get_scoped|get_scoped|apply beta_prod,El|apply beta_prod,Er|].
   eapply outputs; [exact H0|exact HE|]. apply bounds_push; [exact HQ|]. apply bounds_push;assumption.
 - split;[get_scoped|split;[get_scoped|]]. intros u E.
   destruct (proj2 (proj2 (H l r η w γ δ HE HG))) as [[HL HR]|[HL HR]].
   all: change (compare (rank S u) (store S u) (Halt (vv S (left S η) γ (v l))) (store S u) (Halt (vv S (right S η) δ (v r))));
     rewrite HL,HR;apply compare_refl.
 - exact (proj2 (proj2 (triple_err S (comp_object S (left S η) B) (comp_object S (right S η) B) (comp S B η) w (local_type S η B w HE)))).
 - assert (HL : sc S w (cc S (left S η) γ (Fix B (m l)))) by get_scoped.
   assert (HR : sc S w (cc S (right S η) δ (Fix B (m r)))) by get_scoped.
   assert (HT : triple S (comp_object S (left S η) B) (comp_object S (right S η) B) (comp S B η)
     w (cc S (left S η) γ (Fix B (m l))) (cc S (right S η) δ (Fix B (m r)))).
   { eapply fix_induction; [exact HL|exact HR|apply (proj2 (interpretation_future S)),future_law,HE|apply local_type,HE|].
     intros u E p q Hpq. rewrite !beta_fix. eapply outputs; [exact H|exact HE|].
     apply bounds_push;[apply return_thunk,Hpq|eapply bindings_future;eassumption]. }
   exact (proj2 (proj2 HT)).
Qed.

Definition open_value (i:nat) : vobject S.
Proof. refine (VObj _ (var_vty i) (fun _ _ _=>False) _ _ _ _);firstorder. Defined.
Definition open_answer (i:nat) : cobject S.
Proof.
 refine (CObj _ (var_cty i) (fun w x y=>sc S w x /\ sc S w y) _ _ _ _ _).
 - intros w z x y E [HX HY];split;eapply sc_next;eassumption.
 - firstorder.
 - firstorder.
 - firstorder.
 - firstorder.
Defined.
Definition neutral := Assignment S open_value open_answer.
Lemma empty_bindings w : bindings S [] (diagonal S neutral) w var_vl var_vl.
Proof. intros [|i] A E;discriminate. Qed.
Lemma unchanged M : cc S neutral var_vl M = trc M.
Proof. change (subst_cm var_vty var_cty var_vl (trc M)=trc M);apply instId'_cm. Qed.
Theorem tag_observations F : family_c [] F TObs -> agree_observations [] (F true) [] (F false).
Proof.
 intros T o; rewrite (Instrumentation.whole_program _ _ (project_c _ _ _ T true) o),
 (Instrumentation.whole_program _ _ (project_c _ _ _ T false) o).
 apply depth_adequate. intro r.
 pose proof (proj2 family_compatibility _ _ _ T true false (diagonal S neutral) (r,0) var_vl var_vl
  (lawful_diag S _) (empty_bindings _)) as [_ [_ Hf]].
 specialize (Hf _ (@stay stages (r,0))). change (compare r [] (cc S neutral var_vl (F true)) [] (cc S neutral var_vl (F false))) in Hf.
 now rewrite !unchanged in Hf.
Qed.
Print Assumptions tag_observations.
