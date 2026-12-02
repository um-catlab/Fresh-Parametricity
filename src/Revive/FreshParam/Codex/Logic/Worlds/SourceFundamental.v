(* Every PL term has a meaning in the supported Kripke interpretation.
   In particular source functions can be applied at heterogeneous abstract
   objects represented by different target types, and every source fixpoint
   is justified by finite approximations. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import FPLSubst Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceTerms.
Import ListNotations.

Lemma named_app_support L m x : supported_c L m -> supported_v L x -> supported_c L (App m x).
Proof. intros H K f E; cbn; rewrite (H f E), (K f E); reflexivity. Qed.
Lemma typed_sub_tv L m A : supported_c L m -> supported_c L (TAppV m A).
Proof. intros H f E; cbn; rewrite H; auto. Qed.
Lemma typed_sub_tc L m A : supported_c L m -> supported_c L (TAppC m A).
Proof. intros H f E; cbn; rewrite H; auto. Qed.

Section fundamental.
Context (S : site) (HA : allocatable S).
Lemma val_force e w B v x : domains S e w (TU B) v x ->
 exists m n, v=VThunk m /\ x=VThunk n /\ complete S e w B m n.
Proof.
 intros [[_ [_ (m1 & m2 & E1 & E2 & Hm)]] [[_ [_ (n1 & n2 & F1 & F2 & Hn)]] [_ [_ (m & n & E & F & HR)]]]].
 rewrite E in E1,E2; rewrite F in F1,F2. injection E1 as <-; injection E2 as <-; injection F1 as <-; injection F2 as <-.
 exists m,n. exact (conj E (conj F (conj Hm (conj Hn HR)))).
Qed.
Lemma return_thunk e w B m n : complete S e w B m n -> domains S e w (TU B) (VThunk m) (VThunk n).
Proof.
 intros [HP [HQ HR]]. split; [|split]; split.
 all: try solve [apply support_thunk; eapply comp_support; first [exact HP|exact HQ|exact HR]].
 all: split; [apply support_thunk; eapply comp_support; first [exact HQ|exact HP|exact HR]|].
 all: do 2 eexists; split; [reflexivity|split;[reflexivity|]]; assumption.
Qed.
Lemma val_prod e w A B v x : domains S e w (TProd A B) v x ->
 exists a b p q, v=VPair a b /\ x=VPair p q /\ domains S e w A a p /\ domains S e w B b q.
Proof.
 intros [[_ [_ (a1 & b1 & a2 & b2 & E1 & E2 & HP & HQ)]]
         [[_ [_ (p1 & q1 & p2 & q2 & F1 & F2 & HP' & HQ')]]
          [_ [_ (a & b & p & q & E & F & HR & HR')]]]].
 rewrite E in E1,E2; rewrite F in F1,F2. injection E1 as <- <-; injection E2 as <- <-; injection F1 as <- <-; injection F2 as <- <-.
 exists a,b,p,q; repeat split; assumption || reflexivity.
Qed.
Lemma bool_beta a γ V M N (b:bool) : vv S a γ V = (if b then VTru else VFls) ->
 silent (cc S a γ (RecB V M N)) (if b then cc S a γ M else cc S a γ N).
Proof.
 destruct b; intros H; apply silent_once; [intro L|reflexivity|intro L|reflexivity];
    unfold vv in H; unfold cc; cbn [trc subst_cm]; rewrite H; constructor.
Qed.

Ltac forall_support := eapply source_support_c;
 [first [eassumption|econstructor; eassumption]|first [eapply bound_left; eassumption|eapply bound_right; eassumption]].
Ltac pair_support := eapply source_support_v;
 [first [eassumption|econstructor; eassumption]|first [eapply bound_left; eassumption|eapply bound_right; eassumption]].

Theorem fundamental :
 (forall Σ Γ V A, PL ∣ Σ ∣ Γ ⊢v V : A -> good_v S Γ V A) /\
 (forall Σ Γ M B, PL ∣ Σ ∣ Γ ⊢c M : B -> good_c S Γ M B).
Proof.
 apply typed_ind; intros; try discriminate; intros η w γ δ HE HG.
 - apply (HG n A ltac:(assumption)).
 - split; [intros f E;reflexivity|split;[intros f E;reflexivity|left;auto]].
 - split; [intros f E;reflexivity|split;[intros f E;reflexivity|right;auto]].
 - split; [pair_support|split;[pair_support|]]. do 4 eexists. split;[reflexivity|split;[reflexivity|]]; split; [apply H|apply H0]; assumption.
 - split; [pair_support|split;[pair_support|]]. do 2 eexists; split; [reflexivity|split;[reflexivity|]]. apply H; assumption.
 - destruct (val_force _ _ _ _ _ (good_domains S _ _ _ _ _ _ _ H HE HG)) as (p & q & Hp & Hq & HB).
   eapply expand; [exact HE|forall_support|forall_support| | |exact HB].
   + change (silent (Force (vv S (left S η) γ V)) p). rewrite Hp; apply silent_force.
   + change (silent (Force (vv S (right S η) δ V)) q). rewrite Hq; apply silent_force.
 - assert (Sl : sc S w (cc S (left S η) γ (Lam A M))) by forall_support.
   assert (Sr : sc S w (cc S (right S η) δ (Lam A M))) by forall_support.
   split; [exact Sl|split;[exact Sr|]]. intros u E x y Hx Hy Hr.
   eapply expand; [exact HE| | |apply beta_lam|apply beta_lam|].
   + apply named_app_support; [eapply sc_next; eassumption|eapply value_support,Hx].
   + apply named_app_support; [eapply sc_next; eassumption|eapply value_support,Hy].
   + eapply good_complete; [exact H|exact HE|]. apply bounds_push; [exact (conj Hx (conj Hy Hr))|eapply bindings_future; eassumption].
 - destruct (good_domains S _ _ _ _ _ _ _ H0 HE HG) as [Hx [Hy Hr]].
   exact (proj2 (proj2 (H η w γ δ HE HG)) w (stay w) _ _ Hx Hy Hr).
 - assert (Sl : sc S w (cc S (left S η) γ (TLamV M))) by forall_support.
   assert (Sr : sc S w (cc S (right S η) δ (TLamV M))) by forall_support.
   split; [exact Sl|split;[exact Sr|]]. intros u E P Q R HS i j Hi Hj.
   eapply expand; [apply lawful_v; eassumption| | |apply beta_allv|apply beta_allv|].
   + apply supported_name; [eapply sc_next; eassumption|exact Hi].
   + apply supported_name; [eapply sc_next; eassumption|exact Hj].
   + eapply good_complete; [exact H|apply lawful_v; eassumption|].
     apply bounds_shift_v. eapply bindings_future; eassumption.
 - rewrite !special_v. apply (proj2 (vinst_sem S B A η w _ _)).
   destruct (good_complete S _ _ _ _ _ _ _ H HE HG) as [HL [HR HM]].
   apply (raw_to_fresh S HA B η); [exact HE|apply span_v,HE|exact HL|exact HR|exact HM].
 - assert (Sl : sc S w (cc S (left S η) γ (TLamC M))) by forall_support.
   assert (Sr : sc S w (cc S (right S η) δ (TLamC M))) by forall_support.
   split; [exact Sl|split;[exact Sr|]]. intros u E P Q R HS.
   eapply expand; [apply lawful_c; eassumption| | |apply beta_allc|apply beta_allc|].
   + apply typed_sub_tc; eapply sc_next; eassumption.
   + apply typed_sub_tc; eapply sc_next; eassumption.
   + eapply good_complete; [exact H|apply lawful_c; eassumption|].
     apply bounds_shift_c. eapply bindings_future; eassumption.
 - rewrite !special_c. apply (proj2 (cinst_sem S B B' η w _ _)).
   apply (proj2 (proj2 (H η w γ δ HE HG)) w (stay w) _ _ _ (span_c S η B' HE)).
 - pose proof (H η w γ δ HE HG) as [_ [_ HV]]. destruct HV as [[El Er]|[El Er]].
   + eapply expand; [exact HE|forall_support|forall_support|apply (bool_beta _ _ _ _ _ true),El|apply (bool_beta _ _ _ _ _ true),Er|].
     eapply good_complete; [exact H0|exact HE|exact HG].
   + eapply expand; [exact HE|forall_support|forall_support|apply (bool_beta _ _ _ _ _ false),El|apply (bool_beta _ _ _ _ _ false),Er|].
     eapply good_complete; [exact H1|exact HE|exact HG].
 - destruct (val_prod _ _ _ _ _ _ (good_domains S _ _ _ _ _ _ _ H HE HG)) as (a & b & c1 & d & El & Er & HA1 & HB1).
   eapply expand; [exact HE|forall_support|forall_support|apply beta_prod,El|apply beta_prod,Er|].
   eapply good_complete; [exact H0|exact HE|]. apply bounds_push; [exact HB1|]. apply bounds_push; assumption.
 - split; [forall_support|split;[forall_support|]]. intros u E. destruct (proj2 (proj2 (H η w γ δ HE HG))) as [[Hl Hr]|[Hl Hr]].
   all: change (compare (rank S u) (store S u) (Halt (vv S (left S η) γ V)) (store S u) (Halt (vv S (right S η) δ V))); rewrite Hl,Hr; apply compare_refl.
 - exact (proj2 (proj2 (triple_err S (comp_object S (left S η) B) (comp_object S (right S η) B) (comp S B η) w (local_type S η B w HE)))).
 - assert (HL : sc S w (cc S (left S η) γ (Fix B M))) by forall_support.
   assert (HR : sc S w (cc S (right S η) δ (Fix B M))) by forall_support.
   cut (complete S η w B (cc S (left S η) γ (Fix B M)) (cc S (right S η) δ (Fix B M))).
   { intros [_ [_ HK]]; exact HK. }
   change (triple S (comp_object S (left S η) B) (comp_object S (right S η) B) (comp S B η) w (cc S (left S η) γ (Fix B M)) (cc S (right S η) δ (Fix B M))).
   eapply fix_induction.
   + exact HL.
   + exact HR.
   + apply (proj2 (interpretation_future S)),future_law,HE.
   + apply local_type,HE.
   + intros u E p q Hpq. rewrite !beta_fix. eapply good_complete; [exact H|exact HE|].
     apply bounds_push; [apply return_thunk,Hpq|eapply bindings_future; eassumption].
Qed.
End fundamental.
Print Assumptions fundamental.
