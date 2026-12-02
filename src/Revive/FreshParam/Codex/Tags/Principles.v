From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic OblTests FPLSubst Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Sound.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Tags Require Export Site Language.
Import ListNotations.
Local Abbreviation H := finite_heaps.

Definition uniform_v G (V : bool -> vl) A := forall l r e w γ δ, lawful H e -> bindings H G e w γ δ ->
 value H A e w (vv H (left H e) γ (V l)) (vv H (right H e) δ (V r)).
Definition uniform_c G (M : bool -> cm) B := forall l r e w γ δ, lawful H e -> bindings H G e w γ δ ->
 comp H B e w (cc H (left H e) γ (M l)) (cc H (right H e) δ (M r)).
Lemma inputs G V A l r e w γ δ : uniform_v G V A -> lawful H e -> bindings H G e w γ δ ->
 domains H e w A (vv H (left H e) γ (V l)) (vv H (right H e) δ (V r)).
Proof. intros F HE HG. split;[apply (F l l (diagonal H (left H e)));[apply lawful_diag|eapply diagonal_l,HG]|split;[apply (F r r (diagonal H (right H e)));[apply lawful_diag|eapply diagonal_r,HG]|apply (F l r e);assumption]]. Qed.
Lemma outputs G M B l r e w γ δ : uniform_c G M B -> lawful H e -> bindings H G e w γ δ ->
 complete H e w B (cc H (left H e) γ (M l)) (cc H (right H e) δ (M r)).
Proof. intros F HE HG. split;[apply (F l l (diagonal H (left H e)));[apply lawful_diag|eapply diagonal_l,HG]|split;[apply (F r r (diagonal H (right H e)));[apply lawful_diag|eapply diagonal_r,HG]|apply (F l r e);assumption]]. Qed.
Lemma left_env G e w γ δ : bindings H G e w γ δ -> programs (model H) (left H e) w G γ γ.
Proof. intros T i A K;exact (proj1 (T i A K)). Qed.
Lemma source_leaf G M N B : G ⊢PLc M:B -> G ⊢PLc N:B -> G ⨾ [] ⨾ [] ⊩ PEqC B M N -> uniform_c G (pick M N) B.
Proof.
 intros TM TN D l r e w γ δ HE HG.
 pose proof (open_computations H allocate _ _ _ _ TN D (left H e) w γ γ (left_env _ _ _ _ _ HG)) as E.
 pose proof (proj2 (SourceFundamental.fundamental H allocate) _ _ _ _ TM e w γ δ HE HG) as RM.
 pose proof (proj2 (SourceFundamental.fundamental H allocate) _ _ _ _ TN e w γ δ HE HG) as RN.
 destruct l,r;cbn [pick];[exact RM| | |exact RN].
 - eapply (proj1 (proj2 (interpretation_saturated H) B e HE w));eassumption.
 - eapply (proj1 (proj2 (interpretation_saturated H) B e HE w)); [apply (proj1 (comp_per H B (left H e) w)),E|exact RM].
Qed.
Lemma scoped_c G M B : [] ∣ G ⊢FPLc M:B -> forall a γ w, bounded (store H w) G γ -> sc H w (cc H a γ M).
Proof.
 intros T a γ w K. unfold cc. eapply (proj2 fpl_support).
 - exact (proj2 instrument_typed _ _ _ _ T).
 - cbn;lia.
 - apply bounded_map,K.
Qed.
Lemma scoped_v G v A : [] ∣ G ⊢FPLv v:A -> forall a γ w, bounded (store H w) G γ -> sv H w (vv H a γ v).
Proof.
 intros T a γ w K. eapply (proj1 fpl_support).
 - exact (proj1 instrument_typed _ _ _ _ T).
 - cbn;lia.
 - apply bounded_map,K.
Qed.

From Revive.FreshParam.Codex.Tags Require Import Effects.
Lemma new_tests (R : property H cm) (w : world H) A B m n :
 (forall u, @next stages w u -> forall i, i<snd u -> R u (vsubst1 m (VName i)) (vsubst1 n (VName i))) ->
 proceeds w (New A m) (New B n) R.
Proof.
 intros HR [r h] E s t Hs Ht K. pose (u:=(r,S h)).
 assert (F : @next stages (r,h) u) by (change (r<=r /\ h<=S h);lia).
 pose proof (K _ F _ _ (HR u (follow _ _ _ E F) h ltac:(unfold u;cbn;lia))) as HC.
 unfold passes in *. cbn [finite_heaps store rank fst snd] in *.
 assert (HL : forall A, length (repeat TBool h ++ [A]) = length (store H u)).
 { intro;change (length (repeat TBool h ++ [A0]) = length (repeat TBool (S h))); rewrite length_app,!repeat_length;cbn;lia. }
 intros c Hc o. rewrite (after_silent _ _ _ _ (strict_step s (proj1 Hs) _ _ _ _ (S_New _ A m)) ltac:(rewrite strict_cost by apply Hs;reflexivity)),
   (after_silent _ _ _ _ (strict_step t (proj1 Ht) _ _ _ _ (S_New _ B n)) ltac:(rewrite strict_cost by apply Ht;reflexivity)),repeat_length.
 rewrite (same_size r _ _ _ (HL A) c Hc o),(HC c Hc o),(same_size r _ _ _ (HL B) c Hc o);reflexivity.
Qed.
Lemma name_domain e w A i : i<snd w -> domains H e w (TCase A) (VName i) (VName i).
Proof.
 intro Hi. split; [|split]. all: split;[apply live,Hi|split;[apply live,Hi|exists i;auto]].
Qed.
Lemma new_body a γ m i : vsubst1 (subst_cm (up_vl_vty (tv H a)) (up_vl_cty (tc H a)) (up_vl_vl γ) (trc m)) (VName i) =
 cc H a (scons (VName i) γ) m.
Proof. unfold cc;rewrite sub_vl1;reflexivity. Qed.
Lemma new_related G A M B : family_c (TCase A::G) M B -> uniform_c (TCase A::G) M B ->
 uniform_c G (fun b=>New A (M b)) B.
Proof.
 intros HT HM l r e w γ δ HE HG. cbn beta.
 assert (SL : sc H w (cc H (left H e) γ (New A (M l)))) by
   (eapply scoped_c;[eapply (proj2 typed _ _ _ (new_f _ _ _ _ HT) l)|eapply bound_left,HG]).
 assert (SR : sc H w (cc H (right H e) δ (New A (M r)))) by
   (eapply scoped_c;[eapply (proj2 typed _ _ _ (new_f _ _ _ _ HT) r)|eapply bound_right,HG]).
 assert (SC : forall u, next w u -> forall i, i<snd u -> complete H e u B
   (cc H (left H e) (scons (VName i) γ) (M l)) (cc H (right H e) (scons (VName i) δ) (M r))).
 { intros u F i Hi;eapply outputs;[exact HM|exact HE|]. apply bounds_push;[apply name_domain,Hi|eapply bindings_future;eassumption]. }
 unshelve refine (proj2 (proj2 (result_at (comp_object H (left H e) B) (comp_object H (right H e) B)
  (SourceTypes.comp H B e) w _ _ (span_c H e B HE) SL SR _ _ _))).
 all: apply new_tests;intros u F i Hi;rewrite !new_body.
 - exact (proj1 (SC u F i Hi)).
 - exact (proj1 (proj2 (SC u F i Hi))).
 - exact (proj2 (proj2 (SC u F i Hi))).
Qed.

Lemma case_shape v n : case_code v=Some n -> v=VName n.
Proof. destruct v; cbn;intros E;congruence. Qed.
Lemma package_shape v n : package_code v=Some n -> exists p, v=VInj (VName n) p.
Proof. destruct v;cbn;try discriminate;intro E;apply case_shape in E;subst;eauto. Qed.
Lemma compile_test a γ s p m n : cc H a γ (if_tag s p m n) =
 if_tag (vv H a γ s) (vv H a γ p) (cc H a γ m) (cc H a γ n).
Proof.
 unfold cc,vv,if_tag. cbn [trc subst_cm]. rewrite (proj2 Translation.trt_ren), renSubst_cm,substRen_cm.
 f_equal;apply ext_cm;reflexivity.
Qed.
Lemma test_steps L i j x m n :
 step L (if_tag (VName i) (VInj (VName j) x) m n) L (branch_by i j m n).
Proof. unfold if_tag,branch_by;destruct (Nat.eq_dec i j) as [->|D]; [|apply S_NoMatch,D].
 rewrite <-(Simulation.drop_shift m x) at 2. constructor. Qed.
Lemma tag_tests (R : property H cm) (w : world H) i j x y m n p q :
 (forall u, @next stages w u -> R u (branch_by i j m n) (branch_by i j p q)) ->
 proceeds w (if_tag (VName i) (VInj (VName j) x) m n) (if_tag (VName i) (VInj (VName j) y) p q) R.
Proof.
 intros HR [r h] E s t Hs Ht K. unfold passes;cbn [finite_heaps rank store fst snd].
 destruct r as [|r];[apply zero|]. eapply guard.
 - apply strict_step;[apply Hs|apply test_steps].
 - apply strict_step;[apply Ht|apply test_steps].
 - rewrite strict_cost by apply Hs;reflexivity.
 - rewrite strict_cost by apply Ht;reflexivity.
 - assert (F : @next stages (S r,h) (r,h)) by (change (r<=S r /\ h<=h);lia).
   exact (K _ F _ _ (HR (r,h) (follow _ _ _ E F))).
Qed.
Lemma test_related G A s p m n B : family_v G s (TCase A) -> family_v G p TOSum ->
 family_c G m B -> family_c G n B -> uniform_v G s (TCase A) -> uniform_v G p TOSum ->
 uniform_c G m B -> uniform_c G n B -> uniform_c G (fun b=>if_tag (s b) (p b) (m b) (n b)) B.
Proof.
 intros Ts Tp Tm Tn Rs Rp Rm Rn l r e w γ δ HE HG.
 assert (T:=test_f _ _ _ _ _ _ _ Ts Tp Tm Tn).
 pose proof (scoped_c _ _ _ (proj2 typed _ _ _ T l) (left H e) _ _ (bound_left H _ _ _ _ _ HG)) as Sl.
 pose proof (scoped_c _ _ _ (proj2 typed _ _ _ T r) (right H e) _ _ (bound_right H _ _ _ _ _ HG)) as Sr.
 cbn beta in *. rewrite !compile_test in *.
 destruct (Rs l r e w γ δ HE HG) as [_ [_ (i & H1 & H2)]].
 apply case_shape in H1,H2. rewrite H1,H2 in *.
 destruct (Rp l r e w γ δ HE HG) as [_ [_ (j & H3 & H4)]].
 destruct (package_shape _ _ H3) as (x & E1);destruct (package_shape _ _ H4) as (y & E2);rewrite E1,E2 in *.
 unshelve refine (proj2 (proj2 (result_at (comp_object H (left H e) B) (comp_object H (right H e) B)
  (SourceTypes.comp H B e) w _ _ (span_c H e B HE) Sl Sr _ _ _))).
 all: apply tag_tests;intros u F;unfold branch_by;destruct (PeanoNat.Nat.eq_dec i j);
   pose proof (bindings_future H _ _ _ _ _ _ HE F HG) as HU.
 all: first [exact (proj1 (outputs _ _ _ l r e u γ δ Rm HE HU))
 |exact (proj1 (outputs _ _ _ l r e u γ δ Rn HE HU))
 |exact (proj1 (proj2 (outputs _ _ _ l r e u γ δ Rm HE HU)))
 |exact (proj1 (proj2 (outputs _ _ _ l r e u γ δ Rn HE HU)))
 |exact (Rm l r e u γ δ HE HU)|exact (Rn l r e u γ δ HE HU)].
Qed.

Definition select_types a c t := Assignment H (fun i=>vobj H t (a i)) (fun i=>cobj H t (c i)).
Definition select_env a c e := Env H (select_types a c (left H e)) (select_types a c (right H e))
 (fun i=>vr H e (a i)) (fun i=>cr H e (c i)).
Lemma selection a c e : rmatch H a c e (select_env a c e).
Proof. split; [split|split;[split|split]];intros i w x y;reflexivity. Qed.
Lemma selected_law a c e : lawful H e -> lawful H (select_env a c e).
Proof. intros [Hv Hc]. split;intro i;[apply (Hv (a i))|apply (Hc (c i))]. Qed.
Lemma realized_sub a c t γ σ m :
 cc H t γ (subst_cm (fun i=>var_vty (a i)) (fun i=>var_cty (c i)) σ m) =
 cc H (select_types a c t) (fun i=>vv H t γ (σ i)) m.
Proof.
 unfold cc,vv. rewrite (proj2 Translation.trt_subst),substSubst_cm. apply ext_cm;reflexivity.
Qed.
Lemma substituted_family G D m B a c σ : uniform_c G m B ->
 (forall i A, nth_error G i=Some A -> uniform_v D (fun b=>σ b i) (ren_vty a c A)) ->
 uniform_c D (fun b=>subst_cm (fun i=>var_vty (a i)) (fun i=>var_cty (c i)) (σ b) (m b)) (ren_cty a c B).
Proof.
 intros M K l r e w γ δ HE HG. cbn beta;rewrite !realized_sub.
 pose proof (selection a c e) as R. apply (proj2 (ren_types H) _ _ _ _ _ R w),M;[apply selected_law,HE|].
 intros i A I. pose proof (inputs _ _ _ l r _ _ _ _ (K i A I) HE HG) as [HL [HR Hv]]. split;[|split].
 - apply (proj1 (ren_types H) _ _ _ _ _ (rdiag H _ _ _ _ (proj1 R)) w),HL.
 - apply (proj1 (ren_types H) _ _ _ _ _ (rdiag H _ _ _ _ (proj1 (proj2 R))) w),HR.
 - apply (proj1 (ren_types H) _ _ _ _ _ R w),Hv.
Qed.
