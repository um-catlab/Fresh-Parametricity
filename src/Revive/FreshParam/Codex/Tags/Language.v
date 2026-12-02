(* The tag-inspection calculus is FPL with its dynamic case replaced by the
   test that branches on the key and discards the payload. A Boolean-indexed
   expression records two fillings of the same context. The leaf is an
   arbitrary equation in the original PL logic. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic Translate OblTests.
From Revive.FreshParam.Codex.Tags Require Import Instrumentation.
From Revive.FreshParam.Codex.Bridge Require Import AlgebraAdequacy.
Import ListNotations.

Definition if_tag s p yes no := RecOSum s p (ren_cm id id shift yes) no.
Definition pick (m n : cm) (b : bool) := if b then m else n.
Inductive family_v : list vty -> (bool -> vl) -> vty -> Prop :=
| var_f G i A : nth_error G i=Some A -> family_v G (fun _=>var_vl i) A
| tru_f G : family_v G (fun _=>VTru) TBool
| fls_f G : family_v G (fun _=>VFls) TBool
| pair_f G v u A D : family_v G v A -> family_v G u D -> family_v G (fun b=>VPair (v b) (u b)) (TProd A D)
| thunk_f G m B : family_c G m B -> family_v G (fun b=>VThunk (m b)) (TU B)
| inj_f G s v A : family_v G s (TCase A) -> family_v G v A -> family_v G (fun b=>VInj (s b) (v b)) TOSum
with family_c : list vty -> (bool -> cm) -> cty -> Prop :=
| force_f G v B : family_v G v (TU B) -> family_c G (fun b=>Force (v b)) B
| lam_f G A m B : family_c (A::G) m B -> family_c G (fun b=>Lam A (m b)) (TArr A B)
| app_f G m v A B : family_c G m (TArr A B) -> family_v G v A -> family_c G (fun b=>App (m b) (v b)) B
| allv_f G m B : family_c (shiftV G) m B -> family_c G (fun b=>TLamV (m b)) (TAllV B)
| specv_f G m B A : family_c G m (TAllV B) -> family_c G (fun b=>TAppV (m b) A) (vinst B A)
| allc_f G m B : family_c (shiftC G) m B -> family_c G (fun b=>TLamC (m b)) (TAllC B)
| specc_f G m B D : family_c G m (TAllC B) -> family_c G (fun b=>TAppC (m b) D) (cinst B D)
| bool_f G v m n B : family_v G v TBool -> family_c G m B -> family_c G n B -> family_c G (fun b=>RecB (v b) (m b) (n b)) B
| prod_f G v m A A' B : family_v G v (TProd A A') -> family_c (A'::A::G) m B -> family_c G (fun b=>RecProd (v b) (m b)) B
| halt_f G v : family_v G v TBool -> family_c G (fun b=>Halt (v b)) TObs
| err_f G B : family_c G (fun _=>Err) B
| fix_f G m B : family_c (TU B :: G) m B -> family_c G (fun b=>Fix B (m b)) B
| new_f G A m B : family_c (TCase A :: G) m B -> family_c G (fun b=>New A (m b)) B
| test_f G s p A y n B : family_v G s (TCase A) -> family_v G p TOSum -> family_c G y B -> family_c G n B ->
  family_c G (fun b=>if_tag (s b) (p b) (y b) (n b)) B
| pointwise_f G B m n : family_c G m B -> (forall b, m b=n b) -> family_c G n B
| sub_f G D m B a c σ : family_c G m B ->
  (forall i A, nth_error G i=Some A -> family_v D (fun b=>σ b i) (ren_vty a c A)) ->
  family_c D (fun b=>subst_cm (fun i=>var_vty (a i)) (fun i=>var_cty (c i)) (σ b) (m b)) (ren_cty a c B)
| eq_f G M N B : G ⊢PLc M:B -> G ⊢PLc N:B -> G ⨾ [] ⨾ [] ⊩ PEqC B M N -> family_c G (pick M N) B.
Scheme v_ind_f := Induction for family_v Sort Prop with c_ind_f := Induction for family_c Sort Prop.
Combined Scheme families from v_ind_f,c_ind_f.
Theorem typed :
 (forall G v A, family_v G v A -> forall b, [] ∣ G ⊢FPLv v b : A) /\
 (forall G m B, family_c G m B -> forall b, [] ∣ G ⊢FPLc m b : B).
Proof.
 apply families;intros;try solve [econstructor; eauto; exact I].
 - unfold if_tag;eapply T_RecOSum; [reflexivity|eauto|eauto|apply typed_cwk;eauto|eauto].
 - rewrite <-e;auto.
 - rewrite rinstInst'_cty. eapply (proj2 (typed_subst FPL) [] G);[apply H|exact I|].
   intros i A K. pose proof (H0 i A K b) as Z. rewrite rinstInst'_vty in Z;exact Z.
 - destruct b;cbn [pick];apply (proj2 embed_typed);assumption.
Qed.
Theorem instrument_typed :
  (forall Σ Γ V A, FPL ∣ Σ ∣ Γ ⊢v V:A -> FPL ∣ map trV Σ ∣ map trV Γ ⊢v trv V:trV A) /\
  (forall Σ Γ M B, FPL ∣ Σ ∣ Γ ⊢c M:B -> FPL ∣ map trV Σ ∣ map trV Γ ⊢c trc M:trC B).
Proof.
 apply typed_ind; intros; cbn.
 all: try solve [econstructor; eauto; exact I].
 - constructor; rewrite nth_error_map,e;reflexivity.
 - econstructor; [reflexivity|rewrite nth_error_map,e0;reflexivity].
 - constructor;constructor; [exact I|]. rewrite <-!map_tr_shiftV. apply typed_cwk;assumption.
 - rewrite tr_vinst. constructor;[reflexivity|]. apply (T_App _ _ _ _ _ (TCase (trV A)));[|constructor;reflexivity].
   change (TArr (TCase (trV A)) (vinst (trC B) (trV A))) with (vinst (TArr (TCase (var_vty 0)) (trC B)) (trV A)).
   constructor;[exact I|apply typed_cwk;assumption].
 - constructor;rewrite <-!map_tr_shiftC;assumption.
 - rewrite tr_cinst;constructor;[exact I|assumption].
Qed.
