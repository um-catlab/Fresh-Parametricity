(* A framed substitution fixes the live interface, and every value that
   it imports from the trailing environment is fresh for those positions. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Bridge Require Import ContextPath PathAbstraction AdapterSubstitution OpenAdapters Reentry WrapperSubst.
Import ListNotations.

Definition framed_sub n ζ := neutral n ζ /\ forall i, n<=i ->
 exists x, val ζ i = ren_vl id id (Nat.add n) x.
Definition install ζv := Close var_vty var_cty (scons ζv var_vl).
Lemma install_framed v : framed_sub 0 (install v).
Proof.
 split;[repeat split;intros;try reflexivity;lia|]. intros i _. exists (val (install v) i).
 change (val (install v) i = ren_vl id id id (val (install v) i)). now rewrite rinstId'_vl.
Qed.
Lemma framed_under n ζ b : framed_sub n ζ -> framed_sub (slot_scope b n) (lift_slot b ζ).
Proof.
 intros [Hn HF]. split;[apply neutral_lift,Hn|]. destruct b;cbn [slot_scope].
 - intros [|i] Hi;[lia|]. destruct (HF i ltac:(lia)) as [x Hx]. exists x.
   change (ren_vl id id unscoped.shift (val ζ i) = ren_vl id id (Nat.add (S n)) x).
   rewrite Hx renRen_vl. apply extRen_vl;reflexivity.
 - intros i Hi. destruct (HF _ Hi) as [x Hx]. exists (ren_vl unscoped.shift id id x).
   change (ren_vl unscoped.shift id id (val ζ i) = ren_vl id id (Nat.add n) (ren_vl unscoped.shift id id x)).
   rewrite Hx !renRen_vl. apply extRen_vl;reflexivity.
 - intros i Hi. destruct (HF _ Hi) as [x Hx]. exists (ren_vl id unscoped.shift id x).
   change (ren_vl id unscoped.shift id (val ζ i) = ren_vl id id (Nat.add n) (ren_vl id unscoped.shift id x)).
   rewrite Hx !renRen_vl. apply extRen_vl;reflexivity.
Qed.
Lemma path_framed bs n ζ : framed_sub n ζ -> framed_sub (n + term_depth bs) (lift_path bs ζ).
Proof.
 revert n ζ;induction bs as [|[] bs IH];intros n ζ Hf;cbn [term_depth lift_path];[now rewrite Nat.add_0_r| | |].
 - replace (n+S (term_depth bs)) with (S n+term_depth bs) by lia. apply IH,(framed_under _ _ term),Hf.
 - apply IH,(framed_under _ _ valtype),Hf.
 - apply IH,(framed_under _ _ comptype),Hf.
Qed.

Lemma commutes_swap n k ζ M : k<n -> framed_sub n ζ ->
 comp (lift_slot term ζ) (ren_cm id id (swap0 k) M) = ren_cm id id (swap0 k) (comp ζ M).
Proof.
 intros Hk [[HT HV] HF]. unfold comp,lift_slot;cbn [tv tc val].
 rewrite renSubst_cm substRen_cm. apply ext_cm.
 - intros i. unfold funcomp. reflexivity.
 - intros i. unfold funcomp. reflexivity.
 - intros i. unfold funcomp,swap0. destruct (PeanoNat.Nat.eqb_spec i k) as [->|Hne].
   + cbn. rewrite (HV _ Hk). cbn. rewrite Nat.eqb_refl. reflexivity.
   + change (ren_vl id id unscoped.shift (val ζ i) =
       ren_vl id id (fun j => if Nat.eqb j k then 0 else S j) (val ζ i)).
     destruct (PeanoNat.Nat.lt_ge_cases i n) as [Hlt|Hge].
     * rewrite (HV _ Hlt). change (var_vl (S i) = var_vl (if Nat.eqb i k then 0 else S i)). destruct (PeanoNat.Nat.eqb_spec i k);congruence.
     * destruct (HF _ Hge) as [x ->]. rewrite !renRen_vl. apply extRen_vl;try reflexivity.
       intros j;unfold funcomp. destruct (PeanoNat.Nat.eqb_spec (n+j) k);[lia|reflexivity].
Qed.
Lemma variable_sub n k s d A M ζ : k<n -> framed_sub n ζ ->
 comp ζ (adapt_var s d k A M) = adapt_var s d k A (comp ζ M).
Proof.
 intros Hk Hf. destruct Hf as [[HT HV] HF]. unfold adapt_var.
 rewrite (proj1 adapter_sub A s d ζ _ _ HT).
 change (value ζ (var_vl k)) with (val ζ k). rewrite (HV _ Hk).
 rewrite (commutes_swap _ _ _ _ Hk (conj (conj HT HV) HF)). reflexivity.
Qed.
Lemma variables_sub n k Γ s d M ζ : k+length Γ<=n -> framed_sub n ζ ->
 comp ζ (adapt_vars s d k Γ M) = adapt_vars s d k Γ (comp ζ M).
Proof.
 revert k M. induction Γ as [|A Γ IH];intros k M Hlim Hf;[reflexivity|].
 cbn [adapt_vars]. cbn in Hlim. rewrite (IH (S k) _ ltac:(lia) Hf) (variable_sub n k s d A M ζ ltac:(lia) Hf). reflexivity.
Qed.
Lemma crossed_sub n Γ s d B M ζ : length Γ<=n -> framed_sub n ζ ->
 comp ζ (cross_program s d Γ B M) = cross_program s d Γ B (comp ζ M).
Proof.
 intros Hlen Hf. unfold cross_program. rewrite (variables_sub n 0 _ _ _ _ _ Hlen Hf).
 rewrite (proj2 adapter_sub B s d ζ _ (proj1 (proj1 Hf))). reflexivity.
Qed.
Print Assumptions crossed_sub.
