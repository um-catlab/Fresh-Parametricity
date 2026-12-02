(* Reindexing source type relations. A variable denotes its supported
   restriction; at composite types support is already intrinsic. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceClosure.

Section subst.
Context (S : site).
Local Abbreviation VV := (value S).
Local Abbreviation CC := (comp S).
Definition agree {X} (P Q : property S X) := forall w, equivalent (P w) (Q w).
Definition rside a b f g :=
 (forall i, agree (VV (var_vty (a i)) (diagonal S f)) (VV (var_vty i) (diagonal S g))) /\
 (forall i, agree (CC (var_cty (b i)) (diagonal S f)) (CC (var_cty i) (diagonal S g))).
Definition rmatch a b e f :=
 rside a b (left S e) (left S f) /\ rside a b (right S e) (right S f) /\
 (forall i, agree (VV (var_vty (a i)) e) (VV (var_vty i) f)) /\
 (forall i, agree (CC (var_cty (b i)) e) (CC (var_cty i) f)).
Lemma rdiag a b f g : rside a b f g -> rmatch a b (diagonal S f) (diagonal S g).
Proof. intros H; exact (conj H (conj H H)). Qed.
Lemma rside_v a b f g P : rside a b f g -> rside (up_ren a) b (add_v S P f) (add_v S P g).
Proof. intros [V C]; split; [intros [|i] w x y; [reflexivity|apply V]|exact C]. Qed.
Lemma rside_c a b f g P : rside a b f g -> rside a (up_ren b) (add_c S P f) (add_c S P g).
Proof. intros [V C]; split; [exact V|intros [|i] w x y; [reflexivity|apply C]]. Qed.
Lemma rmatch_v a b e f P Q R : rmatch a b e f -> rmatch (up_ren a) b (bind_v S P Q R e) (bind_v S P Q R f).
Proof. intros [Hl [Hr [Hv Hc]]]. split; [apply rside_v,Hl|split;[apply rside_v,Hr|]].
 split; [intros [|i] w x y; [reflexivity|apply Hv]|exact Hc]. Qed.
Lemma rmatch_c a b e f P Q R : rmatch a b e f -> rmatch a (up_ren b) (bind_c S P Q R e) (bind_c S P Q R f).
Proof. intros [Hl [Hr [Hv Hc]]]. split; [apply rside_c,Hl|split;[apply rside_c,Hr|]].
 split; [exact Hv|intros [|i] w x y; [reflexivity|apply Hc]]. Qed.
Lemma ren_types :
 (forall A a b e f, rmatch a b e f -> agree (VV (ren_vty a b A) e) (VV A f)) /\
 (forall B a b e f, rmatch a b e f -> agree (CC (ren_cty a b B) e) (CC B f)).
Proof.
  apply vty_cty_ind; intros until f; intros Hm w x y.
  1,7: apply Hm.
  all: cbn; unfold scoped; apply and_iff_compat_l, and_iff_compat_l; try reflexivity.
  - split; intros (p & q & p' & q' & -> & -> & HP & HQ); exists p,q,p',q'.
    all: split;[reflexivity|split;[reflexivity|]]; split; [apply (H _ _ _ _ Hm)|apply (H0 _ _ _ _ Hm)]; assumption.
  - split; intros (p & q & -> & -> & HR); exists p,q.
    all: split;[reflexivity|split;[reflexivity|]]; apply (H _ _ _ _ Hm); assumption.
  - split; intros F u E p q HP HQ HR; apply (H0 _ _ _ _ Hm); apply F; try assumption;
    first [apply (H _ _ _ _ (rdiag _ _ _ _ (proj1 Hm)))|apply (H _ _ _ _ (rdiag _ _ _ _ (proj1 (proj2 Hm))))|apply (H _ _ _ _ Hm)]; assumption.
  - split; intros F u E P Q R HS i j Hi Hj; apply (H _ _ _ _ (rmatch_v _ _ _ _ P Q R Hm));
      exact (F u E P Q R HS i j Hi Hj).
  - split; intros F u E P Q R HS; apply (H _ _ _ _ (rmatch_c _ _ _ _ P Q R Hm)); exact (F u E P Q R HS).
Qed.
Lemma drop_v e P Q R : rmatch shift id (bind_v S P Q R e) e.
Proof. split; [split|split; [split|split]]; intros i w x y; reflexivity. Qed.
Lemma drop_c e P Q R : rmatch id shift (bind_c S P Q R e) e.
Proof. split; [split|split; [split|split]]; intros i w x y; reflexivity. Qed.
Lemma drop_sidev a P : rside shift id (add_v S P a) a.
Proof. split; intros i w x y; reflexivity. Qed.
Lemma drop_sidec a P : rside id shift (add_c S P a) a.
Proof. split; intros i w x y; reflexivity. Qed.

Definition sside a b f g :=
 (forall i, agree (VV (a i) (diagonal S f)) (VV (var_vty i) (diagonal S g))) /\
 (forall i, agree (CC (b i) (diagonal S f)) (CC (var_cty i) (diagonal S g))).
Definition smatch a b e f :=
 sside a b (left S e) (left S f) /\ sside a b (right S e) (right S f) /\
 (forall i, agree (VV (a i) e) (VV (var_vty i) f)) /\
 (forall i, agree (CC (b i) e) (CC (var_cty i) f)).
Lemma sdiag a b f g : sside a b f g -> smatch a b (diagonal S f) (diagonal S g).
Proof. intros H; exact (conj H (conj H H)). Qed.
Lemma sside_v a b f g P : sside a b f g ->
 sside (up_vty_vty a) (up_vty_cty b) (add_v S P f) (add_v S P g).
Proof.
  intros [Hv Hc]; split; [intros [|i] w x y; [reflexivity|]|intros i w x y].
  - change (VV (ren_vty shift id (a i)) (diagonal S (add_v S P f)) w x y <-> VV (var_vty i) (diagonal S g) w x y).
    rewrite (proj1 ren_types _ _ _ _ _ (rdiag _ _ _ _ (drop_sidev f P)) w x y). apply Hv.
  - unfold up_vty_cty,funcomp. rewrite (proj2 ren_types _ _ _ _ _ (rdiag _ _ _ _ (drop_sidev f P)) w x y). apply Hc.
Qed.
Lemma sside_c a b f g P : sside a b f g ->
 sside (up_cty_vty a) (up_cty_cty b) (add_c S P f) (add_c S P g).
Proof.
  intros [Hv Hc]; split; [intros i w x y|intros [|i] w x y; [reflexivity|]].
  - unfold up_cty_vty,funcomp. rewrite (proj1 ren_types _ _ _ _ _ (rdiag _ _ _ _ (drop_sidec f P)) w x y). apply Hv.
  - change (CC (ren_cty id shift (b i)) (diagonal S (add_c S P f)) w x y <-> CC (var_cty i) (diagonal S g) w x y).
    rewrite (proj2 ren_types _ _ _ _ _ (rdiag _ _ _ _ (drop_sidec f P)) w x y). apply Hc.
Qed.
Lemma smatch_v a b e f P Q R : smatch a b e f ->
 smatch (up_vty_vty a) (up_vty_cty b) (bind_v S P Q R e) (bind_v S P Q R f).
Proof.
  intros [Hl [Hr [Hv Hc]]]. split; [apply sside_v,Hl|split;[apply sside_v,Hr|]].
  split; [intros [|i] w x y;[reflexivity|]|intros i w x y].
  - change (VV (ren_vty shift id (a i)) (bind_v S P Q R e) w x y <-> VV (var_vty i) f w x y).
    rewrite (proj1 ren_types _ _ _ _ _ (drop_v e P Q R) w x y). apply Hv.
  - unfold up_vty_cty,funcomp. rewrite (proj2 ren_types _ _ _ _ _ (drop_v e P Q R) w x y). apply Hc.
Qed.
Lemma smatch_c a b e f P Q R : smatch a b e f ->
 smatch (up_cty_vty a) (up_cty_cty b) (bind_c S P Q R e) (bind_c S P Q R f).
Proof.
  intros [Hl [Hr [Hv Hc]]]. split; [apply sside_c,Hl|split;[apply sside_c,Hr|]].
  split; [intros i w x y|intros [|i] w x y;[reflexivity|]].
  - unfold up_cty_vty,funcomp. rewrite (proj1 ren_types _ _ _ _ _ (drop_c e P Q R) w x y). apply Hv.
  - change (CC (ren_cty id shift (b i)) (bind_c S P Q R e) w x y <-> CC (var_cty i) f w x y).
    rewrite (proj2 ren_types _ _ _ _ _ (drop_c e P Q R) w x y). apply Hc.
Qed.
Lemma sub_types :
 (forall A a b e f, smatch a b e f -> agree (VV (subst_vty a b A) e) (VV A f)) /\
 (forall B a b e f, smatch a b e f -> agree (CC (subst_cty a b B) e) (CC B f)).
Proof.
  apply vty_cty_ind; intros until f; intros Hm w x y.
  1,7: apply Hm.
  all: cbn; unfold scoped; apply and_iff_compat_l, and_iff_compat_l; try reflexivity.
  - split; intros (p & q & p' & q' & -> & -> & HP & HQ); exists p,q,p',q'.
    all: split;[reflexivity|split;[reflexivity|]]; split; [apply (H _ _ _ _ Hm)|apply (H0 _ _ _ _ Hm)]; assumption.
  - split; intros (p & q & -> & -> & HR); exists p,q.
    all: split;[reflexivity|split;[reflexivity|]]; apply (H _ _ _ _ Hm); assumption.
  - split; intros F u E p q HP HQ HR; apply (H0 _ _ _ _ Hm); apply F; try assumption;
    first [apply (H _ _ _ _ (sdiag _ _ _ _ (proj1 Hm)))|apply (H _ _ _ _ (sdiag _ _ _ _ (proj1 (proj2 Hm))))|apply (H _ _ _ _ Hm)]; assumption.
  - split; intros F u E P Q R HS i j Hi Hj; apply (H _ _ _ _ (smatch_v _ _ _ _ P Q R Hm));
      exact (F u E P Q R HS i j Hi Hj).
  - split; intros F u E P Q R HS; apply (H _ _ _ _ (smatch_c _ _ _ _ P Q R Hm)); exact (F u E P Q R HS).
Qed.
Definition instantiate_v e A := bind_v S (value_object S (left S e) A) (value_object S (right S e) A) (VV A e) e.
Definition instantiate_c e B := bind_c S (comp_object S (left S e) B) (comp_object S (right S e) B) (CC B e) e.
Lemma span_v e A : lawful S e ->
 value_span S (value_object S (left S e) A) (value_object S (right S e) A) (VV A e).
Proof. intro H; split; [apply (proj1 (interpretation_future S)),future_law,H|exact (proj1 (interpretation_saturated S) A e H)]. Qed.
Lemma span_c e B : lawful S e ->
 comp_span S (comp_object S (left S e) B) (comp_object S (right S e) B) (CC B e).
Proof. intro H; split; [apply (proj2 (interpretation_future S)),future_law,H|].
 split; [exact (proj2 (interpretation_saturated S) B e H)|apply (proj2 (all_closure S B)),H]. Qed.
Lemma match_inst_v e A : smatch (scons A var_vty) var_cty e (instantiate_v e A).
Proof.
 split; [split|split; [split|split]]; first [intros [|i] w x y; try reflexivity|intros i w x y; reflexivity].
 all: split; [intro H; destruct (value_support S _ _ _ _ _ H) as [H1 H2]; exact (conj H1 (conj H2 H))|intros [_ [_ H]]; exact H].
Qed.
Lemma match_inst_c e B : smatch var_vty (scons B var_cty) e (instantiate_c e B).
Proof.
 split; [split|split; [split|split]]; first [intros [|i] w x y; try reflexivity|intros i w x y; reflexivity].
 all: split; [intro H; destruct (comp_support S _ _ _ _ _ H) as [H1 H2]; exact (conj H1 (conj H2 H))|intros [_ [_ H]]; exact H].
Qed.
Theorem vinst_sem B A e : agree (CC (vinst B A) e) (CC B (instantiate_v e A)).
Proof. apply (proj2 sub_types _ _ _ _ _ (match_inst_v _ _)). Qed.
Theorem cinst_sem B A e : agree (CC (cinst B A) e) (CC B (instantiate_c e A)).
Proof. apply (proj2 sub_types _ _ _ _ _ (match_inst_c _ _)). Qed.

Definition repr_side a b η ζ :=
 (forall i, vrepr (vobj S ζ i) = actual_v S η (a i)) /\
 (forall i, crepr (cobj S ζ i) = actual_c S η (b i)).
Lemma repr_sub a b η ζ : repr_side a b η ζ ->
 (forall A, actual_v S η (subst_vty a b A) = actual_v S ζ A) /\
 (forall B, actual_c S η (subst_cty a b B) = actual_c S ζ B).
Proof.
  intros [Hp Hq]. split; intro X.
  - unfold actual_v. rewrite (proj1 tr_subst),substSubst_vty. apply ext_vty; intro i; [symmetry;apply Hp|symmetry;apply Hq].
  - unfold actual_c. rewrite (proj2 tr_subst),substSubst_cty. apply ext_cty; intro i; [symmetry;apply Hp|symmetry;apply Hq].
Qed.
Definition substitute_assignment a b η := Assignment S
 (fun i=>value_object S η (a i)) (fun i=>comp_object S η (b i)).
Lemma substitute_repr a b η : repr_side a b η (substitute_assignment a b η).
Proof. split; reflexivity. Qed.
Lemma substitute_side a b η : sside a b η (substitute_assignment a b η).
Proof. split; intros i w x y; split; intro H.
 - destruct (value_support S _ _ _ _ _ H) as [H1 H2]; exact (conj H1 (conj H2 H)).
 - apply H.
 - destruct (comp_support S _ _ _ _ _ H) as [H1 H2]; exact (conj H1 (conj H2 H)).
 - apply H.
Qed.
End subst.
Print Assumptions vinst_sem.
Print Assumptions cinst_sem.
