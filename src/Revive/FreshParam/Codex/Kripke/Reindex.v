(* Conditions for substitution on the object language, separate from HOL.
   Type environments must agree on representations as well as equality,
   since fresh application retains runtime type annotations. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
From Revive.FreshParam.Codex.Kripke Require Export Traversal.
Import ListNotations.

Section reindex.
Context {F : frame} (I : basis F).
Local Notation env := (environment I).
Local Notation equivalent := (@same F).
Local Notation car := (@carrier F).
Local Notation Mk := (Env I).
Local Notation ty := (types I).
Local Notation va := (vals I).
Local Notation lg := (logs I).

Record reindexing := Reindexing {
  matching : (nat -> vty) -> (nat -> cty) -> valuation I -> valuation I -> Prop;
  ident : forall η, matching var_vty var_cty η η;
  match_ext : forall a b a' b' l r, (forall i, a i = a' i) -> (forall i, b i = b' i) ->
                    matching a b l r -> matching a' b' l r;
  binder_V : forall a b l r P, matching a b l r ->
    matching (up_vty_vty a) (up_vty_cty b) (add_value I P l) (add_value I P r);
  binder_C : forall a b l r P, matching a b l r ->
    matching (up_cty_vty a) (up_cty_cty b) (add_comp I P l) (add_comp I P r);
  object_eq : forall a b l r A x y w, matching a b l r ->
    (vequal I l (subst_vty a b A) x y w <-> vequal I r A x y w);
  object_adm : forall a b l r B B' (P Q : vl -> vl -> truth F), matching a b l r ->
    (forall x y w, P x y w <-> Q x y w) -> forall w,
      admissible I l (subst_cty a b B) (subst_cty a b B') P w <-> admissible I r B B' Q w;
  subst_program : forall a b σ l r γ γ' V, matching a b l r ->
    (forall i, meaning I l γ (σ i) = γ' i) ->
    meaning I l γ (subst_vl a b σ V) = meaning I r γ' V;
  var_program : forall η γ i, meaning I η γ (var_vl i) = γ i;
  wk_program : forall η γ x V, meaning I η (scons x γ) (ren_vl id id shift V) = meaning I η γ V;
  wk_program_V : forall η γ P V, meaning I (add_value I P η) γ (ren_vl shift id id V) = meaning I η γ V;
  wk_program_C : forall η γ P V, meaning I (add_comp I P η) γ (ren_vl id shift id V) = meaning I η γ V
}.
Context (J : reindexing).
Definition aligned (a b : {t : lsk & car t}) :=
  exists k (x y : car k), a = existT _ k x /\ b = existT _ k y /\ equivalent k x y.
Definition raw_fit s (l r : env) := matching J (stv s) (stc s) (ty l) (ty r) /\
  (forall i, meaning I (ty l) (va l) (sx s i) = va r i).
Definition variable_fit s (l r : env) := raw_fit s l r /\
  forall i, exists j, sl s i = var_ltm j /\ aligned (lg l j) (lg r i).

Lemma raw_x s l r x : raw_fit s l r -> raw_fit (under_x s) (at_value I l x) (at_value I r x).
Proof.
  intros [HT Hγ]. split; cbn.
  - eapply match_ext; [intro; symmetry; apply rinstId'_vty|intro; symmetry; apply rinstId'_cty|exact HT].
  - intros [|i]; [exact (var_program J (ty l) (scons x (va l)) 0)|]. change (meaning I (ty l) (scons x (va l)) (ren_vl id id shift (sx s i)) = va r i).
    rewrite (wk_program J). apply Hγ.
Qed.
Lemma raw_l s l r t x y : raw_fit s l r -> raw_fit (under_l s) (at_logical I l t x) (at_logical I r t y).
Proof.
  intros [HT Hγ]. split; cbn.
  - eapply match_ext; [intro; symmetry; apply rinstId'_vty|intro; symmetry; apply rinstId'_cty|exact HT].
  - intros i. unfold up_ltm_vl,funcomp. rewrite rinstId'_vl. apply Hγ.
Qed.
Lemma raw_V s l r P : raw_fit s l r -> raw_fit (under_V s) (at_V I l P) (at_V I r P).
Proof.
  intros [HT Hγ]. split; [eapply binder_V,HT|]. intro i. cbn. unfold up_vty_vl,funcomp. rewrite (wk_program_V J). apply Hγ.
Qed.
Lemma raw_C s l r P : raw_fit s l r -> raw_fit (under_C s) (at_C I l P) (at_C I r P).
Proof.
  intros [HT Hγ]. split; [eapply binder_C,HT|]. intro i. cbn. unfold up_cty_vl,funcomp. rewrite (wk_program_C J). apply Hγ.
Qed.
Lemma variable_comparison : forall s l r, variable_fit s l r -> comparison I s l r.
Proof.
  cofix IH. intros s l r [Hraw Hδ]. destruct Hraw as [Ht Hv] eqn:Er. constructor.
  - intros i. destruct (Hδ i) as (j & -> & k & x & y & El & Er' & E).
    cbn [skof]. unfold kinds. rewrite El,Er'. reflexivity.
  - intros i t. destruct (Hδ i) as (j & -> & k & x & y & El & Er' & E).
    unfold eval; cbn [denote]. rewrite El,Er'. cbn. apply same_transport,E.
  - intro V. eapply subst_program; eassumption.
  - intros A x y w. eapply object_eq,Ht.
  - intros B B' P Q Eq w. eapply object_adm; eassumption.
  - intro x. apply IH. split; [apply raw_x;split;assumption|]. intros i. destruct (Hδ i) as (j & E & H).
    exists j. split; [unfold under_x; cbn; unfold up_vl_ltm,funcomp; rewrite E; reflexivity|exact H].
  - intros t x y Hxy. apply IH. split; [apply raw_l;split;assumption|]. intros [|i].
    + exists 0. split; [reflexivity|]. exists t,x,y; auto.
    + destruct (Hδ i) as (j & E & H). exists (S j). split; [cbn; unfold funcomp; rewrite E; reflexivity|exact H].
  - intro P. apply IH. split; [apply raw_V;split;assumption|]. intro i. destruct (Hδ i) as (j & E & H).
    exists j. split; [cbn; unfold up_vty_ltm,funcomp; rewrite E; reflexivity|exact H].
  - intro P. apply IH. split; [apply raw_C;split;assumption|]. intro i. destruct (Hδ i) as (j & E & H).
    exists j. split; [cbn; unfold up_cty_ltm,funcomp; rewrite E; reflexivity|exact H].
Qed.
Definition regular (δ : @logical_env F) := forall i, equivalent (projT1 (δ i)) (projT2 (δ i)) (projT2 (δ i)).
Lemma aligned_refl δ i : regular δ -> aligned (δ i) (δ i).
Proof. intros H. specialize (H i). destruct (δ i) as [k x]. exists k,x,x; auto. Qed.
Lemma instantiate_value e V η γ δ t : regular δ ->
  equivalent t (denote I η γ δ (instP_vl e V) t)
               (denote I η (scons (meaning I η γ V) γ) δ e t).
Proof.
  intro H. apply (substitution_semantics I e (Sub var_vty var_cty (scons V var_vl) var_ltm)
    (Mk η γ δ) (Mk η (scons (meaning I η γ V) γ) δ)).
  apply variable_comparison. split; [split; [apply ident|intros [|i]; [reflexivity|exact (var_program J η γ i)]]|].
  intro i. exists i. split; [reflexivity|apply aligned_refl,H].
Qed.

Theorem leibniz (E : extensional_basis I) Γ Δ A V W φ :
  A :: Γ ⨾ Δ ⊢ₗ φ : LProp -> forall η w γ δ, regular δ ->
  programs I η w Γ γ γ -> logicals I η w Δ δ δ ->
  forcing I η γ δ (PEq A V W) w ->
  (forcing I η γ δ (instP_vl φ V) w <-> forcing I η γ δ (instP_vl φ W) w).
Proof.
  intros H η w γ δ Hr HG HD HVW. unfold forcing.
  rewrite (instantiate_value φ V η γ δ KProp Hr w), (instantiate_value φ W η γ δ KProp Hr w).
  exact (leibniz_body I E _ _ _ _ H η w _ _ _ _ _ _ HG HD HVW).
Qed.
End reindex.
Print Assumptions leibniz.
