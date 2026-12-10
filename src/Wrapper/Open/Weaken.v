(* Contextual equivalence in L_OSum is closed under well-typed substitution.
   A closed equivalence is weakened to any context Δ by hoisting. For a client C for Δ, let
   X̄ be the type binders on C's path from its root to its hole. C becomes the closed-hole
   client (λf. C[(force f) X̄]) (thunk ΛX̄. □), with f : U(∀X̄. B̲) at the far end of C's term
   context so C's own indices are unchanged. Filled with M, it is C[(force (thunk ΛX̄. M)) X̄]
   up to β-junk, and (force (thunk ΛX̄. M)) X̄ ≅ M one redex at a time (adequacy).
   An open equivalence Γ ⊢ M ≅ N is closed by λ's (congruence), weakened, applied to the
   substituted values (congruence), and β-reduced (one redex at a time, by adequacy). *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Import Adequacy.
Import ListNotations.

(* ---------- Currying a context ---------- *)

(* λΓ.M and Γ → B̲, binding the outermost variable of Γ first *)
Fixpoint lams (Γ : list vty) (M : cm) : cm :=
  match Γ with [] => M | A :: Γ => lams Γ (Lam A M) end.
Fixpoint arrs (Γ : list vty) (B : cty) : cty :=
  match Γ with [] => B | A :: Γ => arrs Γ (TArr A B) end.
(* M applied to vs, the value for the innermost variable last *)
Fixpoint apps (M : cm) (vs : list vl) : cm :=
  match vs with [] => M | v :: vs => App (apps M vs) v end.
Fixpoint scons_list (vs : list vl) (σ : nat -> vl) : nat -> vl :=
  match vs with [] => σ | v :: vs => scons v (scons_list vs σ) end.

Fixpoint curry_context (Γ : list vty) : cctx :=
  match Γ with [] => CHole | A :: Γ => ccomp (curry_context Γ) (CLam A CHole) end.
Fixpoint apps_context (vs : list vl) : cctx :=
  match vs with [] => CHole | v :: vs => CAppL (apps_context vs) v end.

Lemma curry_plug Γ M : cplug (curry_context Γ) M = lams Γ M.
Proof.
  revert M. induction Γ as [|A Γ IH]; intros M; [reflexivity |].
  cbn [curry_context lams]. rewrite (proj1 (plug_comp _ _)), IH. reflexivity.
Qed.

Lemma apps_plug vs M : cplug (apps_context vs) M = apps M vs.
Proof. induction vs as [|v vs IH]; cbn; congruence. Qed.

Lemma curry_typed Γ B :
  L_OSum ∣ Γ ⊢ B ⇝c curry_context Γ : [] ⊢ arrs Γ B.
Proof.
  revert B. induction Γ as [|A Γ IH]; intros B; [constructor |]. cbn [curry_context arrs].
  assert (HD : L_OSum ∣ A :: Γ ⊢ B ⇝c CLam A CHole : Γ ⊢ TArr A B) by (apply CT_Lam; [exact I | constructor]).
  exact (proj1 (comp_typed _ _ _ _ _ _ HD) _ _ _ (IH _)).
Qed.

Lemma apps_ctx_typed Δ Γ B vs : Forall2 (fun v A => L_OSum ∣ [] ∣ Δ ⊢v v : A) vs Γ ->
  L_OSum ∣ Δ ⊢ arrs Γ B ⇝c apps_context vs : Δ ⊢ B.
Proof.
  intros H. revert B. induction H as [|v A vs Γ Hv _ IH]; intros B; [constructor |].
  cbn [apps_context arrs]. econstructor; [apply IH | exact Hv].
Qed.

Lemma lams_typed ℓ Σ Γ Δ M B : Forall (okV ℓ) Γ ->
  ℓ ∣ Σ ∣ Γ ++ Δ ⊢c M : B -> ℓ ∣ Σ ∣ Δ ⊢c lams Γ M : arrs Γ B.
Proof.
  intros HG. revert M B. induction HG as [|A Γ HA _ IH]; intros M B HM; [exact HM |].
  cbn. apply IH. constructor; assumption.
Qed.

(* ---------- Typing under a longer context ---------- *)

Lemma frame_value ℓ Σ Γ Δ V A : ℓ ∣ Σ ∣ Γ ⊢v V : A -> ℓ ∣ Σ ∣ Γ ++ Δ ⊢v V : A.
Proof.
  intros H. pose proof (proj1 (typed_subst ℓ) _ _ _ _ H var_vty var_cty var_vl (Γ ++ Δ) (okS_id ℓ)) as T.
  rewrite map_subst_id, instId'_vl, subst_id_vty in T. apply T. intros i X E.
  rewrite subst_id_vty. apply T_Var. rewrite nth_error_app1; [assumption | apply nth_error_Some; congruence].
Qed.

Lemma frame_comp ℓ Σ Γ Δ M B : ℓ ∣ Σ ∣ Γ ⊢c M : B -> ℓ ∣ Σ ∣ Γ ++ Δ ⊢c M : B.
Proof.
  intros H. rewrite <- (instId'_cm M). eapply typed_csubst; [| exact H]. intros i X E.
  apply T_Var. rewrite nth_error_app1; [assumption | apply nth_error_Some; congruence].
Qed.

(* ---------- Type binders on the path to the hole ---------- *)

Inductive tbinder := BV | BC.

(* the type binders (ΛX, ΛX̲) from the root of a context to its hole, outermost first *)
Fixpoint cpath (C : cctx) : list tbinder :=
  match C with
  | CHole => []
  | CForce V | CAppR _ V | CRecB0 V _ _ | CRecProd0 V _ | CHalt V
  | CRecOSum0 V _ _ _ | CRecOSum1 _ V _ _ => vpath V
  | CLam _ K | CAppL K _ | CTAppV K _ | CTAppC K _ | CRecB1 _ K _ | CRecB2 _ _ K
  | CRecProd1 _ K | CFix _ K | CNew _ K | CRecOSum2 _ _ K _ | CRecOSum3 _ _ _ K => cpath K
  | CTLamV K => BV :: cpath K
  | CTLamC K => BC :: cpath K
  end
with vpath (V : vctx) : list tbinder :=
  match V with
  | VCPairL V _ | VCPairR _ V | VCInjL V _ | VCInjR _ V => vpath V
  | VCThunk K => cpath K
  end.

(* a type seen under the binders bs *)
Definition under (b : tbinder) (X : vty) : vty :=
  match b with BV => ren_vty shift id X | BC => ren_vty id shift X end.
Fixpoint frame_type (bs : list tbinder) (X : vty) : vty :=
  match bs with [] => X | b :: bs => frame_type bs (under b X) end.
Fixpoint frame_ctx (bs : list tbinder) (Γ : list vty) : list vty :=
  match bs with [] => Γ | BV :: bs => frame_ctx bs (shiftV Γ) | BC :: bs => frame_ctx bs (shiftC Γ) end.

Lemma frame_ctx_nil bs : frame_ctx bs [] = [].
Proof. induction bs as [|[] bs IH]; cbn; auto. Qed.

Lemma frame_ctx_one bs X : frame_ctx bs [X] = [frame_type bs X].
Proof. revert X. induction bs as [|[] bs IH]; intros X; cbn; auto. Qed.

(* a slot X at the far end of the outer context is seen at the hole under C's type binders *)
Lemma framed ℓ Γ B :
  (forall C Δ D, ℓ ∣ Γ ⊢ B ⇝c C : Δ ⊢ D -> forall X,
     ℓ ∣ Γ ++ [frame_type (cpath C) X] ⊢ B ⇝c C : Δ ++ [X] ⊢ D) /\
  (forall V Δ A, ℓ ∣ Γ ⊢ B ⇝v V : Δ ⊢ A -> forall X,
     ℓ ∣ Γ ++ [frame_type (vpath V) X] ⊢ B ⇝v V : Δ ++ [X] ⊢ A).
Proof.
  apply ctx_typed_ind; intros; cbn [cpath vpath frame_type under].
  all: repeat match goal with
    | H : _ ∣ _ ∣ _ ⊢c _ : _ |- _ => let T := fresh in pose proof (frame_comp _ _ _ [X] _ _ H) as T; clear H; revert T
    | H : _ ∣ _ ∣ _ ⊢v _ : _ |- _ => let T := fresh in pose proof (frame_value _ _ _ [X] _ _ H) as T; clear H; revert T
    end; intros; try solve [constructor | econstructor; first [eassumption | eauto]].
  - apply CT_TLamV. unfold shiftV in *. rewrite map_app. apply H.
  - apply CT_TLamC. unfold shiftC in *. rewrite map_app. apply H.
Qed.

(* ΛX̄. M : ∀X̄. B̲, and its reopening at the hole: M' X̄ *)
Fixpoint quantify (bs : list tbinder) (B : cty) : cty :=
  match bs with [] => B | BV :: bs => TAllV (quantify bs B) | BC :: bs => TAllC (quantify bs B) end.
Fixpoint type_context (bs : list tbinder) : cctx :=
  match bs with [] => CHole | BV :: bs => CTLamV (type_context bs) | BC :: bs => CTLamC (type_context bs) end.
Fixpoint type_close (bs : list tbinder) (M : cm) : cm :=
  match bs with [] => M | BV :: bs => TLamV (type_close bs M) | BC :: bs => TLamC (type_close bs M) end.
Definition atV (M : cm) : cm := TAppV (ren_cm shift id id M) (var_vty 0).
Definition atC (M : cm) : cm := TAppC (ren_cm id shift id M) (var_cty 0).
Fixpoint type_open (bs : list tbinder) (M : cm) : cm :=
  match bs with [] => M | BV :: bs => type_open bs (atV M) | BC :: bs => type_open bs (atC M) end.

Lemma type_context_plug bs M : cplug (type_context bs) M = type_close bs M.
Proof. induction bs as [|[] bs IH]; cbn; congruence. Qed.

Lemma type_context_typed bs B : L_OSum ∣ [] ⊢ B ⇝c type_context bs : [] ⊢ quantify bs B.
Proof. induction bs as [|[] bs IH]; cbn; constructor; exact IH. Qed.

Lemma type_close_typed bs M B : L_OSum ∣ [] ∣ [] ⊢c M : B -> L_OSum ∣ [] ∣ [] ⊢c type_close bs M : quantify bs B.
Proof.
  intros HM. rewrite <- type_context_plug. exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ (type_context_typed bs B)).
Qed.

Lemma atV_typed Γ M B : L_OSum ∣ [] ∣ Γ ⊢c M : TAllV B -> L_OSum ∣ [] ∣ shiftV Γ ⊢c atV M : B.
Proof.
  intros HM. rewrite <- (vinst_ren_up B). eapply T_TAppV; [exact I |].
  eapply (proj2 (typed_ren L_OSum) _ _ _ _ HM shift id id). intros i. apply nth_error_map.
Qed.

Lemma atC_typed Γ M B : L_OSum ∣ [] ∣ Γ ⊢c M : TAllC B -> L_OSum ∣ [] ∣ shiftC Γ ⊢c atC M : B.
Proof.
  intros HM. rewrite <- (cinst_ren_up B). eapply T_TAppC; [exact I |].
  eapply (proj2 (typed_ren L_OSum) _ _ _ _ HM id shift id). intros i. apply nth_error_map.
Qed.

Lemma type_open_typed bs : forall Γ M B, L_OSum ∣ [] ∣ Γ ⊢c M : quantify bs B ->
  L_OSum ∣ [] ∣ frame_ctx bs Γ ⊢c type_open bs M : B.
Proof.
  induction bs as [|[] bs IH]; intros Γ M B HM; cbn in *; [exact HM | |].
  - apply IH, atV_typed, HM.
  - apply IH, atC_typed, HM.
Qed.

Lemma type_open_ren bs ξ : forall M, ren_cm id id ξ (type_open bs M) = type_open bs (ren_cm id id ξ M).
Proof.
  induction bs as [|[] bs IH]; intros M; cbn; [reflexivity | |]; rewrite IH; f_equal;
    unfold atV, atC; cbn; f_equal; rewrite !renRen_cm; apply extRen_cm; reflexivity.
Qed.

Lemma type_open_closed Γ bs M B : L_OSum ∣ [] ∣ [] ⊢c M : quantify bs B ->
  L_OSum ∣ [] ∣ Γ ⊢c type_open bs M : B.
Proof.
  intros HM. pose proof (type_open_typed bs _ _ _ HM) as H. rewrite frame_ctx_nil in H.
  exact (frame_comp _ _ [] Γ _ _ H).
Qed.

(* the hole of the hoisted client: (force f) X̄, with f at the far end of Δ *)
Lemma reopen_typed bs Δ B :
  L_OSum ∣ [] ∣ Δ ++ [frame_type bs (TU (quantify bs B))] ⊢c type_open bs (Force (var_vl (length Δ))) : B.
Proof.
  assert (H0 : L_OSum ∣ [] ∣ [TU (quantify bs B)] ⊢c Force (var_vl 0) : quantify bs B) by (constructor; constructor; reflexivity).
  pose proof (type_open_typed bs _ _ _ H0) as H1. rewrite frame_ctx_one in H1.
  pose proof (proj2 (typed_ren L_OSum) _ _ _ _ H1 id id (fun x => length Δ + x) (Δ ++ [frame_type bs (TU (quantify bs B))])) as H2.
  rewrite type_open_ren, rinstId'_cty in H2.
  replace (ren_cm id id (fun x => length Δ + x) (Force (var_vl 0))) with (Force (var_vl (length Δ))) in H2
    by (cbn; now rewrite Nat.add_0_r).
  apply H2.
  intros x. rewrite nth_error_app2 by lia. replace (length Δ + x - length Δ) with x by lia.
  destruct x as [|[|x]]; cbn; [now rewrite rinstId'_vty | reflexivity | reflexivity].
Qed.

(* ---------- Substituting on the left of the relation ---------- *)

(* a substitution that is the identity on the environment may be applied to the left only *)
Lemma rel_subst_left E τv τc σ :
  (forall x, x < length E -> σ x = var_vl x) ->
  (forall b V W ι, vrel [] 0 [] E b V W ι -> exists b', vrel [] 0 [] E b' (subst_vl τv τc σ V) W ι) /\
  (forall n L R κ, crel [] 0 [] E n L R κ -> exists n', crel [] 0 [] E n' (subst_cm τv τc σ L) R κ).
Proof.
  intros Hσ.
  assert (HS : subst_env [] 0 (map (subst_md var_md var_mc) []) var_md var_mc σ var_vl zb E E).
  { split.
    - intros x ι Hx. rewrite Hσ by (apply nth_error_Some; congruence). rewrite subst_md_id. now constructor.
    - intros x Hx. rewrite Hσ by (apply nth_error_Some; congruence). now constructor. }
  split; intros.
  - pose proof (proj1 (rel_subst [] 0) _ _ _ _ _ _ H τv τc σ var_vty var_cty var_vl _ _ _ _ HS) as H'.
    rewrite instId'_vl, subst_md_id in H'. eauto.
  - pose proof (proj2 (rel_subst [] 0) _ _ _ _ _ _ H τv τc σ var_vty var_cty var_vl _ _ _ _ HS) as H'.
    rewrite instId'_cm, subst_mc_id in H'. eauto.
Qed.

(* ---------- Substituting the closure under a client ---------- *)

(* σ is the identity below k and sends k to a renaming of V *)
Definition hgood (V : vl) (k : nat) (σ : nat -> vl) : Prop :=
  (forall x, x < k -> σ x = var_vl x) /\ exists ξv ξc ξ, σ k = ren_vl ξv ξc ξ V.

Lemma hgood_vl V k σ : hgood V k σ -> hgood V (S k) (up_vl_vl σ).
Proof.
  intros [H1 (ξv & ξc & ξ & H2)]. split.
  - intros [|x] Hx; [reflexivity |]. unfold up_vl_vl, funcomp; cbn. rewrite H1 by lia. reflexivity.
  - unfold up_vl_vl, funcomp; cbn. rewrite H2, renRen_vl. eauto.
Qed.

Lemma hgood_vty V Δ σ : hgood V (length Δ) σ -> hgood V (length (shiftV Δ)) (up_vty_vl σ).
Proof.
  unfold shiftV. rewrite length_map. intros [H1 (ξv & ξc & ξ & H2)]. split.
  - intros x Hx. unfold up_vty_vl, funcomp. rewrite H1 by lia. reflexivity.
  - unfold up_vty_vl, funcomp. rewrite H2, renRen_vl. eauto.
Qed.

Lemma hgood_cty V Δ σ : hgood V (length Δ) σ -> hgood V (length (shiftC Δ)) (up_cty_vl σ).
Proof.
  unfold shiftC. rewrite length_map. intros [H1 (ξv & ξc & ξ & H2)]. split.
  - intros x Hx. unfold up_cty_vl, funcomp. rewrite H1 by lia. reflexivity.
  - unfold up_cty_vl, funcomp. rewrite H2, renRen_vl. eauto.
Qed.

Lemma length_envI Δ : length (envI Δ) = length Δ.
Proof. unfold envI. apply length_map. Qed.

Lemma sub_c V Δ N B τv τc σ : L_OSum ∣ [] ∣ Δ ⊢c N : B -> hgood V (length Δ) σ ->
  exists n, crel [] 0 [] (envI Δ) n (subst_cm τv τc σ N) N (imdC B).
Proof.
  intros HN [Hσ _]. destruct (proj2 (rel_refl L_OSum) _ _ _ _ HN eq_refl) as [n Hn].
  apply (proj2 (rel_subst_left (envI Δ) τv τc σ ltac:(rewrite length_envI; exact Hσ)) _ _ _ _ Hn).
Qed.

Lemma sub_v V Δ W A τv τc σ : L_OSum ∣ [] ∣ Δ ⊢v W : A -> hgood V (length Δ) σ ->
  exists b, vrel [] 0 [] (envI Δ) b (subst_vl τv τc σ W) W (imdV A).
Proof.
  intros HW [Hσ _]. pose proof (proj1 (rel_refl L_OSum) _ _ _ _ HW eq_refl) as Hn.
  apply (proj1 (rel_subst_left (envI Δ) τv τc σ ltac:(rewrite length_envI; exact Hσ)) _ _ _ _ Hn).
Qed.

(* a closed L is related to anything it is related to in the empty environment *)
Lemma rel_closed n L R κ E τv τc σ :
  crel [] 0 [] [] n L R κ -> exists n', crel [] 0 [] E n' (subst_cm τv τc σ L) R κ.
Proof.
  intros H. apply (rel_subst_left [] τv τc σ ltac:(cbn; lia)) in H as [n' H'].
  pose proof (proj2 (rel_subst [] 0) _ _ _ _ _ _ H' var_vty var_cty var_vl var_vty var_cty var_vl
                var_md var_mc zb E ltac:(split; intros [|x]; discriminate)) as H2.
  rewrite !instId'_cm, subst_mc_id in H2. eauto.
Qed.

(* ---------- Reopening a type-closed closure ---------- *)

Lemma unshiftV_ren A M : subst_cm (scons A var_vty) var_cty var_vl (ren_cm shift id id M) = M.
Proof. rewrite renSubst_cm. apply idSubst_cm; reflexivity. Qed.

Lemma unshiftC_ren B M : subst_cm var_vty (scons B var_cty) var_vl (ren_cm id shift id M) = M.
Proof. rewrite renSubst_cm. apply idSubst_cm; reflexivity. Qed.

(* type_open preserves the relation, for left terms under substitutions satisfying P *)
Lemma open_rel (P : (nat -> vl) -> Prop) bs : forall M R B,
  (forall τv τc σ, P σ -> exists n, crel [] 0 [] [] n (subst_cm τv τc σ M) R (imdC (quantify bs B))) ->
  forall τv τc σ, P σ -> exists n, crel [] 0 [] [] n (subst_cm τv τc σ (type_open bs M)) (type_open bs R) (imdC B).
Proof.
  induction bs as [|[] bs IH]; intros M R B H; cbn [type_open]; [exact H | |];
    apply IH; intros τv τc σ Hσ; unfold atV, atC; cbn [subst_cm].
  - destruct (H (funcomp τv shift) τc σ Hσ) as [n Hn]. cbn [quantify imdC modeC] in Hn.
    pose proof (proj2 (rel_ren [] 0) _ _ _ _ _ _ Hn shift id id [] ltac:(intros [|x] e Hx; discriminate)) as H1.
    destruct (rel_closed _ _ _ _ [] (scons (var_vty 0) var_vty) var_cty var_vl H1) as [n' H2].
    rewrite unshiftV_ren in H2. eexists. eapply R_TAppV'; [| symmetry; apply (minstV_ren_up _)].
    rewrite renSubst_cm. exact H2.
  - destruct (H τv (funcomp τc shift) σ Hσ) as [n Hn]. cbn [quantify imdC modeC] in Hn.
    pose proof (proj2 (rel_ren [] 0) _ _ _ _ _ _ Hn id shift id [] ltac:(intros [|x] e Hx; discriminate)) as H1.
    destruct (rel_closed _ _ _ _ [] var_vty (scons (var_cty 0) var_cty) var_vl H1) as [n' H2].
    rewrite unshiftC_ren in H2. eexists. eapply R_TAppC'; [| symmetry; apply (minstC_ren_up _)].
    rewrite renSubst_cm. exact H2.
Qed.

Lemma open_rel_closed bs M R B n : crel [] 0 [] [] n M R (imdC (quantify bs B)) ->
  exists n', crel [] 0 [] [] n' (type_open bs M) (type_open bs R) (imdC B).
Proof.
  intros H. rewrite <- (instId'_cm (type_open bs M)).
  apply (open_rel (fun _ => True)); [| exact I]. intros τv τc σ _. exact (rel_closed _ _ _ _ [] τv τc σ H).
Qed.

(* the reopened hole: (force f) X̄, with f any renaming of thunk Q, against (force (thunk Q)) X̄ *)
Lemma reopen_rel bs B Q k : L_OSum ∣ [] ∣ [] ⊢c Q : quantify bs B ->
  forall τv τc σ, (exists ξv ξc ξ, σ k = ren_vl ξv ξc ξ (VThunk Q)) ->
  exists n, crel [] 0 [] [] n (subst_cm τv τc σ (type_open bs (Force (var_vl k)))) (type_open bs (Force (VThunk Q))) (imdC B).
Proof.
  intros HQ. apply open_rel. intros τv τc σ (ξv & ξc & ξ & E). cbn [subst_cm subst_vl]. rewrite E. cbn [ren_vl].
  destruct (proj2 (rel_refl L_OSum) _ _ _ _ HQ eq_refl) as [n Hn].
  rewrite (rinstInst'_cm ξv ξc ξ Q).
  destruct (rel_closed _ _ _ _ [] (funcomp var_vty ξv) (funcomp var_cty ξc) (funcomp var_vl ξ) Hn) as [n' H'].
  eexists. constructor. econstructor. exact H'.
Qed.

(* (force (thunk ΛX̄. M)) X̄ ≅ M *)
Lemma type_inverse Γ bs M B : L_OSum ∣ [] ∣ [] ⊢c M : B ->
  ctx_equiv L_OSum Γ (type_open bs (type_close bs M)) M B.
Proof.
  intros HM. induction bs as [|b bs IH]; [apply ctx_equiv_refl, (frame_comp _ _ [] Γ), HM |].
  pose proof (type_close_typed bs M B HM) as HY. set (Y := type_close bs M) in *.
  assert (HL : L_OSum ∣ [] ∣ [] ⊢c type_close (b :: bs) M : quantify (b :: bs) B) by (apply type_close_typed, HM).
  eapply ctx_equiv_trans; [| exact IH].
  destruct (proj2 (rel_refl L_OSum) _ _ _ _ HY eq_refl) as [n Hn].
  assert (Hr : exists n', crel [] 0 [] [] n' (type_open (b :: bs) (type_close (b :: bs) M)) (type_open bs Y) (imdC B)).
  { destruct b; cbn [type_open type_close]; apply (open_rel_closed _ _ _ _ (S n)); unfold atV, atC; cbn [ren_cm].
    - eapply R_BTLamV'; [exact Hn |]. fold Y. unfold tsubstV. rewrite renSubst_cm. symmetry. apply idSubst_cm; intros [|x]; reflexivity.
    - eapply R_BTLamC'; [exact Hn |]. fold Y. unfold tsubstC. rewrite renSubst_cm. symmetry. apply idSubst_cm; intros [|x]; reflexivity. }
  destruct Hr as [n' Hr]. destruct (rel_closed _ _ _ _ (envI Γ) var_vty var_cty var_vl Hr) as [n'' H'].
  rewrite instId'_cm in H'. eapply adequacy; [apply type_open_closed, HL | apply type_open_closed, HY | exact H'].
Qed.

Lemma reopen_equiv Γ bs M B : L_OSum ∣ [] ∣ [] ⊢c M : B ->
  ctx_equiv L_OSum Γ (type_open bs (Force (VThunk (type_close bs M)))) M B.
Proof.
  intros HM. pose proof (type_close_typed bs M B HM) as HQ.
  eapply ctx_equiv_trans; [| apply type_inverse, HM].
  destruct (proj2 (rel_refl L_OSum) _ _ _ _ HQ eq_refl) as [n Hn].
  destruct (open_rel_closed bs _ _ B (S n) (R_BForce _ _ _ _ _ _ _ _ Hn)) as [n' Hr].
  destruct (rel_closed _ _ _ _ (envI Γ) var_vty var_cty var_vl Hr) as [n'' H'].
  rewrite instId'_cm in H'. eapply adequacy; [| apply type_open_closed, HQ | exact H'].
  apply type_open_closed. constructor. constructor. exact HQ.
Qed.

(* ---------- The hoisted client ---------- *)

Ltac hg := first [ assumption
                 | apply hgood_vl; hg | apply hgood_vty; hg | apply hgood_cty; hg ].

Ltac hoist_ih :=
  match goal with
  | IH : forall τv τc σ, hgood _ _ σ -> exists _, crel _ _ _ _ _ (subst_cm τv τc σ (cplug ?C _)) _ _
    |- context [subst_cm ?a ?b ?c (cplug ?C _)] =>
      let n := fresh "n" in let Hn := fresh "Hn" in
      destruct (IH a b c ltac:(hg)) as [n Hn]; clear IH
  | IH : forall τv τc σ, hgood _ _ σ -> exists _, vrel _ _ _ _ _ (subst_vl τv τc σ (vplug ?C _)) _ _
    |- context [subst_vl ?a ?b ?c (vplug ?C _)] =>
      let n := fresh "b" in let Hn := fresh "Hb" in
      destruct (IH a b c ltac:(hg)) as [n Hn]; clear IH
  | Hg : hgood ?V _ _, Ht : L_OSum ∣ [] ∣ _ ⊢c ?N : _ |- context [subst_cm ?a ?b ?c ?N] =>
      let n := fresh "n" in let Hn := fresh "Hn" in
      destruct (sub_c V _ _ _ a b c Ht ltac:(hg)) as [n Hn]; clear Ht
  | Hg : hgood ?V _ _, Ht : L_OSum ∣ [] ∣ _ ⊢v ?N : _ |- context [subst_vl ?a ?b ?c ?N] =>
      let n := fresh "b" in let Hn := fresh "Hb" in
      destruct (sub_v V _ _ _ a b c Ht ltac:(hg)) as [n Hn]; clear Ht
  end.

Lemma hoist_rel bs Q B Γ0 : L_OSum ∣ [] ∣ [] ⊢c Q : quantify bs B ->
  (forall C Δ D, L_OSum ∣ Γ0 ⊢ B ⇝c C : Δ ⊢ D -> forall τv τc σ, hgood (VThunk Q) (length Δ) σ ->
     exists n, crel [] 0 [] (envI Δ) n (subst_cm τv τc σ (cplug C (type_open bs (Force (var_vl (length Γ0))))))
                 (cplug C (type_open bs (Force (VThunk Q)))) (imdC D)) /\
  (forall C Δ A, L_OSum ∣ Γ0 ⊢ B ⇝v C : Δ ⊢ A -> forall τv τc σ, hgood (VThunk Q) (length Δ) σ ->
     exists b, vrel [] 0 [] (envI Δ) b (subst_vl τv τc σ (vplug C (type_open bs (Force (var_vl (length Γ0))))))
                 (vplug C (type_open bs (Force (VThunk Q)))) (imdV A)).
Proof.
  intros HQ. apply ctx_typed_ind; intros; cbn [cplug vplug subst_cm subst_vl] in *.
  { (* the hole *)
    destruct (reopen_rel bs B Q (length Γ0) HQ τv τc σ (proj2 H)) as [n Hn].
    destruct (rel_closed _ _ _ _ (envI Γ0) var_vty var_cty var_vl Hn) as [n' H'].
    rewrite instId'_cm in H'. eauto. }
  all: repeat hoist_ih; cbn [imdV imdC modeV modeC] in *.
  all: try (eexists; econstructor; eauto; fail).
  - eexists. econstructor. rewrite <- envI_shiftV. eassumption.
  - eexists. fold (imdC (vinst B' A)). unfold imdC. rewrite mode_vinst. eapply R_TAppV. eassumption.
  - eexists. econstructor. rewrite <- envI_shiftC. eassumption.
  - eexists. fold (imdC (cinst B' B1)). unfold imdC. rewrite mode_cinst. eapply R_TAppC. eassumption.
  - eexists. eapply R_New with (ι := imdV A). eassumption.
Qed.

Lemma same_outcome_trans P Q R : same_outcome P Q -> same_outcome Q R -> same_outcome P R.
Proof.
  intros [H1 H2] [H1' H2']. split; [intros b; rewrite H1; apply H1' | rewrite H2; exact H2'].
Qed.

Lemma same_outcome_sym P Q : same_outcome P Q -> same_outcome Q P.
Proof. intros [H1 H2]. split; [intros b; symmetry; apply H1 | symmetry; exact H2]. Qed.

(* the hoisted client (λf. C[(force f) X̄]) (thunk ΛX̄. □), for X̄ the type binders on C's path *)
Definition hoisted (C : cctx) (Δ : list vty) (B : cty) : cctx :=
  CAppR (Lam (TU (quantify (cpath C) B)) (cplug C (type_open (cpath C) (Force (var_vl (length Δ))))))
        (VCThunk (type_context (cpath C))).

Lemma hoisted_typed C Δ B : ctx_typed L_OSum C Δ B -> ctx_typed L_OSum (hoisted C Δ B) [] B.
Proof.
  intros HC. eapply CT_AppR; [| apply VCT_Thunk, type_context_typed].
  apply T_Lam; [exact I |].
  exact (proj1 (plug_typed L_OSum _ _ _ (reopen_typed (cpath C) Δ B)) _ _ _
           (proj1 (framed L_OSum Δ B) _ _ _ HC (TU (quantify (cpath C) B)))).
Qed.

Lemma hoisted_outcome C Δ B M : ctx_typed L_OSum C Δ B -> L_OSum ∣ [] ∣ [] ⊢c M : B ->
  same_outcome (cplug (hoisted C Δ B) M) (cplug C M).
Proof.
  intros HC HM. set (bs := cpath C). pose proof (type_close_typed bs M B HM) as HQ.
  destruct (proj1 (hoist_rel bs _ B Δ HQ) _ _ _ HC var_vty var_cty (scons (VThunk (type_close bs M)) var_vl)) as [n Hn].
  { split; [intros x Hx; cbn in Hx; lia | exists id, id, id; cbn; rewrite rinstId'_cm; reflexivity]. }
  eapply same_outcome_trans.
  - apply (adequacy_closed (S n) _ _ (imdC TObs)).
    + exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ (hoisted_typed C Δ B HC)).
    + cbn [cplug vplug hoisted]. fold bs. rewrite type_context_plug. apply R_BLam. exact Hn.
  - exact (proj2 (proj2 (reopen_equiv Δ bs M B HM)) C HC).
Qed.

(* ---------- Weakening a closed equivalence ---------- *)

Theorem ctx_equiv_weaken_closed M N B Δ :
  ctx_equiv L_OSum [] M N B -> ctx_equiv L_OSum Δ M N B.
Proof.
  intros [HM [HN H]].
  split; [exact (frame_comp _ _ [] Δ _ _ HM) | split; [exact (frame_comp _ _ [] Δ _ _ HN) |]].
  intros C HC. eapply same_outcome_trans; [apply same_outcome_sym, (hoisted_outcome C Δ B); assumption |].
  eapply same_outcome_trans; [apply H, hoisted_typed; assumption |].
  apply hoisted_outcome; assumption.
Qed.

(* ---------- Substitution ---------- *)

Lemma scons_list_typed Δ Γ vs σ : Forall2 (fun v A => L_OSum ∣ [] ∣ Δ ⊢v v : A) vs Γ ->
  forall x A, nth_error Γ x = Some A -> L_OSum ∣ [] ∣ Δ ⊢v scons_list vs σ x : A.
Proof.
  induction 1 as [|v A0 vs Γ Hv _ IH]; intros [|x] A Hx; cbn in *; try discriminate.
  - injection Hx as <-. exact Hv.
  - apply IH, Hx.
Qed.

Lemma Forall2_seq {P : vl -> vty -> Prop} σ Γ : forall j,
  (forall x A, nth_error Γ x = Some A -> P (σ (j + x)) A) -> Forall2 P (map σ (seq j (length Γ))) Γ.
Proof.
  induction Γ as [|A Γ IH]; intros j H; constructor.
  - rewrite <- (Nat.add_0_r j). apply H. reflexivity.
  - apply IH. intros x A' Hx. replace (S j + x) with (j + S x) by lia. apply H, Hx.
Qed.

Lemma scons_list_seq σ τ k : forall j x, x < k -> scons_list (map σ (seq j k)) τ x = σ (j + x).
Proof.
  induction k as [|k IH]; intros j [|x] Hx; cbn; try lia.
  - now rewrite Nat.add_0_r.
  - rewrite IH by lia. f_equal. lia.
Qed.

Lemma ctx_equiv_beta Δ A M B V : L_OSum ∣ [] ∣ A :: Δ ⊢c M : B -> L_OSum ∣ [] ∣ Δ ⊢v V : A ->
  ctx_equiv L_OSum Δ (App (Lam A M) V) (vsubst1 M V) B.
Proof.
  intros HM HV. assert (HS : L_OSum ∣ [] ∣ Δ ⊢c vsubst1 M V : B) by (eapply typed_vsubst1; eassumption).
  destruct (proj2 (rel_refl L_OSum) _ _ _ _ HS eq_refl) as [n Hn].
  eapply (adequacy _ _ _ _ (S n)); [| exact HS | apply R_BLam, Hn].
  eapply T_App; [apply T_Lam; [exact I | exact HM] | exact HV].
Qed.

(* (λΓ.M) vs ≅ M[vs] *)
Lemma apps_lams_beta Δ Γ vs M B : Forall2 (fun v A => L_OSum ∣ [] ∣ Δ ⊢v v : A) vs Γ ->
  L_OSum ∣ [] ∣ Γ ⊢c M : B ->
  ctx_equiv L_OSum Δ (apps (lams Γ M) vs) (subst_cm var_vty var_cty (scons_list vs var_vl) M) B.
Proof.
  intros H. revert M B. induction H as [|v A vs Γ Hv Hvs IH]; intros M B HM.
  - cbn. rewrite instId'_cm. apply ctx_equiv_refl. exact (frame_comp _ _ [] Δ _ _ HM).
  - cbn [apps lams scons_list].
    assert (HL : L_OSum ∣ [] ∣ Γ ⊢c Lam A M : TArr A B) by (constructor; [exact I | exact HM]).
    specialize (IH _ _ HL).
    eapply ctx_equiv_trans;
      [exact (ctx_equiv_cong _ _ _ _ _ (CAppL CHole v) _ _ IH ltac:(econstructor; [constructor | exact Hv])) |].
    cbn [cplug subst_cm]. rewrite subst_id_vty, subst_cm_upvl.
    replace (subst_cm var_vty var_cty (scons v (scons_list vs var_vl)) M)
      with (vsubst1 (subst_cm var_vty var_cty (up_vl_vl (scons_list vs var_vl)) M) v)
      by (unfold vsubst1; asimpl; apply ext_cm; [reflexivity | reflexivity | intros [|x]; asimpl; reflexivity]).
    apply ctx_equiv_beta; [| exact Hv].
    eapply typed_csubst; [| exact HM]. intros [|x] A' Hx; cbn in Hx.
    + injection Hx as <-. constructor. reflexivity.
    + unfold up_vl_vl, funcomp; cbn. apply typed_wk. exact (scons_list_typed _ _ _ _ Hvs _ _ Hx).
Qed.

(* substitutions that agree on Γ give equivalent instances *)
Lemma ctx_equiv_subst_agree Γ Δ M B σ σ' : L_OSum ∣ [] ∣ Γ ⊢c M : B ->
  (forall x A, nth_error Γ x = Some A -> L_OSum ∣ [] ∣ Δ ⊢v σ x : A) ->
  (forall x, x < length Γ -> σ x = σ' x) ->
  ctx_equiv L_OSum Δ (subst_cm var_vty var_cty σ M) (subst_cm var_vty var_cty σ' M) B.
Proof.
  intros HM Hσ Hag.
  assert (Hσ' : forall x A, nth_error Γ x = Some A -> L_OSum ∣ [] ∣ Δ ⊢v σ' x : A).
  { intros x A Hx. rewrite <- Hag by (apply nth_error_Some; congruence). exact (Hσ _ _ Hx). }
  destruct (proj2 (rel_refl L_OSum) _ _ _ _ HM eq_refl) as [n Hn].
  pose proof (proj2 (rel_subst [] 0) _ _ _ _ _ _ Hn var_vty var_cty σ var_vty var_cty σ' var_md var_mc zb (envI Δ)) as H.
  rewrite subst_mc_id in H.
  eapply adequacy; [eapply typed_csubst; eassumption | eapply typed_csubst; eassumption | apply H; split].
  - intros x ι Hx. unfold envI in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x) as [A|] eqn:E; [injection Hx as <- | discriminate].
    rewrite subst_md_id, <- Hag by (apply nth_error_Some; congruence).
    exact (proj1 (rel_refl L_OSum) _ _ _ _ (Hσ _ _ E) eq_refl).
  - intros x Hx. unfold envI in Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Γ x); discriminate.
Qed.

Theorem ctx_equiv_subst Γ Δ M N B σ :
  (forall x A, nth_error Γ x = Some A -> L_OSum ∣ [] ∣ Δ ⊢v σ x : A) ->
  ctx_equiv L_OSum Γ M N B ->
  ctx_equiv L_OSum Δ (subst_cm var_vty var_cty σ M) (subst_cm var_vty var_cty σ N) B.
Proof.
  intros Hσ H. pose proof H as (HM & HN & _).
  set (vs := map σ (seq 0 (length Γ))).
  assert (Hvs : Forall2 (fun v A => L_OSum ∣ [] ∣ Δ ⊢v v : A) vs Γ) by (apply Forall2_seq; exact Hσ).
  assert (Hag : forall x, x < length Γ -> scons_list vs var_vl x = σ x) by (intros; apply scons_list_seq; lia).
  pose proof (ctx_equiv_cong _ _ _ _ _ _ _ _ H (curry_typed Γ B)) as H1. rewrite !curry_plug in H1.
  apply (ctx_equiv_weaken_closed _ _ _ Δ) in H1.
  pose proof (ctx_equiv_cong _ _ _ _ _ _ _ _ H1 (apps_ctx_typed Δ Γ B vs Hvs)) as H2. rewrite !apps_plug in H2.
  pose proof (scons_list_typed _ _ _ var_vl Hvs) as Hs.
  eapply ctx_equiv_trans;
    [apply ctx_equiv_subst_agree with (Γ := Γ) (σ' := scons_list vs var_vl); [exact HM | exact Hσ | intros; symmetry; apply Hag; assumption] |].
  eapply ctx_equiv_trans; [apply ctx_equiv_sym, (apps_lams_beta Δ Γ vs M B Hvs HM) |].
  eapply ctx_equiv_trans; [exact H2 |].
  eapply ctx_equiv_trans; [apply (apps_lams_beta Δ Γ vs N B Hvs HN) |].
  apply ctx_equiv_subst_agree with (Γ := Γ); [exact HN | exact Hs | exact Hag].
Qed.

(* closing over the context: Γ ⊢ M ≅ N : B̲  ⟺  ⊢ λΓ.M ≅ λΓ.N : Γ → B̲ *)
Corollary ctx_equiv_abstract Γ M N B :
  L_OSum ∣ [] ∣ Γ ⊢c M : B -> L_OSum ∣ [] ∣ Γ ⊢c N : B ->
  ctx_equiv L_OSum Γ M N B <-> ctx_equiv L_OSum [] (lams Γ M) (lams Γ N) (arrs Γ B).
Proof.
  intros HM HN. split; intros H.
  - pose proof (ctx_equiv_cong _ _ _ _ _ _ _ _ H (curry_typed Γ B)) as H1. now rewrite !curry_plug in H1.
  - set (vs := map var_vl (seq 0 (length Γ))).
    assert (Hvs : Forall2 (fun v A => L_OSum ∣ [] ∣ Γ ⊢v v : A) vs Γ) by (apply Forall2_seq; intros; now constructor).
    assert (Hag : forall x, x < length Γ -> scons_list vs var_vl x = var_vl x) by (intros; apply scons_list_seq; lia).
    apply (ctx_equiv_weaken_closed _ _ _ Γ) in H.
    pose proof (ctx_equiv_cong _ _ _ _ _ _ _ _ H (apps_ctx_typed Γ Γ B vs Hvs)) as H2. rewrite !apps_plug in H2.
    pose proof (scons_list_typed _ _ _ var_vl Hvs) as Hs.
    rewrite <- (instId'_cm M), <- (instId'_cm N).
    eapply ctx_equiv_trans;
      [apply ctx_equiv_subst_agree with (Γ := Γ) (σ' := scons_list vs var_vl);
       [exact HM | intros; now constructor | intros; symmetry; apply Hag; assumption] |].
    eapply ctx_equiv_trans; [apply ctx_equiv_sym, (apps_lams_beta Γ Γ vs M B Hvs HM) |].
    eapply ctx_equiv_trans; [exact H2 |].
    eapply ctx_equiv_trans; [apply (apps_lams_beta Γ Γ vs N B Hvs HN) |].
    apply ctx_equiv_subst_agree with (Γ := Γ); [exact HN | exact Hs | exact Hag].
Qed.
