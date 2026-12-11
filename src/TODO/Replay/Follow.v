(* The compiled program follows every native step that does not touch a name, as erasure
   does for L (Model/Erase.v). A step that touches a name is an allocation or a match: for
   those the script decides, and Match.v says what each command does.
   The library here is any library whose realizers are closed: during a run, the case
   names stand for the dictionaries of their copies, which are closed. *)

From Stdlib Require Import List Lia.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
Import ListNotations.

Definition closed_v (v : uv) : Prop := forall σ, subst_uv σ v = v.
Definition lib_closed (l : lib) : Prop := closed_v (lalloc l) /\ forall n, closed_v (lcase l n).

Lemma closed_ren v ξ : closed_v v -> ren_uv ξ v = v.
Proof. intros H. rewrite rinstInst'_uv. apply H. Qed.

(* ---------- The library code commutes with substitution ---------- *)

(* moving a substitution past the shifts recOSumU and injU put in *)
Lemma sub_sh2 σ b : subst_uv (up_uv_uv (up_uv_uv σ)) (ren_uv sh2 b) = ren_uv sh2 (subst_uv σ b).
Proof. rewrite renSubst_uv, substRen_uv. apply ext_uv. intros n. cbn. unfold funcomp. rewrite renRen_uv. reflexivity. Qed.

Lemma ren_sh2 ξ b : ren_uv (upRen_uv_uv (upRen_uv_uv ξ)) (ren_uv sh2 b) = ren_uv sh2 (ren_uv ξ b).
Proof. rewrite !renRen_uv. apply extRen_uv. intros n. reflexivity. Qed.

Lemma sub_sh3 σ N : subst_uc (up_uv_uv (up_uv_uv (up_uv_uv σ))) (ren_uc sh3 N) = ren_uc sh3 (subst_uc σ N).
Proof.
  rewrite renSubst_uc, substRen_uc. apply ext_uc. intros n. cbn. unfold funcomp. rewrite !renRen_uv. reflexivity.
Qed.

Lemma ren_sh3 ξ N : ren_uc (upRen_uv_uv (upRen_uv_uv (upRen_uv_uv ξ))) (ren_uc sh3 N) = ren_uc sh3 (ren_uc ξ N).
Proof. rewrite !renRen_uc. apply extRen_uc. intros n. reflexivity. Qed.

Lemma sub_up_sh3 σ M :
  subst_uc (up_uv_uv (up_uv_uv (up_uv_uv (up_uv_uv σ)))) (ren_uc (up_ren sh3) M) =
  ren_uc (up_ren sh3) (subst_uc (up_uv_uv σ) M).
Proof.
  rewrite renSubst_uc, substRen_uc. apply ext_uc. intros [|n]; [reflexivity |].
  cbn. unfold funcomp. rewrite !renRen_uv. reflexivity.
Qed.

Lemma ren_up_sh3 ξ M :
  ren_uc (upRen_uv_uv (upRen_uv_uv (upRen_uv_uv (upRen_uv_uv ξ)))) (ren_uc (up_ren sh3) M) =
  ren_uc (up_ren sh3) (ren_uc (upRen_uv_uv ξ) M).
Proof. rewrite !renRen_uc. apply extRen_uc. intros [|n]; reflexivity. Qed.

Lemma subst_injU σ a b : subst_uv σ (injU a b) = injU (subst_uv σ a) (subst_uv σ b).
Proof. unfold injU. cbn. rewrite sub_sh2. reflexivity. Qed.

Lemma ren_injU ξ a b : ren_uv ξ (injU a b) = injU (ren_uv ξ a) (ren_uv ξ b).
Proof. unfold injU. cbn. rewrite ren_sh2. reflexivity. Qed.

Lemma subst_newU σ a M : closed_v a -> subst_uc σ (newU a M) = newU a (subst_uc (up_uv_uv σ) M).
Proof. intros H. unfold newU. cbn. rewrite H. reflexivity. Qed.

Lemma ren_newU ξ a M : closed_v a -> ren_uc ξ (newU a M) = newU a (ren_uc (upRen_uv_uv ξ) M).
Proof. intros H. unfold newU. cbn. rewrite closed_ren by exact H. reflexivity. Qed.

Lemma subst_recOSumU σ s V M N :
  subst_uc σ (recOSumU s V M N) =
  recOSumU (subst_uv σ s) (subst_uv σ V) (subst_uc (up_uv_uv σ) M) (subst_uc σ N).
Proof. unfold recOSumU. cbn. rewrite sub_sh2, sub_up_sh3, sub_sh3. reflexivity. Qed.

Lemma ren_recOSumU ξ s V M N :
  ren_uc ξ (recOSumU s V M N) =
  recOSumU (ren_uv ξ s) (ren_uv ξ V) (ren_uc (upRen_uv_uv ξ) M) (ren_uc ξ N).
Proof. unfold recOSumU. cbn. rewrite ren_sh2, ren_up_sh3, ren_sh3. reflexivity. Qed.

(* ---------- Compilation commutes with substitution ---------- *)

Lemma comp_ren l : lib_closed l ->
  (forall V ξv ξc ξx, compV l (ren_vl ξv ξc ξx V) = ren_uv ξx (compV l V)) /\
  (forall M ξv ξc ξx, compC l (ren_cm ξv ξc ξx M) = ren_uc ξx (compC l M)).
Proof.
  intros [Ha Hc]. apply vl_cm_ind_e; intros; cbn [ren_vl ren_cm compV compC];
    rewrite ?ren_injU, ?ren_newU, ?ren_recOSumU by exact Ha; cbn [ren_uv ren_uc];
    repeat match goal with H : forall _ _ _, _ = _ |- _ => rewrite H; clear H end;
    try reflexivity.
  symmetry. apply closed_ren, Hc.
Qed.

Section Subst.
Variable l : lib.
Hypothesis Hl : lib_closed l.

Lemma comp_up σ σ' : (forall n, compV l (σ n) = σ' n) -> forall n, compV l (up_vl_vl σ n) = up_uv_uv σ' n.
Proof.
  intros H [|n]; [reflexivity |]. unfold up_vl_vl, up_uv_uv, funcomp. cbn.
  rewrite (proj1 (comp_ren l Hl)), H. reflexivity.
Qed.

Lemma comp_upV σ σ' : (forall n, compV l (σ n) = σ' n) -> forall n, compV l (up_vty_vl σ n) = σ' n.
Proof. intros H n. unfold up_vty_vl, funcomp. rewrite (proj1 (comp_ren l Hl)), rinstId'_uv. apply H. Qed.

Lemma comp_upC σ σ' : (forall n, compV l (σ n) = σ' n) -> forall n, compV l (up_cty_vl σ n) = σ' n.
Proof. intros H n. unfold up_cty_vl, funcomp. rewrite (proj1 (comp_ren l Hl)), rinstId'_uv. apply H. Qed.

Lemma comp_subst_gen :
  (forall V τv τc σ σ', (forall n, compV l (σ n) = σ' n) -> compV l (subst_vl τv τc σ V) = subst_uv σ' (compV l V)) /\
  (forall M τv τc σ σ', (forall n, compV l (σ n) = σ' n) -> compC l (subst_cm τv τc σ M) = subst_uc σ' (compC l M)).
Proof.
  destruct Hl as [Ha Hc].
  apply vl_cm_ind_e; intros; cbn [subst_vl subst_cm compV compC];
    rewrite ?subst_injU, ?subst_newU, ?subst_recOSumU by exact Ha; cbn [subst_uv subst_uc];
    try (symmetry; apply Hc); try (apply H; fail);
    try (f_equal; eauto using comp_up, comp_upV, comp_upC; fail).
Qed.

Lemma comp_subst :
  (forall V τv τc σ, compV l (subst_vl τv τc σ V) = subst_uv (funcomp (compV l) σ) (compV l V)) /\
  (forall M τv τc σ, compC l (subst_cm τv τc σ M) = subst_uc (funcomp (compV l) σ) (compC l M)).
Proof. split; intros; [apply (proj1 comp_subst_gen) | apply (proj2 comp_subst_gen)]; reflexivity. Qed.

Lemma comp_vsubst1 M V : compC l (vsubst1 M V) = usubst1 (compC l M) (compV l V).
Proof. unfold vsubst1, usubst1. rewrite (proj2 comp_subst). apply ext_uc; intros [|n]; reflexivity. Qed.

Lemma comp_vsubst2 M V W : compC l (vsubst2 M V W) = usubst2 (compC l M) (compV l V) (compV l W).
Proof. unfold vsubst2, usubst2. rewrite (proj2 comp_subst). apply ext_uc; intros [|[|n]]; reflexivity. Qed.

Lemma comp_tsubstV M A : compC l (tsubstV M A) = compC l M.
Proof. unfold tsubstV. rewrite (proj2 comp_subst). apply idSubst_uc; intros n; reflexivity. Qed.

Lemma comp_tsubstC M B : compC l (tsubstC M B) = compC l M.
Proof. unfold tsubstC. rewrite (proj2 comp_subst). apply idSubst_uc; intros n; reflexivity. Qed.

End Subst.

(* ---------- Native stacks ---------- *)

(* a native evaluation context: arguments, and type arguments that compile to nothing *)
Inductive nframe : Type := FApp (V : vl) | FAppV (A : vty) | FAppC (B : cty).

Fixpoint nplug (H : list nframe) (M : cm) : cm :=
  match H with
  | [] => M
  | FApp V :: H => nplug H (App M V)
  | FAppV A :: H => nplug H (TAppV M A)
  | FAppC B :: H => nplug H (TAppC M B)
  end.

Fixpoint compH (l : lib) (H : list nframe) : list uv :=
  match H with
  | [] => []
  | FApp V :: H => compV l V :: compH l H
  | _ :: H => compH l H
  end.

Lemma comp_nplug l H M : compC l (nplug H M) = plug (compH l H) (compC l M).
Proof. revert M. induction H as [|[V|A|B] H IH]; intros M; cbn [nplug compH plug]; [reflexivity | ..]; rewrite IH; reflexivity. Qed.

(* the next step touches a name: an allocation or a match, under a native stack *)
Inductive at_name : cm -> Prop :=
| AN_New A M : at_name (New A M)
| AN_Match s V M N : at_name (RecOSum s V M N)
| AN_App M V : at_name M -> at_name (App M V)
| AN_AppV M A : at_name M -> at_name (TAppV M A)
| AN_AppC M B : at_name M -> at_name (TAppC M B).

Lemma at_name_plug M : at_name M ->
  exists H R, M = nplug H R /\ ((exists A M0, R = New A M0) \/ (exists s V M0 N0, R = RecOSum s V M0 N0)).
Proof.
  induction 1 as [A M | s V M N | M V _ IH | M A _ IH | M B _ IH].
  - exists [], (New A M). split; [reflexivity | left; eauto].
  - exists [], (RecOSum s V M N). split; [reflexivity | right; eauto 6].
  - destruct IH as (H & R & -> & HR). exists (H ++ [FApp V]), R. split; [| exact HR].
    clear. revert R. induction H as [|[] H IH]; intros R; cbn; auto.
  - destruct IH as (H & R & -> & HR). exists (H ++ [FAppV A]), R. split; [| exact HR].
    clear. revert R. induction H as [|[] H IH]; intros R; cbn; auto.
  - destruct IH as (H & R & -> & HR). exists (H ++ [FAppC B]), R. split; [| exact HR].
    clear. revert R. induction H as [|[] H IH]; intros R; cbn; auto.
Qed.

Lemma classic_at_name M : at_name M \/ ~ at_name M.
Proof.
  induction M; try (right; intros H; inversion H; fail); try (left; constructor; fail).
  - destruct IHM as [H | H]; [left; constructor; exact H | right; intros H'; inversion H'; contradiction].
  - destruct IHM as [H | H]; [left; constructor; exact H | right; intros H'; inversion H'; contradiction].
  - destruct IHM as [H | H]; [left; constructor; exact H | right; intros H'; inversion H'; contradiction].
Qed.

(* ---------- Simulation ---------- *)

(* a native step either touches a name, or is followed by the compiled program: by one or
   more realizer steps, or by none when it is a type application *)
Lemma comp_sim l Σ M Σ' M' : lib_closed l ->
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ ->
  at_name M \/
  (Σ' = Σ /\ ((exists N, compC l M ⤳ N /\ N ⤳* compC l M') \/ (compC l M = compC l M' /\ ntappC M' < ntappC M))).
Proof.
  intros Hl. induction 1; cbn [compC compV].
  - right. split; [reflexivity | left; eexists; split; [constructor | constructor]].
  - right. split; [reflexivity | left; eexists; split; [constructor | rewrite comp_vsubst1 by exact Hl; constructor]].
  - right. split; [reflexivity | right; split; [rewrite comp_tsubstV by exact Hl; reflexivity |]].
    unfold tsubstV. rewrite (proj2 ntapp_tsubst). cbn. lia.
  - right. split; [reflexivity | right; split; [rewrite comp_tsubstC by exact Hl; reflexivity |]].
    unfold tsubstC. rewrite (proj2 ntapp_tsubst). cbn. lia.
  - right. split; [reflexivity | left; eexists; split; [constructor | constructor]].
  - right. split; [reflexivity | left; eexists; split; [constructor | constructor]].
  - right. split; [reflexivity | left; eexists; split; [constructor | rewrite comp_vsubst2 by exact Hl; constructor]].
  - right. split; [reflexivity | left; eexists; split; [constructor | rewrite comp_vsubst1 by exact Hl; constructor]].
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - destruct IHstep as [HN | (-> & [[N [Hs Hr]] | [He Hlt]])].
    + left. constructor. exact HN.
    + right. split; [reflexivity | left]. exists (UApp N (compV l V)). split; [constructor; exact Hs | apply usteps_app, Hr].
    + right. split; [reflexivity | right]. split; [rewrite He; reflexivity | cbn; lia].
  - destruct IHstep as [HN | (-> & [[N [Hs Hr]] | [He Hlt]])].
    + left. constructor. exact HN.
    + right. split; [reflexivity | left]. exists N. split; assumption.
    + right. split; [reflexivity | right]. split; [exact He | cbn; lia].
  - destruct IHstep as [HN | (-> & [[N [Hs Hr]] | [He Hlt]])].
    + left. constructor. exact HN.
    + right. split; [reflexivity | left]. exists N. split; assumption.
    + right. split; [reflexivity | right]. split; [exact He | cbn; lia].
  - right. split; [reflexivity | left; eexists; split; [constructor | constructor]].
  - right. split; [reflexivity | right; split; [reflexivity | cbn; lia]].
  - right. split; [reflexivity | right; split; [reflexivity | cbn; lia]].
Qed.

(* steps that touch no name *)
Inductive quiet : list vty -> cm -> cm -> Prop :=
| Q_refl Σ M : quiet Σ M M
| Q_step Σ M M1 M2 : ~ at_name M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ ∣ M1⟩ -> quiet Σ M1 M2 -> quiet Σ M M2.

(* the compiled program follows native steps that touch no name *)
Theorem quiet_comp l Σ M M' : lib_closed l -> quiet Σ M M' -> compC l M ⤳* compC l M'.
Proof.
  intros Hl. induction 1 as [| Σ M M1 M2 HN Hs _ IH]; [constructor |].
  apply (usteps_trans _ (compC l M1)); [| exact IH].
  destruct (comp_sim l _ _ _ _ Hl Hs) as [HA | (_ & [[N [H1 H2]] | [He _]])];
    [contradiction | econstructor; eassumption | rewrite He; constructor].
Qed.

Lemma trivial_closed : lib_closed (mkLib UTru (fun _ => UTru)).
Proof. split; [intros σ; reflexivity | intros n σ; reflexivity]. Qed.

(* a native run, cut at its first step that touches a name *)
Lemma first_name Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ ->
  (Σ' = Σ /\ quiet Σ M M') \/
  (exists M1, quiet Σ M M1 /\ at_name M1 /\ ⟨Σ ∣ M1⟩ ↦* ⟨Σ' ∣ M'⟩).
Proof.
  induction 1 as [Σ M | Σ M Σ1 M1 Σ2 M2 Hs Hr0 IH].
  - left. split; [reflexivity | constructor].
  - destruct (classic_at_name M) as [HA | HA].
    + right. exists M. split; [constructor | split; [exact HA | exact (St_step _ _ _ _ _ _ Hs Hr0)]].
    + assert (Σ1 = Σ) as ->.
      { destruct (comp_sim (mkLib UTru (fun _ => UTru)) _ _ _ _ trivial_closed Hs)
          as [? | [? _]]; [contradiction | assumption]. }
      destruct IH as [[-> Hq] | (M3 & Hq & HA3 & Hr)].
      * left. split; [reflexivity | exact (Q_step _ _ _ _ HA Hs Hq)].
      * right. exists M3. split; [exact (Q_step _ _ _ _ HA Hs Hq) | split; assumption].
Qed.

(* ---------- Programs do not see the case names' realizers ---------- *)

(* a term typed in Σ uses only case names below |Σ|; a program, none *)
Lemma comp_agree ℓ l l' : lalloc l = lalloc l' ->
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A ->
     (forall n, n < length Σ -> lcase l n = lcase l' n) -> compV l V = compV l' V) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B ->
     (forall n, n < length Σ -> lcase l n = lcase l' n) -> compC l M = compC l' M).
Proof.
  intros Ea. apply (typed_ind ℓ); intros; cbn [compV compC]; rewrite ?Ea;
    try reflexivity; try (f_equal; auto; fail).
  1: match goal with E : nth_error _ _ = Some _, Hag : forall _, _ < _ -> _ |- _ =>
       apply Hag, nth_error_Some; congruence end.
  all: apply H; intros k Hk; apply H0; unfold shiftV, shiftC in Hk; rewrite ?length_map in Hk; exact Hk.
Qed.

Lemma comp_program l l' P : lalloc l = lalloc l' -> L_OSum ∣ [] ∣ [] ⊢c P : TObs -> compC l P = compC l' P.
Proof. intros Ea HP. apply (proj2 (comp_agree L_OSum l l' Ea) _ _ _ _ HP). cbn. lia. Qed.

(* ---------- Closed terms compile to closed realizers ---------- *)

Lemma up_fix σ m : (forall n, n < m -> σ n = var_uv n) -> forall n, n < S m -> up_uv_uv σ n = var_uv n.
Proof. intros H [|n] Hn; [reflexivity |]. cbn. unfold funcomp. rewrite H by lia. reflexivity. Qed.

(* a term typed in Γ compiles to a realizer that a substitution fixing the first |Γ|
   variables leaves alone *)
Lemma comp_scoped ℓ l : lib_closed l ->
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A ->
     forall σ, (forall n, n < length Γ -> σ n = var_uv n) -> subst_uv σ (compV l V) = compV l V) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B ->
     forall σ, (forall n, n < length Γ -> σ n = var_uv n) -> subst_uc σ (compC l M) = compC l M).
Proof.
  intros [Ha Hc]. apply (typed_ind ℓ); intros; cbn [compV compC];
    rewrite ?subst_injU, ?subst_newU, ?subst_recOSumU by exact Ha; cbn [subst_uv subst_uc];
    unfold shiftV, shiftC in *; rewrite ?length_map in *;
    repeat match goal with
    | IH : forall σ, (forall n, n < length ?G -> σ n = var_uv n) -> subst_uv σ ?X = ?X |- context [subst_uv ?τ ?X] =>
        rewrite (IH τ) by (cbn [length]; repeat apply up_fix; assumption)
    | IH : forall σ, (forall n, n < length ?G -> σ n = var_uv n) -> subst_uc σ ?X = ?X |- context [subst_uc ?τ ?X] =>
        rewrite (IH τ) by (cbn [length]; repeat apply up_fix; assumption)
    end; try reflexivity.
  - apply H, nth_error_Some. congruence.
  - apply Hc.
Qed.

Lemma comp_closedV l V A Σ : lib_closed l -> L_OSum ∣ Σ ∣ [] ⊢v V : A -> closed_v (compV l V).
Proof. intros Hl HV σ. apply (proj1 (comp_scoped _ l Hl) _ _ _ _ HV). cbn. lia. Qed.
