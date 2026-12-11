(* Type erasure from L to the realizers: ΛX. M, M[A], ΛX̲. M and M[B̲] erase to M,
   and type annotations are dropped. The constructs of L_OSum alone (case names, inj, new,
   rec_OSum) are sent to dummies here; Compile.v compiles them through the name library.
   Erasure commutes with substitution and simulates the operational semantics by pure
   steps, so a closed program of type Obs and its erasure have the same outcome:
     halts P b ⟹ ⌊P⌋ observes halt ⌊b⌋,  errs P ⟹ ⌊P⌋ observes ℧,  diverges P ⟹ ⌊P⌋
   observes nothing, each on every script (erased programs never consult it). *)

From Stdlib Require Import List Lia.
Require Import core unscoped.
From Revive.FreshParam.Realizers Require Export Execution.
From Revive.FreshParam.Language Require Export Safety.
Import ListNotations.

Fixpoint erv (V : vl) : uv :=
  match V with
  | var_vl n => var_uv n
  | VTru => UTru
  | VFls => UFls
  | VPair V W => UPair (erv V) (erv W)
  | VThunk M => UThunk (erc M)
  | VInj _ _ | VCase _ => UTru
  end
with erc (M : cm) : uc :=
  match M with
  | Force V => UForce (erv V)
  | Lam _ M => ULam (erc M)
  | App M V => UApp (erc M) (erv V)
  | TLamV M | TLamC M => erc M
  | TAppV M _ => erc M
  | TAppC M _ => erc M
  | RecB V M N => URecB (erv V) (erc M) (erc N)
  | RecProd V M => URecProd (erv V) (erc M)
  | Halt V => UHalt (erv V)
  | Err => UErr
  | Fix _ M => UFix (erc M)
  | New _ _ | RecOSum _ _ _ _ => UErr
  end.

Scheme vl_ind_e := Induction for vl Sort Prop
  with cm_ind_e := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind_e from vl_ind_e, cm_ind_e.

Lemma erase_ren :
  (forall V ξv ξc ξx, erv (ren_vl ξv ξc ξx V) = ren_uv ξx (erv V)) /\
  (forall M ξv ξc ξx, erc (ren_cm ξv ξc ξx M) = ren_uc ξx (erc M)).
Proof.
  apply vl_cm_ind_e; intros; cbn; try reflexivity;
    repeat match goal with H : forall _ _ _, _ = _ |- _ => rewrite H end; reflexivity.
Qed.

(* erasing a substitution under each kind of binder *)
Lemma erv_up σ σ' : (forall n, erv (σ n) = σ' n) -> forall n, erv (up_vl_vl σ n) = up_uv_uv σ' n.
Proof.
  intros H [|n]; [reflexivity |]. unfold up_vl_vl, up_uv_uv, funcomp. cbn.
  rewrite (proj1 erase_ren), H. reflexivity.
Qed.

Lemma erv_upV σ σ' : (forall n, erv (σ n) = σ' n) -> forall n, erv (up_vty_vl σ n) = σ' n.
Proof. intros H n. unfold up_vty_vl, funcomp. rewrite (proj1 erase_ren), rinstId'_uv. apply H. Qed.

Lemma erv_upC σ σ' : (forall n, erv (σ n) = σ' n) -> forall n, erv (up_cty_vl σ n) = σ' n.
Proof. intros H n. unfold up_cty_vl, funcomp. rewrite (proj1 erase_ren), rinstId'_uv. apply H. Qed.

Lemma erase_subst_gen :
  (forall V τv τc σ σ', (forall n, erv (σ n) = σ' n) -> erv (subst_vl τv τc σ V) = subst_uv σ' (erv V)) /\
  (forall M τv τc σ σ', (forall n, erv (σ n) = σ' n) -> erc (subst_cm τv τc σ M) = subst_uc σ' (erc M)).
Proof.
  apply vl_cm_ind_e; intros; cbn; try reflexivity;
    try (f_equal; eauto using erv_up, erv_upV, erv_upC; fail).
Qed.

Lemma erase_subst :
  (forall V τv τc σ, erv (subst_vl τv τc σ V) = subst_uv (funcomp erv σ) (erv V)) /\
  (forall M τv τc σ, erc (subst_cm τv τc σ M) = subst_uc (funcomp erv σ) (erc M)).
Proof.
  split; intros; [apply (proj1 erase_subst_gen) | apply (proj2 erase_subst_gen)]; reflexivity.
Qed.

Lemma erase_vsubst1 M V : erc (vsubst1 M V) = usubst1 (erc M) (erv V).
Proof. unfold vsubst1, usubst1. rewrite (proj2 erase_subst). apply ext_uc; intros [|n]; reflexivity. Qed.

Lemma erase_vsubst2 M V W : erc (vsubst2 M V W) = usubst2 (erc M) (erv V) (erv W).
Proof. unfold vsubst2, usubst2. rewrite (proj2 erase_subst). apply ext_uc; intros [|[|n]]; reflexivity. Qed.

Lemma erase_tsubstV M A : erc (tsubstV M A) = erc M.
Proof. unfold tsubstV. rewrite (proj2 erase_subst). apply idSubst_uc; intros n; reflexivity. Qed.

Lemma erase_tsubstC M B : erc (tsubstC M B) = erc M.
Proof. unfold tsubstC. rewrite (proj2 erase_subst). apply idSubst_uc; intros n; reflexivity. Qed.

(* ---------- Simulation ---------- *)

Lemma usteps_app M M' V : M ⤳* M' -> UApp M V ⤳* UApp M' V.
Proof. apply (plug_usteps [V]). Qed.

(* type applications: the steps erasure forgets *)
Fixpoint ntappV (V : vl) : nat :=
  match V with
  | VPair V W => ntappV V + ntappV W
  | VThunk M => ntappC M
  | VInj s V => ntappV s + ntappV V
  | _ => 0
  end
with ntappC (M : cm) : nat :=
  match M with
  | Force V | Halt V => ntappV V
  | Lam _ M | TLamV M | TLamC M | Fix _ M | New _ M => ntappC M
  | App M V => ntappC M + ntappV V
  | TAppV M _ | TAppC M _ => S (ntappC M)
  | RecB V M N => ntappV V + ntappC M + ntappC N
  | RecProd V M => ntappV V + ntappC M
  | Err => 0
  | RecOSum s V M N => ntappV s + ntappV V + ntappC M + ntappC N
  end.

(* substituting types, and variables for variables, keeps the count *)
Definition varsub (σ : nat -> vl) : Prop := forall n, exists k, σ n = var_vl k.

Lemma varsub_up σ : varsub σ -> varsub (up_vl_vl σ).
Proof.
  intros H [|n]; [exists 0; reflexivity |]. destruct (H n) as [k Hk].
  exists (S k). unfold up_vl_vl, funcomp. cbn. rewrite Hk. reflexivity.
Qed.

Lemma varsub_upV σ : varsub σ -> varsub (up_vty_vl σ).
Proof. intros H n. destruct (H n) as [k Hk]. exists k. unfold up_vty_vl, funcomp. rewrite Hk. reflexivity. Qed.

Lemma varsub_upC σ : varsub σ -> varsub (up_cty_vl σ).
Proof. intros H n. destruct (H n) as [k Hk]. exists k. unfold up_cty_vl, funcomp. rewrite Hk. reflexivity. Qed.

Lemma ntapp_subst :
  (forall V τv τc σ, varsub σ -> ntappV (subst_vl τv τc σ V) = ntappV V) /\
  (forall M τv τc σ, varsub σ -> ntappC (subst_cm τv τc σ M) = ntappC M).
Proof.
  apply vl_cm_ind_e; intros; cbn; try reflexivity;
    try (destruct (H n) as [k ->]; reflexivity);
    repeat match goal with
    | H : forall _ _ _, varsub _ -> _ = _ |- _ =>
        rewrite H by (repeat first [apply varsub_up | apply varsub_upV | apply varsub_upC]; assumption);
        clear H
    end; reflexivity.
Qed.

Lemma ntapp_tsubst :
  (forall V τv τc, ntappV (subst_vl τv τc var_vl V) = ntappV V) /\
  (forall M τv τc, ntappC (subst_cm τv τc var_vl M) = ntappC M).
Proof.
  split; intros; [apply (proj1 ntapp_subst) | apply (proj2 ntapp_subst)]; intros n; exists n; reflexivity.
Qed.

(* one L step is either one or more realizer steps, or a forgotten type application *)
Lemma erase_sim Σ M Σ' M' :
  ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> forall Γ B, L ∣ Σ ∣ Γ ⊢c M : B ->
  (exists N, erc M ⤳ N /\ N ⤳* erc M') \/ (erc M = erc M' /\ ntappC M' < ntappC M).
Proof.
  induction 1; intros Γ B0 HT; cbn.
  - left. eexists; split; [constructor | constructor].
  - left. eexists; split; [constructor | rewrite erase_vsubst1; constructor].
  - right. split; [rewrite erase_tsubstV; reflexivity |].
    unfold tsubstV. rewrite (proj2 ntapp_tsubst). cbn. lia.
  - right. split; [rewrite erase_tsubstC; reflexivity |].
    unfold tsubstC. rewrite (proj2 ntapp_tsubst). cbn. lia.
  - left. eexists; split; [constructor | constructor].
  - left. eexists; split; [constructor | constructor].
  - left. eexists; split; [constructor | rewrite erase_vsubst2; constructor].
  - left. eexists; split; [constructor | rewrite erase_vsubst1; constructor].
  - inversion HT; discriminate.
  - inversion HT; discriminate.
  - inversion HT; discriminate.
  - inversion HT; subst.
    match goal with H : L ∣ _ ∣ _ ⊢c M : _ |- _ => destruct (IHstep _ _ H) as [[N [Hs Hr]] | [He Hlt]] end.
    + left. exists (UApp N (erv V)). split; [constructor; exact Hs | apply usteps_app, Hr].
    + right. split; [rewrite He; reflexivity | cbn; lia].
  - inversion HT; subst.
    match goal with H : L ∣ _ ∣ _ ⊢c M : _ |- _ => destruct (IHstep _ _ H) as [[N [Hs Hr]] | [He Hlt]] end;
      [left; exists N; split; assumption | right; split; [exact He | cbn; lia]].
  - inversion HT; subst.
    match goal with H : L ∣ _ ∣ _ ⊢c M : _ |- _ => destruct (IHstep _ _ H) as [[N [Hs Hr]] | [He Hlt]] end;
      [left; exists N; split; assumption | right; split; [exact He | cbn; lia]].
  - left. eexists; split; [constructor | constructor].
  - right. split; [reflexivity | cbn; lia].
  - right. split; [reflexivity | cbn; lia].
Qed.

Lemma steps_trans Σ1 M1 Σ2 M2 Σ3 M3 :
  ⟨Σ1 ∣ M1⟩ ↦* ⟨Σ2 ∣ M2⟩ -> ⟨Σ2 ∣ M2⟩ ↦* ⟨Σ3 ∣ M3⟩ -> ⟨Σ1 ∣ M1⟩ ↦* ⟨Σ3 ∣ M3⟩.
Proof. induction 1; intros H3; [exact H3 | econstructor; eauto]. Qed.

Lemma usteps_one M N : M ⤳ N -> M ⤳* N.
Proof. intros H. econstructor; [exact H | constructor]. Qed.

Lemma erase_steps Σ M Σ' M' :
  ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> forall Γ B, L ∣ Σ ∣ Γ ⊢c M : B -> erc M ⤳* erc M'.
Proof.
  induction 1 as [| Σ M Σ1 M1 Σ2 M2 Hs H IH]; intros Γ B HT; [constructor |].
  apply (usteps_trans _ (erc M1)); [| eapply IH, preservation; eassumption].
  destruct (erase_sim _ _ _ _ Hs _ _ HT) as [[N [H1 H2]] | [He _]];
    [econstructor; eassumption | rewrite He; constructor].
Qed.

(* ---------- Outcomes of closed L programs ---------- *)

Theorem erase_halts P b : L ∣ [] ∣ [] ⊢c P : TObs -> halts P b -> erc P ⤳* UHalt (erv b).
Proof. intros HP [Σ H]. exact (erase_steps _ _ _ _ H _ _ HP). Qed.

Theorem erase_errs P : L ∣ [] ∣ [] ⊢c P : TObs -> errs P -> erc P ⤳* UErr.
Proof. intros HP [Σ H]. exact (erase_steps _ _ _ _ H _ _ HP). Qed.

(* a diverging run forgets only finitely many steps at a time *)
Lemma erase_progress n : forall Σ M B,
  ntappC M <= n -> L ∣ Σ ∣ [] ⊢c M : B ->
  (forall Σ1 M1, ⟨Σ ∣ M⟩ ↦* ⟨Σ1 ∣ M1⟩ -> exists Σ2 M2, ⟨Σ1 ∣ M1⟩ ↦ ⟨Σ2 ∣ M2⟩) ->
  exists Σ' M' N, ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ /\ erc M ⤳ N /\ N ⤳* erc M'.
Proof.
  induction n as [| n IH]; intros Σ M B Hn HT Hd;
    destruct (Hd Σ M (St_refl _ _)) as [Σ1 [M1 Hs]];
    destruct (erase_sim _ _ _ _ Hs _ _ HT) as [[N [H1 H2]] | [He Hlt]];
    try (exists Σ1, M1, N; split; [econstructor; [exact Hs | constructor] | split; assumption]);
    try lia.
  destruct (IH Σ1 M1 B ltac:(lia) (preservation _ _ _ _ _ Hs _ _ HT)) as [Σ' [M' [N [HM [H1 H2]]]]].
  - intros Σ2 M2 H. apply Hd. econstructor; eassumption.
  - exists Σ', M', N. split; [econstructor; eassumption |]. rewrite He. split; assumption.
Qed.

(* counted realizer steps *)
Inductive ustepsn : nat -> uc -> uc -> Prop :=
| USn0 M : ustepsn 0 M M
| USnS n M M' M'' : M ⤳ M' -> ustepsn n M' M'' -> ustepsn (S n) M M''.

Lemma usteps_n M N : M ⤳* N -> exists n, ustepsn n M N.
Proof. induction 1; [exists 0; constructor | destruct IHusteps as [n Hn]; exists (S n); econstructor; eassumption]. Qed.

(* two counted runs from the same start: the shorter is a prefix of the longer *)
Lemma ustepsn_prefix m X A : ustepsn m X A -> forall k B, ustepsn k X B ->
  (k <= m /\ ustepsn (m - k) B A) \/ (m <= k /\ ustepsn (k - m) A B).
Proof.
  induction 1 as [X | m X X1 A Hs H IH]; intros k B HB.
  - right. split; [lia |]. rewrite PeanoNat.Nat.sub_0_r. exact HB.
  - inversion HB as [| k' ? X2 ? Hs2 HB2]; subst.
    + left. split; [lia |]. cbn. econstructor; eassumption.
    + rewrite (ustep_det _ _ _ Hs2 Hs) in HB2. destruct (IH _ _ HB2) as [[Hk H'] | [Hk H']];
        [left | right]; (split; [lia | cbn; exact H']).
Qed.

Lemma ustepsn_usteps n M N : ustepsn n M N -> M ⤳* N.
Proof. induction 1; [constructor | econstructor; eassumption]. Qed.

Lemma erase_div_aux k : forall Σ M B N,
  L ∣ Σ ∣ [] ⊢c M : B ->
  (forall Σ1 M1, ⟨Σ ∣ M⟩ ↦* ⟨Σ1 ∣ M1⟩ -> exists Σ2 M2, ⟨Σ1 ∣ M1⟩ ↦ ⟨Σ2 ∣ M2⟩) ->
  ustepsn k (erc M) N -> exists N', N ⤳ N'.
Proof.
  induction k as [k IH] using Wf_nat.lt_wf_ind. intros Σ M B N HT Hd Hk.
  destruct (erase_progress (ntappC M) Σ M B (le_n _) HT Hd) as [Σ' [M' [X [HM [H1 H2]]]]].
  inversion Hk as [| k' ? N1 ? Hs1 Hk']; subst; [exists X; exact H1 |].
  rewrite (ustep_det _ _ _ Hs1 H1) in Hk'.
  destruct (usteps_n _ _ H2) as [m Hm].
  destruct (ustepsn_prefix _ _ _ Hm _ _ Hk') as [[Hle HNA] | [Hle HAN]].
  - destruct (PeanoNat.Nat.eq_dec k' m) as [-> | Hne].
    + rewrite PeanoNat.Nat.sub_diag in HNA. inversion HNA; subst.
      apply (IH 0 ltac:(lia) Σ' M' B (erc M')).
      * eapply steps_typed; eassumption.
      * intros Σ1 M1 H. apply Hd. eapply steps_trans; eassumption.
      * constructor.
    + inversion HNA as [| j ? N2 ? Hs3 _]; [lia |]. exists N2. exact Hs3.
  - apply (IH (k' - m) ltac:(lia) Σ' M' B N).
    + eapply steps_typed; eassumption.
    + intros Σ1 M1 H. apply Hd. eapply steps_trans; eassumption.
    + exact HAN.
Qed.

Theorem erase_diverges P : L ∣ [] ∣ [] ⊢c P : TObs -> diverges P ->
  forall N, erc P ⤳* N -> exists N', N ⤳ N'.
Proof.
  intros HP Hd N HN. destruct (usteps_n _ _ HN) as [k Hk].
  exact (erase_div_aux k [] P TObs N HP Hd Hk).
Qed.

(* a computation whose every pure reduct steps purely observes nothing *)
Lemma pure_div_no_observes n s M T : execution n s M T ->
  (forall N, M ⤳* N -> exists N', N ⤳ N') -> False.
Proof.
  induction 1 as [s T HT | n s M s1 M1 T H E IH]; intros Hd.
  - destruct (Hd T (USt_refl _)) as [N' HN]. exact (uterm_no_ustep _ _ HT HN).
  - destruct (Hd M (USt_refl _)) as [N' HN]. inversion H as [? ? ? P | ? ? ? ? Q]; subst.
    + apply IH. intros N HN1. apply Hd. econstructor; eassumption.
    + exact (estep_no_ustep _ _ _ _ _ Q _ HN).
Qed.

Corollary erase_halts_observes P b s :
  L ∣ [] ∣ [] ⊢c P : TObs -> halts P b -> observes s (erc P) (UHalt (erv b)).
Proof.
  intros HP H. apply (usteps_observes s _ _ (erase_halts P b HP H)).
  exists 0. constructor. constructor.
Qed.

Corollary erase_errs_observes P s : L ∣ [] ∣ [] ⊢c P : TObs -> errs P -> observes s (erc P) UErr.
Proof.
  intros HP H. apply (usteps_observes s _ _ (erase_errs P HP H)).
  exists 0. constructor. constructor.
Qed.

Corollary erase_diverges_observes P s T : L ∣ [] ∣ [] ⊢c P : TObs -> diverges P -> ~ observes s (erc P) T.
Proof. intros HP H [n E]. exact (pure_div_no_observes _ _ _ _ E (erase_diverges P HP H)). Qed.
