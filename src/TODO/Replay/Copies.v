(* Native terms that name copies. A realizer run can hold several copies of one name at
   once: a saved payload was built before a revisit, so it names the copies of that visit.
   To follow such a run natively, let the case names of a native term name copies, and let
   f send each copy to its name. mapC f erases the copies, giving the native program.
   Every step that touches no name, and every match, commutes with this erasure. A match
   between two copies of one name is a match, even when the copies differ. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Determinism.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO.Replay Require Import Follow.
Import ListNotations.

Fixpoint mapV (f : nat -> nat) (V : vl) : vl :=
  match V with
  | var_vl n => var_vl n
  | VTru => VTru
  | VFls => VFls
  | VPair V W => VPair (mapV f V) (mapV f W)
  | VThunk M => VThunk (mapC f M)
  | VInj s V => VInj (mapV f s) (mapV f V)
  | VCase n => VCase (f n)
  end
with mapC (f : nat -> nat) (M : cm) : cm :=
  match M with
  | Force V => Force (mapV f V)
  | Lam A M => Lam A (mapC f M)
  | App M V => App (mapC f M) (mapV f V)
  | TLamV M => TLamV (mapC f M)
  | TAppV M A => TAppV (mapC f M) A
  | TLamC M => TLamC (mapC f M)
  | TAppC M B => TAppC (mapC f M) B
  | RecB V M N => RecB (mapV f V) (mapC f M) (mapC f N)
  | RecProd V M => RecProd (mapV f V) (mapC f M)
  | Halt V => Halt (mapV f V)
  | Err => Err
  | Fix B M => Fix B (mapC f M)
  | New A M => New A (mapC f M)
  | RecOSum s V M N => RecOSum (mapV f s) (mapV f V) (mapC f M) (mapC f N)
  end.

(* ---------- Erasing copies commutes with substitution ---------- *)

Section Map.
Variable f : nat -> nat.

Lemma map_ren :
  (forall V ξv ξc ξx, mapV f (ren_vl ξv ξc ξx V) = ren_vl ξv ξc ξx (mapV f V)) /\
  (forall M ξv ξc ξx, mapC f (ren_cm ξv ξc ξx M) = ren_cm ξv ξc ξx (mapC f M)).
Proof.
  apply vl_cm_ind_e; intros; cbn; try reflexivity;
    repeat match goal with H : forall _ _ _, _ = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

Lemma map_up σ σ' : (forall n, mapV f (σ n) = σ' n) -> forall n, mapV f (up_vl_vl σ n) = up_vl_vl σ' n.
Proof.
  intros H [|n]; [reflexivity |]. unfold up_vl_vl, funcomp. cbn. rewrite (proj1 map_ren), H. reflexivity.
Qed.

Lemma map_upV σ σ' : (forall n, mapV f (σ n) = σ' n) -> forall n, mapV f (up_vty_vl σ n) = up_vty_vl σ' n.
Proof. intros H n. unfold up_vty_vl, funcomp. rewrite (proj1 map_ren), H. reflexivity. Qed.

Lemma map_upC σ σ' : (forall n, mapV f (σ n) = σ' n) -> forall n, mapV f (up_cty_vl σ n) = up_cty_vl σ' n.
Proof. intros H n. unfold up_cty_vl, funcomp. rewrite (proj1 map_ren), H. reflexivity. Qed.

Lemma map_subst_gen :
  (forall V τv τc σ σ', (forall n, mapV f (σ n) = σ' n) -> mapV f (subst_vl τv τc σ V) = subst_vl τv τc σ' (mapV f V)) /\
  (forall M τv τc σ σ', (forall n, mapV f (σ n) = σ' n) -> mapC f (subst_cm τv τc σ M) = subst_cm τv τc σ' (mapC f M)).
Proof.
  apply vl_cm_ind_e; intros; cbn; try reflexivity; try (apply H; fail);
    try (f_equal; eauto using map_up, map_upV, map_upC; fail).
Qed.

Lemma map_subst M τv τc σ : mapC f (subst_cm τv τc σ M) = subst_cm τv τc (funcomp (mapV f) σ) (mapC f M).
Proof. apply (proj2 map_subst_gen). reflexivity. Qed.

Lemma map_vsubst1 M V : mapC f (vsubst1 M V) = vsubst1 (mapC f M) (mapV f V).
Proof. unfold vsubst1. rewrite map_subst. apply ext_cm; intros [|n]; reflexivity. Qed.

Lemma map_vsubst2 M V W : mapC f (vsubst2 M V W) = vsubst2 (mapC f M) (mapV f V) (mapV f W).
Proof. unfold vsubst2. rewrite map_subst. apply ext_cm; intros [|[|n]]; reflexivity. Qed.

Lemma map_tsubstV M A : mapC f (tsubstV M A) = tsubstV (mapC f M) A.
Proof. unfold tsubstV. rewrite map_subst. apply ext_cm; intros n; reflexivity. Qed.

Lemma map_tsubstC M B : mapC f (tsubstC M B) = tsubstC (mapC f M) B.
Proof. unfold tsubstC. rewrite map_subst. apply ext_cm; intros n; reflexivity. Qed.

(* ---------- Steps ---------- *)

Lemma at_name_map M : at_name (mapC f M) -> at_name M.
Proof. induction M; cbn; intros H; inversion H; subst; constructor; auto. Qed.

Lemma map_at_name M : at_name M -> at_name (mapC f M).
Proof. induction 1; cbn; constructor; auto. Qed.

(* a step that touches no name commutes with erasing copies *)
Lemma map_step Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ~ at_name M -> ⟨Σ ∣ mapC f M⟩ ↦ ⟨Σ' ∣ mapC f M'⟩.
Proof.
  induction 1; intros HN; cbn [mapC mapV];
    rewrite ?map_vsubst1, ?map_vsubst2, ?map_tsubstV, ?map_tsubstC; cbn [mapC mapV];
    try (exfalso; apply HN; constructor; fail); try (constructor; fail);
    constructor; apply IHstep; intros H'; apply HN; constructor; exact H'.
Qed.

Lemma map_quiet Σ M M' : quiet Σ M M' -> quiet Σ (mapC f M) (mapC f M').
Proof.
  induction 1 as [| Σ M M1 M2 HN Hs _ IH]; [constructor |].
  apply (Q_step _ _ (mapC f M1)); [intros H; apply HN, at_name_map, H | apply map_step; assumption | exact IH].
Qed.

(* and the erased program can step only that way *)
Lemma map_back Σ M Σ1 M1 Σ2 X : ~ at_name M ->
  ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ -> ⟨Σ ∣ mapC f M⟩ ↦ ⟨Σ2 ∣ X⟩ -> Σ2 = Σ1 /\ X = mapC f M1.
Proof.
  intros HN H1 H2. destruct (Determinism.step_det _ _ _ _ (map_step _ _ _ _ H1 HN) _ _ H2) as [-> ->]. auto.
Qed.

(* if the erased program steps, without touching a name, so does the copy-labelled one *)
Lemma map_lift Σ M Σ' X : ⟨Σ ∣ mapC f M⟩ ↦ ⟨Σ' ∣ X⟩ -> ~ at_name M -> exists M', ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩.
Proof.
  revert Σ' X. induction M; intros Σ' X Hs HN; cbn [mapC] in Hs; inversion Hs; subst;
    try (exfalso; apply HN; constructor; fail).
  all: try match goal with
       | H : mapV f ?V = _ |- _ => destruct V; cbn in H; try discriminate; inversion H; subst
       | H : _ = mapV f ?V |- _ => destruct V; cbn in H; try discriminate; inversion H; subst
       | H : mapC f ?M = _ |- _ => destruct M; cbn in H; try discriminate; inversion H; subst
       | H : _ = mapC f ?M |- _ => destruct M; cbn in H; try discriminate; inversion H; subst
       end.
  all: try (eexists; constructor; fail).
  all: match goal with Hs' : ⟨_ ∣ mapC f ?M0⟩ ↦ ⟨_ ∣ _⟩ |- _ =>
         destruct (IHM _ _ Hs') as [M'' HM'']; [intros Ha; apply HN; constructor; exact Ha |];
         eexists; first [eapply S_App; exact HM'' | eapply S_AppV; exact HM'' | eapply S_AppC; exact HM'']
       end.
Qed.

(* so a step of the erased program that touches no name is the erasure of a step *)
Lemma map_reflect Σ M Σ' X : ⟨Σ ∣ mapC f M⟩ ↦ ⟨Σ' ∣ X⟩ -> ~ at_name M ->
  exists M', ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ /\ X = mapC f M'.
Proof.
  intros Hs HN. destruct (map_lift _ _ _ _ Hs HN) as [M' HM'].
  destruct (map_back _ _ _ _ _ _ HN HM' Hs) as [_ ->]. eauto.
Qed.

(* a match: copies of one name match *)
Lemma map_match Σ n m V M N : f n = f m ->
  ⟨Σ ∣ mapC f (RecOSum (VCase n) (VInj (VCase m) V) M N)⟩ ↦ ⟨Σ ∣ mapC f (vsubst1 M V)⟩.
Proof. intros E. cbn [mapC mapV]. rewrite map_vsubst1, E. constructor. Qed.

Lemma map_nomatch Σ n m V M N : f n <> f m ->
  ⟨Σ ∣ mapC f (RecOSum (VCase n) (VInj (VCase m) V) M N)⟩ ↦ ⟨Σ ∣ mapC f N⟩.
Proof. intros E. cbn [mapC mapV]. constructor. exact E. Qed.

(* an allocation: a copy k of the new name |Σ| *)
Lemma map_new Σ A M k : f k = length Σ ->
  ⟨Σ ∣ mapC f (New A M)⟩ ↦ ⟨(Σ ++ [A]) ∣ mapC f (vsubst1 M (VCase k))⟩.
Proof. intros E. cbn [mapC]. rewrite map_vsubst1. cbn [mapV]. rewrite E. constructor. Qed.

Lemma map_nplug H M : mapC f (nplug H M) =
  nplug (map (fun F => match F with FApp V => FApp (mapV f V) | F => F end) H) (mapC f M).
Proof. revert M. induction H as [|[V|A|B] H IH]; intros M; cbn; [reflexivity | ..]; rewrite IH; reflexivity. Qed.

End Map.
