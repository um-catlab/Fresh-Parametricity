(* Reflection, reduced to the commands. A realizer state is a copy-labelled native term M
   compiled against a closed table D; erased by f, it is on the native run from P. Extra
   holds what the commands need: the certified state, the copies' places on the run, and
   the saved items. Given that each command keeps the invariant and eats script, an
   outcome the realizer observes is native: quiet stretches are followed by Follow.v and
   Copies.v, and a terminal is the native outcome (Ticks.v).
   What is left for reflect is the hypothesis command, for an Extra that certified scripts
   give, and the start. *)

From Stdlib Require Import List Lia Wf_nat.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO Require Import Library.
From Revive.FreshParam.TODO.Replay Require Import Labels Code Follow Copies State Ticks.
Import ListNotations.

(* ---------- Runs of the realizer along pure steps ---------- *)

Lemma exec_pure n s R R' T : R ⤳ R' -> execution n s R T -> exists n', n = S n' /\ execution n' s R' T.
Proof.
  intros Hs E. inversion E as [? ? HT | n' ? ? s1 M1 ? Hs' E']; subst.
  - exfalso. exact (uterm_no_step s T s R' HT (S_Pure _ _ _ Hs)).
  - destruct (step_det _ _ _ _ _ _ (S_Pure _ _ _ Hs) Hs') as [<- <-]. eauto.
Qed.

Lemma exec_usteps n s R R' T : R ⤳* R' -> execution n s R T -> exists n', n' <= n /\ execution n' s R' T.
Proof.
  intros H. revert n. induction H as [M | M M1 M2 Hs _ IH]; intros n E; [exists n; auto |].
  destruct (exec_pure _ _ _ _ _ Hs E) as (n' & -> & E'). destruct (IH _ E') as (n'' & Hle & E'').
  exists n''. split; [lia | exact E''].
Qed.

(* ---------- Programs name no copies ---------- *)

Lemma map_agree ℓ f :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> (forall n, n < length Σ -> f n = n) -> mapV f V = V) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> (forall n, n < length Σ -> f n = n) -> mapC f M = M).
Proof.
  apply (typed_ind ℓ); intros; cbn [mapV mapC]; try reflexivity; try (f_equal; auto; fail).
  1: f_equal; match goal with E : nth_error _ _ = Some _, Hag : forall _, _ < _ -> _ |- _ =>
       apply Hag, nth_error_Some; congruence end.
  all: f_equal; apply H; intros k Hk; apply H0; unfold shiftV, shiftC in Hk; rewrite ?length_map in Hk; exact Hk.
Qed.

Lemma map_program f P : program P -> mapC f P = P.
Proof. intros HP. apply (proj2 (map_agree L_OSum f) _ _ _ _ HP). cbn. lia. Qed.

(* ---------- The induction ---------- *)

Lemma mapV_bool f V b : mapV f V = b -> b = VTru \/ b = VFls -> V = b.
Proof. intros E [-> | ->]; destruct V; cbn in E; try discriminate; reflexivity. Qed.

Section Reflection.
Variable P : cm.
Hypothesis HP : program P.

Variable Extra : script -> (nat -> copyInfo) -> (nat -> nat) -> cm -> Prop.

Definition Inv (s : script) (D : nat -> copyInfo) (f : nat -> nat) (M : cm) : Prop :=
  (forall k, entry_closed (D k)) /\ (exists t Σ, run_t [] P t Σ (mapC f M)) /\ Extra s D f M.

(* a step that touches no name keeps what the commands need *)
Hypothesis extra_step : forall s D f Σ M M',
  Extra s D f M -> ~ at_name M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ ∣ M'⟩ -> Extra s D f M'.

(* each command keeps the invariant, and eats script *)
Hypothesis command : forall s D f M T,
  Inv s D f M -> at_name M -> obs T -> observes s (compC (copyLib D) M) T ->
  exists s' D' f' M', length s' < length s /\ Inv s' D' f' M' /\ observes s' (compC (copyLib D') M') T.

Theorem reflect_inv s D f M o :
  Inv s D f M -> observes s (compC (copyLib D) M) (terminal_of o) -> native P o.
Proof.
  revert D f M. induction s as [s IHs] using (well_founded_induction (well_founded_ltof _ (@length bool))).
  intros D f M HI [n E]. revert M HI E.
  induction n as [n IHn] using lt_wf_ind. intros M.
  induction M as [M IHm] using (well_founded_induction (well_founded_ltof _ ntappC)).
  intros HI E. destruct HI as (Hc & (t & Σ & Hr) & Hx).
  pose proof (copyLib_closed D Hc) as HD.
  pose proof (steps_typed _ _ _ _ _ (run_t_steps _ _ _ _ _ Hr) _ HP) as HT.
  destruct (classic_at_name M) as [HA | HA].
  - (* a command *)
    destruct (command s D f M (terminal_of o) (conj Hc (conj (ex_intro _ t (ex_intro _ Σ Hr)) Hx)) HA
                (obs_terminal_of o) (ex_intro _ n E)) as (s' & D' & f' & M' & Hlt & HI' & HO').
    exact (IHs s' Hlt D' f' M' HI' HO').
  - destruct (progress _ _ _ _ HT) as [Hterm | (Σ' & X & Hs)].
    + (* a terminal *)
      apply (state_outcome D f P t Σ M s o Hr); [| exists n; exact E].
      destruct (terminal_obs _ _ _ HT Hterm) as [[b Eb] | Ee].
      * rewrite Eb in HT. inversion HT; subst.
        match goal with Hv : _ ∣ _ ∣ _ ⊢v b : TBool |- _ => pose proof (canon_bool _ _ _ Hv) as Hb end.
        destruct M; cbn in Eb; try discriminate. inversion Eb as [Eb']. subst.
        destruct (mapV_bool f _ _ eq_refl Hb) as [];
          destruct Hb as [Hb | Hb]; rewrite Hb in *; [left | right; left]; f_equal; apply (mapV_bool f _ _ Hb); auto.
      * destruct M; cbn in Ee; try discriminate. right; right; reflexivity.
    + (* a step that touches no name *)
      destruct (map_reflect f _ _ _ _ Hs HA) as (M1 & Hs1 & ->).
      destruct (comp_sim _ _ _ _ _ HD Hs1) as [HA' | (-> & [[N [H1 H2]] | [He Hlt]])]; [contradiction | |].
      * destruct (exec_pure _ _ _ _ _ H1 E) as (n' & -> & E').
        destruct (exec_usteps _ _ _ _ _ H2 E') as (n'' & Hle & E'').
        apply (IHn n'' ltac:(lia) M1); [| exact E''].
        split; [exact Hc | split; [| exact (extra_step _ _ _ _ _ _ Hx HA Hs1)]].
        exists t, Σ. apply (run_t_snoc _ _ _ _ _ _ _ Hr); [| exact Hs].
        intros HM. apply HA, (at_name_map f), at_match_name, HM.
      * apply (IHm M1 Hlt); [| rewrite <- He; exact E].
        split; [exact Hc | split; [| exact (extra_step _ _ _ _ _ _ Hx HA Hs1)]].
        exists t, Σ. apply (run_t_snoc _ _ _ _ _ _ _ Hr); [| exact Hs].
        intros HM. apply HA, (at_name_map f), at_match_name, HM.
Qed.

(* the start: the program itself, compiled against any closed table *)
Definition emptyEntry : copyInfo := Copy' emptyWait emptyPay [] Ω.

Lemma emptyEntry_closed : entry_closed emptyEntry.
Proof. split; [intros σ; reflexivity | split; [intros σ; reflexivity | split; [constructor | intros σ; reflexivity]]]. Qed.

Corollary reflect_start s o :
  Extra s (fun _ => emptyEntry) id P ->
  observes s (compC (libOf allocV) P) (terminal_of o) -> native P o.
Proof.
  intros Hx HO. apply (reflect_inv s (fun _ => emptyEntry) id P o).
  - split; [intros k; apply emptyEntry_closed | split; [| exact Hx]].
    exists 0, []. rewrite map_program by exact HP. constructor.
  - rewrite (comp_program _ (libOf allocV)) by (reflexivity || exact HP). exact HO.
Qed.

End Reflection.
