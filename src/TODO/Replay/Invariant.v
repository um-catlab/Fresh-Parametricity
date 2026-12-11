(* The invariant reflection needs (README.md): what a certified script, its table of copies,
   and the native run say about a realizer state. Defined here, with the quiet case: a step
   that touches no name keeps it. The command cases are what is left of reflect. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO Require Import Library.
From Revive.FreshParam.TODO.Replay Require Import Labels Code Script Methods Match Follow Copies State Ticks Reflect.
Import ListNotations.

(* a step that touches no name does not read the store *)
Lemma quiet_store Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ~ at_name M ->
  Σ' = Σ /\ forall Σ2, ⟨Σ2 ∣ M⟩ ↦ ⟨Σ2 ∣ M'⟩.
Proof.
  induction 1; intros HN; try (exfalso; apply HN; constructor; fail);
    try (split; [reflexivity | intros; constructor; fail]).
  all: destruct IHstep as [-> IH]; [intros Ha; apply HN; constructor; exact Ha |];
       split; [reflexivity | intros Σ2; constructor; apply IH].
Qed.

(* a term typed in Σ names only case names below |Σ| *)
Lemma typed_below ℓ :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> belowV (length Σ) V) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> belowC (length Σ) M).
Proof.
  apply (typed_ind ℓ); intros; cbn [belowV belowC] in *; repeat split; auto.
  all: try (apply nth_error_Some; congruence).
  all: unfold shiftV, shiftC in *; rewrite ?length_map in *; assumption.
Qed.

Section Invariant.
Variable P : cm.

(* copy k was made by an allocation on the native run *)
Definition placed (f : nat -> nat) (D : nat -> copyInfo) (k : nat) (c : copy) : Prop :=
  f k = supply (born c) /\
  exists H0 A0 M0 Σk,
    run_t [] P (tick (born c)) Σk (mapC f (nplug H0 (New A0 M0))) /\ length Σk = supply (born c) /\
    belowC k (nplug H0 (New A0 M0)) /\
    chere (D k) = compH (copyLib D) H0 /\ cbody (D k) = compC (copyLib D) M0.

(* what copy k holds came from the match at its tick *)
Definition saved (f : nat -> nat) (D : nat -> copyInfo) (k : nat) (c : copy) : Prop :=
  match held c with
  | nothing => cwait (D k) = emptyWait /\ cpay (D k) = emptyPay
  | payload u => cwait (D k) = emptyWait /\
      exists W H0 q0 p0 V0 M0 N0 Σu,
        cpay (D k) = single (compV (copyLib D) W) /\ belowV k W /\
        belowC k (matchAt H0 q0 p0 V0 M0 N0) /\
        run_t [] P (tick u) Σu (mapC f (matchAt H0 q0 p0 V0 M0 N0)) /\
        f p0 = f k /\ mapV f W = mapV f V0
  | receiver u => cpay (D k) = emptyPay /\
      exists H0 q0 p0 V0 M0 N0 Σu,
        cwait (D k) = waiterOf (escape (compH (copyLib D) H0)) (UThunk (ULam (compC (copyLib D) M0))) /\
        belowC k (matchAt H0 q0 p0 V0 M0 N0) /\
        run_t [] P (tick u) Σu (mapC f (matchAt H0 q0 p0 V0 M0 N0)) /\ length Σu = supply u /\
        f q0 = f k
  end.

Definition Extra (s : script) (D : nat -> copyInfo) (f : nat -> nat) (M : cm) : Prop :=
  exists a d cs,
    follows (State a d) cs /\ s = encode cs /\
    belowC (length d) M /\
    (exists Σ, run_t [] P (tick a) Σ (mapC f M) /\ length Σ = supply a) /\
    (forall k c, nth_error d k = Some c -> placed f D k c /\ saved f D k c) /\
    (forall k, length d <= k -> D k = emptyEntry).

(* the quiet case *)
Theorem extra_step s D f Σ M M' :
  Extra s D f M -> ~ at_name M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ ∣ M'⟩ -> Extra s D f M'.
Proof.
  intros (a & d & cs & Hf & Es & Hb & (Σe & Hr & HΣ) & Hd & He) HN Hs.
  exists a, d, cs. split; [exact Hf | split; [exact Es | split; [exact (below_step _ _ _ _ _ Hs HN Hb) |]]].
  split; [| split; [exact Hd | exact He]].
  exists Σe. split; [| exact HΣ].
  destruct (quiet_store _ _ _ _ Hs HN) as [_ Hall].
  apply (run_t_snoc _ _ _ _ _ _ _ Hr); [intros HM; apply HN, (at_name_map f), at_match_name, HM |].
  apply map_step; [apply Hall | exact HN].
Qed.

(* the start: a certified script, and the program itself *)
Lemma extra_start s : program P -> certified s -> Extra s (fun _ => emptyEntry) id P.
Proof.
  intros HP (cs & Hf & ->). exists (Point 0 0), [], cs. split; [exact Hf | split; [reflexivity |]].
  split; [| split; [| split; [intros k c E; destruct k; discriminate | intros; reflexivity]]].
  - exact (proj2 (typed_below L_OSum) _ _ _ _ HP).
  - exists []. rewrite map_program by exact HP. split; [constructor | reflexivity].
Qed.

(* ---------- Older copies keep their facts as the table grows ---------- *)

Lemma below_matchAt k H q p V M N :
  belowC k (matchAt H q p V M N) <->
  belowH k H /\ q < k /\ p < k /\ belowV k V /\ belowC k M /\ belowC k N.
Proof. unfold matchAt. rewrite below_nplug. cbn [belowC belowV]. tauto. Qed.

Lemma keep_old f f' D D' k c :
  (forall j, j <= k -> f j = f' j) -> (forall j, j <= k -> D j = D' j) ->
  placed f D k c -> saved f D k c -> placed f' D' k c /\ saved f' D' k c.
Proof.
  intros Ef ED Hp Hs.
  assert (Ef' : forall j, j < k -> f j = f' j) by (intros; apply Ef; lia).
  assert (ED' : forall j, j < k -> D j = D' j) by (intros; apply ED; lia).
  assert (Ek : D' k = D k) by (symmetry; apply ED; lia).
  split.
  - destruct Hp as (Hf & H0 & A0 & M0 & Σk & Hr & HΣ & Hb & Hh & Hbody).
    split; [rewrite <- Ef by lia; exact Hf |].
    pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbM]. cbn [belowC] in HbM.
    exists H0, A0, M0, Σk. split; [rewrite <- (moved_map f f' k _ Ef' Hb); exact Hr |].
    split; [exact HΣ | split; [exact Hb |]].
    rewrite Ek. split; [rewrite Hh; apply compH_below with k; assumption |].
    rewrite Hbody. apply (moved_comp D D' k); assumption.
  - unfold saved in *. rewrite Ek. destruct (held c) as [| u | u].
    + exact Hs.
    + destruct Hs as (Hwait & H0 & q0 & p0 & V0 & M0 & N0 & Σu & Hw & Hb & Hr & HΣu & Hq).
      split; [exact Hwait |]. exists H0, q0, p0, V0, M0, N0, Σu.
      pose proof Hb as Hb'. apply below_matchAt in Hb' as (HbH & Hq0 & Hp0 & HbV & HbM & HbN).
      split; [rewrite Hw; rewrite (compH_below D D' k H0 ED' HbH), (moved_comp D D' k M0 ED' HbM); reflexivity |].
      split; [exact Hb |]. split; [rewrite <- (moved_map f f' k _ Ef' Hb); exact Hr |].
      split; [exact HΣu |]. rewrite <- !Ef by lia. exact Hq.
    + destruct Hs as (Hwait & W & H0 & q0 & p0 & V0 & M0 & N0 & Σu & Hpay & HbW & Hb & Hr & Hp' & HW).
      split; [exact Hwait |]. exists W, H0, q0, p0, V0, M0, N0, Σu.
      pose proof Hb as Hb'. apply below_matchAt in Hb' as (HbH & Hq0 & Hp0 & HbV & HbM & HbN).
      split; [rewrite Hpay; f_equal; apply (proj1 (comp_below D D' k ED') W HbW) |].
      split; [exact HbW | split; [exact Hb |]]. split; [rewrite <- (moved_map f f' k _ Ef' Hb); exact Hr |].
      split; [rewrite <- !Ef by lia; exact Hp' |].
      rewrite <- (proj1 (map_below f f' k Ef') W HbW), <- (proj1 (map_below f f' k Ef') V0 HbV). exact HW.
Qed.

(* ---------- The create case ---------- *)

Fixpoint scH (m : nat) (H : list nframe) : Prop :=
  match H with [] => True | FApp V :: H => scV m V /\ scH m H | _ :: H => scH m H end.

Lemma sc_nplug m H M : scC m (nplug H M) <-> scH m H /\ scC m M.
Proof.
  revert M. induction H as [|[V|A|B] H IH]; intros M; cbn [nplug scH]; [tauto | ..];
    rewrite IH; cbn [scC]; tauto.
Qed.

Lemma compH_closed l H : lib_closed l -> scH 0 H -> Forall closed_v (compH l H).
Proof.
  intros Hl. induction H as [|[V|A|B] H IH]; cbn [scH compH]; intros Hs; auto.
  destruct Hs. constructor; [apply comp_sc_closed |]; auto.
Qed.

Lemma body_closed l M : lib_closed l -> scC 1 M -> forall σ, subst_uc (up_uv_uv σ) (compC l M) = compC l M.
Proof.
  intros Hl HM σ. apply (proj2 (comp_sc l Hl) M 1); [exact HM |].
  intros [|n] Hn; [reflexivity | lia].
Qed.

(* the erased state is typed, so the state is closed *)
Lemma state_sc P' t Σ f M : program P' -> run_t [] P' t Σ (mapC f M) -> scC 0 M.
Proof.
  intros HP Hr. pose proof (steps_typed _ _ _ _ _ (run_t_steps _ _ _ _ _ Hr) _ HP) as HT.
  rewrite <- (proj2 (sc_map f)). exact (proj2 (typed_sc L_OSum) _ _ _ _ HT).
Qed.

Definition upd {X : Type} (g : nat -> X) (n : nat) (x : X) : nat -> X :=
  fun j => if Nat.eqb j n then x else g j.

Lemma upd_eq {X} (g : nat -> X) n x : upd g n x n = x.
Proof. unfold upd. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_ne {X} (g : nat -> X) n x j : j <> n -> upd g n x j = g j.
Proof. intros H. unfold upd. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma command_create (HP : program P) s D f H A M0 T :
  Inv P Extra s D f (nplug H (New A M0)) -> obs T ->
  observes s (compC (copyLib D) (nplug H (New A M0))) T ->
  exists s' D' f' M', length s' < length s /\ Inv P Extra s' D' f' M' /\
    observes s' (compC (copyLib D') M') T.
Proof.
  intros (Hc & _ & (a & d & cs & Hf & -> & Hb & (Σe & Hr & HΣ) & Hd & He)) HT HO.
  pose proof (copyLib_closed D Hc) as HD.
  destruct cs as [|c cs'].
  { exfalso. exact (state_alloc_exhausted D H A M0 T HO). }
  change (encode (c :: cs')) with (bits c ++ encode cs') in HO |- *.
  destruct (state_alloc_only_create D H A M0 c (encode cs') T HO) as [p ->].
  inversion Hf as [| ? ? st' ? Hrule Hf']; subst. inversion Hrule; subst.
  set (n := length d) in *.
  pose proof (state_sc P (tick a) Σe f _ HP Hr) as Hsc.
  apply sc_nplug in Hsc as [HscH HscM]. cbn [scC] in HscM.
  pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbM]. cbn [belowC] in HbM.
  set (e := Copy' emptyWait emptyPay (compH (copyLib D) H) (compC (copyLib D) M0)).
  set (D' := upd D n e). set (f' := upd f n (supply a)).
  assert (AD : forall j, j < n -> D j = D' j) by (intros j Hj; symmetry; apply upd_ne; lia).
  assert (AF : forall j, j < n -> f j = f' j) by (intros j Hj; symmetry; apply upd_ne; lia).
  assert (Hc' : forall k, entry_closed (D' k)).
  { intros k. unfold D'. destruct (Nat.eq_dec k n) as [-> | Hne]; [rewrite upd_eq | rewrite upd_ne by exact Hne; apply Hc].
    split; [intros σ; reflexivity | split; [intros σ; reflexivity | split]].
    - apply compH_closed; assumption.
    - apply body_closed; assumption. }
  pose proof (copyLib_closed D' Hc') as HD'.
  assert (EH : compH (copyLib D) H = compH (copyLib D') H) by (apply compH_below with n; assumption).
  assert (EM : compC (copyLib D) M0 = compC (copyLib D') M0) by (apply (moved_comp D D' n); assumption).
  assert (En : D' n = Copy' emptyWait emptyPay (compH (copyLib D') H) (compC (copyLib D') M0))
    by (assert (Ee : D' n = e) by apply upd_eq; rewrite Ee; unfold e; rewrite EH, EM; reflexivity).
  assert (Hr' : run_t [] P (tick a) Σe (mapC f' (nplug H (New A M0))))
    by (rewrite <- (moved_map f f' n _ AF Hb); exact Hr).
  exists (encode cs'), D', f', (nplug H (vsubst1 M0 (VCase n))).
  split; [rewrite length_app; cbn [bits enc repeat app length]; lia |].
  split.
  - split; [exact Hc' |]. split.
    + exists (tick a), (Σe ++ [A]). apply run_alloc; [unfold f'; rewrite upd_eq; symmetry; exact HΣ | exact Hr'].
    + exists (Point (tick a) (S (supply a))), (d ++ [Copy a nothing]), cs'.
      split; [exact Hf' | split; [reflexivity |]].
      split.
      { rewrite length_app. cbn [length]. apply below_nplug. split.
        - apply (below_mono_H n); [lia | exact HbH].
        - apply below_vsubst1; [apply (proj2 (below_mono n (n + 1) ltac:(lia))); exact HbM | cbn; lia]. }
      split; [exists (Σe ++ [A]); split;
              [apply run_alloc; [unfold f'; rewrite upd_eq; symmetry; exact HΣ | exact Hr'] |
               rewrite length_app, HΣ; cbn; lia] |].
      split.
      { intros k c E. destruct (Nat.lt_ge_cases k n) as [Hk | Hk].
        - rewrite nth_error_app1 in E by exact Hk. destruct (Hd k c E) as [Hp Hs].
          apply (keep_old f f' D D' k c); [intros; apply AF; lia | intros; apply AD; lia | exact Hp | exact Hs].
        - rewrite nth_error_app2 in E by exact Hk.
          match type of E with nth_error _ ?m = _ => destruct m as [|j] eqn:Ek end; [| exfalso; cbn in E; destruct j; cbn in E; discriminate].
          cbn in E. inversion E; subst c. assert (k = n) as -> by lia. split.
          + split; [unfold f'; rewrite upd_eq; reflexivity |].
            exists H, A, M0, Σe. split; [exact Hr' | split; [exact HΣ | split; [exact Hb |]]].
            rewrite En. split; reflexivity.
          + cbn [saved held]. rewrite En. split; reflexivity. }
      intros k Hk. rewrite length_app in Hk. cbn [length] in Hk. unfold D'. rewrite upd_ne by lia. apply He. lia.
  - rewrite <- (state_create_copy D' HD' H A M0 n (encode cs') T HT En).
    rewrite <- (moved_comp D D' n _ AD Hb). exact HO.
Qed.

(* ---------- The match cases ---------- *)

Lemma typed_nplug ℓ Σ H R B : ℓ ∣ Σ ∣ [] ⊢c nplug H R : B -> exists B', ℓ ∣ Σ ∣ [] ⊢c R : B'.
Proof.
  induction H as [|F H IH] in R, B |- *; intros HT; [eauto |].
  destruct F; cbn [nplug] in HT; destruct (IH _ _ HT) as [B' HF]; inversion HF; subst; eauto.
Qed.

(* the match in a state on the run is between copies *)
Lemma match_shape P' t Σ f H s0 V0 M0 N0 : program P' ->
  run_t [] P' t Σ (mapC f (nplug H (RecOSum s0 V0 M0 N0))) ->
  exists q p V, s0 = VCase q /\ V0 = VInj (VCase p) V.
Proof.
  intros HP Hr. pose proof (steps_typed _ _ _ _ _ (run_t_steps _ _ _ _ _ Hr) _ HP) as HT.
  rewrite map_nplug in HT. destruct (typed_nplug _ _ _ _ _ HT) as [B HR]. cbn [mapC] in HR.
  inversion HR; subst.
  match goal with Hs : _ ∣ _ ∣ [] ⊢v mapV f s0 : TCase _, Hv : _ ∣ _ ∣ [] ⊢v mapV f V0 : TOSum |- _ =>
    destruct (canon_case _ _ _ _ Hs) as [n En]; destruct (canon_osum _ _ _ Hv) as (m & W & Em) end.
  destruct s0; cbn in En; try discriminate.
  destruct V0; cbn in Em; try discriminate. inversion Em as [[E1 E2]].
  match goal with E1 : mapV f ?V1 = VCase _ |- _ => destruct V1; cbn in E1; try discriminate end. eauto.
Qed.

Lemma name_of d k c : nth_error d k = Some c -> name d k = Some (supply (born c)).
Proof. intros E. unfold name. rewrite E. reflexivity. Qed.

(* miss: the copies belong to different names *)
Lemma command_miss (HP : program P) s D f H q p V M0 N0 a b cs' T :
  Inv P Extra s D f (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0)) ->
  (exists a0 d, follows (State a0 d) (miss a b :: cs') /\ s = encode (miss a b :: cs') /\
     belowC (length d) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0)) /\
     (exists Σ, run_t [] P (tick a0) Σ (mapC f (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0))) /\ length Σ = supply a0) /\
     (forall k c, nth_error d k = Some c -> placed f D k c /\ saved f D k c) /\
     (forall k, length d <= k -> D k = emptyEntry)) ->
  observes s (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0))) T ->
  exists s' D' f' M', length s' < length s /\ Inv P Extra s' D' f' M' /\
    observes s' (compC (copyLib D') M') T.
Proof.
  intros (Hc & _ & _) (a0 & d & Hf & -> & Hb & (Σe & Hr & HΣ) & Hd & He) HO.
  change (encode (miss a b :: cs')) with (bits (miss a b) ++ encode cs') in HO |- *.
  apply state_miss in HO as (-> & -> & HO).
  inversion Hf as [| ? ? st' ? Hrule Hf']; subst. inversion Hrule as [| ? ? ? ? ns nr Ens Enr Hne | | | |]; subst.
  pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbR]. cbn [belowC belowV] in HbR.
  destruct HbR as (Hq & (Hp & HbV) & HbM & HbN).
  exists (encode cs'), D, f, (nplug H N0).
  split; [rewrite length_app; cbn [bits enc repeat app length]; lia |].
  split; [| exact HO].
  assert (Hfq : f q = nr /\ f p = ns).
  { unfold name in Ens, Enr.
    destruct (nth_error d p) as [cp|] eqn:Ep; [| discriminate]. destruct (nth_error d q) as [cq|] eqn:Eq; [| discriminate].
    cbn in Ens, Enr. inversion Ens; inversion Enr; subst.
    destruct (Hd p cp Ep) as [[Hfp _] _]. destruct (Hd q cq Eq) as [[Hfq _] _]. auto. }
  destruct Hfq as [Hfq Hfp].
  pose proof (run_miss f [] P (tick a0) Σe H q p V M0 N0 ltac:(rewrite Hfq, Hfp; auto) Hr) as Hr'.
  split; [exact Hc |]. split; [exists (S (tick a0)), Σe; exact Hr' |].
  exists (next a0), d, cs'. split; [exact Hf' | split; [reflexivity |]].
  split; [apply below_nplug; split; assumption |].
  split; [exists Σe; split; [exact Hr' | exact HΣ] |].
  split; [exact Hd | exact He].
Qed.

(* the labels a deliver names are the match's copies *)
Lemma deliver_labels D H q p V M N a b rest T :
  observes (bits (deliver a b) ++ rest) (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T ->
  a = p /\ b = q.
Proof.
  rewrite comp_nplug, comp_match. cbn [bits]. rewrite <- !app_assoc, match_recv, recv_deliver.
  intros (r1 & r2 & E1 & E2 & _). apply strip_enc_inv in E1 as [-> ->]. apply strip_enc_inv in E2 as [-> _]. auto.
Qed.

(* the saved match and the current one are the same native match *)
Lemma same_match f t Σ Σ' H q p V M N H0 q0 p0 V0 M0 N0 :
  run_t [] P t Σ (mapC f (matchAt H q p V M N)) -> run_t [] P t Σ' (mapC f (matchAt H0 q0 p0 V0 M0 N0)) ->
  Σ = Σ' /\ mapH f H = mapH f H0 /\ f q = f q0 /\ f p = f p0 /\ mapV f V = mapV f V0 /\
  mapC f M = mapC f M0 /\ mapC f N = mapC f N0.
Proof.
  intros Hr Hr0. unfold matchAt in *.
  destruct (one_match_per_tick _ _ _ _ _ _ _ Hr Hr0) as [<- EX];
    [rewrite map_nplug; apply at_match_nplug; constructor | rewrite map_nplug; apply at_match_nplug; constructor |].
  rewrite !map_nplug in EX. cbn [mapC mapV] in EX.
  apply nplug_inj in EX as [EH ER]; [| exact I | exact I]. inversion ER. auto 8.
Qed.

(* deliver: the receiver's copy carries the payload saved at this match *)
Lemma command_deliver s D f H q p V M0 N0 a0 d a b cs' T :
  (forall k, entry_closed (D k)) ->
  follows (State a0 d) (deliver a b :: cs') -> s = encode (deliver a b :: cs') ->
  belowC (length d) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0)) ->
  (exists Σ, run_t [] P (tick a0) Σ (mapC f (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0))) /\ length Σ = supply a0) ->
  (forall k c, nth_error d k = Some c -> placed f D k c /\ saved f D k c) ->
  (forall k, length d <= k -> D k = emptyEntry) ->
  observes s (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0))) T ->
  exists s' D' f' M', length s' < length s /\ Inv P Extra s' D' f' M' /\
    observes s' (compC (copyLib D') M') T.
Proof.
  intros Hc Hf -> Hb (Σe & Hr & HΣ) Hd He HO.
  change (encode (deliver a b :: cs')) with (bits (deliver a b) ++ encode cs') in HO |- *.
  destruct (deliver_labels _ _ _ _ _ _ _ _ _ _ _ HO) as [-> ->].
  inversion Hf as [| ? ? st' ? Hrule Hf']; subst.
  inversion Hrule as [| | ? ? ? ? bq u Eq Etick | | |]; subst.
  destruct (Hd q _ Eq) as [_ Hs]. unfold saved in Hs. cbn [held] in Hs.
  destruct Hs as (_ & W & H0 & q0 & p0 & V0 & M1 & N1 & Σu & Hpay & HbW & Hb0 & Hr0 & Hp0 & HW).
  pose proof (copyLib_closed D Hc) as HD.
  rewrite (state_deliver D HD H q p V W M0 N0 p q (encode cs') T Hpay) in HO. destruct HO as (_ & _ & HO).
  rewrite Etick in Hr0.
  destruct (same_match f _ _ _ H q p V M0 N0 H0 q0 p0 V0 M1 N1 Hr Hr0) as (_ & _ & _ & Efp & EfV & _).
  pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbR]. cbn [belowC belowV] in HbR.
  destruct HbR as (Hq & (Hp & HbV) & HbM & HbN).
  pose proof (run_deliver f [] P (tick a0) Σe H q p V W M0 N0 ltac:(rewrite Efp; symmetry; exact Hp0)
                ltac:(rewrite HW; symmetry; exact EfV) Hr) as Hr'.
  exists (encode cs'), D, f, (nplug H (vsubst1 M0 W)).
  split; [rewrite length_app; cbn [bits enc repeat app length]; lia |].
  split; [| exact HO].
  split; [exact Hc |]. split; [exists (S (tick a0)), Σe; exact Hr' |].
  exists (next a0), d, cs'. split; [exact Hf' | split; [reflexivity |]].
  split; [apply below_nplug; split; [exact HbH | apply below_vsubst1; [exact HbM |]] |].
  { apply (proj1 (below_mono q (length d) ltac:(lia))), HbW. }
  split; [exists Σe; split; [exact Hr' | exact HΣ] |].
  split; [exact Hd | exact He].
Qed.

Lemma take_labels D H q p V M N a rest T :
  observes (bits (take a) ++ rest) (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T ->
  a = p.
Proof.
  rewrite comp_nplug, comp_match. unfold matchOf, dictOf.
  run_to (compH (copyLib D) H) (match_start (sendOf q (cwait (D q)) (cpay (D q)) (escape (chere (D q))) (UThunk (ULam (cbody (D q)))))
    (recvOf q (cwait (D q)) (cpay (D q)) (escape (chere (D q))) (UThunk (ULam (cbody (D q)))))
    (sendOf p (cwait (D p)) (cpay (D p)) (escape (chere (D p))) (UThunk (ULam (cbody (D p)))))
    (recvOf p (cwait (D p)) (cpay (D p)) (escape (chere (D p))) (UThunk (ULam (cbody (D p)))))
    (compV (copyLib D) V) (compC (copyLib D) M) (compC (copyLib D) N)).
  cbn [bits]. rewrite <- !app_assoc, send_take.
  intros (r & E & _). apply strip_enc_inv in E as [-> _]. reflexivity.
Qed.

(* take: the sender's copy holds the receiver saved at this match *)
Lemma command_take s D f H q p V M0 N0 a0 d a cs' T : obs T ->
  (forall k, entry_closed (D k)) ->
  follows (State a0 d) (take a :: cs') -> s = encode (take a :: cs') ->
  belowC (length d) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0)) ->
  (exists Σ, run_t [] P (tick a0) Σ (mapC f (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0))) /\ length Σ = supply a0) ->
  (forall k c, nth_error d k = Some c -> placed f D k c /\ saved f D k c) ->
  (forall k, length d <= k -> D k = emptyEntry) ->
  observes s (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M0 N0))) T ->
  exists s' D' f' M', length s' < length s /\ Inv P Extra s' D' f' M' /\
    observes s' (compC (copyLib D') M') T.
Proof.
  intros HT Hc Hf -> Hb (Σe & Hr & HΣ) Hd He HO.
  change (encode (take a :: cs')) with (bits (take a) ++ encode cs') in HO |- *.
  pose proof (take_labels _ _ _ _ _ _ _ _ _ _ HO) as ->.
  inversion Hf as [| ? ? st' ? Hrule Hf']; subst.
  inversion Hrule as [| | | | | ? ? ? bp u Ep Etick]; subst.
  destruct (Hd p _ Ep) as [_ Hs]. unfold saved in Hs. cbn [held] in Hs.
  destruct Hs as (_ & H0 & q0 & p0 & V0 & M1 & N1 & Σu & Hw & Hb0 & Hr0 & HΣu & Hq0).
  pose proof (copyLib_closed D Hc) as HD.
  rewrite (state_take_native D HD H q p V M0 N0 H0 M1 p (encode cs') T HT Hw) in HO. destruct HO as (_ & HO).
  rewrite <- Etick in Hr.
  destruct (same_match f _ _ _ H q p V M0 N0 H0 q0 p0 V0 M1 N1 Hr Hr0) as (<- & _ & Efq & _).
  pose proof (run_take f [] P (tick u) Σe Σe H q p V M0 N0 H0 q0 p0 V0 M1 N1
                ltac:(rewrite Efq; exact Hq0) Hr0 Hr) as Hr'.
  assert (Hpd : p < length d) by (apply nth_error_Some; congruence).
  pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbR]. cbn [belowC belowV] in HbR.
  destruct HbR as (Hq & (Hp & HbV) & HbM & HbN).
  apply below_matchAt in Hb0 as (HbH0 & _ & _ & _ & HbM1 & _).
  exists (encode cs'), D, f, (nplug H0 (vsubst1 M1 V)).
  split; [rewrite length_app; cbn [bits enc repeat app length]; lia |].
  split; [| exact HO].
  split; [exact Hc |]. split; [exists (S (tick u)), Σe; exact Hr' |].
  exists (next u), d, cs'. split; [exact Hf' | split; [reflexivity |]].
  split; [apply below_nplug; split |].
  { apply (below_mono_H p); [lia | exact HbH0]. }
  { apply below_vsubst1; [apply (proj2 (below_mono p (length d) ltac:(lia))), HbM1 | exact HbV]. }
  split; [exists Σe; split; [exact Hr' | exact HΣu] |].
  split; [exact Hd | exact He].
Qed.

Lemma push_labels D H q p V M N a c rest T : obs T ->
  observes (bits (push a c) ++ rest) (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T ->
  a = p.
Proof.
  intros HT. rewrite comp_nplug, comp_match. unfold matchOf, dictOf at 2.
  run_to (compH (copyLib D) H) (match_start (sendOf q (cwait (D q)) (cpay (D q)) (escape (chere (D q))) (UThunk (ULam (cbody (D q)))))
    (recvOf q (cwait (D q)) (cpay (D q)) (escape (chere (D q))) (UThunk (ULam (cbody (D q)))))
    (sendOf p (cwait (D p)) (cpay (D p)) (escape (chere (D p))) (UThunk (ULam (cbody (D p)))))
    (recvOf p (cwait (D p)) (cpay (D p)) (escape (chere (D p))) (UThunk (ULam (cbody (D p)))))
    (compV (copyLib D) V) (compC (copyLib D) M) (compC (copyLib D) N)).
  cbn [bits]. rewrite <- !app_assoc, (send_push _ _ _ _ _ _ _ _ _ T HT).
  intros (r & E & _). apply strip_enc_inv in E as [-> _]. reflexivity.
Qed.

Lemma single_closed w : closed_v w -> closed_v (single w).
Proof. intros Hw σ. rewrite subst_single, Hw. reflexivity. Qed.

(* push: save the payload, and go back to the sender's allocation as a new copy *)
Lemma command_push (HP : program P) s D f H q p V M N a0 d a c cs' T : obs T ->
  (forall k, entry_closed (D k)) ->
  follows (State a0 d) (push a c :: cs') -> s = encode (push a c :: cs') ->
  belowC (length d) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N)) ->
  (exists Σ, run_t [] P (tick a0) Σ (mapC f (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) /\ length Σ = supply a0) ->
  (forall k c, nth_error d k = Some c -> placed f D k c /\ saved f D k c) ->
  (forall k, length d <= k -> D k = emptyEntry) ->
  observes s (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T ->
  exists s' D' f' M', length s' < length s /\ Inv P Extra s' D' f' M' /\
    observes s' (compC (copyLib D') M') T.
Proof.
  intros HT Hc Hf -> Hb (Σe & Hr & HΣ) Hd He HO.
  change (encode (push a c :: cs')) with (bits (push a c) ++ encode cs') in HO |- *.
  pose proof (push_labels _ _ _ _ _ _ _ _ _ _ _ HT HO) as ->.
  inversion Hf as [| ? ? st' ? Hrule Hf']; subst.
  inversion Hrule as [| | | | ? ? ? b h Ep |]; subst.
  set (n := length d) in *.
  assert (Hpd : p < n) by (apply nth_error_Some; congruence).
  destruct (Hd p _ Ep) as [(Hfp & H0 & A0 & M0 & Σk & Hrk & HΣk & Hbk & Hh & Hbody) _]. cbn [born] in *.
  pose proof (state_sc P (tick a0) Σe f _ HP Hr) as Hsc.
  apply sc_nplug in Hsc as [_ HscR]. cbn [scC scV] in HscR. destruct HscR as (_ & (_ & HscV) & _).
  pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbR]. cbn [belowC belowV] in HbR.
  destruct HbR as (Hq & (Hp & HbV) & HbM & HbN).
  pose proof Hbk as Hbk'. apply below_nplug in Hbk' as [HbH0 HbN0]. cbn [belowC] in HbN0.
  pose proof (copyLib_closed D Hc) as HD.
  set (e := Copy' emptyWait (single (compV (copyLib D) V)) (chere (D p)) (cbody (D p))).
  set (D' := upd D n e). set (f' := upd f n (supply b)).
  assert (AD : forall j, j < n -> D j = D' j) by (intros j Hj; symmetry; apply upd_ne; lia).
  assert (AF : forall j, j < n -> f j = f' j) by (intros j Hj; symmetry; apply upd_ne; lia).
  assert (Hc' : forall k, entry_closed (D' k)).
  { intros k. unfold D'. destruct (Nat.eq_dec k n) as [-> | Hne]; [rewrite upd_eq | rewrite upd_ne by exact Hne; apply Hc].
    destruct (Hc p) as (_ & _ & Hhere & Hbd).
    split; [intros σ; reflexivity | split; [apply single_closed, comp_sc_closed; assumption | split; assumption]]. }
  pose proof (copyLib_closed D' Hc') as HD'.
  assert (EV : compV (copyLib D) V = compV (copyLib D') V) by exact (proj1 (comp_below D D' n AD) V HbV).
  assert (EH0 : compH (copyLib D) H0 = compH (copyLib D') H0)
    by (apply compH_below with p; [intros; apply AD; lia | exact HbH0]).
  assert (EM0 : compC (copyLib D) M0 = compC (copyLib D') M0)
    by (apply (moved_comp D D' p); [intros; apply AD; lia | exact HbN0]).
  assert (EDp : D' p = D p) by (symmetry; apply AD; exact Hpd).
  assert (Hm : made_at D' p H0 M0) by (unfold made_at; rewrite EDp, Hh, Hbody, EH0, EM0; split; reflexivity).
  assert (En : D' n = Copy' emptyWait (single (compV (copyLib D') V)) (chere (D' p)) (cbody (D' p)))
    by (assert (Ee : D' n = e) by apply upd_eq; rewrite Ee, EDp, <- EV; reflexivity).
  rewrite (moved_comp D D' n _ AD Hb) in HO.
  rewrite (state_push_native D' HD' H q p V M N p n (encode cs') T H0 M0 HT Hm En) in HO.
  destruct HO as (_ & HO).
  assert (Hrk' : run_t [] P (tick b) Σk (mapC f' (nplug H0 (New A0 M0))))
    by (rewrite <- (moved_map f f' p _ ltac:(intros; apply AF; lia) Hbk); exact Hrk).
  assert (Hrn : run_t [] P (tick b) (Σk ++ [A0]) (mapC f' (nplug H0 (vsubst1 M0 (VCase n)))))
    by (apply run_alloc; [unfold f'; rewrite upd_eq; symmetry; exact HΣk | exact Hrk']).
  exists (encode cs'), D', f', (nplug H0 (vsubst1 M0 (VCase n))).
  split; [rewrite length_app; cbn [bits enc repeat app length]; lia |].
  split; [| exact HO].
  split; [exact Hc' |]. split; [exists (tick b), (Σk ++ [A0]); exact Hrn |].
  exists (Point (tick b) (S (supply b))), (d ++ [Copy b (payload a0)]), cs'.
  split; [exact Hf' | split; [reflexivity |]].
  split.
  { rewrite length_app. cbn [length]. apply below_nplug. split.
    - apply (below_mono_H p); [lia | exact HbH0].
    - apply below_vsubst1; [apply (proj2 (below_mono p (n + 1) ltac:(lia))); exact HbN0 | cbn; lia]. }
  split; [exists (Σk ++ [A0]); split; [exact Hrn | rewrite length_app, HΣk; cbn; lia] |].
  split.
  { intros k c E. destruct (Nat.lt_ge_cases k n) as [Hk | Hk].
    - rewrite nth_error_app1 in E by exact Hk. destruct (Hd k c E) as [Hp' Hs'].
      apply (keep_old f f' D D' k c); [intros; apply AF; lia | intros; apply AD; lia | exact Hp' | exact Hs'].
    - rewrite nth_error_app2 in E by exact Hk.
      match type of E with nth_error _ ?m = _ => destruct m as [|j] eqn:Ek end;
        [| exfalso; cbn in E; destruct j; cbn in E; discriminate].
      cbn in E. inversion E; subst c. assert (k = n) as -> by lia. split.
      + split; [unfold f'; rewrite upd_eq; reflexivity |].
        exists H0, A0, M0, Σk. split; [exact Hrk' | split; [exact HΣk | split]].
        * apply (proj2 (below_mono p n ltac:(lia))). exact Hbk.
        * rewrite En, EDp, Hh, Hbody, EH0, EM0. split; reflexivity.
      + cbn [saved held]. rewrite En. split; [reflexivity |].
        exists V, H, q, p, V, M, N, Σe. split; [reflexivity |]. split; [exact HbV |].
        split; [exact Hb |]. split; [unfold matchAt; rewrite <- (moved_map f f' n _ AF Hb); exact Hr |].
        split; [| reflexivity]. rewrite <- (AF p Hpd), Hfp. unfold f'. rewrite upd_eq. reflexivity. }
  intros k Hk. rewrite length_app in Hk. cbn [length] in Hk. unfold D'. rewrite upd_ne by lia. apply He. lia.
Qed.

Lemma pull_labels D H q p V M N a b c rest T : obs T ->
  observes (bits (pull a b c) ++ rest) (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T ->
  a = p /\ b = q.
Proof.
  intros HT. rewrite comp_nplug, comp_match. cbn [bits]. rewrite <- !app_assoc, match_recv.
  unfold dictOf. rewrite (recv_pull _ _ _ _ _ _ _ _ _ _ T HT).
  intros (r1 & r2 & E1 & E2 & _). apply strip_enc_inv in E1 as [-> ->]. apply strip_enc_inv in E2 as [-> _]. auto.
Qed.

Lemma waiterOf_closed e w : closed_v e -> closed_v w -> closed_v (waiterOf e w).
Proof.
  intros He Hw σ. unfold waiterOf. rewrite !(closed_ren _ shift) by assumption.
  cbn [subst_uv subst_uc]. rewrite He, Hw. reflexivity.
Qed.

(* pull: save the receiver, and go back to the receiver's allocation as a new copy *)
Lemma command_pull (HP : program P) s D f H q p V M N a0 d a b0 c cs' T : obs T ->
  (forall k, entry_closed (D k)) ->
  follows (State a0 d) (pull a b0 c :: cs') -> s = encode (pull a b0 c :: cs') ->
  belowC (length d) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N)) ->
  (exists Σ, run_t [] P (tick a0) Σ (mapC f (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) /\ length Σ = supply a0) ->
  (forall k c, nth_error d k = Some c -> placed f D k c /\ saved f D k c) ->
  (forall k, length d <= k -> D k = emptyEntry) ->
  observes s (compC (copyLib D) (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T ->
  exists s' D' f' M', length s' < length s /\ Inv P Extra s' D' f' M' /\
    observes s' (compC (copyLib D') M') T.
Proof.
  intros HT Hc Hf -> Hb (Σe & Hr & HΣ) Hd He HO.
  change (encode (pull a b0 c :: cs')) with (bits (pull a b0 c) ++ encode cs') in HO |- *.
  destruct (pull_labels _ _ _ _ _ _ _ _ _ _ _ _ HT HO) as [-> ->].
  inversion Hf as [| ? ? st' ? Hrule Hf']; subst.
  inversion Hrule as [| | | ? ? ? ? b h Ep | |]; subst.
  set (n := length d) in *.
  assert (Hpd : q < n) by (apply nth_error_Some; congruence).
  destruct (Hd q _ Ep) as [(Hfp & H0 & A0 & M0 & Σk & Hrk & HΣk & Hbk & Hh & Hbody) _]. cbn [born] in *.
  pose proof (state_sc P (tick a0) Σe f _ HP Hr) as Hsc.
  apply sc_nplug in Hsc as [HscH HscR]. cbn [scC scV] in HscR. destruct HscR as (_ & (_ & HscV) & HscM & _).
  pose proof Hb as Hb'. apply below_nplug in Hb' as [HbH HbR]. cbn [belowC belowV] in HbR.
  destruct HbR as (Hq & (Hp & HbV) & HbM & HbN).
  pose proof Hbk as Hbk'. apply below_nplug in Hbk' as [HbH0 HbN0]. cbn [belowC] in HbN0.
  pose proof (copyLib_closed D Hc) as HD.
  set (e := Copy' (waiterOf (escape (compH (copyLib D) H)) (UThunk (ULam (compC (copyLib D) M)))) emptyPay
                  (chere (D q)) (cbody (D q))).
  set (D' := upd D n e). set (f' := upd f n (supply b)).
  assert (AD : forall j, j < n -> D j = D' j) by (intros j Hj; symmetry; apply upd_ne; lia).
  assert (AF : forall j, j < n -> f j = f' j) by (intros j Hj; symmetry; apply upd_ne; lia).
  assert (Hc' : forall k, entry_closed (D' k)).
  { intros k. unfold D'. destruct (Nat.eq_dec k n) as [-> | Hne]; [rewrite upd_eq | rewrite upd_ne by exact Hne; apply Hc].
    destruct (Hc q) as (_ & _ & Hhere & Hbd).
    split; [| split; [intros σ; reflexivity | split; assumption]].
    apply waiterOf_closed; [apply escape_closed, compH_closed; assumption |].
    intros σ. cbn [subst_uv subst_uc]. rewrite body_closed by assumption. reflexivity. }
  pose proof (copyLib_closed D' Hc') as HD'.
  assert (EH : compH (copyLib D) H = compH (copyLib D') H) by (apply compH_below with n; assumption).
  assert (EM : compC (copyLib D) M = compC (copyLib D') M) by (apply (moved_comp D D' n); assumption).
  assert (EH0 : compH (copyLib D) H0 = compH (copyLib D') H0)
    by (apply compH_below with q; [intros; apply AD; lia | exact HbH0]).
  assert (EM0 : compC (copyLib D) M0 = compC (copyLib D') M0)
    by (apply (moved_comp D D' q); [intros; apply AD; lia | exact HbN0]).
  assert (EDp : D' q = D q) by (symmetry; apply AD; exact Hpd).
  assert (Hm : made_at D' q H0 M0) by (unfold made_at; rewrite EDp, Hh, Hbody, EH0, EM0; split; reflexivity).
  assert (En : D' n = Copy' (waiterOf (escape (compH (copyLib D') H)) (UThunk (ULam (compC (copyLib D') M)))) emptyPay
                            (chere (D' q)) (cbody (D' q)))
    by (assert (Ee : D' n = e) by apply upd_eq; rewrite Ee, EDp, <- EH, <- EM; reflexivity).
  rewrite (moved_comp D D' n _ AD Hb) in HO.
  rewrite (state_pull_native D' HD' H q p V M N p q n (encode cs') T H0 M0 HT Hm En) in HO.
  destruct HO as (_ & _ & HO).
  assert (Hrk' : run_t [] P (tick b) Σk (mapC f' (nplug H0 (New A0 M0))))
    by (rewrite <- (moved_map f f' q _ ltac:(intros; apply AF; lia) Hbk); exact Hrk).
  assert (Hrn : run_t [] P (tick b) (Σk ++ [A0]) (mapC f' (nplug H0 (vsubst1 M0 (VCase n)))))
    by (apply run_alloc; [unfold f'; rewrite upd_eq; symmetry; exact HΣk | exact Hrk']).
  exists (encode cs'), D', f', (nplug H0 (vsubst1 M0 (VCase n))).
  split; [rewrite length_app; cbn [bits enc repeat app length]; lia |].
  split; [| exact HO].
  split; [exact Hc' |]. split; [exists (tick b), (Σk ++ [A0]); exact Hrn |].
  exists (Point (tick b) (S (supply b))), (d ++ [Copy b (receiver a0)]), cs'.
  split; [exact Hf' | split; [reflexivity |]].
  split.
  { rewrite length_app. cbn [length]. apply below_nplug. split.
    - apply (below_mono_H q); [lia | exact HbH0].
    - apply below_vsubst1; [apply (proj2 (below_mono q (n + 1) ltac:(lia))); exact HbN0 | cbn; lia]. }
  split; [exists (Σk ++ [A0]); split; [exact Hrn | rewrite length_app, HΣk; cbn; lia] |].
  split.
  { intros k c E. destruct (Nat.lt_ge_cases k n) as [Hk | Hk].
    - rewrite nth_error_app1 in E by exact Hk. destruct (Hd k c E) as [Hp' Hs'].
      apply (keep_old f f' D D' k c); [intros; apply AF; lia | intros; apply AD; lia | exact Hp' | exact Hs'].
    - rewrite nth_error_app2 in E by exact Hk.
      match type of E with nth_error _ ?m = _ => destruct m as [|j] eqn:Ek end;
        [| exfalso; cbn in E; destruct j; cbn in E; discriminate].
      cbn in E. inversion E; subst c. assert (k = n) as -> by lia. split.
      + split; [unfold f'; rewrite upd_eq; reflexivity |].
        exists H0, A0, M0, Σk. split; [exact Hrk' | split; [exact HΣk | split]].
        * apply (proj2 (below_mono q n ltac:(lia))). exact Hbk.
        * rewrite En, EDp, Hh, Hbody, EH0, EM0. split; reflexivity.
      + cbn [saved held]. rewrite En. split; [reflexivity |].
        exists H, q, p, V, M, N, Σe. split; [reflexivity |].
        split; [exact Hb |]. split; [unfold matchAt; rewrite <- (moved_map f f' n _ AF Hb); exact Hr |].
        split; [exact HΣ |]. rewrite <- (AF q Hpd), Hfp. unfold f'. rewrite upd_eq. reflexivity. }
  intros k Hk. rewrite length_app in Hk. cbn [length] in Hk. unfold D'. rewrite upd_ne by lia. apply He. lia.
Qed.

End Invariant.

(* what is left of reflection: each certified command keeps the invariant *)
Definition command_keeps (P : cm) : Prop :=
  forall s D f M T,
    Inv P (Extra P) s D f M -> at_name M -> obs T -> observes s (compC (copyLib D) M) T ->
    exists s' D' f' M', length s' < length s /\ Inv P (Extra P) s' D' f' M' /\
      observes s' (compC (copyLib D') M') T.

Theorem reflect_by_commands P o s : program P -> command_keeps P ->
  certified s -> observes s (compC (libOf allocV) P) (terminal_of o) -> native P o.
Proof.
  intros HP Hc Hs HO.
  apply (reflect_start P HP (Extra P) (extra_step P) Hc s o (extra_start P s HP Hs) HO).
Qed.

(* each certified command keeps the invariant: one case per command *)
Theorem commands_proved P : program P -> command_keeps P.
Proof.
  intros HP s D f M T HI HA HT HO.
  destruct HI as (Hc & Hrun & (a0 & d & cs & Hf & Es & Hb & HΣ & Hd & He)).
  destruct (at_name_plug M HA) as (H & R & -> & [(A & M0 & ->) | (s0 & V0 & M0 & N0 & ->)]).
  - apply (command_create P HP s D f H A M0 T); [| exact HT | exact HO].
    split; [exact Hc | split; [exact Hrun |]]. exists a0, d, cs. auto 6.
  - destruct HΣ as (Σe & Hr & HΣ').
    destruct (match_shape P (tick a0) Σe f H s0 V0 M0 N0 HP Hr) as (q & p & V & -> & ->).
    destruct cs as [|c cs'].
    { subst s. exfalso. exact (state_match_exhausted D H q p V M0 N0 T HO). }
    destruct c as [c | a b | a b | a b c | a c | a].
    + exfalso. subst s. change (encode (create c :: cs')) with (bits (create c) ++ encode cs') in HO.
      exact (state_match_no_create D H q p V M0 N0 c (encode cs') T HO).
    + apply (command_miss P HP s D f H q p V M0 N0 a b cs' T); [| | exact HO].
      * split; [exact Hc | split; [exact Hrun |]]. exists a0, d, (miss a b :: cs').
        split; [exact Hf | split; [exact Es | split; [exact Hb | split; [exists Σe; auto | auto]]]].
      * exists a0, d. split; [exact Hf | split; [exact Es | split; [exact Hb | split; [exists Σe; auto | auto]]]].
    + exact (command_deliver P s D f H q p V M0 N0 a0 d a b cs' T Hc Hf Es Hb
               (ex_intro _ Σe (conj Hr HΣ')) Hd He HO).
    + exact (command_pull P HP s D f H q p V M0 N0 a0 d a b c cs' T HT Hc Hf Es Hb
               (ex_intro _ Σe (conj Hr HΣ')) Hd He HO).
    + exact (command_push P HP s D f H q p V M0 N0 a0 d a c cs' T HT Hc Hf Es Hb
               (ex_intro _ Σe (conj Hr HΣ')) Hd He HO).
    + exact (command_take P s D f H q p V M0 N0 a0 d a cs' T HT Hc Hf Es Hb
               (ex_intro _ Σe (conj Hr HΣ')) Hd He HO).
Qed.
