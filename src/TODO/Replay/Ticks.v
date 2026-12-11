(* One match per tick. A tick counts the matches a run has made. Native runs are
   deterministic, so two runs from one state that have made the same number of matches,
   and both stand at a match, stand at the same match. This is why a saved item, used
   only at the tick where it was saved, meets the match where it was saved. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import OpSem Determinism.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO Require Import Library.
From Revive.FreshParam.TODO.Replay Require Import Follow Copies State.
Import ListNotations.

(* the next step is a match, under a native stack *)
Inductive at_match : cm -> Prop :=
| AM_Match s V M N : at_match (RecOSum s V M N)
| AM_App M V : at_match M -> at_match (App M V)
| AM_AppV M A : at_match M -> at_match (TAppV M A)
| AM_AppC M B : at_match M -> at_match (TAppC M B).

(* a native run that makes t matches *)
Inductive run_t : list vty -> cm -> nat -> list vty -> cm -> Prop :=
| R_refl Σ M : run_t Σ M 0 Σ M
| R_match Σ M Σ1 M1 t Σ2 M2 :
    at_match M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ -> run_t Σ1 M1 t Σ2 M2 -> run_t Σ M (S t) Σ2 M2
| R_other Σ M Σ1 M1 t Σ2 M2 :
    ~ at_match M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ1 ∣ M1⟩ -> run_t Σ1 M1 t Σ2 M2 -> run_t Σ M t Σ2 M2.

Theorem one_match_per_tick Σ M t Σ1 X Σ2 Y :
  run_t Σ M t Σ1 X -> run_t Σ M t Σ2 Y -> at_match X -> at_match Y -> Σ1 = Σ2 /\ X = Y.
Proof.
  intros H1. revert Σ2 Y. induction H1 as [Σ M | Σ M Σa Ma t Σ1 X HM Hs _ IH | Σ M Σa Ma t Σ1 X HM Hs _ IH];
    intros Σ2 Y H2 HX HY.
  - inversion H2; subst; [auto | contradiction].
  - inversion H2 as [| ? ? Σb Mb ? ? ? HM' Hs' Hr | ? ? Σb Mb ? ? ? HM' Hs' Hr]; subst; [| contradiction].
    destruct (Determinism.step_det _ _ _ _ Hs _ _ Hs') as [-> ->]. eauto.
  - inversion H2 as [| ? ? Σb Mb ? ? ? HM' Hs' Hr | ? ? Σb Mb ? ? ? HM' Hs' Hr]; subst; [contradiction | contradiction |].
    destruct (Determinism.step_det _ _ _ _ Hs _ _ Hs') as [-> ->]. eauto.
Qed.

Lemma classic_at_match M : at_match M \/ ~ at_match M.
Proof.
  induction M; try (right; intros H; inversion H; fail); try (left; constructor; fail).
  all: destruct IHM as [H | H]; [left; constructor; exact H | right; intros H'; inversion H'; contradiction].
Qed.

(* every native run makes some number of matches *)
Lemma steps_run_t Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩ -> exists t, run_t Σ M t Σ' M'.
Proof.
  induction 1 as [Σ M | Σ M Σ1 M1 Σ2 M2 Hs _ [t IH]]; [exists 0; constructor |].
  destruct (classic_at_match M) as [HM | HM]; [exists (S t); econstructor 2 | exists t; econstructor 3]; eassumption.
Qed.

Lemma run_t_steps Σ M t Σ' M' : run_t Σ M t Σ' M' -> ⟨Σ ∣ M⟩ ↦* ⟨Σ' ∣ M'⟩.
Proof. induction 1; [constructor | econstructor; eassumption | econstructor; eassumption]. Qed.

(* ---------- Extending a run ---------- *)

Lemma run_t_snoc Σ0 M0 t Σ M Σ' M' :
  run_t Σ0 M0 t Σ M -> ~ at_match M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> run_t Σ0 M0 t Σ' M'.
Proof.
  induction 1; intros HM Hs.
  - econstructor 3; [exact HM | exact Hs | constructor].
  - econstructor 2; eauto.
  - econstructor 3; eauto.
Qed.

Lemma run_t_snoc_match Σ0 M0 t Σ M Σ' M' :
  run_t Σ0 M0 t Σ M -> at_match M -> ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> run_t Σ0 M0 (S t) Σ' M'.
Proof.
  induction 1; intros HM Hs.
  - econstructor 2; [exact HM | exact Hs | constructor].
  - econstructor 2; eauto.
  - econstructor 3; eauto.
Qed.

Lemma at_match_name M : at_match M -> at_name M.
Proof. induction 1; constructor; assumption. Qed.

(* a quiet stretch makes no match: the run stays at its tick *)
Lemma run_t_quiet Σ0 M0 t Σ M M' : run_t Σ0 M0 t Σ M -> quiet Σ M M' -> run_t Σ0 M0 t Σ M'.
Proof.
  intros H Hq. revert H. induction Hq as [| Σ M M1 M2 HN Hs _ IH]; intros H; [exact H |].
  apply IH. apply (run_t_snoc _ _ _ _ _ _ _ H); [intros HM; apply HN, at_match_name, HM | exact Hs].
Qed.

(* ---------- A quiet stretch of a realizer state ---------- *)

(* a realizer state is a copy-labelled term compiled against the table D; erased by f, it is
   on the native run from P at tick t. Along a quiet stretch it stays there, and the realizer
   observes the same *)
Lemma state_quiet D f Σ0 P t Σ M M' s T :
  lib_closed (copyLib D) -> run_t Σ0 P t Σ (mapC f M) -> quiet Σ M M' ->
  run_t Σ0 P t Σ (mapC f M') /\
  (observes s (compC (copyLib D) M) T <-> observes s (compC (copyLib D) M') T).
Proof.
  intros HD Hr Hq. split.
  - exact (run_t_quiet _ _ _ _ _ _ Hr (map_quiet f _ _ _ Hq)).
  - apply usteps_observes. apply (quiet_comp _ Σ); assumption.
Qed.

(* ---------- A match of a realizer state, natively ---------- *)

Lemma step_nplug H Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ⟨Σ ∣ nplug H M⟩ ↦ ⟨Σ' ∣ nplug H M'⟩.
Proof.
  revert M M'. induction H as [|[V|A|B] H IH]; intros M M' Hs; cbn [nplug]; [exact Hs | ..];
    apply IH; constructor; exact Hs.
Qed.

Lemma at_match_nplug H M : at_match M -> at_match (nplug H M).
Proof. revert M. induction H as [|[V|A|B] H IH]; intros M HM; cbn [nplug]; [exact HM | ..]; apply IH; constructor; exact HM. Qed.

Definition matchAt (H : list nframe) (q p : nat) (V : vl) (M N : cm) : cm :=
  nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N).

(* a miss: the copies belong to different names, and the native match falls through *)
Lemma run_miss f Σ0 P t Σ H q p V M N : f q <> f p ->
  run_t Σ0 P t Σ (mapC f (matchAt H q p V M N)) -> run_t Σ0 P (S t) Σ (mapC f (nplug H N)).
Proof.
  intros E Hr. unfold matchAt in Hr. rewrite map_nplug in Hr |- *.
  apply (run_t_snoc_match _ _ _ _ _ _ _ Hr); [apply at_match_nplug; constructor |].
  apply step_nplug. exact (map_nomatch f Σ q p V M N E).
Qed.

(* a delivery of W: the copies belong to one name, and W erases to the native payload *)
Lemma run_deliver f Σ0 P t Σ H q p V W M N : f q = f p -> mapV f W = mapV f V ->
  run_t Σ0 P t Σ (mapC f (matchAt H q p V M N)) -> run_t Σ0 P (S t) Σ (mapC f (nplug H (vsubst1 M W))).
Proof.
  intros E EW Hr. unfold matchAt in Hr. rewrite map_nplug in Hr |- *.
  rewrite map_vsubst1, EW, <- map_vsubst1.
  apply (run_t_snoc_match _ _ _ _ _ _ _ Hr); [apply at_match_nplug; constructor |].
  apply step_nplug. exact (map_match f Σ q p V M N E).
Qed.

(* ---------- A take, natively ---------- *)

Definition frame (F : nframe) (M : cm) : cm :=
  match F with FApp V => App M V | FAppV A => TAppV M A | FAppC B => TAppC M B end.

Lemma nplug_snoc H F M : nplug (H ++ [F]) M = frame F (nplug H M).
Proof. revert M. induction H as [|[] H IH]; intros M; cbn; [destruct F; reflexivity | ..]; apply IH. Qed.

(* not itself an application *)
Definition head_ok (R : cm) : Prop :=
  match R with App _ _ | TAppV _ _ | TAppC _ _ => False | _ => True end.

Lemma nplug_inj H1 H2 R1 R2 : head_ok R1 -> head_ok R2 -> nplug H1 R1 = nplug H2 R2 -> H1 = H2 /\ R1 = R2.
Proof.
  revert H2. induction H1 as [|F1 H1 IH] using rev_ind; intros H2 Ok1 Ok2 E;
    destruct H2 as [|F2 H2 _] using rev_ind.
  - auto.
  - rewrite nplug_snoc in E. cbn in E. subst. destruct F2; contradiction.
  - rewrite nplug_snoc in E. cbn in E. subst. destruct F1; contradiction.
  - rewrite !nplug_snoc in E. destruct F1, F2; cbn in E; inversion E; subst;
      destruct (IH H2 Ok1 Ok2 ltac:(assumption)) as [-> ->]; auto.
Qed.

Definition mapH (f : nat -> nat) (H : list nframe) : list nframe :=
  map (fun F => match F with FApp V => FApp (mapV f V) | F => F end) H.

(* a take: the saved receiver came from the match nplug H0 (case … M0 …) at tick u, and now
   the run is again at a match at tick u, between copies of one name. Both are the same
   native match, so the saved receiver resumes it with the current payload V *)
Lemma run_take f Σ0 P u Σ Σ' H q p V M N H0 q0 p0 V0 M0 N0 : f q = f p ->
  run_t Σ0 P u Σ' (mapC f (matchAt H0 q0 p0 V0 M0 N0)) ->
  run_t Σ0 P u Σ (mapC f (matchAt H q p V M N)) ->
  run_t Σ0 P (S u) Σ (mapC f (nplug H0 (vsubst1 M0 V))).
Proof.
  intros E Hr0 Hr. unfold matchAt in *.
  destruct (one_match_per_tick _ _ _ _ _ _ _ Hr Hr0) as [<- EX];
    [rewrite map_nplug; apply at_match_nplug; constructor | rewrite map_nplug; apply at_match_nplug; constructor |].
  rewrite !map_nplug in EX. cbn [mapC mapV] in EX.
  apply nplug_inj in EX as [EH ER]; [| exact I | exact I]. inversion ER; subst.
  pose proof (run_deliver f Σ0 P u Σ H q p V V M N E eq_refl Hr) as Hd.
  rewrite map_nplug, map_vsubst1 in Hd |- *. fold (mapH f H) in Hd, EH. fold (mapH f H0) in EH |- *.
  rewrite <- EH. match goal with E' : mapC f M = mapC f M0 |- _ => rewrite <- E' end. exact Hd.
Qed.

(* ---------- An allocation, natively ---------- *)

Lemma at_match_new H A M : ~ at_match (nplug H (New A M)).
Proof.
  revert M. induction H as [|F H IH] using rev_ind; intros M HM; [inversion HM |].
  rewrite nplug_snoc in HM. destruct F; cbn in HM; inversion HM; subst; eapply IH; eassumption.
Qed.

(* the allocation of name |Σ|, as copy c. A create is one; a push or a pull revisits one:
   the run, cut where the allocation was, goes on with the new copy *)
Lemma run_alloc f Σ0 P t Σ H A M c : f c = length Σ ->
  run_t Σ0 P t Σ (mapC f (nplug H (New A M))) ->
  run_t Σ0 P t (Σ ++ [A]) (mapC f (nplug H (vsubst1 M (VCase c)))).
Proof.
  intros E Hr. rewrite map_nplug in Hr |- *.
  apply (run_t_snoc _ _ _ _ _ _ _ Hr).
  - intros HM. cbn [mapC] in HM. eapply at_match_new; exact HM.
  - apply step_nplug. exact (map_new f Σ A M c E).
Qed.

(* ---------- The end of a run ---------- *)

(* a realizer state that is a terminal, on the native run from P, observes P's outcome *)
Lemma state_outcome D f P t Σ M s o :
  run_t [] P t Σ (mapC f M) -> M = Halt VTru \/ M = Halt VFls \/ M = Err ->
  observes s (compC (copyLib D) M) (terminal_of o) -> native P o.
Proof.
  intros Hr HM HO. apply run_t_steps in Hr.
  destruct HM as [-> | [-> | ->]]; cbn [compC compV mapC mapV] in HO, Hr;
    apply observes_term in HO; [| constructor | | constructor | | constructor];
    destruct o; cbn in HO; try discriminate; cbn; eexists; exact Hr.
Qed.
