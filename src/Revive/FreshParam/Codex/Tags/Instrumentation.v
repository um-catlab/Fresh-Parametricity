(* Instrument every value-type application in a whole FPL program. The added
   case arguments are private. Native allocations and tests still see the
   same equality pattern, including when instrumentation evaluates a pending
   application before the next native allocation. *)
From Stdlib Require Import List Lia PeanoNat.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Ground Require Export Outcomes.
From Revive.FreshParam.Codex.Nominal Require Export Replay.
Import ListNotations.

Definition head M := match M with App _ _ | TAppV _ _ | TAppC _ _ => false | _ => true end.
Inductive prepared : cm -> cm -> Prop :=
| p_head M : head M = true -> prepared M (trc M)
| p_arg M P v : prepared M P -> prepared (App M v) (App P (trv v))
| p_tyC M P B : prepared M P -> prepared (TAppC M B) (TAppC P (trC B))
| p_tyV M P A n : prepared M P -> prepared (TAppV M A) (App (TAppV P (trV A)) (VName n)).

Lemma ready_spine M : forall L P, residual M P ->
 exists k K Q, path k L P K Q /\ prepared M Q.
Proof.
 induction M; intros L P HR;
  try solve [inversion HR; subst; eexists 0,L,_; split; [constructor|apply p_head;reflexivity]].
 - destruct (arg_inv _ _ _ HR) as (Q & -> & HQ). destruct (IHM L Q HQ) as (k & K & Z & Hz & HP).
   exists k,K,(App Z (trv v)). split; [eapply (path_ctx (fun z => App z (trv v))); [intros;now apply S_App|exact Hz]|now constructor].
 - destruct (prepare _ _ _ L HR) as (i & J & Q & n & Hi & HQ).
   destruct (IHM J Q HQ) as (k & K & Z & Hz & HP).
   exists (i+k),K,(App (TAppV Z (trV v)) (VName n)). split; [|now constructor].
   eapply path_cat; [exact Hi|]. eapply (path_ctx (fun z=> App (TAppV z (trV v)) (VName n))); [intros;now apply S_App,S_AppV|exact Hz].
 - destruct (comp_arg_inv _ _ _ HR) as (Q & -> & HQ). destruct (IHM L Q HQ) as (k & K & Z & Hz & HP).
   exists k,K,(TAppC Z (trC c)). split; [eapply (path_ctx (fun z=>TAppC z (trC c))); [intros;now apply S_AppC|exact Hz]|now constructor].
Qed.

Lemma prepared_step L M K N : step L M K N -> forall P, prepared M P ->
 exists J Q, advances L P J Q /\ length J = length K /\ residual N Q.
Proof.
 induction 1; intros P HP; inversion HP; subst; try discriminate;
  repeat match goal with H : prepared (Lam _ _) _ |- _ => inversion H; subst; clear H
                       | H : prepared (TLamV _) _ |- _ => inversion H; subst; clear H
                       | H : prepared (TLamC _) _ |- _ => inversion H; subst; clear H
                       | H : prepared Err _ |- _ => inversion H; subst; clear H end.
 all: try solve [eexists Σ,(trc _); split; [apply advance1;constructor|split;constructor]].
 all: try solve [eexists Σ,(trc _); split; [rewrite tr_vsub1;apply advance1;constructor|split;constructor]].
 all: try solve [eexists Σ,(trc _); split; [rewrite tr_vsub2;apply advance1;constructor|split;constructor]].
 all: try solve [eexists Σ,(trc _); split; [rewrite tr_tsubC;apply advance1;constructor|split;constructor]].
 all: try solve [eexists Σ,_; split; [apply beta_fresh|split;constructor]].
 all: try solve [exists Σ,Err; split; [apply advance1;constructor|split;[reflexivity|exact (code Err)]]].
 - exists Σ,(trc (vsubst1 M (VThunk (Fix B M)))); split; [rewrite tr_vsub1;apply advance1,S_Fix|split;constructor].
 - exists (Σ++[trV A]),(trc (vsubst1 M (VName (length Σ)))). split; [rewrite tr_vsub1;apply advance1,S_New|split;[now rewrite !length_app|constructor]].
 - exists Σ,(trc N). split; [apply advance1,S_NoMatch;assumption|split;constructor].
 - destruct (IHstep _ ltac:(eassumption)) as (J & Q & Hs & Hj & Hq).
   exists J,(App Q (trv V)). split; [eapply (advance_ctx (fun z=>App z _)); [intros; now apply S_App|exact Hs]|auto using arg].
 - destruct (IHstep _ ltac:(eassumption)) as (J & Q & Hs & Hj & Hq).
   eexists J,(App (TAppV Q _) _). split; [eapply (advance_ctx (fun z=>App (TAppV z _) _)); [intros;now apply S_App,S_AppV|exact Hs]|auto using case_arg].
 - destruct (IHstep _ ltac:(eassumption)) as (J & Q & Hs & Hj & Hq).
   eexists J,(TAppC Q _). split; [eapply (advance_ctx (fun z=>TAppC z _)); [intros; now apply S_AppC|exact Hs]|auto using comp_arg].
 - exists Σ,Err. split; [exists 1; econstructor; [apply S_App,S_ErrAppV|econstructor; [apply S_ErrApp|constructor]]|split;[reflexivity|exact (code Err)]].
Qed.

Definition coincide (L : list vty) (f g : nat -> nat) := forall i, i < length L -> f i=g i.
Lemma atoms_scoped :
 (forall L Γ v A, FPL ∣ L ∣ Γ ⊢v v : A -> forall f g, coincide L f g -> atomsV f v = atomsV g v) /\
 (forall L Γ m B, FPL ∣ L ∣ Γ ⊢c m : B -> forall f g, coincide L f g -> atomsC f m = atomsC g m).
Proof.
 apply typed_ind; cbn; intros; f_equal; eauto.
 all: try solve [match goal with IH: forall _ _, coincide (shiftV _) _ _ -> _ |- _ =>
   apply IH; intros i Hi; unfold shiftV in Hi; rewrite length_map in Hi;auto end].
 all: try solve [match goal with IH: forall _ _, coincide (shiftC _) _ _ -> _ |- _ =>
   apply IH; intros i Hi; unfold shiftC in Hi; rewrite length_map in Hi;auto end].
 match goal with E : nth_error _ _ = Some _ |- _ => match goal with H : coincide _ _ _ |- _ =>
   apply H;apply nth_error_Some;congruence end end.
Qed.

Lemma heap_increases L M K N : step L M K N -> length L <= length K.
Proof. induction 1; try lia; rewrite length_app;cbn;lia. Qed.
Lemma path_grows k L M K N : path k L M K N -> length L <= length K.
Proof. induction 1; [lia|pose proof (heap_increases _ _ _ _ H);lia]. Qed.
Definition fits (L K : list vty) f := forall i, i < length L -> f i < length K.
Lemma fits_future f L K : injective f -> future f L K -> fits L K f.
Proof.
 intros Hinj F i Hi. destruct (Nat.lt_ge_cases (f i) (length K)); auto.
 pose proof (F (f i-length K)) as E.
 replace (length K + (f i - length K)) with (f i) in E by lia. apply Hinj in E. lia.
Qed.
Definition configuration L M K P := exists f, injective f /\ fits L K f /\ residual (atomsC f M) P.
Lemma simulate_native L M L1 N : step L M L1 N -> forall Γ B, FPL ∣ L ∣ Γ ⊢c M : B ->
 forall K P, configuration L M K P -> exists K1 Q, advances K P K1 Q /\ configuration L1 N K1 Q.
Proof.
 intros Hs Γ B HT K P (f & Hin & HF & HR).
 destruct (ready_spine _ K _ HR) as (k & J & Z & Hk & HZ).
 pose proof (path_grows _ _ _ _ _ Hk) as Hg.
 pose (g := continue_names (length L) (length J) f).
 assert (Hig : injective g) by (apply continue_injective; [intros i Hi; specialize (HF i Hi);lia|eauto]).
 assert (HC : coincide L f g).
 { intros i Hi. unfold g,continue_names. apply Nat.ltb_lt in Hi. now rewrite Hi. }
 rewrite (proj2 atoms_scoped _ _ _ _ HT f g HC) in HZ.
 destruct (replay_step _ _ _ _ _ Hs Hig J (continue_future L J f)) as (J1 & Hre & Hf).
 destruct (prepared_step _ _ _ _ Hre _ HZ) as (K1 & Q & Hq & Hl & HQ).
 exists K1,Q;split; [eapply prefix_advance; eassumption|]. exists g. split; [exact Hig|].
 split; [intros i Hi;rewrite Hl; apply (fits_future _ _ _ Hig Hf),Hi|exact HQ].
Qed.

Lemma config_observation L o K P : configuration L (observation o) K P -> P=observation o.
Proof. intros (f & _ & _ & H). rewrite atoms_observation in H. destruct o; inversion H; reflexivity. Qed.
Lemma native_forward L M Lf O : steps L M Lf O -> forall o, O=observation o ->
 FPL ∣ L ∣ [] ⊢c M : TObs -> forall K P, configuration L M K P -> reaches K P o.
Proof.
 induction 1; intros o -> HT K P Hco.
 - rewrite (config_observation _ _ _ _ Hco). exists K;constructor.
 - destruct (simulate_native _ _ _ _ H _ _ HT _ _ Hco) as (J & Q & [i Hs] & HQ).
   destruct (IHsteps _ eq_refl (preservation _ _ _ _ _ H _ _ HT) _ _ HQ) as (Jf & Hj).
   destruct (to_path _ _ _ _ Hj) as (j & Hj'). exists Jf. eapply from_path,path_cat; eassumption.
Qed.
Lemma native_terminal L M : FPL ∣ L ∣ [] ⊢c M : TObs -> terminal M -> exists o, M=observation o.
Proof.
 intros HT Ht. destruct (terminal_obs _ _ _ HT Ht) as [[b ->]| ->]; [|exists error;reflexivity].
 inversion HT; subst. match goal with HB : _ ∣ _ ∣ _ ⊢v _ : TBool |- _ =>
 destruct (canon_bool _ _ _ HB) as [->| ->]; [exists yes|exists no];reflexivity end.
Qed.
Lemma native_backward k : forall K P Kf o, path k K P Kf (observation o) ->
 forall L M, FPL ∣ L ∣ [] ⊢c M : TObs -> configuration L M K P -> reaches L M o.
Proof.
 induction k as [k IH] using Wf_nat.lt_wf_ind. intros K P Kf o Hrun L M HT Hco.
 destruct (progress _ _ _ _ HT) as [Ht|(L1 & N & Hs)].
 - destruct (native_terminal _ _ HT Ht) as (a & ->). rewrite (config_observation _ _ _ _ Hco) in Hrun.
   assert (T : terminal (observation a)) by (destruct a;constructor).
   pose proof (terminal_path_eq _ _ _ _ _ T Hrun) as E. exists L;rewrite <-E; constructor.
 - destruct (simulate_native _ _ _ _ Hs _ _ HT _ _ Hco) as (J & Q & [i Hi] & HQ).
   assert (T : terminal (observation o)) by (destruct o;constructor).
   destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hrun T) as (j & E & Hj).
   destruct (IH j ltac:(lia) _ _ _ _ Hj _ _ (preservation _ _ _ _ _ Hs _ _ HT) HQ) as (Lf & Hf).
   exists Lf;econstructor;eassumption.
Qed.
Lemma atoms_identity :
 (forall v, atomsV id v = v) /\ (forall m, atomsC id m=m).
Proof. apply atom_ind;cbn;intros;f_equal;auto. Qed.
Theorem whole_program L M : FPL ∣ L ∣ [] ⊢c M : TObs -> agree_observations L M L (trc M).
Proof.
 intro HT. assert (H : configuration L M L (trc M)).
 { exists id; split; [intros i j E;exact E|]. split; [intros i Hi;exact Hi|].
   rewrite (proj2 atoms_identity); constructor. }
 intro o;split;intros (K & Hrun).
 - exact (native_forward _ _ _ _ Hrun _ eq_refl HT _ _ H).
 - destruct (to_path _ _ _ _ Hrun) as (k & Hk). exact (native_backward _ _ _ _ _ Hk _ _ HT H).
Qed.
Print Assumptions whole_program.
