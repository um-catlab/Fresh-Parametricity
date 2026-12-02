(* Reconstruct the universal-dictionary argument for the pure PL calculus.
   The producer is first run with an abstract representation X. A reified
   dictionary has a decoder that is still uniform in X. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Adequacy Derived Translate CtxEquiv.
From Revive.FreshParam.Codex.Pure Require Import Church Factor Return.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Operational Require Import ChurchDictionary.
Import ListNotations.

Definition X := var_vty 0.
Definition weakT := ren_vty shift id.
Definition weakV := ren_vl shift id id.
Definition atB := subst_vl (scons TBool var_vty) var_cty var_vl.
Definition ask f := TAppV (Force f) TBool.
Definition askX f := TAppV (Force (weakV f)) X.

Lemma generic_application B f : [] ⊢PLv f : TU (TAllV B) -> [] ⊢PLc askX f : B.
Proof.
  intro H. pose proof (typed_shiftV _ _ _ _ _ H) as Hw.
  replace B with (vinst (ren_cty (up_ren shift) id B) X) at 1.
  - eapply T_TAppV; [reflexivity|]. apply T_Force, Hw.
  - unfold vinst, X. rewrite renSubst_cty. apply idSubst_cty; intros [|i]; reflexivity.
Qed.
Lemma ask_specialized f : tsubstV (askX f) TBool = ask f.
Proof. unfold tsubstV,askX,ask,weakV; cbn. rewrite renSubst_vl. f_equal; f_equal. apply idSubst_vl; reflexivity. Qed.
Lemma type_instance A B : vinst (FTy A) B = FTy (subst_vty (scons B var_vty) var_cty A).
Proof. unfold vinst,FTy; cbn. do 4 f_equal. rewrite renSubst_vty, substRen_vty. apply ext_vty; intros [|i]; reflexivity. Qed.
Lemma dict_instance Y : subst_vty (scons TBool var_vty) var_cty (dict X (weakT Y)) = dict TBool Y.
Proof.
  unfold dict,converter. cbn [subst_vty subst_cty]. fold (vinst (FTy (weakT Y)) TBool).
  rewrite type_instance. unfold weakT. rewrite renSubst_vty. replace (subst_vty _ _ Y) with Y by (symmetry; apply idSubst_vty; reflexivity).
  change (TProd (TU (TArr TBool (FTy Y))) (TU (TArr Y (vinst (FTy X) TBool))) = dict TBool Y).
  now rewrite type_instance.
Qed.
Lemma solver_typed Y f : [] ⊢PLv f : TU (provider Y) -> [] ⊢PLc ask f : FTy (dict TBool Y).
Proof.
  intro H. rewrite <-dict_instance, <-type_instance. apply T_TAppV; [reflexivity|apply T_Force,H].
Qed.
Lemma specialize_cequiv B m n : cequiv [] m n B -> cequiv [] (tsubstV m TBool) (tsubstV n TBool) (vinst B TBool).
Proof.
  intros H ρ γ γ' Hρ HG. rewrite !erase_tsubstV. apply sem_vinst, H.
  - apply wf_rconsV; [apply (tRV_sat (semV TBool) ρ Hρ)|assumption].
  - intros [|i] A E; discriminate.
Qed.
Lemma ret_specialized A v : tsubstV (ret A v) TBool = ret (subst_vty (scons TBool var_vty) var_cty A) (atB v).
Proof.
  unfold ret,tsubstV,atB; cbn. f_equal; f_equal; f_equal; try (f_equal; f_equal);
    rewrite ?renSubst_vty, ?substRen_vty, ?renSubst_vl, ?substRen_vl;
    first [apply ext_vty|apply ext_vl]; intros [|i]; reflexivity.
Qed.

Lemma cequiv_obs P Q : [] ⊢PLc P : TObs -> [] ⊢PLc Q : TObs -> cequiv [] P Q TObs -> same_outcome P Q.
Proof.
  intros HP HQ H. set (η := PEnv (fun _ => boolPER) (fun _ => obsC)).
  specialize (H (diag η) var_uv var_uv (wf_diag η) ltac:(intros [|i] T E; discriminate)).
  rewrite !instId'_uc in H. apply same_outcome_erase; [exact HP|exact HQ|exact (H [] [] perp_obs)].
Qed.

Lemma call_fund p q A k : [] ⊢PLc p : FTy A -> [] ⊢PLc q : FTy A -> [] ⊢PLv k : TU (TArr A TObs) ->
  cequiv [] p q (FTy A) -> same_outcome (App (TAppC p TObs) k) (App (TAppC q TObs) k).
Proof.
  intros Hp Hq Hk H. apply cequiv_obs.
  - eapply T_App; [rewrite <-FTy_inst; apply T_TAppC; [reflexivity|exact Hp]|exact Hk].
  - eapply T_App; [rewrite <-FTy_inst; apply T_TAppC; [reflexivity|exact Hq]|exact Hk].
  - eapply c_app; [rewrite <-FTy_inst; apply c_tappC, H|apply vrefl,Hk].
Qed.

Definition bit (b : bool) := if b then VTru else VFls.
Definition consume_fields Y b := RecProd (var_vl 0)
  (bind Y TObs (App (Force (var_vl 1)) VTru)
    (bind TBool TObs (App (Force (var_vl 1)) (var_vl 0)) (Halt (bit b)))).
Definition local_call b Y f := bind (dict TBool Y) TObs (ask f) (consume_fields Y b).
Definition consume Y b := VThunk (Lam (dict TBool Y) (consume_fields Y b)).
Lemma dict_PL Y : plV Y = true -> plV (dict X (weakT Y)) = true /\ plV (dict TBool Y) = true.
Proof. intro HY. unfold dict,converter,FTy,weakT,X. cbn. rewrite !(proj1 pl_ren), HY. auto. Qed.
Lemma fields_typed Y b : plV Y = true -> [dict TBool Y] ⊢PLc consume_fields Y b : TObs.
Proof.
  intro HY. apply (T_RecProd _ _ _ _ _ (converter TBool Y) (converter Y TBool)); [apply T_Var;reflexivity|].
  apply T_Bind; [exact HY|reflexivity| |].
  - apply (T_App _ _ _ _ _ TBool); [apply T_Force,T_Var;reflexivity|constructor].
  - apply T_Bind; [reflexivity|reflexivity| |apply T_Halt;destruct b;constructor].
    apply (T_App _ _ _ _ _ Y); [apply T_Force|]; apply T_Var; reflexivity.
Qed.
Lemma consume_typed Y b : plV Y = true -> [] ⊢PLv consume Y b : TU (TArr (dict TBool Y) TObs).
Proof. intro HY. apply T_Thunk,T_Lam; [apply (proj2 (dict_PL Y HY))|now apply fields_typed]. Qed.
Lemma halts_suffix m n b : ⟨[] ∣ m⟩ ↦* ⟨[] ∣ n⟩ -> halts m b -> halts n b.
Proof.
  intros H (L & Hobs). apply to_path in H as (i & Hi). apply to_path in Hobs as (j & Hj).
  destruct (path_terminal_prefix _ _ _ _ _ Hi _ _ _ Hj (Te_Halt b)) as (k & _ & Hk).
  exists L; eapply from_path; exact Hk.
Qed.
Lemma ret_steps A v k : ⟨[] ∣ App (TAppC (ret A v) TObs) k⟩ ↦* ⟨[] ∣ App (Force k) v⟩.
Proof.
  eapply St_step; [apply S_App,S_BetaC|]. cbn [ret tsubstC subst_cm]. eapply St_step; [apply S_Beta|].
  unfold vsubst1,tsubstC; cbn. rewrite renSubst_vl, substSubst_vl.
  replace (subst_vl _ _ _ v) with v by (symmetry; apply idSubst_vl; intros i; reflexivity). constructor.
Qed.
Lemma beta_force A m v : ⟨[] ∣ App (Force (VThunk (Lam A m))) v⟩ ↦* ⟨[] ∣ vsubst1 m v⟩.
Proof. econstructor; [apply S_App,S_Force|]. econstructor; [apply S_Beta|constructor]. Qed.
Definition decoder_body b down := bind TBool TObs
  (App (Force (ren_vl id id shift down)) (var_vl 0)) (Halt (bit b)).
Lemma feed_pair Y b up down : ⟨[] ∣ App (Force (consume Y b)) (VPair up down)⟩ ↦*
  ⟨[] ∣ bind Y TObs (App (Force up) VTru) (decoder_body b down)⟩.
Proof.
  eapply steps_trans; [apply beta_force|]. eapply St_step; [apply S_RecProd|].
  unfold vsubst1,vsubst2,consume_fields,bind,decoder_body. cbn. destruct b; cbn; asimpl; constructor.
Qed.
Lemma feed_value b down y : vsubst1 (decoder_body b down) y =
  bind TBool TObs (App (Force down) y) (Halt (bit b)).
Proof.
  unfold vsubst1,decoder_body,bind. destruct b; cbn; rewrite renSubst_vl.
  replace (subst_vl _ _ _ down) with down by (symmetry; apply idSubst_vl; reflexivity). reflexivity.
  replace (subst_vl _ _ _ down) with down by (symmetry; apply idSubst_vl; reflexivity). reflexivity.
Qed.

Lemma atB_typed A v : [] ⊢PLv v : A -> [] ⊢PLv atB v : subst_vty (scons TBool var_vty) var_cty A.
Proof.
  intro H. apply (proj1 (typed_subst PL) _ _ _ _ H); [split;intros [|i];reflexivity|intros [|i] T E;discriminate].
Qed.
Lemma decoder_body_typed Y b down : [] ⊢PLv down : converter Y TBool -> [Y] ⊢PLc decoder_body b down : TObs.
Proof.
  intros Hd. apply T_Bind; [reflexivity|reflexivity| |apply T_Halt;destruct b;constructor].
  apply (T_App _ _ _ _ _ Y); [apply T_Force,typed_wk,Hd|apply T_Var;reflexivity].
Qed.
Lemma decoder_cannot_halt Y b d y o :
  [] ⊢PLv d : converter (weakT Y) X -> [] ⊢PLv y : Y ->
  ~ halts (bind TBool TObs (App (Force (atB d)) y) (Halt (bit b))) o.
Proof.
  intros Hd Hy. set (p := App (Force d) (weakV y)).
  assert (Hp : [] ⊢PLc p : FTy X).
  { apply (T_App _ _ _ _ _ (weakT Y)); [now apply T_Force|exact (typed_shiftV _ _ _ _ _ Hy)]. }
  pose proof (no_abstract_result p 0 (scons TBool var_vty) (VThunk (Lam TBool (Halt (bit b)))) o Hp) as H.
  unfold p,weakV in H. cbn [subst_cm] in H. rewrite renSubst_vl in H.
  replace (subst_vl _ _ _ y) with y in H by (symmetry;apply idSubst_vl;reflexivity). exact H.
Qed.

Theorem no_source_roundtrip Y f b o : plV Y = true -> [] ⊢PLv f : TU (provider Y) ->
  ~ halts (local_call b Y f) o.
Proof.
  intros HY Hf Hrun. set (A := dict X (weakT Y)). set (p := askX f).
  assert (Hp : [] ⊢PLc p : FTy A) by (apply generic_application,Hf).
  assert (Hk : [] ⊢PLv consume Y b : TU (TArr (dict TBool Y) TObs)) by (apply consume_typed,HY).
  assert (Hc : halts (App (TAppC (subst_cm (scons TBool var_vty) var_cty var_vl p) TObs) (consume Y b)) o).
  { change (halts (App (TAppC (tsubstV (askX f) TBool) TObs) (consume Y b)) o). now rewrite ask_specialized. }
  destruct (halt_after_type_substitution p A _ _ _ Hp Hc) as (v & Hv & Hgeneric).
  pose proof (returned_factor p A v (proj1 (dict_PL Y HY)) Hp Hgeneric) as EQ.
  set (d := reify A v) in *. assert (Hd : [] ⊢PLv d : A) by (apply reify_typed; [apply (proj1 (dict_PL Y HY))|exact Hv]).
  pose proof (specialize_cequiv _ _ _ EQ) as EQb. unfold p,A in EQb. rewrite ask_specialized, ret_specialized, type_instance, !dict_instance in EQb.
  pose proof (atB_typed _ _ Hd) as Hdb. unfold A in Hdb. rewrite dict_instance in Hdb.
  assert (Hret : [] ⊢PLc ret (dict TBool Y) (atB d) : FTy (dict TBool Y)) by
    (apply T_Ret; [apply (proj2 (dict_PL Y HY))|exact Hdb]).
  destruct (call_fund _ _ _ _ (solver_typed _ _ Hf) Hret Hk EQb) as [E _].
  apply (proj1 (E o)) in Hrun. apply (halts_suffix _ _ _ (ret_steps _ _ _)) in Hrun.
  destruct (canon_prod _ _ _ _ _ Hd) as (up & down & Ed).
  rewrite Ed in Hrun, Hd, Hdb. cbn [atB subst_vl] in Hrun,Hdb. inversion Hd; subst. inversion Hdb; subst.
  apply (halts_suffix _ _ _ (feed_pair _ _ _ _)) in Hrun.
  destruct (bind_halts (App (Force (atB up)) VTru) Y (decoder_body b (atB down)) o ltac:(apply (T_App _ _ _ _ _ TBool); [apply T_Force;eassumption|constructor])
    HY ltac:(apply decoder_body_typed;eassumption) Hrun) as (y & Hy & Hdecode).
  rewrite feed_value in Hdecode. eapply decoder_cannot_halt; eassumption.
Qed.
Print Assumptions no_source_roundtrip.
