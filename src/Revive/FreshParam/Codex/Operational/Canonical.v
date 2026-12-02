(* A sufficient condition on exactly one instantiation of the Church dictionary.
   All equalities and quantifiers below are in the existing PL calculus. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLExamples Derived Translate CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import ChurchDictionary Separate.
Import ListNotations.
Open Scope prop_scope.

Definition Y := var_vty 0.
Definition D := dict TBool Y.
Definition encT := converter TBool Y.
Definition decT := converter Y TBool.
Definition Src := TU (provider Y).
Definition K := TU (TArr D TObs).
Definition call (f : vl) := TAppV (Force f) TBool.
Definition runObs p c := App (TAppC p TObs) c.
Definition returns f x d := PEqC (FTy D) (call f) (ret D (VPair x d)).
Definition down y d b := runObs (App (Force d) y) (Separate.k b).

(* Construct proofs for ordinary evaluation-position PL beta steps. Every
   step is justified by an equational rule of PL, also under application. *)
Ltac single_step extra :=
  cbv beta delta [PEqC] iota;
  lazymatch goal with
  | |- deriv ?G ?D0 ?P (PEq (TU ?B) (VThunk ?m0) (VThunk ?n)) =>
    let m := eval vm_compute in m0 in
    let t := eval vm_compute in B in
    change (deriv G D0 P (PEqC t m n));
    first [extra | lazymatch m with
    | Force (VThunk ?m1) => apply D_BetaU; tc
    | App (Lam ?A ?m1) ?v => eapply (D_BetaLam G D0 P A m1 v t); tc
    | RecProd (VPair ?x ?y) ?m1 =>
      let xT := eval vm_compute in (inferV G x) in
      let yT := eval vm_compute in (inferV G y) in
      lazymatch xT with Some ?A => lazymatch yT with Some ?C =>
         apply (D_BetaProd G D0 P x y m1 A C t); tc end end
    | TAppV (TLamV ?m1) ?A =>
      let bT := eval vm_compute in (inferC (shiftV G) m1) in
      lazymatch bT with Some ?C => apply (D_BetaTV G D0 P m1 C A); [tc|reflexivity] end
    | TAppC (TLamC ?m1) ?B1 =>
      let bT := eval vm_compute in (inferC (shiftC G) m1) in
      lazymatch bT with Some ?C => apply (D_BetaTC G D0 P m1 C B1); [tc|reflexivity] end
    | App ?m1 ?v =>
      let aT := eval vm_compute in (inferV G v) in
      lazymatch aT with Some ?A => apply (D_CongApp G D0 P A); [single_step extra|tc] end
    | TAppV ?m1 ?A =>
      let bT := eval vm_compute in (inferC G m1) in
      lazymatch bT with Some (TAllV ?C) => eapply (D_CongTAppV G D0 P C m1 _ A); [single_step extra|reflexivity] end
    | TAppC ?m1 ?B1 =>
      let bT := eval vm_compute in (inferC G m1) in
      lazymatch bT with Some (TAllC ?C) => eapply (D_CongTAppC G D0 P C m1 _ B1); [single_step extra|reflexivity] end
    end]
  end.
Ltac evaluates extra :=
  first [solve [apply D_Refl; tc] |
    eapply eq_trans with (V := VThunk _); [single_step extra|evaluates extra|tc]].

(* Projecting the decoder is a program at ∀X. F X. Its equality at Bool
   follows from that type's ordinary empty-relation free theorem. *)
Definition projection_type := TAllV (FTy (var_vty 0)).
Definition projection := TLamV (bind (dict (var_vty 0) (var_vty 1)) (FTy (var_vty 0))
  (TAppV (Force (var_vl 3)) (var_vty 0))
  (RecProd (var_vl 0) (App (Force (var_vl 0)) (var_vl 3)))).
Definition obsΓ := [Y; decT; encT; Src].
Definition projected b := runObs (TAppV projection TBool) (Separate.k b).

Definition project_for f y := TLamV (bind (dict (var_vty 0) (var_vty 1)) (FTy (var_vty 0))
  (TAppV (Force (ren_vl shift id id f)) (var_vty 0))
  (RecProd (var_vl 0) (App (Force (var_vl 0)) (ren_vl shift id (fun n => 3+n) y)))).
Definition observe_projection f y b := runObs (TAppV (project_for f y) TBool) (Separate.k b).

Lemma universal_projection G Φ : G ⨾ [] ⨾ Φ ⊩ PAllV Src (PAllV Y
  (PEqC TObs (observe_projection (var_vl 1) (var_vl 0) VTru)
              (observe_projection (var_vl 1) (var_vl 0) VFls))).
Proof.
  apply D_AllVI, D_AllVI.
  set (localΓ := Y :: Src :: G).
  set (localΦ := map lift_vl (map lift_vl Φ)).
  set (p := project_for (var_vl 1) (var_vl 0)).
  assert (H : localΓ ⨾ [] ⨾ localΦ ⊩ appC (relC projection_type eqEnv) p p).
  { apply (D_IffE2 _ _ _ _ (PEqC projection_type p p));
      [apply D_IdExtC; tc|form_with_error|apply D_Refl; tc]. }
  norm H.
  pose proof (D_AllTVE _ _ _ _ TBool H eq_refl) as HX. norm HX.
  pose proof (D_AllTVE _ _ _ _ TBool HX eq_refl) as HX'. norm HX'.
  pose proof (D_AllLE _ _ _ _ _ no_pairs HX' ltac:(ltc)) as HR. norm HR.
  pose proof (D_AllTCE _ _ _ _ TObs HR eq_refl) as HC. norm HC.
  pose proof (D_AllTCE _ _ _ _ TObs HC eq_refl) as HC'. norm HC'.
  pose proof (D_AllLE _ _ _ _ _ (eqR (TU TObs)) HC' ltac:(ltc)) as HRel. norm HRel.
  pose proof (CompRel_eq localΓ [] localΦ TObs eq_refl) as Hadm. norm Hadm.
  pose proof (D_ImpE _ _ _ _ _ HRel Hadm) as HK.
  pose proof (D_AllVE _ _ _ _ _ (Separate.k VTru) HK ltac:(tc)) as HK1. norm HK1.
  pose proof (D_AllVE _ _ _ _ _ (Separate.k VFls) HK1 ltac:(tc)) as HK2. norm HK2.
  match type of HK2 with | deriv _ _ _ (PImp ?pre _) =>
    assert (Hp : localΓ ⨾ [] ⨾ localΦ ⊩ pre) by
      (apply D_AllVI, D_AllVI, D_ImpI, D_FalseE; [apply D_Hyp; left; reflexivity|ltc]) end.
  pose proof (D_ImpE _ _ _ _ _ HK2 Hp) as final.
  vm_compute.
  match type of final with deriv _ _ _ (PEq _ (VThunk ?l) (VThunk ?r)) =>
    eapply eq_trans with (V := VThunk l); [apply eq_sym; [tc|administrative]| |tc];
    eapply eq_trans; [exact final|administrative|tc] end.
Qed.

Lemma projection_free Φ : obsΓ ⨾ [] ⨾ Φ ⊩ PEqC TObs (projected VTru) (projected VFls).
Proof.
  exact (D_AllVE _ _ _ _ _ (var_vl 0)
    (D_AllVE _ _ _ _ _ (var_vl 3) (universal_projection obsΓ Φ) ltac:(tc)) ltac:(tc)).
Qed.

Lemma decoded_choice Φ :
  obsΓ ⨾ [] ⨾ Φ ⊩ returns (var_vl 3) (var_vl 2) (var_vl 1) ->
  obsΓ ⨾ [] ⨾ Φ ⊩ PEqC TObs (down (var_vl 0) (var_vl 1) VTru)
                                (down (var_vl 0) (var_vl 1) VFls).
Proof.
  intros Hret. eapply eq_trans with (V := VThunk (projected VTru)).
  - apply eq_sym; [tc|evaluates ltac:(exact Hret)].
  - eapply eq_trans; [apply projection_free|evaluates ltac:(exact Hret)|tc].
  - tc.
Qed.

Definition invoke_encoder := App (Force (var_vl 1)) VTru.
Definition given_pair b := bind Y TObs invoke_encoder (down (var_vl 0) (var_vl 1) b).
Definition client b := bind D TObs (call (var_vl 0))
  (RecProd (var_vl 0) (bind Y TObs (App (Force (var_vl 1)) VTru)
     (down (var_vl 0) (var_vl 1) b))).
Definition givenΓ := [decT; encT; Src].
Definition client_lift b := ren_cm id id sh2 (client b).

Lemma congruent_callbacks Φ :
  In (returns (var_vl 2) (var_vl 1) (var_vl 0)) Φ ->
  givenΓ ⨾ [] ⨾ Φ ⊩ PEqC TObs (given_pair VTru) (given_pair VFls).
Proof.
  intros Hret.
  assert (Hk : givenΓ ⨾ [] ⨾ Φ ⊩ PEqC (TArr Y TObs)
     (Lam Y (down (var_vl 0) (var_vl 1) VTru))
     (Lam Y (down (var_vl 0) (var_vl 1) VFls))).
  { apply D_XiLam; [ltc|]. apply decoded_choice, D_Hyp.
    change (In (lift_vl (returns (var_vl 2) (var_vl 1) (var_vl 0))) (map lift_vl Φ)).
    apply in_map, Hret. }
  exact (eq_cong givenΓ [] Φ (TU (TArr Y TObs)) (TU TObs)
    (VThunk (App (TAppC (App (Force (var_vl 2)) VTru) TObs) (var_vl 0)))
    (VThunk (Lam Y (down (var_vl 0) (var_vl 1) VTru)))
    (VThunk (Lam Y (down (var_vl 0) (var_vl 1) VFls)))
    ltac:(tc) ltac:(tc) Hk).
Qed.

Lemma returned_case Φ :
  In (returns (var_vl 2) (var_vl 1) (var_vl 0)) Φ ->
  givenΓ ⨾ [] ⨾ Φ ⊩ PEqC TObs (client_lift VTru) (client_lift VFls).
Proof.
  intros Hin. pose proof (D_Hyp givenΓ [] Φ _ Hin) as Hret.
  eapply eq_trans with (V := VThunk (given_pair VTru)).
  - evaluates ltac:(exact Hret).
  - eapply eq_trans; [apply congruent_callbacks, Hin|apply eq_sym; [tc|evaluates ltac:(exact Hret)]|tc].
  - tc.
Qed.

(* Only Obs continuations are tested in the other branch. Both error and
   divergence satisfy this condition, which is sufficient on its own. *)
Definition insensitive f := PAllV K (PAllV K
   (PEqC TObs (runObs (call (ren_vl id id sh2 f)) (var_vl 1))
              (runObs (call (ren_vl id id sh2 f)) (var_vl 0)))).
Definition returned := PExV encT (PExV decT (returns (var_vl 2) (var_vl 1) (var_vl 0))).
Definition alternatives := POr returned (insensitive (var_vl 0)).
Definition body_eq := PEqC TObs (client VTru) (client VFls).

Lemma insensitive_case Φ :
  In (insensitive (var_vl 0)) Φ -> [Src] ⨾ [] ⨾ Φ ⊩ body_eq.
Proof.
  intros Hin. pose proof (D_Hyp [Src] [] Φ _ Hin) as H.
  let lhs := eval vm_compute in (client VTru) in
  let rhs := eval vm_compute in (client VFls) in
  lazymatch lhs with App _ ?k1 => lazymatch rhs with App _ ?k2 =>
    exact (D_AllVE _ _ _ _ _ k2 (D_AllVE _ _ _ _ _ k1 H ltac:(tc)) ltac:(tc))
  end end.
Qed.

Theorem conditional :
  [Src] ⨾ [] ⨾ [] ⊩ alternatives ->
  [] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls).
Proof.
  intro H. apply D_XiTLamV; [ltc|]. apply D_XiLam; [ltc|].
  change ([Src] ⨾ [] ⨾ [] ⊩ body_eq).
  eapply D_OrE; [exact H| |apply insensitive_case; left; reflexivity|ltc].
  eapply D_ExVE; [apply D_Hyp; left; reflexivity| |ltc].
  eapply D_ExVE; [apply D_Hyp; left; reflexivity| |ltc].
  apply returned_case. left; reflexivity.
Qed.

Corollary conditional_failure :
  [Src] ⨾ [] ⨾ [] ⊩ alternatives ->
  ([] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls)) /\
  ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof. intros H. split; [apply conditional, H|apply separates_roundtrips]. Qed.

Print Assumptions conditional_failure.

Definition emptyD := LLamV D (LLamV D PFalse).
Definition kΓ := [K; K; Src].
Definition uniform_value := TU projection_type.
Definition apply_at f := TAppV (Force f) D.

Lemma uniform_at_D Φ : kΓ ⨾ [] ⨾ Φ ⊩ PAllV uniform_value
  (PEqC TObs (runObs (apply_at (var_vl 0)) (var_vl 2))
              (runObs (apply_at (var_vl 0)) (var_vl 1))).
Proof.
  apply D_AllVI. set (G := uniform_value :: kΓ).
  set (P := map lift_vl Φ). set (g := Force (var_vl 0)).
  assert (H : G ⨾ [] ⨾ P ⊩ appC (relC projection_type eqEnv) g g).
  { apply (D_IffE2 _ _ _ _ (PEqC projection_type g g));
      [apply D_IdExtC; tc|form_with_error|apply D_Refl; tc]. }
  norm H.
  pose proof (D_AllTVE _ _ _ _ D H eq_refl) as HX. norm HX.
  pose proof (D_AllTVE _ _ _ _ D HX eq_refl) as HX'. norm HX'.
  pose proof (D_AllLE _ _ _ _ _ emptyD HX' ltac:(ltc)) as HR. norm HR.
  pose proof (D_AllTCE _ _ _ _ TObs HR eq_refl) as HC. norm HC.
  pose proof (D_AllTCE _ _ _ _ TObs HC eq_refl) as HC'. norm HC'.
  pose proof (D_AllLE _ _ _ _ _ (eqR (TU TObs)) HC' ltac:(ltc)) as HRel. norm HRel.
  pose proof (CompRel_eq G [] P TObs eq_refl) as Hadm. norm Hadm.
  pose proof (D_ImpE _ _ _ _ _ HRel Hadm) as HK.
  pose proof (D_AllVE _ _ _ _ _ (var_vl 2) HK ltac:(tc)) as HK1. norm HK1.
  pose proof (D_AllVE _ _ _ _ _ (var_vl 1) HK1 ltac:(tc)) as HK2. norm HK2.
  match type of HK2 with | deriv _ _ _ (PImp ?pre _) =>
    assert (Hp : G ⨾ [] ⨾ P ⊩ pre) by
      (apply D_AllVI, D_AllVI, D_ImpI, D_FalseE; [apply D_Hyp; left; reflexivity|ltc]) end.
  pose proof (D_ImpE _ _ _ _ _ HK2 Hp) as final.
  vm_compute.
  match type of final with deriv _ _ _ (PEq _ (VThunk ?l) (VThunk ?r)) =>
    eapply eq_trans with (V := VThunk l); [apply eq_sym; [tc|administrative]| |tc];
    eapply eq_trans; [exact final|administrative|tc] end.
Qed.

(* Failure modes as PL programs. The divergent computation is fix x. force x. *)
Definition failed (error : bool) (A : vty) : cm :=
  if error then Err else Fix (FTy A) (Force (var_vl 0)).
Definition uniform_failure e := VThunk (TLamV (failed e (var_vty 0))).

Lemma uniform_typed G e : G ⊢PLv uniform_failure e : uniform_value.
Proof.
  destruct e; apply T_Thunk, T_TLamV.
  - apply T_Err; reflexivity.
  - apply T_Fix; [reflexivity|apply T_Force, T_Var; reflexivity].
Qed.

Lemma failure_at G Φ e : G ⨾ [] ⨾ Φ ⊩ PEqC (FTy D)
    (apply_at (uniform_failure e)) (failed e D).
Proof.
  eapply eq_trans with (V := VThunk (TAppV (TLamV (failed e (var_vty 0))) D)).
  - apply (D_CongTAppV G [] Φ (FTy (var_vty 0)) _ _ D); [|reflexivity].
    apply D_BetaU. pose proof (uniform_typed G e) as Hty. inversion Hty; assumption.
  - destruct e.
    + exact (D_BetaTV G [] Φ Err (FTy (var_vty 0)) D ltac:(apply T_Err; reflexivity) eq_refl).
    + exact (D_BetaTV G [] Φ (failed false (var_vty 0)) (FTy (var_vty 0)) D
         ltac:(apply T_Fix; [reflexivity|apply T_Force, T_Var; reflexivity]) eq_refl).
  - apply T_Thunk. apply (T_TAppV _ _ _ _ (FTy (var_vty 0)) D); [reflexivity|].
    apply T_Force, uniform_typed.
Qed.

Lemma congr_observe G Φ m n k : G ⨾ [] ⨾ Φ ⊩ PEqC (FTy D) m n ->
  G ⊢PLv k : K -> G ⨾ [] ⨾ Φ ⊩ PEqC TObs (runObs m k) (runObs n k).
Proof.
  intros H Hk. apply (D_CongApp G [] Φ K); [|assumption].
  apply (D_CongTAppC G [] Φ (TArr (TU (TArr D (var_cty 0))) (var_cty 0)) _ _ TObs);
    [exact H|reflexivity].
Qed.

Definition fails_with e f := PEqC (FTy D) (call f) (failed e D).

Lemma failures_insensitive e Φ : In (fails_with e (var_vl 0)) Φ ->
  [Src] ⨾ [] ⨾ Φ ⊩ insensitive (var_vl 0).
Proof.
  intro Hin. apply D_AllVI, D_AllVI. set (P := map lift_vl (map lift_vl Φ)).
  assert (F : kΓ ⨾ [] ⨾ P ⊩ fails_with e (var_vl 2)).
  { apply D_Hyp. replace (fails_with e (var_vl 2)) with (lift_vl (lift_vl (fails_with e (var_vl 0)))) by (destruct e; reflexivity).
    apply in_map, in_map, Hin. }
  pose proof (uniform_at_D P) as Hu.
  pose proof (D_AllVE _ _ _ _ _ (uniform_failure e) Hu (uniform_typed kΓ e)) as H.
  assert (E : kΓ ⨾ [] ⨾ P ⊩ PEqC (FTy D) (call (var_vl 2)) (apply_at (uniform_failure e))).
  { eapply eq_trans; [exact F| |tc]. apply eq_sym; [|apply failure_at].
    apply T_Thunk. apply (T_TAppV _ _ _ _ (FTy (var_vty 0)) D); [reflexivity|].
    apply T_Force, uniform_typed. }
  eapply eq_trans; [apply congr_observe; [exact E|tc]| |tc].
  eapply eq_trans; [exact H|apply congr_observe; [apply eq_sym; [tc|exact E]|tc]|].
  apply T_Thunk, (T_App _ _ _ _ _ K); [|tc].
  apply (T_TAppC _ _ _ _ (TArr (TU (TArr D (var_cty 0))) (var_cty 0)) TObs); [reflexivity|].
  apply (T_TAppV _ _ _ _ (FTy (var_vty 0)) D); [reflexivity|].
  apply T_Force, uniform_typed.
Qed.

Definition canonicity := POr returned (POr (fails_with true (var_vl 0)) (fails_with false (var_vl 0))).

Lemma canonicity_to_alternatives :
  [Src] ⨾ [] ⨾ [] ⊩ canonicity -> [Src] ⨾ [] ⨾ [] ⊩ alternatives.
Proof.
  intro H. eapply D_OrE; [exact H| | |ltc].
  - apply D_OrI1, D_Hyp; left; reflexivity.
  - eapply D_OrE; [apply D_Hyp; left; reflexivity| | |ltc].
    all: apply D_OrI2; eapply failures_insensitive; left; reflexivity.
Qed.

Theorem canonical_failure :
  [Src] ⨾ [] ⨾ [] ⊩ canonicity ->
  ([] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls)) /\
  ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof. intros H. apply conditional_failure, canonicity_to_alternatives, H. Qed.

Print Assumptions canonical_failure.
