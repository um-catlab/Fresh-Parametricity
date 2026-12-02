(* A contraction law at one computation p:F D. After p returns (up,down),
   a consumer may use it immediately and may run a supplied computation
   whenever it wishes. Memoization supplies ret (up,down); replay supplies p. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLExamples Derived Translate CtxEquiv.
From Revive.FreshParam.Codex.Operational Require Import Canonical ChurchDictionary Separate.
Import ListNotations.
Open Scope prop_scope.

Definition consumerT := TU (TArr encT (TArr decT (TArr (TU (FTy D)) TObs))).
Definition with_dictionary h p get_again :=
  bind D TObs p (RecProd (var_vl 0)
    (App (App (App (Force (ren_vl id id (fun n => 3+n) h)) (var_vl 1)) (var_vl 0))
         (VThunk get_again))).
Definition cached := ret D (VPair (var_vl 1) (var_vl 0)).
Definition replay f := PAllV consumerT
  (PEqC TObs
    (with_dictionary (var_vl 0) (call (ren_vl id id shift f)) cached)
    (with_dictionary (var_vl 0) (call (ren_vl id id shift f))
      (call (ren_vl id id (fun n => 4+n) f)))).

Definition after y p b := runObs
  (bind D (FTy TBool) p
    (RecProd (var_vl 0) (App (Force (var_vl 0)) (ren_vl id id (fun n => 3+n) y))))
  (Separate.k b).
Definition observe_dictionary b := VThunk (Lam encT (Lam decT (Lam (TU (FTy D))
  (bind Canonical.Y TObs (App (Force (var_vl 2)) VTru)
     (after (var_vl 0) (Force (var_vl 1)) b))))).
Definition replayed b := bind D TObs (call (var_vl 0))
  (RecProd (var_vl 0) (bind Canonical.Y TObs (App (Force (var_vl 1)) VTru)
    (observe_projection (var_vl 4) (var_vl 0) b))).

(* Congruence for the value argument of an application follows from Leibniz. *)
Lemma same_function G Δ Φ A B m v w :
  G ⊢PLc m : TArr A B -> G ⊢PLv v : A ->
  G ⨾ Δ ⨾ Φ ⊩ PEq A v w -> G ⨾ Δ ⨾ Φ ⊩ PEqC B (App m v) (App m w).
Proof.
  intros Hm Hv He.
  set (body := VThunk (App (ren_cm id id shift m) (var_vl 0))).
  assert (Hbody : A :: G ⊢PLv body : TU B).
  { apply T_Thunk, (T_App _ _ _ _ _ A); [apply typed_cwk, Hm|apply T_Var; reflexivity]. }
  assert (E : forall x, subst_vl var_vty var_cty (scons x var_vl) body = VThunk (App m x)).
  { intro x. unfold body. cbn [subst_vl subst_cm]. rewrite renSubst_cm.
    erewrite idSubst_cm; [reflexivity|reflexivity..]. }
  pose proof (eq_cong G Δ Φ A (TU B) body v w Hbody) as H.
  rewrite !E in H. apply H; [apply T_Thunk, (T_App _ _ _ _ _ A); assumption|assumption].
Qed.

(* Normalize administrative redexes and descend into the two binds and the
   product eliminator. All steps use the source equational rules. *)
Ltac eq_programs extra :=
  first [solve [extra] | solve [apply D_Refl; tc] |
    lazymatch goal with |- deriv ?G ?L ?P ?goal =>
      let q := eval cbv beta delta [PEqC] iota in goal in
      lazymatch q with PEq (TU ?B) (VThunk ?m) (VThunk ?n) =>
        let m' := eval vm_compute in m in let n' := eval vm_compute in n in
        change (deriv G L P (PEqC B m' n'));
        first [
          eapply eq_trans with (V := VThunk _); [single_step ltac:(fail 0)|eq_programs extra|tc] |
          lazymatch m' with
          | App ?fn ?v => lazymatch n' with App fn ?w =>
              let aT := eval vm_compute in (inferV G v) in
              lazymatch aT with Some ?t => apply (same_function G L P t B); [tc|tc|eq_programs extra] end end
          | Lam ?A ?c => apply D_XiLam; [ltc|eq_programs extra]
          | RecProd ?v ?c =>
              let aT := eval vm_compute in (inferV G v) in
              lazymatch aT with Some (TProd ?a ?b) => apply (D_XiProd G L P v _ _ a b); [tc|eq_programs extra] end
          end ]
      end
    end].

Lemma replay_choice : [Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (replayed VTru) (replayed VFls).
Proof.
  assert (H : [Canonical.Y;decT;encT;D;Src] ⨾ [] ⨾ [] ⊩
       PEqC TObs (observe_projection (var_vl 4) (var_vl 0) VTru)
                 (observe_projection (var_vl 4) (var_vl 0) VFls)).
  { exact (D_AllVE _ _ _ _ _ (var_vl 0)
        (D_AllVE _ _ _ _ _ (var_vl 4)
           (universal_projection [Canonical.Y;decT;encT;D;Src] []) ltac:(tc)) ltac:(tc)). }
  eq_programs ltac:(exact H).
Qed.

Definition left b := with_dictionary (observe_dictionary b) (call (var_vl 0)) cached.
Definition right b := with_dictionary (observe_dictionary b) (call (var_vl 0)) (call (var_vl 3)).

Lemma caches : ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (left VTru) (client VTru)) /\
               ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (left VFls) (client VFls)).
Proof. split; eq_programs ltac:(fail 0). Qed.

Definition expanded b := bind D TObs (call (var_vl 0))
  (RecProd (var_vl 0) (bind Canonical.Y TObs (App (Force (var_vl 1)) VTru)
    (after (var_vl 0) (call (var_vl 4)) b))).

Lemma repeats : ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (right VTru) (expanded VTru)) /\
                ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (right VFls) (expanded VFls)).
Proof. split; eq_programs ltac:(fail 0). Qed.

Lemma projections : ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (replayed VTru) (expanded VTru)) /\
                    ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (replayed VFls) (expanded VFls)).
Proof. split; eq_programs ltac:(fail 0). Qed.

Theorem replay_would_refute_transfer :
  [Src] ⨾ [] ⨾ [] ⊩ replay (var_vl 0) ->
  ([] ⨾ [] ⨾ [] ⊩ PEqC interface (roundtrip VTru) (roundtrip VFls)) /\
  ~ ctx_equiv FPL [] (wrapped VTru) (wrapped VFls) (trC interface).
Proof.
  intros H. split; [|apply separates_roundtrips]. apply D_XiTLamV; [ltc|]. apply D_XiLam; [ltc|].
  change ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (client VTru) (client VFls)).
  pose proof (D_AllVE _ _ _ _ _ (observe_dictionary VTru) H ltac:(tc)) as HT.
  pose proof (D_AllVE _ _ _ _ _ (observe_dictionary VFls) H ltac:(tc)) as HF.
  change ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (left VTru) (right VTru)) in HT.
  change ([Src] ⨾ [] ⨾ [] ⊩ PEqC TObs (left VFls) (right VFls)) in HF.
  destruct caches as [CT CF], repeats as [RT RF], projections as [PT PF].
  eapply eq_trans; [eapply eq_sym; [|exact CT]; tc| |tc].
  eapply eq_trans; [exact HT| |tc]. eapply eq_trans; [exact RT| |tc].
  eapply eq_trans; [eapply eq_sym; [|exact PT]; tc| |tc].
  eapply eq_trans; [exact replay_choice| |tc]. eapply eq_trans; [exact PF| |tc].
  eapply eq_trans; [eapply eq_sym; [|exact RF]; tc| |tc].
  eapply eq_trans; [eapply eq_sym; [|exact HF]; tc|exact CF|tc].
Qed.

Print Assumptions replay_would_refute_transfer.
