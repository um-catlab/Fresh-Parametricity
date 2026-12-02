(* A separately polymorphic decoder can never observe which success
   continuation it receives. Here Y is an arbitrary free value type, and
   functions return values by the impredicative Church encoding F.

   In the source proof, identity extension is instantiated with the empty
   relation on Bool. Admissibility is used only for equality at Obs. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLExamples Derived Translate.
Import ListNotations.
Open Scope prop_scope.

Definition Y := var_vty 0.
Definition decoder : cty := TAllV (TArr (var_vty 1) (FTy (var_vty 0))).
Definition Γ := [TU decoder; Y].
Definition producer := App (TAppV (Force (var_vl 0)) TBool) (var_vl 1).
Definition body b := bind TBool TObs producer (Halt b).
Definition k b := VThunk (Lam TBool (Halt b)).
Definition no_pairs := LLamV TBool (LLamV TBool PFalse).

(* The existing inferencer leaves Err unannotated. When it occurs in the
   pointedness guard, infer the expected type from the relation instead. *)
Ltac form_with_error :=
  first [solve [ltc] | solve [tc] | solve [reflexivity] |
    solve [eapply L_AppV; [|tc]; form_with_error] |
    solve [eapply L_AppV; [ltc|]; form_with_error] |
    solve [eapply L_AppL; [|ltc]; form_with_error] |
    solve [eapply L_AppL; [ltc|]; form_with_error] |
    solve [eapply L_AppV; form_with_error] | solve [constructor; form_with_error]].

(* The relational clauses introduce administrative force/thunk redexes in
   evaluation position. Remove them using only the equational rules of PL. *)
Ltac administrative :=
  cbv beta delta [PEqC] iota; first [solve [apply D_Refl; tc] |
    lazymatch goal with
    | |- deriv ?G ?D ?P (PEq (TU ?B) (VThunk (Force (VThunk ?m))) (VThunk ?n)) =>
       eapply eq_trans; [apply (D_BetaU G D P m B); tc|administrative|tc]
    | |- deriv ?G ?D ?P (PEq (TU _) (VThunk (App ?m ?v)) (VThunk (App _ ?v))) =>
       let A := eval vm_compute in (inferV G v) in
       lazymatch A with Some ?a => apply (D_CongApp G D P a); [administrative|tc] end
    | |- deriv ?G ?D ?P (PEq (TU _) (VThunk (TAppV ?m ?a)) (VThunk (TAppV ?n ?a))) =>
       let B := eval vm_compute in (inferC G m) in
       lazymatch B with Some (TAllV ?b) => refine (D_CongTAppV G D P b m n a _ _); [administrative|reflexivity] end
    | |- deriv ?G ?D ?P (PEq (TU _) (VThunk (TAppC ?m ?a)) (VThunk (TAppC ?n ?a))) =>
       let B := eval vm_compute in (inferC G m) in
       lazymatch B with Some (TAllC ?b) => refine (D_CongTAppC G D P b m n a _ _); [administrative|reflexivity] end
    end].

Lemma source : Γ ⨾ [] ⨾ [] ⊩ PEqC TObs (body VTru) (body VFls).
Proof.
  set (f := Force (var_vl 0)).
  assert (H : Γ ⨾ [] ⨾ [] ⊩ appC (relC decoder eqEnv) f f).
  { apply (D_IffE2 _ _ _ _ (PEqC decoder f f)); [apply D_IdExtC; tc|form_with_error|apply D_Refl; tc]. }
  norm H.
  pose proof (D_AllTVE _ _ _ _ TBool H eq_refl) as HX. norm HX.
  pose proof (D_AllTVE _ _ _ _ TBool HX eq_refl) as HX'. norm HX'.
  pose proof (D_AllLE _ _ _ _ _ no_pairs HX' ltac:(ltc)) as HR. norm HR.
  pose proof (D_AllVE _ _ _ _ _ (var_vl 1) HR ltac:(tc)) as Hy. norm Hy.
  pose proof (D_AllVE _ _ _ _ _ (var_vl 1) Hy ltac:(tc)) as Hy'. norm Hy'.
  pose proof (D_ImpE _ _ _ _ _ Hy' ltac:(apply D_Refl; tc)) as Hf. norm Hf.
  pose proof (D_AllTCE _ _ _ _ TObs Hf eq_refl) as HC. norm HC.
  pose proof (D_AllTCE _ _ _ _ TObs HC eq_refl) as HC'. norm HC'.
  pose proof (D_AllLE _ _ _ _ _ (eqR (TU TObs)) HC' ltac:(ltc)) as HRel.
  norm HRel.
  pose proof (CompRel_eq Γ [] [] TObs eq_refl) as Hadm. norm Hadm.
  pose proof (D_ImpE _ _ _ _ _ HRel Hadm) as HK.
  pose proof (D_AllVE _ _ _ _ _ (k VTru) HK ltac:(tc)) as HK1. norm HK1.
  pose proof (D_AllVE _ _ _ _ _ (k VFls) HK1 ltac:(tc)) as HK2. norm HK2.
  match type of HK2 with | deriv _ _ _ (PImp ?pre _) =>
    assert (Hp : Γ ⨾ [] ⨾ [] ⊩ pre) by
      (apply D_AllVI, D_AllVI, D_ImpI, D_FalseE; [apply D_Hyp; left; reflexivity|ltc]) end.
  pose proof (D_ImpE _ _ _ _ _ HK2 Hp) as final.
  unfold body, bind, producer. clear -final.
  match type of final with deriv _ _ _ (PEq _ (VThunk ?l) (VThunk ?r)) =>
    eapply eq_trans with (V := VThunk l); [apply eq_sym; [tc|administrative]| |tc];
    eapply eq_trans; [exact final|administrative|tc] end.
Qed.

Print Assumptions source.
