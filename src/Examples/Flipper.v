(* Representation independence for a flipper, proved in the logic of Logic/Derivations.v.

   A flipper is a client-side abstract type of states with an initial state, a step and an
   observation:
     K_Y̲  := ∀X. X → U(X → F X) → U(X → F 𝔹) → Y̲
     Flip := ∀Y̲. U K_Y̲ → Y̲
   Two implementations hand the client different representations:
     flip₁ := ΛY̲. λk. (force k)[𝔹] true  not id
     flip₂ := ΛY̲. λk. (force k)[𝔹] false not not
   The first stores the state, the second its negation. The theorem: flip₁ = flip₂ at Flip.
   By identity extension it suffices that they are related by the relation of Flip. That
   follows by instantiating the client's ∀X with S := {(true, false), (false, true)}: the
   initial states are related by S, not preserves S, and id and not agree on related
   states. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Derived.
From Revive.FreshParam.Examples Require Import Tactics.
Import ListNotations.
Local Open Scope L_scope.
Open Scope prop_scope.

(* K_Y̲ := ∀X. X → U(X → F X) → U(X → F 𝔹) → Y̲,   Flip := ∀Y̲. U K_Y̲ → Y̲ *)
Definition KY : cty :=
  TAllV (TArr (var_vty 0)
         (TArr (TU (TArr (var_vty 0) (FTy (var_vty 0))))
         (TArr (TU (TArr (var_vty 0) (FTy TBool))) (var_cty 0)))).
Definition Flip : cty := TAllC (TArr (TU KY) (var_cty 0)).

Definition notV : vl := VThunk (Lam TBool (RecB (var_vl 0) (ret TBool VFls) (ret TBool VTru))).
Definition idV : vl := VThunk (Lam TBool (ret TBool (var_vl 0))).

(* flip₁ := ΛY̲. λk. (force k)[𝔹] true not id,  flip₂ := ΛY̲. λk. (force k)[𝔹] false not not *)
Definition flip1 : cm :=
  TLamC (Lam (TU KY) (App (App (App (TAppV (Force (var_vl 0)) TBool) VTru) notV) idV)).
Definition flip2 : cm :=
  TLamC (Lam (TU KY) (App (App (App (TAppV (Force (var_vl 0)) TBool) VFls) notV) notV)).

(* S b b' := (b = true ∧ b' = false) ∨ (b = false ∧ b' = true) *)
Definition Sab (b b' : vl) : ltm :=
  (PEq TBool b VTru ∧ PEq TBool b' VFls) ∨ (PEq TBool b VFls ∧ PEq TBool b' VTru).
Definition S : ltm := LLamV TBool (LLamV TBool (Sab (var_vl 1) (var_vl 0))).

(* ---------- tactics for this proof ---------- *)

(* S true false and S false true *)
Ltac prove_S :=
  lazymatch goal with |- deriv ?G ?D ?F _ =>
    first [ change (deriv G D F (Sab VTru VFls)); unfold Sab;
            apply dOrIL; [ftc | apply dAndI; [ftc | ftc | apply D_Refl; tc | apply D_Refl; tc]]
          | change (deriv G D F (Sab VFls VTru)); unfold Sab;
            apply dOrIR; [ftc | apply dAndI; [ftc | ftc | apply D_Refl; tc | apply D_Refl; tc]] ]
  end.

(* ⊥ from an equation true = false or false = true *)
Ltac close_bot E :=
  first [ apply (D_ImpE _ _ _ (PEq TBool VTru VFls)); [ftc | trueNeFalse | exact E]
        | apply (D_ImpE _ _ _ (PEq TBool VTru VFls));
            [ftc | trueNeFalse | apply dEqSym; [tc | tc | exact E]] ].

(* in a branch whose newest hypothesis is a conjunction of Boolean equations *)
Ltac branch_bot :=
  let Ha := fresh "Ha" in
  lazymatch goal with |- deriv ?G ?D (?a :: ?F) _ =>
    pose proof (D_Hyp G D (a :: F) a (in_eq _ _)) as Ha end;
  lazymatch type of Ha with deriv _ _ _ (PAnd ?p ?q) =>
    let E1 := fresh "E" in let E2 := fresh "E" in
    pose proof (dAndE1 _ _ _ p q ltac:(ftc) ltac:(ftc) Ha) as E1;
    pose proof (dAndE2 _ _ _ p q ltac:(ftc) ltac:(ftc) Ha) as E2;
    first [ close_bot E1 | close_bot E2 ]
  end.

(* the case S b b' with b = b': the hypothesis S b b' is contradictory, by TrueNeFalse *)
Ltac refute b b' :=
  intro1; apply dFalseE; [ftc |];
  let Hs := fresh "Hs" in get_hyp 0 Hs;
  lazymatch type of Hs with deriv ?G ?D ?F _ => change (deriv G D F (Sab b b')) in Hs end;
  unfold Sab in Hs;
  lazymatch type of Hs with deriv _ _ _ (POr ?p ?q) =>
    apply (dOrE _ _ _ p q); [ftc | ftc | ftc | exact Hs | branch_bot | branch_bot]
  end.

(* the case S b b' with b ≠ b': unfold the relation at F, reduce both sides, and use the
   hypothesis on the continuations *)
Ltac consistent :=
  intros_all;
  eapply (dRelSteps _ _ _ (var_ltm 0) (var_cty 1) (var_cty 0));
    [ftc | ftc | ftc | reduce | reduce |];
  norm_goal;
  lazymatch goal with
  | |- deriv _ _ _ (LAppV (LAppV _ (VThunk (App _ ?c))) (VThunk (App _ ?d))) =>
      let Hk := fresh "Hk" in
      get_hyp 0 Hk; elimV Hk c; elimV Hk d; elimImp Hk;
      [first [apply D_Refl; tc | prove_S] | exact Hk]
  end.

(* ---------- the theorem ---------- *)

Lemma flip1_typed : [] ⊢L_c flip1 : Flip.
Proof. ftc. Qed.

Lemma flip2_typed : [] ⊢L_c flip2 : Flip.
Proof. ftc. Qed.

Definition S_typed : [] ⨾ [] ⊢ₗ S : Rel TBool TBool.
Proof. ftc. Defined.

Theorem flipper : [] ⨾ [] ⨾ [] ⊩ flip1 =ᶜ[Flip] flip2.
Proof.
  (* Flip is closed: by identity extension it suffices that the flippers are related by
     the relation of Flip *)
  apply (dIffE1 _ _ _ (appC (relC Flip eqEnv) flip1 flip2)); [ftc | ftc | |].
  { apply D_IdExtC; [exact flip1_typed | exact flip2_typed]. }
  (* unfold the ∀Y̲ clause: fix Y̲, Z̲ and R with CompRel(R), and k, k' related at U K *)
  apply (rConvB _ _ _ 2); [ftc |].
  intros_all.
  (* flip₁[Y̲] k and flip₂[Z̲] k' reduce to the client applied to the implementations *)
  eapply (dRelSteps _ _ _ (var_ltm 0) (var_cty 1) (var_cty 0)); [ftc | ftc | ftc | reduce | reduce |].
  norm_goal.
  (* instantiate the ∀X clause of K with (𝔹, 𝔹, S), then apply the three → clauses *)
  get_hyp 0 H.
  elimTV H TBool. elimTV H TBool. elimL H S.
  elimV H VTru. elimV H VFls.
  (* S true false *)
  elimImp H. { prove_S. }
  (* not and not are related at U(X → F X) *)
  elimV H notV. elimV H notV.
  elimImp H.
  { indB; indB; [refute VTru VTru | consistent | consistent | refute VFls VFls]. }
  (* id and not are related at U(X → F 𝔹) *)
  elimV H idV. elimV H notV.
  elimImp H.
  { indB; indB; [refute VTru VTru | consistent | consistent | refute VFls VFls]. }
  (* both sides of the result reduce to the goal's components *)
  eapply (dRelStepsF _ _ _ (var_ltm 0) (var_cty 1) (var_cty 0)) in H;
    [| ftc | ftc | ftc | reduce | reduce].
  norm_hyp H. exact H.
Qed.

Print Assumptions flipper.

(* ---------- in the model ---------- *)

(* By soundness (Model/LogicSound.v), the PER of U Flip relates the two flippers, in every
   environment. Δ is empty, so the logical environment is arbitrary. *)
From Revive.FreshParam.Model Require Import LogicSound.

Corollary flipper_model η γ : ⟦ U Flip ⟧ᵛᵖ η (evl γ (thunk flip1)) (evl γ (thunk flip2)).
Proof.
  exact (deriv_sound_closed _ (L_Eq _ _ _ _ _ (T_Thunk _ _ _ _ _ flip1_typed) (T_Thunk _ _ _ _ _ flip2_typed))
           flipper η γ (fun _ => existT carrierK KProp True)).
Qed.

Print Assumptions flipper_model.
