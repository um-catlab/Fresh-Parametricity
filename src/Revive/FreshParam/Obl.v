(* Obliviousness: the prelim's Fig. 18 with four choices.
   (i)   σ is a free case variable of the terms compared;
   (ii)  "=" is contextual equivalence in L_FPL;
   (iii) type variables get arbitrary Rocq predicates;
   (iv)  Obs (and 𝔹) are trivial.
   Obl is indexed by a PL type and holds of FPL terms of the translated type, open in Γ.
     X        ρ X
     A × A'   V ≅ (V₁, V₂) with V₁, V₂ oblivious
     U B̲      force V oblivious
     A → B̲    M V oblivious for every oblivious V : ⟦A⟧
     ∀X̲. B̲    M[X̲] oblivious, X̲ fresh with any predicate
     ∀X. B̲    with X and σ : Case X fresh and any predicate P for X:
              M[X] σ oblivious, and M[X] σ ≅ new_X σ'. M[X] σ'
   Under a binder, terms shift; the predicates of outer variables are re-indexed by
   renaming. *)

From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Export Translate OblTests.
Import ListNotations.

Record oenv := OEnv { oV : nat -> vl -> Prop; oC : nat -> cm -> Prop }.

(* under ∀X: X is P; outer predicates hold of renamings of what they held of *)
Definition oupV (P : vl -> Prop) (ρ : oenv) : oenv :=
  OEnv (scons P (fun X V' => exists V, V' = ren_vl shift id shift V /\ oV ρ X V))
       (fun X M' => exists M, M' = ren_cm shift id shift M /\ oC ρ X M).
(* under ∀X̲ *)
Definition oupC (P : cm -> Prop) (ρ : oenv) : oenv :=
  OEnv (fun X V' => exists V, V' = ren_vl id shift id V /\ oV ρ X V)
       (scons P (fun X M' => exists M, M' = ren_cm id shift id M /\ oC ρ X M)).

(* M[X] σ, with X and σ fresh, and new_X σ'. M[X] σ' *)
Definition oblGiven (M : cm) : cm := App (TAppV (ren_cm shift id shift M) (var_vty 0)) (var_vl 0).
Definition oblFresh (M : cm) : cm :=
  New (var_vty 0) (App (TAppV (ren_cm shift id (fun n => S (S n)) M) (var_vty 0)) (var_vl 0)).

Fixpoint OblV (A : vty) (ρ : oenv) (Γ : list vty) (V : vl) {struct A} : Prop :=
  match A with
  | var_vty X => oV ρ X V
  | TProd A1 A2 => exists V1 V2, ctx_equiv_v FPL Γ V (VPair V1 V2) (trV (TProd A1 A2)) /\
                                 OblV A1 ρ Γ V1 /\ OblV A2 ρ Γ V2
  | TU B => OblC B ρ Γ (Force V)
  | _ => True
  end
with OblC (B : cty) (ρ : oenv) (Γ : list vty) (M : cm) {struct B} : Prop :=
  match B with
  | var_cty X => oC ρ X M
  | TObs => True
  | TArr A B1 => forall V, [] ∣ Γ ⊢FPLv V : trV A -> OblV A ρ Γ V -> OblC B1 ρ Γ (App M V)
  | TAllV B1 => forall P : vl -> Prop,
      OblC B1 (oupV P ρ) (TCase (var_vty 0) :: shiftV Γ) (oblGiven M) /\
      ctx_equiv FPL (TCase (var_vty 0) :: shiftV Γ) (oblGiven M) (oblFresh M) (trC B1)
  | TAllC B1 => forall P : cm -> Prop,
      OblC B1 (oupC P ρ) (shiftC Γ) (TAppC (ren_cm id shift id M) (var_cty 0))
  end.

(* ---------- eq_σ𝔹 is not oblivious ---------- *)

(* the context instantiates X with 𝔹 and gives σ and σ𝔹 the same name:
   (λf. new σ. (force f) σ σ) (thunk (λa:Case 𝔹. (ΛX. λb:Case X. [ ]) [𝔹])) *)
Definition aliasX : cctx :=
  CAppR (Lam KAB (New TBool (App (App (Force (var_vl 1)) (var_vl 0)) (var_vl 0))))
        (VCThunk (CLam (TCase TBool) (CTAppV (CTLamV (CLam (TCase (var_vty 0)) CHole)) TBool))).

Lemma aliasX_typed : ctx_typed FPL aliasX [TCase (var_vty 0); TCase TBool] TObs.
Proof.
  unfold ctx_typed, aliasX. apply (CT_AppR _ _ _ _ _ _ KAB).
  - constructor; [exact I |]. constructor; [reflexivity |].
    econstructor; [econstructor; [constructor; constructor; reflexivity | constructor; reflexivity] |].
    constructor; reflexivity.
  - constructor. constructor; [exact I |].
    apply (CT_TAppV _ _ _ _ _ _ (TArr (TCase (var_vty 0)) TObs)); [exact I |].
    constructor. constructor; [exact I |]. constructor.
Qed.

Theorem eqB_not_Obl ρ : ~ OblC (TAllV TObs) ρ [TCase TBool] eqB.
Proof.
  intros H. destruct (H (fun _ => True)) as [_ [_ [_ Heq]]].
  destruct (Heq _ aliasX_typed) as [Hh _].
  assert (Ht : halts (cplug aliasX (oblGiven eqB)) VTru) by (eexists; run).
  assert (Hf : halts (cplug aliasX (oblFresh eqB)) VFls) by (eexists; run).
  apply Hh in Ht. discriminate (halts_det _ _ _ Ht Hf).
Qed.
