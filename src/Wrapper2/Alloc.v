(* The allocation relation  ΣI ∣ Γ ⊢ L ⊒ R : κ  ("L is R plus dead case allocations").
   The left runs the same program as the right, except that it allocates cases the right
   never sees and passes each one to a λσ that drops it. There are no η-expansions and no
   step index.
   Parameters: πl lists, for each right case name m, the left name π m; nL is the number of
   left names allocated. A left name not in πl is dead. ΣI gives the mode of each right
   name. Γ lists the term variables, shared by both sides: Live ι, or Dead (a left-only case
   variable).
   Rules: congruence for every constructor (type annotations and arguments are unrelated;
   modes carry the interface), and the three junk rules
     D-New  new σ. L ⊒ R           if L ⊒ R, σ dead
     D-λ    λσ. L ⊒ R : Pend κ     if L ⊒ R : κ, σ ∉ fv L
     D-App  L d ⊒ R : κ            if L ⊒ R : Pend κ, d dead
   Every junk step makes the left term smaller (csize), which bounds the junk between two
   real steps. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export CtxEquiv.
From Revive.FreshParam.Wrapper Require Export Translate Adapters Modes.
Import ListNotations.

Scheme vl_ind' := Induction for vl Sort Prop
  with cm_ind' := Induction for cm Sort Prop.
Combined Scheme vl_cm_ind from vl_ind', cm_ind'.

(* ---------- Size ---------- *)

(* the number of term constructors; type annotations do not count *)
Fixpoint vsize (V : vl) : nat :=
  match V with
  | VPair V W => 1 + vsize V + vsize W
  | VThunk M => 1 + csize M
  | VInj s V => 1 + vsize s + vsize V
  | _ => 1
  end
with csize (M : cm) : nat :=
  match M with
  | Force V => 1 + vsize V
  | Lam _ M | TLamV M | TLamC M | TAppV M _ | TAppC M _ | Fix _ M | New _ M => 1 + csize M
  | App M V => 1 + csize M + vsize V
  | RecB V M N => 1 + vsize V + csize M + csize N
  | RecProd V M => 1 + vsize V + csize M
  | Halt V => 1 + vsize V
  | Err => 1
  | RecOSum s V M N => 1 + vsize s + vsize V + csize M + csize N
  end.

Lemma size_ren :
  (forall V ξv ξc ξ, vsize (ren_vl ξv ξc ξ V) = vsize V) /\
  (forall M ξv ξc ξ, csize (ren_cm ξv ξc ξ M) = csize M).
Proof.
  apply vl_cm_ind; intros; cbn;
    repeat match goal with H : forall _ _ _, _ = _ |- _ => rewrite H end; reflexivity.
Qed.

(* a substitution that puts only variables, names and booleans in place *)
Definition small (σ : nat -> vl) : Prop := forall x, vsize (σ x) = 1.

Lemma small_up_vl σ : small σ -> small (up_vl_vl σ).
Proof.
  intros H [|x]; [reflexivity |]. unfold up_vl_vl, funcomp; cbn. rewrite (proj1 size_ren). apply H.
Qed.
Lemma small_up_vty σ : small σ -> small (up_vty_vl σ).
Proof. intros H x. unfold up_vty_vl, funcomp. rewrite (proj1 size_ren). apply H. Qed.
Lemma small_up_cty σ : small σ -> small (up_cty_vl σ).
Proof. intros H x. unfold up_cty_vl, funcomp. rewrite (proj1 size_ren). apply H. Qed.
#[local] Hint Resolve small_up_vl small_up_vty small_up_cty : size.

Lemma size_subst :
  (forall V τv τc σ, small σ -> vsize (subst_vl τv τc σ V) = vsize V) /\
  (forall M τv τc σ, small σ -> csize (subst_cm τv τc σ M) = csize M).
Proof.
  apply vl_cm_ind; intros; cbn; try (now auto);
    repeat match goal with H : forall _ _ _, small _ -> _ = _ |- _ => rewrite H by auto 6 with size end;
    reflexivity.
Qed.

Lemma small_scons V σ : vsize V = 1 -> small σ -> small (scons V σ).
Proof. intros HV H [|x]; [exact HV | apply H]. Qed.

Lemma small_var : small var_vl.
Proof. intros x. reflexivity. Qed.

(* ---------- Contexts ---------- *)

Inductive entry := Live (ι : md) | Dead.

Definition ren_entry ξv ξc (e : entry) : entry :=
  match e with Live ι => Live (ren_md ξv ξc ι) | Dead => Dead end.

Definition shiftEV (Γ : list entry) : list entry := map (ren_entry shift id) Γ.
Definition shiftEC (Γ : list entry) : list entry := map (ren_entry id shift) Γ.
Definition shiftIV (ΣI : list md) : list md := map (ren_md shift id) ΣI.
Definition shiftIC (ΣI : list md) : list md := map (ren_md id shift) ΣI.

(* ---------- The relation ---------- *)

Section Rel.
Variables (πl : list nat) (nL : nat).

Inductive dead (Γ : list entry) : vl -> Prop :=
| D_Var x : nth_error Γ x = Some Dead -> dead Γ (var_vl x)
| D_Name k : k < nL -> ~ In k πl -> dead Γ (VCase k).

Inductive vrel : list md -> list entry -> vl -> vl -> md -> Prop :=
| R_Var ΣI Γ x ι : nth_error Γ x = Some (Live ι) -> vrel ΣI Γ (var_vl x) (var_vl x) ι
| R_Tru ΣI Γ : vrel ΣI Γ VTru VTru MBool
| R_Fls ΣI Γ : vrel ΣI Γ VFls VFls MBool
| R_Pair ΣI Γ V1 V2 W1 W2 ι1 ι2 :
    vrel ΣI Γ V1 W1 ι1 -> vrel ΣI Γ V2 W2 ι2 -> vrel ΣI Γ (VPair V1 V2) (VPair W1 W2) (MProd ι1 ι2)
| R_Thunk ΣI Γ L R κ : crel ΣI Γ L R κ -> vrel ΣI Γ (VThunk L) (VThunk R) (MU κ)
| R_Inj ΣI Γ s s' V V' ι :
    vrel ΣI Γ s s' (MCase ι) -> vrel ΣI Γ V V' ι -> vrel ΣI Γ (VInj s V) (VInj s' V') MOSum
| R_Name ΣI Γ m k ι :
    nth_error πl m = Some k -> nth_error ΣI m = Some ι -> vrel ΣI Γ (VCase k) (VCase m) (MCase ι)
with crel : list md -> list entry -> cm -> cm -> mc -> Prop :=
| R_Force ΣI Γ V W κ : vrel ΣI Γ V W (MU κ) -> crel ΣI Γ (Force V) (Force W) κ
| R_Lam ΣI Γ A A' L R ι κ :
    crel ΣI (Live ι :: Γ) L R κ -> crel ΣI Γ (Lam A L) (Lam A' R) (MArr ι κ)
| R_App ΣI Γ M M' V V' ι κ :
    crel ΣI Γ M M' (MArr ι κ) -> vrel ΣI Γ V V' ι -> crel ΣI Γ (App M V) (App M' V') κ
| R_TLamV ΣI Γ L R κ :
    crel (shiftIV ΣI) (shiftEV Γ) L R κ -> crel ΣI Γ (TLamV L) (TLamV R) (MAll κ)
| R_TAppV ΣI Γ M M' A A' ι κ :
    crel ΣI Γ M M' (MAll κ) -> crel ΣI Γ (TAppV M A) (TAppV M' A') (minstV κ ι)
| R_TLamC ΣI Γ L R κ :
    crel (shiftIC ΣI) (shiftEC Γ) L R κ -> crel ΣI Γ (TLamC L) (TLamC R) (MAllC κ)
| R_TAppC ΣI Γ M M' B B' κ κ' :
    crel ΣI Γ M M' (MAllC κ) -> crel ΣI Γ (TAppC M B) (TAppC M' B') (minstC κ κ')
| R_RecB ΣI Γ V V' M M' N N' κ :
    vrel ΣI Γ V V' MBool -> crel ΣI Γ M M' κ -> crel ΣI Γ N N' κ ->
    crel ΣI Γ (RecB V M N) (RecB V' M' N') κ
| R_RecProd ΣI Γ V V' M M' ι1 ι2 κ :
    vrel ΣI Γ V V' (MProd ι1 ι2) -> crel ΣI (Live ι2 :: Live ι1 :: Γ) M M' κ ->
    crel ΣI Γ (RecProd V M) (RecProd V' M') κ
| R_Halt ΣI Γ V V' : vrel ΣI Γ V V' MBool -> crel ΣI Γ (Halt V) (Halt V') MObs
| R_Err ΣI Γ κ : crel ΣI Γ Err Err κ
| R_Fix ΣI Γ B B' M M' κ :
    crel ΣI (Live (MU κ) :: Γ) M M' κ -> crel ΣI Γ (Fix B M) (Fix B' M') κ
| R_New ΣI Γ A A' M M' ι κ :
    crel ΣI (Live (MCase ι) :: Γ) M M' κ -> crel ΣI Γ (New A M) (New A' M') κ
| R_RecOSum ΣI Γ s s' V V' M M' N N' ι κ :
    vrel ΣI Γ s s' (MCase ι) -> vrel ΣI Γ V V' MOSum ->
    crel ΣI (Live ι :: Γ) M M' κ -> crel ΣI Γ N N' κ ->
    crel ΣI Γ (RecOSum s V M N) (RecOSum s' V' M' N') κ
(* junk: a dead case, allocated, abstracted over, passed *)
| R_DNew ΣI Γ A M R κ :
    crel ΣI (Dead :: Γ) M (ren_cm id id shift R) κ -> crel ΣI Γ (New A M) R κ
| R_DLam ΣI Γ A M R κ :
    crel ΣI Γ M R κ -> crel ΣI Γ (Lam A (ren_cm id id shift M)) R (MPend κ)
| R_DApp ΣI Γ M R d κ :
    crel ΣI Γ M R (MPend κ) -> dead Γ d -> crel ΣI Γ (App M d) R κ.

End Rel.

Scheme vrel_ind' := Induction for vrel Sort Prop
  with crel_ind' := Induction for crel Sort Prop.
Combined Scheme rel_ind from vrel_ind', crel_ind'.

(* ---------- Junk steps shrink the left ---------- *)

Lemma dead_small πl nL Γ d : dead πl nL Γ d -> vsize d = 1.
Proof. intros []; reflexivity. Qed.

(* new σ. L ↦ L[σₖ/σ] *)
Lemma junk_new_size A M k : csize (vsubst1 M (VCase k)) < csize (New A M).
Proof.
  unfold vsubst1. rewrite (proj2 size_subst); [cbn; lia |].
  apply small_scons; [reflexivity | exact small_var].
Qed.

(* (λσ. L) d ↦ L *)
Lemma junk_app_size A M d : vsize d = 1 ->
  csize (vsubst1 (ren_cm id id shift M) d) < csize (App (Lam A (ren_cm id id shift M)) d).
Proof.
  intros Hd. unfold vsubst1. rewrite (proj2 size_subst); [| apply small_scons; [exact Hd | exact small_var]].
  cbn. rewrite (proj2 size_ren). lia.
Qed.
