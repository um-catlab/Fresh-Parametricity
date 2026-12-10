(* The simulation relation  ΣI ∣ Γ ⊢ L ▷ⁿ R : κ  ("L is R plus administrative junk").
   Parameters: πl lists, for each right case name m, the left name π m; nL is the number
   of left names allocated. A left name not in πl is dead. ΣI gives the mode of each right
   name. Γ lists the term variables, shared by both sides: Live ι, or Dead (a left-only
   case variable that the right never mentions).
   The index n bounds the number of left steps taken before the right must step
   (junk steps); values carry a budget n only through E-U, spent when the thunk is forced.
   Rules: congruence for every constructor (type annotations and arguments are unrelated;
   modes carry the interface), and
     D-New  new σ. L ▷ R          if L ▷ R, σ dead
     D-λ    λσ. L ▷ R : Pend κ    if L ▷ R : κ, σ ∉ fv L
     D-App  L d ▷ R : κ           if L ▷ R : Pend κ, d dead
     B-λ, B-U, B-Λ, B-Λ̲           left β-redexes
     E-λ    λx. L ▷ R             if L ▷ R x
     E-Λ, E-Λ̲                      likewise
     E-U    thunk L ▷ V           if L ▷ force V
     E-×    rec_× V {y,z. L} ▷ R[V'/x]   if V ▷ V' and L ▷ R[(y,z)/x]
   A junk universal is ∀X. Pend κ: the left takes a case argument the right lacks. *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export CtxEquiv.
From Revive.FreshParam.Wrapper Require Export Translate.
From Revive.FreshParam.Wrapper Require Export Adapters Modes.
Import ListNotations.

Inductive entry := Live (ι : md) | Dead.

Definition ren_entry ξv ξc (e : entry) : entry :=
  match e with Live ι => Live (ren_md ξv ξc ι) | Dead => Dead end.
Definition subst_entry μv μc (e : entry) : entry :=
  match e with Live ι => Live (subst_md μv μc ι) | Dead => Dead end.

Definition shiftEV (Γ : list entry) : list entry := map (ren_entry shift id) Γ.
Definition shiftEC (Γ : list entry) : list entry := map (ren_entry id shift) Γ.
Definition shiftIV (ΣI : list md) : list md := map (ren_md shift id) ΣI.
Definition shiftIC (ΣI : list md) : list md := map (ren_md id shift) ΣI.

(* (y, z) for x, under the binders y, z *)
Definition pairsub : nat -> vl := scons (VPair (var_vl 1) (var_vl 0)) (fun i => var_vl (S (S i))).

(* the term variable a right computation forces at its head, if any *)
Fixpoint rhead (R : cm) : option nat :=
  match R with
  | Force (var_vl x) => Some x
  | App M _ | TAppV M _ | TAppC M _ => rhead M
  | _ => None
  end.

Section Rel.
Variables (πl : list nat) (nL : nat).

Inductive dead (Γ : list entry) : vl -> Prop :=
| D_Var x : nth_error Γ x = Some Dead -> dead Γ (var_vl x)
| D_Name k : k < nL -> ~ In k πl -> dead Γ (VCase k).

Inductive vrel : list md -> list entry -> nat -> vl -> vl -> md -> Prop :=
| R_Var ΣI Γ x ι : nth_error Γ x = Some (Live ι) -> vrel ΣI Γ 0 (var_vl x) (var_vl x) ι
| R_Tru ΣI Γ : vrel ΣI Γ 0 VTru VTru MBool
| R_Fls ΣI Γ : vrel ΣI Γ 0 VFls VFls MBool
| R_Pair ΣI Γ b1 b2 V1 V2 W1 W2 ι1 ι2 :
    vrel ΣI Γ b1 V1 W1 ι1 -> vrel ΣI Γ b2 V2 W2 ι2 ->
    vrel ΣI Γ 0 (VPair V1 V2) (VPair W1 W2) (MProd ι1 ι2)
| R_Thunk ΣI Γ n L R κ : crel ΣI Γ n L R κ -> vrel ΣI Γ 0 (VThunk L) (VThunk R) (MU κ)
| R_Inj ΣI Γ b1 b2 s s' V V' ι :
    vrel ΣI Γ b1 s s' (MCase ι) -> vrel ΣI Γ b2 V V' ι ->
    vrel ΣI Γ 0 (VInj s V) (VInj s' V') MOSum
| R_Name ΣI Γ m k ι :
    nth_error πl m = Some k -> nth_error ΣI m = Some ι ->
    vrel ΣI Γ 0 (VCase k) (VCase m) (MCase ι)
| R_EtaU ΣI Γ n L V κ : crel ΣI Γ n L (Force V) κ -> vrel ΣI Γ (S n) (VThunk L) V (MU κ)
| R_VMono ΣI Γ b b' V W ι : vrel ΣI Γ b V W ι -> b <= b' -> vrel ΣI Γ b' V W ι
with crel : list md -> list entry -> nat -> cm -> cm -> mc -> Prop :=
| R_Force ΣI Γ b V W κ : vrel ΣI Γ b V W (MU κ) -> crel ΣI Γ b (Force V) (Force W) κ
| R_Lam ΣI Γ n A A' L R ι κ :
    crel ΣI (Live ι :: Γ) n L R κ -> crel ΣI Γ 0 (Lam A L) (Lam A' R) (MArr ι κ)
| R_App ΣI Γ n b M M' V V' ι κ :
    crel ΣI Γ n M M' (MArr ι κ) -> vrel ΣI Γ b V V' ι -> crel ΣI Γ n (App M V) (App M' V') κ
| R_TLamV ΣI Γ n L R κ :
    crel (shiftIV ΣI) (shiftEV Γ) n L R κ -> crel ΣI Γ 0 (TLamV L) (TLamV R) (MAll κ)
| R_TAppV ΣI Γ n M M' A A' ι κ :
    crel ΣI Γ n M M' (MAll κ) -> crel ΣI Γ n (TAppV M A) (TAppV M' A') (minstV κ ι)
| R_TLamC ΣI Γ n L R κ :
    crel (shiftIC ΣI) (shiftEC Γ) n L R κ -> crel ΣI Γ 0 (TLamC L) (TLamC R) (MAllC κ)
| R_TAppC ΣI Γ n M M' B B' κ κ' :
    crel ΣI Γ n M M' (MAllC κ) -> crel ΣI Γ n (TAppC M B) (TAppC M' B') (minstC κ κ')
| R_RecB ΣI Γ b n1 n2 V V' M M' N N' κ :
    vrel ΣI Γ b V V' MBool -> crel ΣI Γ n1 M M' κ -> crel ΣI Γ n2 N N' κ ->
    crel ΣI Γ 0 (RecB V M N) (RecB V' M' N') κ
| R_RecProd ΣI Γ b n V V' M M' ι1 ι2 κ :
    vrel ΣI Γ b V V' (MProd ι1 ι2) -> crel ΣI (Live ι2 :: Live ι1 :: Γ) n M M' κ ->
    crel ΣI Γ 0 (RecProd V M) (RecProd V' M') κ
| R_Halt ΣI Γ b V V' : vrel ΣI Γ b V V' MBool -> crel ΣI Γ 0 (Halt V) (Halt V') MObs
| R_Err ΣI Γ κ : crel ΣI Γ 0 Err Err κ
| R_Fix ΣI Γ n B B' M M' κ :
    crel ΣI (Live (MU κ) :: Γ) n M M' κ -> crel ΣI Γ 0 (Fix B M) (Fix B' M') κ
| R_New ΣI Γ n A A' M M' ι κ :
    crel ΣI (Live (MCase ι) :: Γ) n M M' κ -> crel ΣI Γ 0 (New A M) (New A' M') κ
| R_RecOSum ΣI Γ b1 b2 n1 n2 s s' V V' M M' N N' ι κ :
    vrel ΣI Γ b1 s s' (MCase ι) -> vrel ΣI Γ b2 V V' MOSum ->
    crel ΣI (Live ι :: Γ) n1 M M' κ -> crel ΣI Γ n2 N N' κ ->
    crel ΣI Γ 0 (RecOSum s V M N) (RecOSum s' V' M' N') κ
| R_DNew ΣI Γ n A M R κ :
    crel ΣI (Dead :: Γ) n M (ren_cm id id shift R) κ -> crel ΣI Γ (S n) (New A M) R κ
| R_DLam ΣI Γ n A M R κ :
    crel ΣI Γ n M R κ -> crel ΣI Γ n (Lam A (ren_cm id id shift M)) R (MPend κ)
| R_DApp ΣI Γ n M R d κ :
    crel ΣI Γ n M R (MPend κ) -> dead Γ d -> crel ΣI Γ (S n) (App M d) R κ
| R_BLam ΣI Γ n A M V R κ :
    crel ΣI Γ n (vsubst1 M V) R κ -> crel ΣI Γ (S n) (App (Lam A M) V) R κ
| R_BForce ΣI Γ n M R κ : crel ΣI Γ n M R κ -> crel ΣI Γ (S n) (Force (VThunk M)) R κ
| R_BTLamV ΣI Γ n M A R κ :
    crel ΣI Γ n (tsubstV M A) R κ -> crel ΣI Γ (S n) (TAppV (TLamV M) A) R κ
| R_BTLamC ΣI Γ n M B R κ :
    crel ΣI Γ n (tsubstC M B) R κ -> crel ΣI Γ (S n) (TAppC (TLamC M) B) R κ
| R_ELam ΣI Γ n A M R ι κ :
    crel ΣI (Live ι :: Γ) n M (App (ren_cm id id shift R) (var_vl 0)) κ ->
    crel ΣI Γ (S n) (Lam A M) R (MArr ι κ)
| R_ETLamV ΣI Γ n M R κ :
    crel (shiftIV ΣI) (shiftEV Γ) n M (TAppV (ren_cm shift id id R) (var_vty 0)) κ ->
    crel ΣI Γ (S n) (TLamV M) R (MAll κ)
| R_ETLamC ΣI Γ n M R κ :
    crel (shiftIC ΣI) (shiftEC Γ) n M (TAppC (ren_cm id shift id R) (var_cty 0)) κ ->
    crel ΣI Γ (S n) (TLamC M) R (MAllC κ)
| R_EProd ΣI Γ b n V V' M R0 ι1 ι2 κ :
    vrel ΣI Γ b V V' (MProd ι1 ι2) ->
    crel ΣI (Live ι2 :: Live ι1 :: Γ) n M (subst_cm var_vty var_cty pairsub R0) κ ->
    crel ΣI Γ (S n) (RecProd V M) (vsubst1 R0 V') κ
| R_CMono ΣI Γ n n' M R κ : crel ΣI Γ n M R κ -> n <= n' -> crel ΣI Γ n' M R κ.

End Rel.

Scheme vrel_ind' := Induction for vrel Sort Prop
  with crel_ind' := Induction for crel Sort Prop.
Combined Scheme rel_ind from vrel_ind', crel_ind'.

(* ---------- Growing the parameters ---------- *)

(* πl' and ΣI' extend πl and ΣI; new left names are at least nL *)
Definition ext (πl : list nat) (nL : nat) (ΣI : list md) (πl' : list nat) (nL' : nat) (ΣI' : list md) :=
  nL <= nL' /\ exists p s, πl' = πl ++ p /\ ΣI' = ΣI ++ s /\ forall k, In k p -> nL <= k.

Lemma nth_error_app_some {A} (l l' : list A) n a : nth_error l n = Some a -> nth_error (l ++ l') n = Some a.
Proof. intros H. rewrite nth_error_app1; [exact H |]. apply nth_error_Some. congruence. Qed.

Lemma dead_ext πl nL πl' nL' ΣI ΣI' Γ d :
  ext πl nL ΣI πl' nL' ΣI' -> dead πl nL Γ d -> dead πl' nL' Γ d.
Proof.
  intros [Hn [p [s [-> [-> Hp]]]]] Hd. destruct Hd as [x Hx | k Hk Hin].
  - now constructor.
  - constructor; [lia |]. intros Hin'. apply in_app_or in Hin' as [? | Hin']; [auto |].
    specialize (Hp _ Hin'). lia.
Qed.

Lemma ext_shift πl nL ΣI πl' nL' ΣI' f :
  ext πl nL ΣI πl' nL' ΣI' -> ext πl nL (map f ΣI) πl' nL' (map f ΣI').
Proof.
  intros [Hn [p [s [-> [-> Hp]]]]]. split; [exact Hn |]. exists p, (map f s).
  rewrite map_app. auto.
Qed.

Lemma rel_ext πl nL πl' nL' :
  (forall ΣI Γ b V W ι, vrel πl nL ΣI Γ b V W ι ->
     forall ΣI', ext πl nL ΣI πl' nL' ΣI' -> vrel πl' nL' ΣI' Γ b V W ι) /\
  (forall ΣI Γ n L R κ, crel πl nL ΣI Γ n L R κ ->
     forall ΣI', ext πl nL ΣI πl' nL' ΣI' -> crel πl' nL' ΣI' Γ n L R κ).
Proof.
  apply rel_ind; intros; try (econstructor; eauto using dead_ext, ext_shift; fail).
  destruct H as [Hn [p [s [-> [-> Hp]]]]].
  econstructor; apply nth_error_app_some; eassumption.
Qed.
