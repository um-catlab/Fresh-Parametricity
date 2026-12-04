(* Contextual equivalence for L and L_OSum.
   A context is a computation or value with one computation hole; plugging captures
   (the hole sits under the context's binders, so M may use them).
   ℓ ∣ Γ ⊢ B̲ ⇝c C : Γ' ⊢ B̲' types a context whose hole expects Γ ⊢ B̲ and which, filled,
   has type B̲' in Γ'. Programs start with nothing allocated, so contexts contain no case
   names (Σ = []), but they may allocate.
   M ≅ N when every context into closed programs of type Obs gives the same outcome.
   ≅ is a congruence: plugging both sides into a typed context preserves it.
   By type safety, programs with the same outcome also agree on divergence. *)

From Stdlib Require Import List.
Require Import Revive.gen.unscoped.
From Revive.FreshParam Require Export Derived OpSem Safety.
Import ListNotations.

Inductive cctx : Type :=
| CHole
| CForce (C : vctx)
| CLam (A : vty) (C : cctx)
| CAppL (C : cctx) (V : vl)
| CAppR (M : cm) (C : vctx)
| CTLamV (C : cctx)
| CTAppV (C : cctx) (A : vty)
| CTLamC (C : cctx)
| CTAppC (C : cctx) (B : cty)
| CRecB0 (C : vctx) (M N : cm)
| CRecB1 (V : vl) (C : cctx) (N : cm)
| CRecB2 (V : vl) (M : cm) (C : cctx)
| CRecProd0 (C : vctx) (M : cm)
| CRecProd1 (V : vl) (C : cctx)
| CHalt (C : vctx)
| CFix (B : cty) (C : cctx)
| CNew (A : vty) (C : cctx)
| CRecOSum0 (C : vctx) (V : vl) (M N : cm)
| CRecOSum1 (s : vl) (C : vctx) (M N : cm)
| CRecOSum2 (s V : vl) (C : cctx) (N : cm)
| CRecOSum3 (s V : vl) (M : cm) (C : cctx)
| CUnpack0 (A : vty) (B : cty) (C : vctx) (M : cm)
| CUnpack1 (A : vty) (B : cty) (V : vl) (C : cctx)
with vctx : Type :=
| VCPairL (C : vctx) (W : vl)
| VCPairR (V : vl) (C : vctx)
| VCThunk (C : cctx)
| VCInjL (C : vctx) (V : vl)
| VCInjR (s : vl) (C : vctx)
| VCPack (A A' : vty) (C : vctx).

Fixpoint cplug (C : cctx) (M : cm) : cm :=
  match C with
  | CHole => M
  | CForce C => Force (vplug C M)
  | CLam A C => Lam A (cplug C M)
  | CAppL C V => App (cplug C M) V
  | CAppR M' C => App M' (vplug C M)
  | CTLamV C => TLamV (cplug C M)
  | CTAppV C A => TAppV (cplug C M) A
  | CTLamC C => TLamC (cplug C M)
  | CTAppC C B => TAppC (cplug C M) B
  | CRecB0 C M1 M2 => RecB (vplug C M) M1 M2
  | CRecB1 V C M2 => RecB V (cplug C M) M2
  | CRecB2 V M1 C => RecB V M1 (cplug C M)
  | CRecProd0 C M1 => RecProd (vplug C M) M1
  | CRecProd1 V C => RecProd V (cplug C M)
  | CHalt C => Halt (vplug C M)
  | CFix B C => Fix B (cplug C M)
  | CNew A C => New A (cplug C M)
  | CRecOSum0 C V M1 M2 => RecOSum (vplug C M) V M1 M2
  | CRecOSum1 s C M1 M2 => RecOSum s (vplug C M) M1 M2
  | CRecOSum2 s V C M2 => RecOSum s V (cplug C M) M2
  | CRecOSum3 s V M1 C => RecOSum s V M1 (cplug C M)
  | CUnpack0 A B C M1 => Unpack A B (vplug C M) M1
  | CUnpack1 A B V C => Unpack A B V (cplug C M)
  end
with vplug (C : vctx) (M : cm) : vl :=
  match C with
  | VCPairL C W => VPair (vplug C M) W
  | VCPairR V C => VPair V (vplug C M)
  | VCThunk C => VThunk (cplug C M)
  | VCInjL C V => VInj (vplug C M) V
  | VCInjR s C => VInj s (vplug C M)
  | VCPack A A' C => VPack A A' (vplug C M)
  end.

Scheme cctx_ind' := Induction for cctx Sort Prop
  with vctx_ind' := Induction for vctx Sort Prop.
Combined Scheme ctx_ind from cctx_ind', vctx_ind'.

(* ---------- Context typing ---------- *)

Reserved Notation "ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B'"
  (at level 70, Γ at next level, B at next level, C at next level, Γ' at next level).
Reserved Notation "ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A'"
  (at level 70, Γ at next level, B at next level, C at next level, Γ' at next level).

Inductive cctx_typed (ℓ : lang) (Γ : list vty) (B : cty) : cctx -> list vty -> cty -> Prop :=
| CT_Hole :
    ℓ ∣ Γ ⊢ B ⇝c CHole : Γ ⊢ B
| CT_Force C Γ' B' :
    ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TU B' ->
    ℓ ∣ Γ ⊢ B ⇝c CForce C : Γ' ⊢ B'
| CT_Lam C Γ' A B' :
    okV ℓ A -> ℓ ∣ Γ ⊢ B ⇝c C : A :: Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CLam A C : Γ' ⊢ TArr A B'
| CT_AppL C V Γ' A B' :
    ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ TArr A B' -> ℓ ∣ [] ∣ Γ' ⊢v V : A ->
    ℓ ∣ Γ ⊢ B ⇝c CAppL C V : Γ' ⊢ B'
| CT_AppR M C Γ' A B' :
    ℓ ∣ [] ∣ Γ' ⊢c M : TArr A B' -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A ->
    ℓ ∣ Γ ⊢ B ⇝c CAppR M C : Γ' ⊢ B'
| CT_TLamV C Γ' B' :
    ℓ ∣ Γ ⊢ B ⇝c C : shiftV Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CTLamV C : Γ' ⊢ TAllV B'
| CT_TAppV C A Γ' B' :
    okV ℓ A -> ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ TAllV B' ->
    ℓ ∣ Γ ⊢ B ⇝c CTAppV C A : Γ' ⊢ vinst B' A
| CT_TLamC C Γ' B' :
    ℓ ∣ Γ ⊢ B ⇝c C : shiftC Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CTLamC C : Γ' ⊢ TAllC B'
| CT_TAppC C B1 Γ' B' :
    okC ℓ B1 -> ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ TAllC B' ->
    ℓ ∣ Γ ⊢ B ⇝c CTAppC C B1 : Γ' ⊢ cinst B' B1
| CT_RecB0 C M N Γ' B' :
    ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TBool -> ℓ ∣ [] ∣ Γ' ⊢c M : B' -> ℓ ∣ [] ∣ Γ' ⊢c N : B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecB0 C M N : Γ' ⊢ B'
| CT_RecB1 V C N Γ' B' :
    ℓ ∣ [] ∣ Γ' ⊢v V : TBool -> ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> ℓ ∣ [] ∣ Γ' ⊢c N : B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecB1 V C N : Γ' ⊢ B'
| CT_RecB2 V M C Γ' B' :
    ℓ ∣ [] ∣ Γ' ⊢v V : TBool -> ℓ ∣ [] ∣ Γ' ⊢c M : B' -> ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecB2 V M C : Γ' ⊢ B'
| CT_RecProd0 C M Γ' A A' B' :
    ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TProd A A' -> ℓ ∣ [] ∣ A' :: A :: Γ' ⊢c M : B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecProd0 C M : Γ' ⊢ B'
| CT_RecProd1 V C Γ' A A' B' :
    ℓ ∣ [] ∣ Γ' ⊢v V : TProd A A' -> ℓ ∣ Γ ⊢ B ⇝c C : A' :: A :: Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecProd1 V C : Γ' ⊢ B'
| CT_Halt C Γ' :
    ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TBool ->
    ℓ ∣ Γ ⊢ B ⇝c CHalt C : Γ' ⊢ TObs
| CT_Fix C Γ' B' :
    okC ℓ B' -> ℓ ∣ Γ ⊢ B ⇝c C : TU B' :: Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CFix B' C : Γ' ⊢ B'
| CT_New C A Γ' B' :
    ℓ = L_OSum -> ℓ ∣ Γ ⊢ B ⇝c C : TCase A :: Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CNew A C : Γ' ⊢ B'
| CT_RecOSum0 C V M N Γ' A B' :
    ℓ = L_OSum -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TCase A -> ℓ ∣ [] ∣ Γ' ⊢v V : TOSum ->
    ℓ ∣ [] ∣ A :: Γ' ⊢c M : B' -> ℓ ∣ [] ∣ Γ' ⊢c N : B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecOSum0 C V M N : Γ' ⊢ B'
| CT_RecOSum1 s C M N Γ' A B' :
    ℓ = L_OSum -> ℓ ∣ [] ∣ Γ' ⊢v s : TCase A -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TOSum ->
    ℓ ∣ [] ∣ A :: Γ' ⊢c M : B' -> ℓ ∣ [] ∣ Γ' ⊢c N : B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecOSum1 s C M N : Γ' ⊢ B'
| CT_RecOSum2 s V C N Γ' A B' :
    ℓ = L_OSum -> ℓ ∣ [] ∣ Γ' ⊢v s : TCase A -> ℓ ∣ [] ∣ Γ' ⊢v V : TOSum ->
    ℓ ∣ Γ ⊢ B ⇝c C : A :: Γ' ⊢ B' -> ℓ ∣ [] ∣ Γ' ⊢c N : B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecOSum2 s V C N : Γ' ⊢ B'
| CT_RecOSum3 s V M C Γ' A B' :
    ℓ = L_OSum -> ℓ ∣ [] ∣ Γ' ⊢v s : TCase A -> ℓ ∣ [] ∣ Γ' ⊢v V : TOSum ->
    ℓ ∣ [] ∣ A :: Γ' ⊢c M : B' -> ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝c CRecOSum3 s V M C : Γ' ⊢ B'
| CT_Unpack0 C M Γ' A B' :
    okC ℓ B' -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TEx A ->
    ℓ ∣ [] ∣ A :: shiftV Γ' ⊢c M : ren_cty shift id B' ->
    ℓ ∣ Γ ⊢ B ⇝c CUnpack0 A B' C M : Γ' ⊢ B'
| CT_Unpack1 V C Γ' A B' :
    okC ℓ B' -> ℓ ∣ [] ∣ Γ' ⊢v V : TEx A ->
    ℓ ∣ Γ ⊢ B ⇝c C : A :: shiftV Γ' ⊢ ren_cty shift id B' ->
    ℓ ∣ Γ ⊢ B ⇝c CUnpack1 A B' V C : Γ' ⊢ B'
with vctx_typed (ℓ : lang) (Γ : list vty) (B : cty) : vctx -> list vty -> vty -> Prop :=
| VCT_PairL C W Γ' A A' :
    ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A -> ℓ ∣ [] ∣ Γ' ⊢v W : A' ->
    ℓ ∣ Γ ⊢ B ⇝v VCPairL C W : Γ' ⊢ TProd A A'
| VCT_PairR V C Γ' A A' :
    ℓ ∣ [] ∣ Γ' ⊢v V : A -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' ->
    ℓ ∣ Γ ⊢ B ⇝v VCPairR V C : Γ' ⊢ TProd A A'
| VCT_Thunk C Γ' B' :
    ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' ->
    ℓ ∣ Γ ⊢ B ⇝v VCThunk C : Γ' ⊢ TU B'
| VCT_InjL C V Γ' A :
    ℓ = L_OSum -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ TCase A -> ℓ ∣ [] ∣ Γ' ⊢v V : A ->
    ℓ ∣ Γ ⊢ B ⇝v VCInjL C V : Γ' ⊢ TOSum
| VCT_InjR s C Γ' A :
    ℓ = L_OSum -> ℓ ∣ [] ∣ Γ' ⊢v s : TCase A -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A ->
    ℓ ∣ Γ ⊢ B ⇝v VCInjR s C : Γ' ⊢ TOSum
| VCT_Pack C A A' Γ' :
    okV ℓ A' -> ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ einst A A' ->
    ℓ ∣ Γ ⊢ B ⇝v VCPack A A' C : Γ' ⊢ TEx A
where "ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B'" := (cctx_typed ℓ Γ B C Γ' B')
  and "ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A'" := (vctx_typed ℓ Γ B C Γ' A').

Scheme cctx_typed_ind' := Induction for cctx_typed Sort Prop
  with vctx_typed_ind' := Induction for vctx_typed Sort Prop.
Combined Scheme ctx_typed_ind from cctx_typed_ind', vctx_typed_ind'.

(* filling a typed context with a term of the hole's type *)
Lemma plug_typed ℓ Γ B M : ℓ ∣ [] ∣ Γ ⊢c M : B ->
  (forall C Γ' B', ℓ ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> ℓ ∣ [] ∣ Γ' ⊢c cplug C M : B') /\
  (forall C Γ' A', ℓ ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' -> ℓ ∣ [] ∣ Γ' ⊢v vplug C M : A').
Proof.
  intros HM. apply ctx_typed_ind; intros; cbn; try (econstructor; eassumption).
  exact HM.
Qed.

(* ---------- Composition ---------- *)

(* ccomp C D fills C's hole with D *)
Fixpoint ccomp (C D : cctx) : cctx :=
  match C with
  | CHole => D
  | CForce C => CForce (vcomp C D)
  | CLam A C => CLam A (ccomp C D)
  | CAppL C V => CAppL (ccomp C D) V
  | CAppR M C => CAppR M (vcomp C D)
  | CTLamV C => CTLamV (ccomp C D)
  | CTAppV C A => CTAppV (ccomp C D) A
  | CTLamC C => CTLamC (ccomp C D)
  | CTAppC C B => CTAppC (ccomp C D) B
  | CRecB0 C M N => CRecB0 (vcomp C D) M N
  | CRecB1 V C N => CRecB1 V (ccomp C D) N
  | CRecB2 V M C => CRecB2 V M (ccomp C D)
  | CRecProd0 C M => CRecProd0 (vcomp C D) M
  | CRecProd1 V C => CRecProd1 V (ccomp C D)
  | CHalt C => CHalt (vcomp C D)
  | CFix B C => CFix B (ccomp C D)
  | CNew A C => CNew A (ccomp C D)
  | CRecOSum0 C V M N => CRecOSum0 (vcomp C D) V M N
  | CRecOSum1 s C M N => CRecOSum1 s (vcomp C D) M N
  | CRecOSum2 s V C N => CRecOSum2 s V (ccomp C D) N
  | CRecOSum3 s V M C => CRecOSum3 s V M (ccomp C D)
  | CUnpack0 A B C M => CUnpack0 A B (vcomp C D) M
  | CUnpack1 A B V C => CUnpack1 A B V (ccomp C D)
  end
with vcomp (C : vctx) (D : cctx) : vctx :=
  match C with
  | VCPairL C W => VCPairL (vcomp C D) W
  | VCPairR V C => VCPairR V (vcomp C D)
  | VCThunk C => VCThunk (ccomp C D)
  | VCInjL C V => VCInjL (vcomp C D) V
  | VCInjR s C => VCInjR s (vcomp C D)
  | VCPack A A' C => VCPack A A' (vcomp C D)
  end.

Lemma plug_comp D M :
  (forall C, cplug (ccomp C D) M = cplug C (cplug D M)) /\
  (forall C, vplug (vcomp C D) M = vplug C (cplug D M)).
Proof. apply ctx_ind; intros; cbn; congruence. Qed.

Lemma comp_typed ℓ Γ B D Γ0 B0 : ℓ ∣ Γ ⊢ B ⇝c D : Γ0 ⊢ B0 ->
  (forall C Γ' B', ℓ ∣ Γ0 ⊢ B0 ⇝c C : Γ' ⊢ B' -> ℓ ∣ Γ ⊢ B ⇝c ccomp C D : Γ' ⊢ B') /\
  (forall C Γ' A', ℓ ∣ Γ0 ⊢ B0 ⇝v C : Γ' ⊢ A' -> ℓ ∣ Γ ⊢ B ⇝v vcomp C D : Γ' ⊢ A').
Proof.
  intros HD. apply ctx_typed_ind; intros; cbn; try (econstructor; eassumption).
  exact HD.
Qed.

(* C takes computations of type B̲ in Γ to closed programs of type Obs *)
Definition ctx_typed (ℓ : lang) (C : cctx) (Γ : list vty) (B : cty) : Prop :=
  ℓ ∣ Γ ⊢ B ⇝c C : [] ⊢ TObs.

(* halt with the same boolean, or both raise ℧; then they also agree on divergence *)
Definition same_outcome (P Q : cm) : Prop :=
  (forall b, halts P b <-> halts Q b) /\ (errs P <-> errs Q).

Definition ctx_equiv (ℓ : lang) (Γ : list vty) (M N : cm) (B : cty) : Prop :=
  ℓ ∣ [] ∣ Γ ⊢c M : B /\ ℓ ∣ [] ∣ Γ ⊢c N : B /\
  forall C, ctx_typed ℓ C Γ B -> same_outcome (cplug C M) (cplug C N).

Notation "Γ ⊢L M ≅ N : B" := (ctx_equiv L Γ M N B) (at level 70, M at next level, N at next level).
Notation "Γ ⊢L_OSum M ≅ N : B" := (ctx_equiv L_OSum Γ M N B) (at level 70, M at next level, N at next level).

(* values are compared through ret, which any context can run *)
Definition ctx_equiv_v (ℓ : lang) (Γ : list vty) (V W : vl) (A : vty) : Prop :=
  ctx_equiv ℓ Γ (ret A V) (ret A W) (FTy A).

(* ---------- ≅ is an equivalence on well-typed computations ---------- *)

Lemma ctx_equiv_refl ℓ Γ M B : ℓ ∣ [] ∣ Γ ⊢c M : B -> ctx_equiv ℓ Γ M M B.
Proof. intros H. split; [exact H | split; [exact H |]]. intros C _. split; [intros b |]; reflexivity. Qed.

Lemma ctx_equiv_sym ℓ Γ M N B : ctx_equiv ℓ Γ M N B -> ctx_equiv ℓ Γ N M B.
Proof.
  intros [HM [HN H]]. split; [exact HN | split; [exact HM |]].
  intros C HC. destruct (H C HC) as [H1 H2]. split; [intros b; symmetry; apply H1 | symmetry; exact H2].
Qed.

Lemma ctx_equiv_trans ℓ Γ M N P B :
  ctx_equiv ℓ Γ M N B -> ctx_equiv ℓ Γ N P B -> ctx_equiv ℓ Γ M P B.
Proof.
  intros [HM [_ H]] [_ [HP H']]. split; [exact HM | split; [exact HP |]].
  intros C HC. destruct (H C HC) as [H1 H2], (H' C HC) as [H1' H2'].
  split; [intros b; rewrite H1; apply H1' | rewrite H2; exact H2'].
Qed.

(* ---------- ≅ is a congruence ---------- *)

Lemma ctx_equiv_cong ℓ Γ M N B D Γ' B' :
  ctx_equiv ℓ Γ M N B -> ℓ ∣ Γ ⊢ B ⇝c D : Γ' ⊢ B' ->
  ctx_equiv ℓ Γ' (cplug D M) (cplug D N) B'.
Proof.
  intros [HM [HN H]] HD.
  split; [exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ HD) |].
  split; [exact (proj1 (plug_typed _ _ _ _ HN) _ _ _ HD) |].
  intros C HC. rewrite <- !(proj1 (plug_comp D _)).
  apply H. exact (proj1 (comp_typed _ _ _ _ _ _ HD) _ _ _ HC).
Qed.

(* ---------- Divergence is matched as well ---------- *)

Lemma same_outcome_diverges ℓ P Q :
  ℓ ∣ [] ∣ [] ⊢c P : TObs -> ℓ ∣ [] ∣ [] ⊢c Q : TObs ->
  same_outcome P Q -> (diverges P <-> diverges Q).
Proof.
  intros HP HQ [Hh He]. rewrite (diverges_iff _ _ HP), (diverges_iff _ _ HQ).
  split; intros [H1 H2]; split.
  - intros b Hb. apply (H1 b), Hh, Hb.
  - intros Hq. apply H2, He, Hq.
  - intros b Hb. apply (H1 b), Hh, Hb.
  - intros Hp. apply H2, He, Hp.
Qed.

Lemma ctx_equiv_diverges ℓ Γ M N B C :
  ctx_equiv ℓ Γ M N B -> ctx_typed ℓ C Γ B ->
  (diverges (cplug C M) <-> diverges (cplug C N)).
Proof.
  intros [HM [HN H]] HC. apply (same_outcome_diverges ℓ).
  - exact (proj1 (plug_typed _ _ _ _ HM) _ _ _ HC).
  - exact (proj1 (plug_typed _ _ _ _ HN) _ _ _ HC).
  - exact (H C HC).
Qed.
