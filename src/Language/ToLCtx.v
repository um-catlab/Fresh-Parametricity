(* The translation of L_OSum contexts into L contexts, with alloc free (ToLTerm.v).
     cctr Γ B̲ ξh ξ Γ' C C' B̲'    the context C : Γ ⊢ B̲ ⇝ Γ' ⊢ B̲' translates to C';
                                  its parts at the renaming ξ, its hole at ξh
   There is one rule for each rule of context typing (CtxEquiv.v). A part of C off the path
   to the hole is a term, and is translated by the term relation; the hole is kept. The
   rules for inj, new and rec_OSum place the hole inside the library code of ToLTerm.v,
   at the same renaming the term rule uses there. So ξh is ξ shifted by every binder on
   the way to the hole, and plugging is exact:
     plug_toL        C ⇝ C' (hole at ξh) and M ⇝[ξh] M' give C[M] ⇝[ξ] C'[M'];
     toL_ctx_exists  every typed L_OSum context has a translation, at every ξ;
     toL_ctx_typed   the translation is a typed L context, whose hole has a context that
                     ξh embeds ⦇Γ⦈, Alloc in. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export ToLTerm CtxEquiv.
Import ListNotations.

(* ---------- The library code, with a hole ---------- *)

(* injT with the hole in the name, and in the payload *)
Definition injC0 (C : vctx) (V : vl) : vctx := VCThunk (CRecProd0 C (sendT V)).
Definition injC1 (s : vl) (C : vctx) : vctx := VCThunk (CRecProd1 s (CAppR (Force (var_vl 1)) C)).

(* newT with the hole in the body *)
Definition newC (a : vl) (A : vty) (B : cty) (C : cctx) : cctx :=
  CAppR (allocT a A B) (VCThunk (CLam (Dict A) C)).

(* recvT with the hole in the match branch, and in the no-match branch *)
Definition recvC2 (A : vty) (B : cty) (C : cctx) (N : cm) : cctx :=
  CAppL (CAppR (optT B) (VCThunk (CLam A C))) (VThunk N).
Definition recvC3 (A : vty) (B : cty) (M : cm) (C : cctx) : cctx :=
  CAppR (App (optT B) (VThunk (Lam A M))) (VCThunk C).

(* matchT with the hole in the name, the tagged value, and each branch *)
Definition matchC0 (C : vctx) (V : vl) (A : vty) (B : cty) (M N : cm) : cctx :=
  CRecProd0 C (matchBodyT V A B M N).
Definition matchC1 (s : vl) (C : vctx) (A : vty) (B : cty) (M N : cm) : cctx :=
  CRecProd1 s (CAppL (CTAppC (CForce C) B) (contT A B M N)).
Definition matchC2 (s V : vl) (A : vty) (B : cty) (C : cctx) (N : cm) : cctx :=
  CRecProd1 s (CAppR (tagT V B) (VCThunk (CLam Tag (recvC2 A B C N)))).
Definition matchC3 (s V : vl) (A : vty) (B : cty) (M : cm) (C : cctx) : cctx :=
  CRecProd1 s (CAppR (tagT V B) (VCThunk (CLam Tag (recvC3 A B M C)))).

Lemma plug_injC0 C V M : vplug (injC0 C V) M = injT (vplug C M) V.
Proof. reflexivity. Qed.
Lemma plug_injC1 s C M : vplug (injC1 s C) M = injT s (vplug C M).
Proof. reflexivity. Qed.
Lemma plug_newC a A B C M : cplug (newC a A B C) M = newT a A B (cplug C M).
Proof. reflexivity. Qed.
Lemma plug_matchC0 C V A B M N P : cplug (matchC0 C V A B M N) P = matchT (vplug C P) V A B M N.
Proof. reflexivity. Qed.
Lemma plug_matchC1 s C A B M N P : cplug (matchC1 s C A B M N) P = matchT s (vplug C P) A B M N.
Proof. reflexivity. Qed.
Lemma plug_matchC2 s V A B C N P : cplug (matchC2 s V A B C N) P = matchT s V A B (cplug C P) N.
Proof. reflexivity. Qed.
Lemma plug_matchC3 s V A B M C P : cplug (matchC3 s V A B M C) P = matchT s V A B M (cplug C P).
Proof. reflexivity. Qed.

(* ---------- The translation ---------- *)

Inductive cctr (Γ : list vty) (B : cty) (ξh : nat -> nat) :
  (nat -> nat) -> list vty -> cctx -> cctx -> cty -> Prop :=
| CR_Hole :
    cctr Γ B ξh ξh Γ CHole CHole B
| CR_Force ξ Γ' C C' B' :
    vctr Γ B ξh ξ Γ' C C' (TU B') ->
    cctr Γ B ξh ξ Γ' (CForce C) (CForce C') B'
| CR_Lam ξ Γ' A C C' B' :
    cctr Γ B ξh (up_ren ξ) (A :: Γ') C C' B' ->
    cctr Γ B ξh ξ Γ' (CLam A C) (CLam ⦇A⦈ᵛ C') (TArr A B')
| CR_AppL ξ Γ' C C' V V' A B' :
    cctr Γ B ξh ξ Γ' C C' (TArr A B') -> Γ' ⊢v V ⇝[ξ] V' : A ->
    cctr Γ B ξh ξ Γ' (CAppL C V) (CAppL C' V') B'
| CR_AppR ξ Γ' M M' C C' A B' :
    Γ' ⊢c M ⇝[ξ] M' : TArr A B' -> vctr Γ B ξh ξ Γ' C C' A ->
    cctr Γ B ξh ξ Γ' (CAppR M C) (CAppR M' C') B'
| CR_TLamV ξ Γ' C C' B' :
    cctr Γ B ξh ξ (shiftV Γ') C C' B' ->
    cctr Γ B ξh ξ Γ' (CTLamV C) (CTLamV C') (TAllV B')
| CR_TAppV ξ Γ' C C' A B' :
    cctr Γ B ξh ξ Γ' C C' (TAllV B') ->
    cctr Γ B ξh ξ Γ' (CTAppV C A) (CTAppV C' ⦇A⦈ᵛ) (vinst B' A)
| CR_TLamC ξ Γ' C C' B' :
    cctr Γ B ξh ξ (shiftC Γ') C C' B' ->
    cctr Γ B ξh ξ Γ' (CTLamC C) (CTLamC C') (TAllC B')
| CR_TAppC ξ Γ' C C' B1 B' :
    cctr Γ B ξh ξ Γ' C C' (TAllC B') ->
    cctr Γ B ξh ξ Γ' (CTAppC C B1) (CTAppC C' ⦇B1⦈ᶜ) (cinst B' B1)
| CR_RecB0 ξ Γ' C C' M M' N N' B' :
    vctr Γ B ξh ξ Γ' C C' TBool -> Γ' ⊢c M ⇝[ξ] M' : B' -> Γ' ⊢c N ⇝[ξ] N' : B' ->
    cctr Γ B ξh ξ Γ' (CRecB0 C M N) (CRecB0 C' M' N') B'
| CR_RecB1 ξ Γ' V V' C C' N N' B' :
    Γ' ⊢v V ⇝[ξ] V' : TBool -> cctr Γ B ξh ξ Γ' C C' B' -> Γ' ⊢c N ⇝[ξ] N' : B' ->
    cctr Γ B ξh ξ Γ' (CRecB1 V C N) (CRecB1 V' C' N') B'
| CR_RecB2 ξ Γ' V V' M M' C C' B' :
    Γ' ⊢v V ⇝[ξ] V' : TBool -> Γ' ⊢c M ⇝[ξ] M' : B' -> cctr Γ B ξh ξ Γ' C C' B' ->
    cctr Γ B ξh ξ Γ' (CRecB2 V M C) (CRecB2 V' M' C') B'
| CR_RecProd0 ξ Γ' C C' M M' A A' B' :
    vctr Γ B ξh ξ Γ' C C' (TProd A A') -> A' :: A :: Γ' ⊢c M ⇝[up_ren (up_ren ξ)] M' : B' ->
    cctr Γ B ξh ξ Γ' (CRecProd0 C M) (CRecProd0 C' M') B'
| CR_RecProd1 ξ Γ' V V' C C' A A' B' :
    Γ' ⊢v V ⇝[ξ] V' : TProd A A' -> cctr Γ B ξh (up_ren (up_ren ξ)) (A' :: A :: Γ') C C' B' ->
    cctr Γ B ξh ξ Γ' (CRecProd1 V C) (CRecProd1 V' C') B'
| CR_Halt ξ Γ' C C' :
    vctr Γ B ξh ξ Γ' C C' TBool ->
    cctr Γ B ξh ξ Γ' (CHalt C) (CHalt C') TObs
| CR_Fix ξ Γ' C C' B' :
    cctr Γ B ξh (up_ren ξ) (TU B' :: Γ') C C' B' ->
    cctr Γ B ξh ξ Γ' (CFix B' C) (CFix ⦇B'⦈ᶜ C') B'
| CR_New ξ Γ' A C C' B' :
    cctr Γ B ξh (up_ren ξ) (TCase A :: Γ') C C' B' ->
    cctr Γ B ξh ξ Γ' (CNew A C) (newC (var_vl (ξ (length Γ'))) ⦇A⦈ᵛ ⦇B'⦈ᶜ C') B'
| CR_RecOSum0 ξ Γ' C C' V V' M M' N N' A B' :
    vctr Γ B ξh ξ Γ' C C' (TCase A) -> Γ' ⊢v V ⇝[funcomp sh2 ξ] V' : TOSum ->
    A :: Γ' ⊢c M ⇝[up_ren (funcomp sh3 ξ)] M' : B' -> Γ' ⊢c N ⇝[funcomp sh3 ξ] N' : B' ->
    cctr Γ B ξh ξ Γ' (CRecOSum0 C V M N) (matchC0 C' V' ⦇A⦈ᵛ ⦇B'⦈ᶜ M' N') B'
| CR_RecOSum1 ξ Γ' s s' C C' M M' N N' A B' :
    Γ' ⊢v s ⇝[ξ] s' : TCase A -> vctr Γ B ξh (funcomp sh2 ξ) Γ' C C' TOSum ->
    A :: Γ' ⊢c M ⇝[up_ren (funcomp sh3 ξ)] M' : B' -> Γ' ⊢c N ⇝[funcomp sh3 ξ] N' : B' ->
    cctr Γ B ξh ξ Γ' (CRecOSum1 s C M N) (matchC1 s' C' ⦇A⦈ᵛ ⦇B'⦈ᶜ M' N') B'
| CR_RecOSum2 ξ Γ' s s' V V' C C' N N' A B' :
    Γ' ⊢v s ⇝[ξ] s' : TCase A -> Γ' ⊢v V ⇝[funcomp sh2 ξ] V' : TOSum ->
    cctr Γ B ξh (up_ren (funcomp sh3 ξ)) (A :: Γ') C C' B' -> Γ' ⊢c N ⇝[funcomp sh3 ξ] N' : B' ->
    cctr Γ B ξh ξ Γ' (CRecOSum2 s V C N) (matchC2 s' V' ⦇A⦈ᵛ ⦇B'⦈ᶜ C' N') B'
| CR_RecOSum3 ξ Γ' s s' V V' M M' C C' A B' :
    Γ' ⊢v s ⇝[ξ] s' : TCase A -> Γ' ⊢v V ⇝[funcomp sh2 ξ] V' : TOSum ->
    A :: Γ' ⊢c M ⇝[up_ren (funcomp sh3 ξ)] M' : B' -> cctr Γ B ξh (funcomp sh3 ξ) Γ' C C' B' ->
    cctr Γ B ξh ξ Γ' (CRecOSum3 s V M C) (matchC3 s' V' ⦇A⦈ᵛ ⦇B'⦈ᶜ M' C') B'
with vctr (Γ : list vty) (B : cty) (ξh : nat -> nat) :
  (nat -> nat) -> list vty -> vctx -> vctx -> vty -> Prop :=
| VR_PairL ξ Γ' C C' W W' A A' :
    vctr Γ B ξh ξ Γ' C C' A -> Γ' ⊢v W ⇝[ξ] W' : A' ->
    vctr Γ B ξh ξ Γ' (VCPairL C W) (VCPairL C' W') (TProd A A')
| VR_PairR ξ Γ' V V' C C' A A' :
    Γ' ⊢v V ⇝[ξ] V' : A -> vctr Γ B ξh ξ Γ' C C' A' ->
    vctr Γ B ξh ξ Γ' (VCPairR V C) (VCPairR V' C') (TProd A A')
| VR_Thunk ξ Γ' C C' B' :
    cctr Γ B ξh ξ Γ' C C' B' ->
    vctr Γ B ξh ξ Γ' (VCThunk C) (VCThunk C') (TU B')
| VR_InjL ξ Γ' C C' V V' A :
    vctr Γ B ξh ξ Γ' C C' (TCase A) -> Γ' ⊢v V ⇝[funcomp sh2 ξ] V' : A ->
    vctr Γ B ξh ξ Γ' (VCInjL C V) (injC0 C' V') TOSum
| VR_InjR ξ Γ' s s' C C' A :
    Γ' ⊢v s ⇝[ξ] s' : TCase A -> vctr Γ B ξh (funcomp sh2 ξ) Γ' C C' A ->
    vctr Γ B ξh ξ Γ' (VCInjR s C) (injC1 s' C') TOSum.

Scheme cctr_ind' := Induction for cctr Sort Prop
  with vctr_ind' := Induction for vctr Sort Prop.
Combined Scheme ctxtr_ind from cctr_ind', vctr_ind'.

(* ---------- Plugging ---------- *)

Theorem plug_toL Γ B ξh M M' :
  Γ ⊢c M ⇝[ξh] M' : B ->
  (forall ξ Γ' C C' B', cctr Γ B ξh ξ Γ' C C' B' -> Γ' ⊢c cplug C M ⇝[ξ] cplug C' M' : B') /\
  (forall ξ Γ' C C' A', vctr Γ B ξh ξ Γ' C C' A' -> Γ' ⊢v vplug C M ⇝[ξ] vplug C' M' : A').
Proof.
  intros HM. apply ctxtr_ind; intros; cbn [cplug vplug];
    rewrite ?plug_injC0, ?plug_injC1, ?plug_newC,
      ?plug_matchC0, ?plug_matchC1, ?plug_matchC2, ?plug_matchC3;
    try (econstructor; eassumption).
  (* hole *) exact HM.
Qed.

(* ---------- Existence ---------- *)

(* the translation of a part of the context that is a term *)
Ltac tr T ξ :=
  first [ destruct (proj1 toL_exists _ _ _ _ T eq_refl ξ); clear T
        | destruct (proj2 toL_exists _ _ _ _ T eq_refl ξ); clear T ].

(* the translation of the part that holds the hole *)
Ltac hole IH ξ := destruct (IH ξ) as (ξh & ?C' & ?); clear IH; exists ξh.

Theorem toL_ctx_exists Γ B :
  (forall C Γ' B', L_OSum ∣ Γ ⊢ B ⇝c C : Γ' ⊢ B' -> forall ξ, exists ξh C', cctr Γ B ξh ξ Γ' C C' B') /\
  (forall C Γ' A', L_OSum ∣ Γ ⊢ B ⇝v C : Γ' ⊢ A' -> forall ξ, exists ξh C', vctr Γ B ξh ξ Γ' C C' A').
Proof.
  apply ctx_typed_ind; intros.
  - (* hole *) exists ξ, CHole. constructor.
  - (* force *) hole H ξ. eexists. econstructor; eassumption.
  - (* λ *) hole H (up_ren ξ). eexists. econstructor; eassumption.
  - (* app, left *) hole H ξ. tr v ξ. eexists. econstructor; eassumption.
  - (* app, right *) tr c ξ. hole H ξ. eexists. econstructor; eassumption.
  - (* ΛX *) hole H ξ. eexists. econstructor; eassumption.
  - (* M[A] *) hole H ξ. eexists. econstructor; eassumption.
  - (* ΛX̲ *) hole H ξ. eexists. econstructor; eassumption.
  - (* M[B̲] *) hole H ξ. eexists. econstructor; eassumption.
  - (* rec_𝔹, scrutinee *) hole H ξ. tr c ξ. tr c0 ξ. eexists. econstructor; eassumption.
  - (* rec_𝔹, first branch *) tr v ξ. hole H ξ. tr c0 ξ. eexists. econstructor; eassumption.
  - (* rec_𝔹, second branch *) tr v ξ. tr c ξ. hole H ξ. eexists. econstructor; eassumption.
  - (* rec_×, scrutinee *) hole H ξ. tr c (up_ren (up_ren ξ)). eexists. econstructor; eassumption.
  - (* rec_×, body *) tr v ξ. hole H (up_ren (up_ren ξ)). eexists. econstructor; eassumption.
  - (* halt *) hole H ξ. eexists. econstructor; eassumption.
  - (* fix *) hole H (up_ren ξ). eexists. econstructor; eassumption.
  - (* new *) hole H (up_ren ξ). eexists. econstructor; eassumption.
  - (* rec_OSum, name *)
    hole H ξ. tr v0 (funcomp sh2 ξ). tr c (up_ren (funcomp sh3 ξ)). tr c0 (funcomp sh3 ξ).
    eexists. econstructor; eassumption.
  - (* rec_OSum, tagged value *)
    tr v ξ. hole H (funcomp sh2 ξ). tr c (up_ren (funcomp sh3 ξ)). tr c0 (funcomp sh3 ξ).
    eexists. econstructor; eassumption.
  - (* rec_OSum, match branch *)
    tr v ξ. tr v0 (funcomp sh2 ξ). hole H (up_ren (funcomp sh3 ξ)). tr c0 (funcomp sh3 ξ).
    eexists. econstructor; eassumption.
  - (* rec_OSum, no-match branch *)
    tr v ξ. tr v0 (funcomp sh2 ξ). tr c (up_ren (funcomp sh3 ξ)). hole H (funcomp sh3 ξ).
    eexists. econstructor; eassumption.
  - (* pair, left *) hole H ξ. tr v0 ξ. eexists. econstructor; eassumption.
  - (* pair, right *) tr v ξ. hole H ξ. eexists. econstructor; eassumption.
  - (* thunk *) hole H ξ. eexists. econstructor; eassumption.
  - (* inj, name *) hole H ξ. tr v0 (funcomp sh2 ξ). eexists. econstructor; eassumption.
  - (* inj, payload *) tr v ξ. hole H (funcomp sh2 ξ). eexists. econstructor; eassumption.
Qed.

(* ---------- The library code with a hole is typed ---------- *)

Lemma CT_InjC0 Δh B0 Δ C V A :
  L ∣ Δh ⊢ B0 ⇝v C : Δ ⊢ Dict A -> L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : A ->
  L ∣ Δh ⊢ B0 ⇝v injC0 C V : Δ ⊢ TU (FTy Tag).
Proof. intros HC HV. constructor. eapply CT_RecProd0; [exact HC | apply T_SendT, HV]. Qed.

Lemma CT_InjC1 Δh B0 Δ s C A :
  L ∣ [] ∣ Δ ⊢v s : Dict A -> L ∣ Δh ⊢ B0 ⇝v C : RecvTy A :: SendTy A :: Δ ⊢ A ->
  L ∣ Δh ⊢ B0 ⇝v injC1 s C : Δ ⊢ TU (FTy Tag).
Proof.
  intros Hs HC. constructor. eapply CT_RecProd1; [exact Hs |].
  eapply CT_AppR; [constructor; constructor; reflexivity | exact HC].
Qed.

Lemma CT_NewC Δh B0 Δ a A B C :
  nth_error Δ a = Some Alloc -> A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ Δh ⊢ B0 ⇝c C : Dict A :: Δ ⊢ B ->
  L ∣ Δh ⊢ B0 ⇝c newC (var_vl a) A B C : Δ ⊢ B.
Proof.
  intros E HA HB HC. eapply CT_AppR; [exact (T_AllocT _ _ _ _ E HA HB) |].
  constructor. constructor; [apply Dict_ok, HA | exact HC].
Qed.

Lemma CT_RecvC2 Δh B0 Δ A B C N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ Δh ⊢ B0 ⇝c C : A :: Tag :: RecvTy A :: Δ ⊢ B -> L ∣ [] ∣ Tag :: RecvTy A :: Δ ⊢c N : B ->
  L ∣ Δh ⊢ B0 ⇝c recvC2 A B C N : Tag :: RecvTy A :: Δ ⊢ B.
Proof.
  intros HA HB HC HN. eapply CT_AppL; [| constructor; exact HN].
  eapply CT_AppR; [exact (T_OptT _ _ _ HB) |]. constructor. constructor; assumption.
Qed.

Lemma CT_RecvC3 Δh B0 Δ A B M C :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: Δ ⊢c M : B -> L ∣ Δh ⊢ B0 ⇝c C : Tag :: RecvTy A :: Δ ⊢ B ->
  L ∣ Δh ⊢ B0 ⇝c recvC3 A B M C : Tag :: RecvTy A :: Δ ⊢ B.
Proof.
  intros HA HB HM HC. eapply CT_AppR; [| constructor; exact HC].
  eapply T_App; [exact (T_OptT _ _ _ HB) |]. constructor. constructor; assumption.
Qed.

Lemma CT_MatchC0 Δh B0 Δ C V A B M N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ Δh ⊢ B0 ⇝v C : Δ ⊢ Dict A ->
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : TU (FTy Tag) ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: SendTy A :: Δ ⊢c M : B ->
  L ∣ [] ∣ Tag :: RecvTy A :: SendTy A :: Δ ⊢c N : B ->
  L ∣ Δh ⊢ B0 ⇝c matchC0 C V A B M N : Δ ⊢ B.
Proof. intros HA HB HC HV HM HN. eapply CT_RecProd0; [exact HC | apply T_MatchBodyT; assumption]. Qed.

Lemma CT_MatchC1 Δh B0 Δ s C A B M N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ Δ ⊢v s : Dict A ->
  L ∣ Δh ⊢ B0 ⇝v C : RecvTy A :: SendTy A :: Δ ⊢ TU (FTy Tag) ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: SendTy A :: Δ ⊢c M : B ->
  L ∣ [] ∣ Tag :: RecvTy A :: SendTy A :: Δ ⊢c N : B ->
  L ∣ Δh ⊢ B0 ⇝c matchC1 s C A B M N : Δ ⊢ B.
Proof.
  intros HA HB Hs HC HM HN. eapply CT_RecProd1; [exact Hs |].
  apply (CT_AppL _ _ _ _ _ _ (TU (TArr Tag B))); [| apply T_ContT; assumption].
  rewrite <- (FTy_inst Tag B). apply CT_TAppC; [exact HB |]. constructor. exact HC.
Qed.

Lemma CT_MatchC2 Δh B0 Δ s V A B C N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ Δ ⊢v s : Dict A ->
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : TU (FTy Tag) ->
  L ∣ Δh ⊢ B0 ⇝c C : A :: Tag :: RecvTy A :: SendTy A :: Δ ⊢ B ->
  L ∣ [] ∣ Tag :: RecvTy A :: SendTy A :: Δ ⊢c N : B ->
  L ∣ Δh ⊢ B0 ⇝c matchC2 s V A B C N : Δ ⊢ B.
Proof.
  intros HA HB Hs HV HC HN. eapply CT_RecProd1; [exact Hs |].
  eapply CT_AppR; [exact (T_TagT _ _ _ HB HV) |].
  constructor. constructor; [apply Tag_ok | apply CT_RecvC2; assumption].
Qed.

Lemma CT_MatchC3 Δh B0 Δ s V A B M C :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ Δ ⊢v s : Dict A ->
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : TU (FTy Tag) ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: SendTy A :: Δ ⊢c M : B ->
  L ∣ Δh ⊢ B0 ⇝c C : Tag :: RecvTy A :: SendTy A :: Δ ⊢ B ->
  L ∣ Δh ⊢ B0 ⇝c matchC3 s V A B M C : Δ ⊢ B.
Proof.
  intros HA HB Hs HV HM HC. eapply CT_RecProd1; [exact Hs |].
  eapply CT_AppR; [exact (T_TagT _ _ _ HB HV) |].
  constructor. constructor; [apply Tag_ok | apply CT_RecvC3; assumption].
Qed.

(* ---------- The translation is typed ---------- *)

(* a part of the context that is a term *)
Ltac typed T E := first [ exact (proj1 toL_typed _ _ _ _ _ T _ E)
                        | exact (proj2 toL_typed _ _ _ _ _ T _ E) ].

(* the part that holds the hole, in the context Δ' that ξ' embeds Γ' in *)
Ltac hole_in IH E :=
  destruct (IH _ E) as (Δh & Hh & ?HC); cbn [toLV toLC] in *; exists Δh; split; [exact Hh |].

Theorem toL_ctx_typed Γ B ξh :
  (forall ξ Γ' C C' B', cctr Γ B ξh ξ Γ' C C' B' -> forall Δ, embeds ξ Γ' Δ ->
     exists Δh, embeds ξh Γ Δh /\ L ∣ Δh ⊢ ⦇B⦈ᶜ ⇝c C' : Δ ⊢ ⦇B'⦈ᶜ) /\
  (forall ξ Γ' C C' A', vctr Γ B ξh ξ Γ' C C' A' -> forall Δ, embeds ξ Γ' Δ ->
     exists Δh, embeds ξh Γ Δh /\ L ∣ Δh ⊢ ⦇B⦈ᶜ ⇝v C' : Δ ⊢ ⦇A'⦈ᵛ).
Proof.
  apply ctxtr_ind; intros; cbn [toLV toLC].
  - (* hole *) exists Δ. split; [exact H | constructor].
  - (* force *) hole_in H H0. constructor. exact HC.
  - (* λ *) hole_in H (embeds_up _ _ _ A H0). constructor; [apply (proj1 toL_ok) | exact HC].
  - (* app, left *) hole_in H H0. econstructor; [exact HC | typed v H0].
  - (* app, right *) hole_in H H0. econstructor; [typed c H0 | exact HC].
  - (* ΛX *) hole_in H (embeds_shiftV _ _ _ H0). constructor. exact HC.
  - (* M[A] *) hole_in H H0. rewrite toL_vinst. constructor; [apply (proj1 toL_ok) | exact HC].
  - (* ΛX̲ *) hole_in H (embeds_shiftC _ _ _ H0). constructor. exact HC.
  - (* M[B̲] *) hole_in H H0. rewrite toL_cinst. constructor; [apply (proj2 toL_ok) | exact HC].
  - (* rec_𝔹, scrutinee *) hole_in H H0. constructor; [exact HC | typed c H0 | typed c0 H0].
  - (* rec_𝔹, first branch *) hole_in H H0. constructor; [typed v H0 | exact HC | typed c0 H0].
  - (* rec_𝔹, second branch *) hole_in H H0. constructor; [typed v H0 | typed c H0 | exact HC].
  - (* rec_×, scrutinee *)
    hole_in H H0. econstructor; [exact HC | typed c (embeds_up _ _ _ A' (embeds_up _ _ _ A H0))].
  - (* rec_×, body *)
    hole_in H (embeds_up _ _ _ A' (embeds_up _ _ _ A H0)). econstructor; [typed v H0 | exact HC].
  - (* halt *) hole_in H H0. constructor. exact HC.
  - (* fix *) hole_in H (embeds_up _ _ _ (TU B') H0). constructor; [apply (proj2 toL_ok) | exact HC].
  - (* new *)
    hole_in H (embeds_up _ _ _ (TCase A) H0).
    apply CT_NewC; [eapply embeds_alloc; eassumption | apply (proj1 toL_ok) | apply (proj2 toL_ok) | exact HC].
  - (* rec_OSum, name *)
    hole_in H H0. apply CT_MatchC0; [apply (proj1 toL_ok) | apply (proj2 toL_ok) | exact HC
      | typed v0 (embeds_sh2 _ _ _ (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)
      | typed c (embeds_up _ _ _ A (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0))
      | typed c0 (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)].
  - (* rec_OSum, tagged value *)
    hole_in H (embeds_sh2 _ _ _ (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0).
    apply CT_MatchC1; [apply (proj1 toL_ok) | apply (proj2 toL_ok) | typed v H0 | exact HC
      | typed c (embeds_up _ _ _ A (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0))
      | typed c0 (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)].
  - (* rec_OSum, match branch *)
    hole_in H (embeds_up _ _ _ A (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)).
    apply CT_MatchC2; [apply (proj1 toL_ok) | apply (proj2 toL_ok) | typed v H0
      | typed v0 (embeds_sh2 _ _ _ (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0) | exact HC
      | typed c0 (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)].
  - (* rec_OSum, no-match branch *)
    hole_in H (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0).
    apply CT_MatchC3; [apply (proj1 toL_ok) | apply (proj2 toL_ok) | typed v H0
      | typed v0 (embeds_sh2 _ _ _ (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)
      | typed c (embeds_up _ _ _ A (embeds_sh3 _ _ _ Tag (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0))
      | exact HC].
  - (* pair, left *) hole_in H H0. constructor; [exact HC | typed v0 H0].
  - (* pair, right *) hole_in H H0. constructor; [typed v H0 | exact HC].
  - (* thunk *) hole_in H H0. constructor. exact HC.
  - (* inj, name *)
    hole_in H H0. apply (CT_InjC0 _ _ _ _ _ ⦇A⦈ᵛ); [exact HC | typed v0 (embeds_sh2 _ _ _ (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0)].
  - (* inj, payload *)
    hole_in H (embeds_sh2 _ _ _ (RecvTy ⦇A⦈ᵛ) (SendTy ⦇A⦈ᵛ) H0).
    apply (CT_InjC1 _ _ _ _ _ ⦇A⦈ᵛ); [typed v H0 | exact HC].
Qed.
