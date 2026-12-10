(* The adapters for open terms. For an L context Γ and an L type B̲,
     adaptG from to Γ B̲ M  :  view_to Γ ⊢ view_to B̲      when  view_from Γ ⊢ M : view_from B̲
   adapts the result with adaptC from to B̲ and every free variable x : A of M with
   adaptV to from A (x is supplied at view_to A and M sees it at view_from A).
     upG = adaptG Source Target        downG = adaptG Target Source
   adaptG Target Target Γ B̲ is the wrapper WG Γ B̲.
   Both are congruences for ≅: the result through boundary_context, each variable through
   substitution (Weaken.v). *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Safety.
From Revive.FreshParam.Wrapper Require Import Adequacy AdapterRel.
From Revive.FreshParam.Wrapper.Open Require Import Weaken.
Import ListNotations.

(* ---------- Definitions ---------- *)

(* adapt the free variable k, of L type A, throughout M *)
Definition advar (outer inner : iface) (k : nat) (A : vty) (M : cm) : cm :=
  adaptV outer inner A (var_vl k) (ren_cm id id (swap0 k) M).

Fixpoint advars (outer inner : iface) (k : nat) (Γ : list vty) (M : cm) : cm :=
  match Γ with [] => M | A :: Γ => advars outer inner (S k) Γ (advar outer inner k A M) end.

Definition adaptG (from to : iface) (Γ : list vty) (B : cty) (M : cm) : cm :=
  advars to from 0 Γ (adaptC from to B M).

Definition upG : list vty -> cty -> cm -> cm := adaptG Source Target.
Definition downG : list vty -> cty -> cm -> cm := adaptG Target Source.

Lemma Wvars_advars : forall Γ k M, Wvars k Γ M = advars Target Target k Γ M.
Proof.
  induction Γ as [|A Γ IH]; intros k M; [reflexivity |].
  cbn. rewrite IH. unfold Wvar, advar. rewrite (proj1 adapt_wrapper). reflexivity.
Qed.

Lemma WG_adaptG Γ B M : WG Γ B M = adaptG Target Target Γ B M.
Proof. unfold WG, adaptG. rewrite Wvars_advars, (proj2 adapt_wrapper). reflexivity. Qed.

Lemma map_viewS Γ : map (viewV Source) Γ = Γ.
Proof. induction Γ; cbn; congruence. Qed.

(* ---------- The variable swap ---------- *)

Lemma nth_error_mid {T} (Pre l : list T) a b x : x <> length Pre ->
  nth_error (Pre ++ a :: l) x = nth_error (Pre ++ b :: l) x.
Proof.
  intros Hx. destruct (Nat.lt_ge_cases x (length Pre)) as [Hl | Hl].
  - rewrite !nth_error_app1 by exact Hl. reflexivity.
  - rewrite !nth_error_app2 by exact Hl.
    destruct (x - length Pre) eqn:E; [lia | reflexivity].
Qed.

Lemma nth_error_swap0 {T} (Pre l : list T) a b x :
  nth_error (b :: Pre ++ a :: l) (swap0 (length Pre) x) = nth_error (Pre ++ b :: l) x.
Proof.
  unfold swap0. destruct (Nat.eqb_spec x (length Pre)) as [-> | Hne].
  - cbn. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - cbn. apply nth_error_mid, Hne.
Qed.

Lemma swap0_vsubst k M : vsubst1 (ren_cm id id (swap0 k) M) (var_vl k) = M.
Proof.
  unfold vsubst1. rewrite renSubst_cm. apply idSubst_cm; [reflexivity | reflexivity |].
  intros x. unfold funcomp, swap0. destruct (Nat.eqb_spec x k) as [-> | _]; reflexivity.
Qed.

(* ---------- Typing ---------- *)

Lemma advars_typed outer inner Σ C : forall Γ Pre M,
  Forall (fun A => plV A = true) Γ ->
  L_OSum ∣ Σ ∣ Pre ++ map (viewV inner) Γ ⊢c M : C ->
  L_OSum ∣ Σ ∣ Pre ++ map (viewV outer) Γ ⊢c advars outer inner (length Pre) Γ M : C.
Proof.
  induction Γ as [|A Γ IH]; intros Pre M HG HM; [exact HM |].
  inversion HG as [|? ? HA HG']; subst. cbn [advars map].
  specialize (IH (Pre ++ [viewV outer A])). rewrite <- !app_assoc, length_app, Nat.add_comm in IH. cbn [app length plus] in IH.
  apply IH; [exact HG' |].
  unfold advar. apply (proj1 adapters_typed); [exact HA | |].
  - apply T_Var. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - eapply typed_cren; [| exact HM]. intros x. apply nth_error_swap0.
Qed.

Lemma adaptG_typed from to Γ B P : Forall (fun A => plV A = true) Γ -> plC B = true ->
  L_OSum ∣ [] ∣ map (viewV from) Γ ⊢c P : viewC from B ->
  L_OSum ∣ [] ∣ map (viewV to) Γ ⊢c adaptG from to Γ B P : viewC to B.
Proof.
  intros HG HB HP. apply (advars_typed to from _ _ Γ []); [exact HG |].
  exact (proj2 adapters_typed B from to _ _ _ HB HP).
Qed.

(* ---------- The relation ---------- *)

Lemma advars_rel2 aL cL aR cR κ : ok aL aR -> ok cL cR -> forall Γ Pre n ML MR,
  Forall (fun A => plV A = true) Γ ->
  crel [] 0 [] (Pre ++ envM cL cR Γ) n ML MR κ ->
  exists n', crel [] 0 [] (Pre ++ envM aL aR Γ) n' (advars aL cL (length Pre) Γ ML) (advars aR cR (length Pre) Γ MR) κ.
Proof.
  intros Ha Hc. induction Γ as [|A Γ IH]; intros Pre n ML MR HG HM; [eauto |].
  inversion HG as [|? ? HA HG']; subst. cbn [advars envM map] in *.
  specialize (IH (Pre ++ [Live (modeV aL aR A)])). rewrite <- !app_assoc, length_app, Nat.add_comm in IH. cbn [app length plus] in IH.
  assert (Hk : crel [] 0 [] (Live (modeV cL cR A) :: Pre ++ Live (modeV aL aR A) :: envM cL cR Γ) n
                 (ren_cm id id (swap0 (length Pre)) ML) (ren_cm id id (swap0 (length Pre)) MR) κ).
  { apply (proj2 (rel_tren [] 0 [] _ _ _ ltac:(intros x e Hx; rewrite nth_error_swap0; exact Hx))). exact HM. }
  assert (Hv : vrel [] 0 [] (Pre ++ Live (modeV aL aR A) :: envM cL cR Γ) 0 (var_vl (length Pre)) (var_vl (length Pre)) (modeV aL aR A)).
  { constructor. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct (proj1 (adgen [] 0) A HA aL aR cL cR [] _ 0 _ _ n _ _ κ Ha Hc Hv Hk) as [n1 H1].
  eapply IH; [exact HG' | exact H1].
Qed.

Lemma advars_rel1 t f κ : forall Γ Pre n ML MR,
  Forall (fun A => plV A = true) Γ ->
  crel [] 0 [] (Pre ++ envM f Source Γ) n ML MR κ ->
  exists n', crel [] 0 [] (Pre ++ envM t Source Γ) n' (advars t f (length Pre) Γ ML) MR κ.
Proof.
  induction Γ as [|A Γ IH]; intros Pre n ML MR HG HM; [eauto |].
  inversion HG as [|? ? HA HG']; subst. cbn [advars envM map] in *.
  specialize (IH (Pre ++ [Live (modeV t Source A)])). rewrite <- !app_assoc, length_app, Nat.add_comm in IH. cbn [app length plus] in IH.
  assert (Hk : crel [] 0 [] (Live (modeV f Source A) :: Pre ++ Live (modeV t Source A) :: envM f Source Γ) n
                 (ren_cm id id (swap0 (length Pre)) ML) (ren_cm id id (swap0 (length Pre)) MR) κ).
  { apply (proj2 (rel_tren [] 0 [] _ _ _ ltac:(intros x e Hx; rewrite nth_error_swap0; exact Hx))). exact HM. }
  assert (Hv : vrel [] 0 [] (Pre ++ Live (modeV t Source A) :: envM f Source Γ) 0 (var_vl (length Pre)) (var_vl (length Pre)) (modeV t Source A)).
  { constructor. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct (proj1 (adr [] 0) A HA t f [] _ 0 _ _ n _ _ κ Hv Hk MR (eq_sym (swap0_vsubst _ _))) as [n1 H1].
  eapply IH; [exact HG' | exact H1].
Qed.

(* ---------- Congruence ---------- *)

Lemma boundary_adapt_open from to Γ B P : plC B = true -> L_OSum ∣ [] ∣ Γ ⊢c P : viewC from B ->
  ctx_equiv L_OSum Γ (cplug (boundary_context from to B) P) (adaptC from to B P) (viewC to B).
Proof.
  intros Hb HP. destruct (proj2 (rel_refl L_OSum) _ _ _ _ HP eq_refl) as [n Hn].
  rewrite <- (proj2 (mode_same_view from)) in Hn.
  destruct (proj2 (adgen [] 0) B Hb from from to to [] (envI Γ) (S n) (Force (VThunk P)) P
              (ok_diag from) (ok_diag to) (R_BForce _ _ _ _ _ _ _ _ Hn)) as [n' H].
  rewrite (proj2 (mode_same_view to)) in H.
  eapply adequacy; [| | eapply R_BLam'; [exact H |]].
  - exact (proj1 (plug_typed _ _ _ _ HP) _ _ _ (boundary_typed from to Γ B Hb)).
  - exact (proj2 adapters_typed B from to _ _ _ Hb HP).
  - unfold vsubst1. rewrite (proj2 adapt_nat). reflexivity.
Qed.

Lemma adaptC_cong from to Γ B X Y : plC B = true ->
  ctx_equiv L_OSum Γ X Y (viewC from B) ->
  ctx_equiv L_OSum Γ (adaptC from to B X) (adaptC from to B Y) (viewC to B).
Proof.
  intros Hb H. pose proof H as (HX & HY & _).
  eapply ctx_equiv_trans; [apply ctx_equiv_sym, boundary_adapt_open; assumption |].
  eapply ctx_equiv_trans; [eapply ctx_equiv_cong; [exact H | apply boundary_typed, Hb] |].
  apply boundary_adapt_open; assumption.
Qed.

(* adapting a value is a congruence in the continuation *)
Lemma adaptV_cong from to A : plV A = true -> forall Δ V K K' C,
  L_OSum ∣ [] ∣ Δ ⊢v V : viewV from A ->
  ctx_equiv L_OSum (viewV to A :: Δ) K K' C ->
  ctx_equiv L_OSum Δ (adaptV from to A V K) (adaptV from to A V K') C.
Proof.
  induction A as [n | | A1 IH1 A2 IH2 | B0 | A0 _ | ]; intros HA Δ V K K' C HV H;
    cbn [plV] in HA; try discriminate; cbn [adaptV].
  - (* X *)
    apply (ctx_equiv_subst (viewV to (var_vty n) :: Δ)); [| exact H].
    intros [|x] A' Hx; cbn in Hx; [injection Hx as <-; destruct from, to; exact HV | constructor; exact Hx].
  - (* 𝔹 *)
    apply (ctx_equiv_subst (viewV to TBool :: Δ)); [| exact H].
    intros [|x] A' Hx; cbn in Hx; [injection Hx as <-; destruct from, to; exact HV | constructor; exact Hx].
  - (* × *)
    apply Bool.andb_true_iff in HA as [HA1 HA2]. rewrite viewV_pair in HV.
    assert (HP : ctx_equiv L_OSum (viewV to A2 :: viewV to A1 :: viewV from A2 :: viewV from A1 :: Δ)
                   (subst_cm var_vty var_cty prodsub K) (subst_cm var_vty var_cty prodsub K') C).
    { apply (ctx_equiv_subst (viewV to (TProd A1 A2) :: Δ)); [| exact H].
      intros [|x] A' Hx; cbn in Hx.
      - injection Hx as <-. rewrite viewV_pair. constructor; constructor; reflexivity.
      - constructor. exact Hx. }
    eapply (ctx_equiv_cong _ _ _ _ _ (CRecProd1 V CHole)); [| eapply CT_RecProd1; [exact HV | constructor]].
    apply IH1; [exact HA1 | constructor; reflexivity |].
    apply IH2; [exact HA2 | constructor; reflexivity |].
    exact HP.
  - (* U B̲ *)
    apply (ctx_equiv_subst (viewV to (TU B0) :: Δ)); [| exact H].
    intros [|x] A' Hx; cbn in Hx; [injection Hx as <- | constructor; exact Hx].
    rewrite viewV_thunk in *. constructor. apply (proj2 adapters_typed); [exact HA |]. constructor. exact HV.
Qed.

Lemma advars_cong outer inner C : forall Γ Pre M N,
  Forall (fun A => plV A = true) Γ ->
  ctx_equiv L_OSum (Pre ++ map (viewV inner) Γ) M N C ->
  ctx_equiv L_OSum (Pre ++ map (viewV outer) Γ) (advars outer inner (length Pre) Γ M) (advars outer inner (length Pre) Γ N) C.
Proof.
  induction Γ as [|A Γ IH]; intros Pre M N HG H; [exact H |].
  inversion HG as [|? ? HA HG']; subst. cbn [advars map] in *.
  specialize (IH (Pre ++ [viewV outer A])). rewrite <- !app_assoc, length_app, Nat.add_comm in IH. cbn [app length plus] in IH.
  apply IH; [exact HG' |]. unfold advar.
  apply adaptV_cong; [exact HA | |].
  - apply T_Var. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - rewrite !(rinstInst'_cm id id (swap0 (length Pre))).
    apply (ctx_equiv_subst (Pre ++ viewV inner A :: map (viewV inner) Γ)); [| exact H].
    intros x A' Hx. apply T_Var. unfold funcomp. rewrite nth_error_swap0. exact Hx.
Qed.

Lemma adaptG_cong from to Γ B P Q :
  Forall (fun A => plV A = true) Γ -> plC B = true ->
  ctx_equiv L_OSum (map (viewV from) Γ) P Q (viewC from B) ->
  ctx_equiv L_OSum (map (viewV to) Γ) (adaptG from to Γ B P) (adaptG from to Γ B Q) (viewC to B).
Proof.
  intros HG Hb H. apply (advars_cong to from _ Γ []); [exact HG |].
  apply adaptC_cong; assumption.
Qed.
