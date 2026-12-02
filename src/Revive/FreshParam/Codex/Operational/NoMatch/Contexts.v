(* Truncating a one-hole native context can erase its hole, precisely when
   a discarded native constructor enclosed it. In that case the result is
   one fixed term for all possible fillings. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import CtxEquiv OblTests.
From Revive.FreshParam.Codex.Ground Require Import Outcomes.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
From Revive.FreshParam.Codex.Operational.NoMatch Require Export Typing.
Import ListNotations.
Section truncation.
Context (h : mode) (Γ : list vty) (B : cty).
Definition cc C G A :=
 (exists D, dest h ∣ tG h Γ ⊢ tC h B ⇝c D : tG h G ⊢ tC h A /\
   forall m p, cmrel h m p -> cmrel h (cplug C m) (cplug D p)) \/
 (exists n, dest h ∣ [] ∣ tG h G ⊢c n:tC h A /\ forall m, cmrel h (cplug C m) n).
Definition vv C G A :=
 (exists D, dest h ∣ tG h Γ ⊢ tC h B ⇝v D : tG h G ⊢ tV h A /\
   forall m p, cmrel h m p -> valrel h (vplug C m) (vplug D p)) \/
 (exists v, dest h ∣ [] ∣ tG h G ⊢v v:tV h A /\ forall m, valrel h (vplug C m) v).

Ltac sides := repeat match goal with
 | H : FPL ∣ [] ∣ ?G ⊢c ?m : ?B |- _ =>
   let p := fresh "p" in let T := fresh "T" in let R := fresh "R" in
   destruct (proj2 (lowered h) _ _ _ _ H) as (p & T & R);clear H
 | H : FPL ∣ [] ∣ ?G ⊢v ?v : ?A |- _ =>
   let p := fresh "p" in let T := fresh "T" in let R := fresh "R" in
   destruct (proj1 (lowered h) _ _ _ _ H) as (p & T & R);clear H end.
Ltac typed := first [eassumption|apply protectV|apply protectC|reflexivity].
Ltac branch C f R :=
 match goal with E : (exists _, _ /\ _) \/ (exists _, _ /\ _) |- _ =>
   destruct E as [(K & HK & Hplug)|(q & Hq & Hplug)];
    [left;exists (C K)|right;exists (f q)]; split;
     [econstructor;typed|intros;cbn;apply R;auto|econstructor;typed|intros;cbn;apply R;auto] end.
Lemma mask_contexts :
 (forall C G A, FPL ∣ Γ ⊢ B ⇝c C : G ⊢ A -> cc C G A) /\
 (forall C G A, FPL ∣ Γ ⊢ B ⇝v C : G ⊢ A -> vv C G A).
Proof.
 apply ctx_typed_ind;unfold cc,vv;intros; sides;autorewrite with trunc_types in *.
 - left;exists CHole;split;[constructor|auto].
 - branch CForce Force rforce.
 - branch (CLam (tV h A)) (Lam (tV h A)) rlam.
 - branch (fun K => CAppL K p) (fun q => App q p) rapp.
 - branch (CAppR p) (App p) rapp.
 - branch CTLamV TLamV rtlv.
 - branch (fun K => CTAppV K (tV h A)) (fun q => TAppV q (tV h A)) rtav.
 - branch CTLamC TLamC rtlc.
 - branch (fun K => CTAppC K (tC h B1)) (fun q => TAppC q (tC h B1)) rtac.
 - branch (fun K => CRecB0 K p0 p) (fun q => RecB q p0 p) rbool.
 - branch (fun K => CRecB1 p0 K p) (fun q => RecB p0 q p) rbool.
 - branch (fun K => CRecB2 p0 p K) (fun q => RecB p0 p q) rbool.
 - branch (fun K => CRecProd0 K p) (fun q => RecProd q p) rsplit.
 - branch (CRecProd1 p) (RecProd p) rsplit.
 - branch CHalt Halt rhalt.
 - branch (CFix (tC h B')) (Fix (tC h B')) rfix.
 - destruct h.
   + branch (CNew A) (New A) (rnew native A A).
   + destruct H as [(K & HK & Hplug)|(q & Hq & Hplug)].
     * left;exists (CAppL (CLam TBool K) VTru); split.
       { eapply CT_AppL; [apply CT_Lam; [reflexivity|exact HK]|apply T_True]. }
       intros;cbn;apply (rnew pure A TBool);auto.
     * right;exists (App (Lam TBool q) VTru);split.
       { eapply T_App;[apply T_Lam; [reflexivity|exact Hq]|constructor]. }
       intros;cbn;apply (rnew pure A TBool);auto.
 - right;exists (loop (tC h B'));split;[apply spin_typed,protectC|intros;apply rcase].
 - right;exists (loop (tC h B'));split;[apply spin_typed,protectC|intros;apply rcase].
 - right;exists (loop (tC h B'));split;[apply spin_typed,protectC|intros;apply rcase].
 - right;exists (loop (tC h B'));split;[apply spin_typed,protectC|intros;apply rcase].
 - branch (fun K => VCPairL K p) (fun q => VPair q p) rpair.
 - branch (VCPairR p) (VPair p) rpair.
 - branch VCThunk VThunk rthunk.
 - destruct h.
   + branch (fun K => VCInjL K p) (fun q => VInj q p) rinj;reflexivity.
   + right;exists VTru;split;[constructor|intros;apply rseal;reflexivity].
 - destruct h.
   + branch (VCInjR p) (VInj p) rinj;reflexivity.
   + right;exists VTru;split;[constructor|intros;apply rseal;reflexivity].
Qed.
End truncation.

Definition zero_equiv G B M N := forall C, ctx_typed FPL C G B -> forall o,
 at_cost [] (cplug C M) 0 o <-> at_cost [] (cplug C N) 0 o.
Lemma compare_zero h GN GT B BT M N P Q :
 FPL ∣ [] ∣ GN ⊢c M:B -> FPL ∣ [] ∣ GN ⊢c N:B -> cmrel h M P -> cmrel h N Q ->
 GT=tG h GN -> BT=tC h B -> ctx_equiv (dest h) GT P Q BT -> zero_equiv GN B M N.
Proof.
 intros HM HN LM LN -> -> (_ & _ & Eq) C HC o.
 pose proof (proj1 (plug_typed _ _ _ _ HM) _ _ _ HC) as TyM.
 pose proof (proj1 (plug_typed _ _ _ _ HN) _ _ _ HC) as TyN.
 destruct (proj1 (mask_contexts h GN B) _ _ _ HC) as [(D & TD & R)|(q & Tq & R)].
 - rewrite tObs in TD. destruct (Eq D TD) as [Hb He].
   rewrite (zero_observation h _ _ [] _ _ TyM (or_intror eq_refl) (R _ _ LM)).
   rewrite (zero_observation h _ _ [] _ _ TyN (or_intror eq_refl) (R _ _ LN)).
   destruct o;[apply Hb|apply Hb|apply He].
 - rewrite (zero_observation h _ _ [] _ _ TyM (or_intror eq_refl) (R _)).
   rewrite (zero_observation h _ _ [] _ _ TyN (or_intror eq_refl) (R _));reflexivity.
Qed.

Require Revive.FreshParam.Codex.Bridge.AlgebraAdequacy.
Lemma literal_zero G B M N : Forall (fun A => plV A=true) G -> plC B=true ->
 G ⊢PL M ≅ N:B -> zero_equiv G B M N.
Proof.
 intros Ggood Bgood Eq. destruct Eq as (HM & HN & E).
 eapply (compare_zero pure G G B B M N M N).
 - exact (proj2 AlgebraAdequacy.embed_typed _ _ _ _ HM).
 - exact (proj2 AlgebraAdequacy.embed_typed _ _ _ _ HN).
 - exact (proj2 (source_rel pure) _ _ _ _ HM).
 - exact (proj2 (source_rel pure) _ _ _ _ HN).
 - symmetry;apply source_context,Ggood.
 - symmetry;apply (proj2 source_types),Bgood.
 - exact (conj HM (conj HN E)).
Qed.
Lemma native_zero G B M N : cmrel native M M -> cmrel native N N ->
 G ⊢FPL M ≅ N:B -> zero_equiv G B M N.
Proof. intros R S (HM & HN & E); eapply (compare_zero native G G B B M N M N);
  eauto using eq_sym,native_context. exact (conj HM (conj HN E)). Qed.
Lemma zero_cong G B M N : zero_equiv G B M N ->
 forall C H A, FPL ∣ G ⊢ B ⇝c C : H ⊢ A -> zero_equiv H A (cplug C M) (cplug C N).
Proof. intros E C H A T D R o;rewrite <-(proj1 (plug_comp C M)), <-(proj1 (plug_comp C N)).
 apply E. exact (proj1 (comp_typed _ _ _ _ _ _ T) _ _ _ R). Qed.
Print Assumptions literal_zero.
