(* Replace dynamic and name types by booleans in PL mode. Native masking
   uses the original types. Both transformations act on open judgments. *)
From Stdlib Require Import List Bool.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Bridge Require Import AbstractAlgebra.
From Revive.FreshParam.Codex.Operational.NoMatch Require Export Machine.
From Revive.FreshParam.Codex.Operational Require Import Approximants.
Import ListNotations.

Definition dest h := match h with native => FPL | pure => PL end.
Definition ground := TyEnv TBool var_vty var_cty.
Definition tV h A := match h with native => A | pure => typeV ground A end.
Definition tC h B := match h with native => B | pure => typeC ground B end.
Definition tG h G := map (tV h) G.
Lemma groundV A : typeV (liftV ground) A = typeV ground A.
Proof. replace A with (ren_vty id id A) at 1 by (apply rinstId'_vty).
 apply (proj1 input_ren). repeat split; intros [|i];reflexivity. Qed.
Lemma groundVC B : typeC (liftV ground) B = typeC ground B.
Proof. replace B with (ren_cty id id B) at 1 by (apply rinstId'_cty).
 apply (proj2 input_ren). repeat split; intros [|i];reflexivity. Qed.
Lemma groundC A : typeV (liftC ground) A = typeV ground A.
Proof. replace A with (ren_vty id id A) at 1 by (apply rinstId'_vty).
 apply (proj1 input_ren). repeat split; intros [|i];reflexivity. Qed.
Lemma groundCC B : typeC (liftC ground) B = typeC ground B.
Proof. replace B with (ren_cty id id B) at 1 by (apply rinstId'_cty).
 apply (proj2 input_ren). repeat split; intros [|i];reflexivity. Qed.

Lemma protectV h A : okV (dest h) (tV h A).
Proof. destruct h; [exact I|apply goodV;repeat split;reflexivity]. Qed.
Lemma protectC h B : okC (dest h) (tC h B).
Proof. destruct h; [exact I|apply goodC;repeat split;reflexivity]. Qed.
Lemma ground_shiftV h G : tG h (shiftV G)=shiftV (tG h G).
Proof. destruct h;unfold tG,tV; [unfold shiftV;now rewrite !map_map|].
 rewrite <- (map_wkV ground). apply map_ext; intro A; symmetry;apply groundV. Qed.
Lemma ground_shiftC h G : tG h (shiftC G)=shiftC (tG h G).
Proof. destruct h;unfold tG,tV; [unfold shiftC;now rewrite !map_map|].
 rewrite <- (map_wkC ground). apply map_ext;intro A; symmetry;apply groundC. Qed.
Lemma tAllV h B : tC h (TAllV B)=TAllV (tC h B).
Proof. destruct h; cbn; [reflexivity|f_equal;apply groundVC]. Qed.
Lemma tAllC h B : tC h (TAllC B)=TAllC (tC h B).
Proof. destruct h; cbn; [reflexivity|f_equal;apply groundCC]. Qed.
Lemma tInstV h B A : tC h (vinst B A)=vinst (tC h B) (tV h A).
Proof. destruct h; [reflexivity|unfold tC,tV;now rewrite abs_vinst,groundVC]. Qed.
Lemma tInstC h B A : tC h (cinst B A)=cinst (tC h B) (tC h A).
Proof. destruct h; [reflexivity|unfold tC;now rewrite abs_cinst,groundCC]. Qed.
Lemma tBool h : tV h TBool=TBool. Proof. destruct h;reflexivity. Qed.
Lemma tObs h : tC h TObs=TObs. Proof. destruct h;reflexivity. Qed.
Lemma tU h B : tV h (TU B)=TU(tC h B). Proof. destruct h;reflexivity. Qed.
Lemma tArr h A B : tC h (TArr A B)=TArr (tV h A) (tC h B). Proof. destruct h;reflexivity. Qed.
Lemma tProd h A B : tV h (TProd A B)=TProd (tV h A) (tV h B). Proof. destruct h;reflexivity. Qed.
Lemma tCons h A G : tG h (A::G)=tV h A::tG h G. Proof. reflexivity. Qed.
Create Rewrite HintDb trunc_types.
#[export] Hint Rewrite ground_shiftV ground_shiftC tInstV tInstC tAllV tAllC tBool tObs tU tArr tProd tCons : trunc_types.

Lemma spin_typed L S G B : okC L B -> L ∣ S ∣ G ⊢c loop B:B.
Proof. intro H;apply T_Fix; [exact H|apply T_Force,T_Var;reflexivity]. Qed.
Lemma lowered h :
 (forall S G v A, FPL ∣ S ∣ G ⊢v v:A -> exists p, dest h ∣ tG h S ∣ tG h G ⊢v p:tV h A /\ valrel h v p) /\
 (forall S G m B, FPL ∣ S ∣ G ⊢c m:B -> exists n, dest h ∣ tG h S ∣ tG h G ⊢c n:tC h B /\ cmrel h m n).
Proof.
 apply typed_ind; intros; repeat match goal with H : exists _, _ /\ _ |- _ => destruct H as (? & ? & ?) end;
   autorewrite with trunc_types in *.
 all: try solve [eexists;split; [econstructor;first [eassumption|apply protectV|apply protectC]..|constructor; eassumption]].
 - exists (var_vl n). split; [apply T_Var;unfold tG;rewrite nth_error_map,e;reflexivity|constructor].
 - destruct h; [eexists;split; [eapply T_Inj; [reflexivity|eassumption|eassumption]|apply rinj;auto]|exists VTru;split;[constructor|apply rseal;reflexivity]].
 - destruct h. 
   + exists (VName n);split;[apply T_Name;[reflexivity|unfold tG;rewrite nth_error_map,e0;reflexivity]|apply (rname native)].
   + exists VTru;split;[constructor|apply (rname pure)].
 - exists (RecB x1 x0 x);split;[apply T_RecB|apply rbool];assumption.
 - destruct h.
   + eexists;split;[eapply T_New; [reflexivity|eassumption]|apply (rnew native _ A);assumption].
   + eexists;split;[eapply T_App with (A:=TBool); [eapply T_Lam; [reflexivity|eassumption]|apply T_True]|apply (rnew pure _ TBool);assumption].
 - eexists; split; [apply spin_typed,protectC|apply rcase].
Qed.
Lemma source_rel h :
 (forall S G v A, PL ∣ S ∣ G ⊢v v:A -> valrel h v v) /\
 (forall S G m B, PL ∣ S ∣ G ⊢c m:B -> cmrel h m m).
Proof. apply typed_ind;intros;try discriminate; constructor;assumption. Qed.
Lemma source_types :
 (forall A, plV A=true -> typeV ground A=A) /\ (forall B, plC B=true -> typeC ground B=B).
Proof. apply vty_cty_ind;cbn; intros;try discriminate; try reflexivity;
 rewrite ?groundVC,?groundCC; repeat match goal with H : _ && _=true |- _ => apply andb_true_iff in H as [] end;
 f_equal;eauto. Qed.
Lemma source_context G : Forall (fun A => plV A=true) G -> tG pure G=G.
Proof. induction 1;cbn;[reflexivity|f_equal;[apply (proj1 source_types),H|apply IHForall]]. Qed.
Lemma native_context G : tG native G=G.
Proof. unfold tG,tV;apply map_id. Qed.
