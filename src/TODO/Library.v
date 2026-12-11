(* What a name library must provide, and why that is enough.
   A library is a realizer for alloc, together with a set of certified scripts, such that
     (1) alloc is closed and in the PER of Alloc                         (alloc_good)
     (2) completeness: every outcome of a closed L_OSum program is observed from its
         compilation on some certified script                           (complete)
     (3) reflection: an outcome observed from the compilation on a certified script is an
         outcome of the program                                         (reflect)
   The certified scripts are one set, fixed before any program: which scripts may be used
   cannot depend on the program run.
   Given any library, a logic proof of M = N gives contextual equivalence in L_OSum
   (deriv_ctx_equiv). If C[M] reaches an outcome, completeness gives a certified script on
   which ⌊C[M]⌋⁺ observes it; the model (LogicOSum.v) says ⌊C[N]⌋⁺ observes the same on
   every script; reflection takes it back to C[N].
   This file proves that, with no admits. Construct.v is where a library is built. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToL CtxEquiv.
From Revive.FreshParam.Model Require Export LogicOSum.
Import ListNotations.

(* ---------- Outcomes ---------- *)

Inductive outcome : Type := OTrue | OFalse | OErr.

(* the outcome of an L_OSum program, run from the empty heap *)
Definition native (P : cm) (o : outcome) : Prop :=
  match o with OTrue => halts P VTru | OFalse => halts P VFls | OErr => errs P end.

(* the same outcome, as a terminal of the realizers *)
Definition terminal_of (o : outcome) : uc :=
  match o with OTrue => UHalt UTru | OFalse => UHalt UFls | OErr => UErr end.

Lemma obs_terminal_of o : obs (terminal_of o).
Proof. unfold obs. destruct o; cbn; auto. Qed.

Definition program (P : cm) : Prop := L_OSum ∣ [] ∣ [] ⊢c P : TObs.

(* ---------- Libraries ---------- *)

(* run-time case names never occur in programs, so their realizers are never used *)
Definition libOf (a : uv) : lib := mkLib a (fun _ => UTru).

Record library := mkLibrary {
  alloc : uv;
  certified : script -> Prop;
  alloc_good : alloc_ok alloc;
  complete : forall P o, program P -> native P o ->
    exists s, certified s /\ observes s (compC (libOf alloc) P) (terminal_of o);
  reflect : forall P o s, program P -> certified s ->
    observes s (compC (libOf alloc) P) (terminal_of o) -> native P o }.

Lemma lib_ok_empty Lb : lib_ok (libOf (alloc Lb)) [].
Proof. split; [apply alloc_good | intros [|n] A E; discriminate E]. Qed.

(* ---------- Transfer ---------- *)

(* programs whose compilations agree on every script have the same outcomes *)
Lemma transfer Lb P Q : program P -> program Q ->
  compC (libOf (alloc Lb)) P ∼ compC (libOf (alloc Lb)) Q ->
  forall o, native P o -> native Q o.
Proof.
  intros HP HQ E o H. destruct (complete Lb P o HP H) as [s [Hs Ho]].
  apply (reflect Lb Q o s HQ Hs). apply E; [apply obs_terminal_of | exact Ho].
Qed.

(* related at Obs: the empty stacks are a test, so the two agree on every script *)
Lemma obs_per_obsEq η P Q : ⟦ TObs ⟧ᶜᵖ η P Q -> P ∼ Q.
Proof. intros H. apply (H [] []). intros M M' (b & -> & -> & _). apply obsEq_refl. Qed.

(* a program that halts, halts with a boolean *)
Lemma halts_bool P b : program P -> halts P b -> b = VTru \/ b = VFls.
Proof.
  intros HP [Σ H]. pose proof (steps_typed _ _ _ _ _ H _ HP) as HT.
  inversion HT; subst. eapply canon_bool; eassumption.
Qed.

(* any environment: the programs are closed and of type Obs *)
Definition η0 : PEnv := mkPEnv (fun _ => boolPER) (fun _ => obsC).

(* ---------- The theorem ---------- *)

Theorem deriv_ctx_equiv (Lb : library) Γ M N B :
  Forall (fun A => A ∈ᵛ L) Γ -> Γ ⊢L_c M : B -> Γ ⊢L_c N : B ->
  Γ ⨾ [] ⨾ [] ⊩ M =ᶜ[B] N -> Γ ⊢L_OSum M ≅ N : B.
Proof.
  intros HΓ HM HN D.
  pose proof (proj2 typed_L_OSum _ _ _ _ HM) as HM'.
  pose proof (proj2 typed_L_OSum _ _ _ _ HN) as HN'.
  split; [exact HM' | split; [exact HN' |]]. intros C HC.
  assert (HP : program (cplug C M)) by exact (proj1 (plug_typed _ _ _ _ HM') _ _ _ HC).
  assert (HQ : program (cplug C N)) by exact (proj1 (plug_typed _ _ _ _ HN') _ _ _ HC).
  pose proof (obs_per_obsEq η0 _ _
    (deriv_ctx_obs _ Γ M N B C (lib_ok_empty Lb) HΓ HM HN D HC η0)) as E.
  pose proof (transfer Lb _ _ HP HQ E) as T1.
  pose proof (transfer Lb _ _ HQ HP (obsEq_sym _ _ E)) as T2.
  split.
  - intros b. split; intros H.
    + destruct (halts_bool _ _ HP H) as [-> | ->]; [exact (T1 OTrue H) | exact (T1 OFalse H)].
    + destruct (halts_bool _ _ HQ H) as [-> | ->]; [exact (T2 OTrue H) | exact (T2 OFalse H)].
  - split; [exact (T1 OErr) | exact (T2 OErr)].
Qed.
