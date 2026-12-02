(* The name fragment of a three-run model. Left-to-middle and middle-to-right
   worlds are partial bijections. At a shared middle name the relation saved
   for the composite location is relational composition on payloads. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Syntax.
Import ListNotations.

Definition payload := vl -> vl -> Prop.
Definition chain (R S : payload) : payload := fun x z => exists y, R x y /\ S y z.
Definition same (R S : payload) := forall x y, R x y <-> S x y.
Definition converse (R : payload) : payload := fun x y => R y x.

Record world := World {
  left_size : nat;
  right_size : nat;
  lookup : nat -> option (nat * payload);
  live : forall i j R, lookup i = Some (j,R) -> i < left_size /\ j < right_size;
  injective : forall i i' j R R', lookup i = Some (j,R) -> lookup i' = Some (j,R') -> i = i'
}.

Definition names (W : world) (R : payload) i j :=
  exists R', lookup W i = Some (j,R') /\ same R R'.
Inductive sums (W : world) : payload :=
| boxed n m R x y : names W R n m -> R x y -> sums W (VInj (VName n) x) (VInj (VName m) y).

Definition vacant (a b : nat) : world.
Proof. refine (World a b (fun _ => None) _ _); intros; discriminate. Defined.

Definition extend (W : world) (R : payload) : world.
Proof.
  refine (World (S (left_size W)) (S (right_size W))
    (fun i => if Nat.eqb i (left_size W) then Some (right_size W,R) else lookup W i) _ _).
  - intros i j T. destruct (Nat.eqb i (left_size W)) eqn:E.
    + apply Nat.eqb_eq in E. inversion 1; subst; lia.
    + intro H. destruct (live _ _ _ _ H); lia.
  - intros i i' j T U. destruct (Nat.eqb i (left_size W)) eqn:E, (Nat.eqb i' (left_size W)) eqn:F;
      intros H G; try apply Nat.eqb_eq in E; try apply Nat.eqb_eq in F.
    + congruence.
    + injection H as <- _. destruct (live _ _ _ _ G); lia.
    + injection G as <- _. destruct (live _ _ _ _ H); lia.
    + eapply injective; eassumption.
Defined.

Definition compose_lookup W V i : option (nat * payload) :=
  match lookup W i with
  | None => None
  | Some (j,R) => option_map (fun kS => (fst kS, chain R (snd kS))) (lookup V j)
  end.

Lemma compose_lookup_some W V i k T :
  compose_lookup W V i = Some (k,T) <->
  exists j R S, lookup W i = Some (j,R) /\ lookup V j = Some (k,S) /\ T = chain R S.
Proof.
  unfold compose_lookup. destruct (lookup W i) as [[j R]|] eqn:E.
  - destruct (lookup V j) as [[m S]|] eqn:F; cbn.
    + split; [injection 1 as <- <-; eauto 8 |].
      intros (j' & R' & S' & H & G & ->). injection H as <- <-. rewrite F in G.
      injection G as <- <-. reflexivity.
    + split; [discriminate |]. intros (j' & R' & S' & H & G & _). injection H as <- <-. congruence.
  - split; [discriminate |]. intros (j & R & S & H & _). discriminate.
Qed.

Definition compose (W V : world) : world.
Proof.
  refine (World (left_size W) (right_size V) (compose_lookup W V) _ _).
  - intros i k T H. apply compose_lookup_some in H as (j & R & S & E & F & _).
    pose proof (live _ _ _ _ E). pose proof (live _ _ _ _ F). tauto.
  - intros i i' k T T' H G. apply compose_lookup_some in H as (j & R & S & E & F & _).
    apply compose_lookup_some in G as (j' & R' & S' & E' & F' & _).
    assert (j = j') by (eapply injective; eassumption). subst j'. eapply injective; eassumption.
Defined.

Lemma compose_names W V i j k R S : names W R i j -> names V S j k ->
  names (compose W V) (chain R S) i k.
Proof.
  intros (R' & E & HR) (S' & F & HS). exists (chain R' S'). split.
  - apply compose_lookup_some. eauto 8.
  - intros x z; split; intros (y & Hy & Hz); exists y; split; [apply HR | apply HS | apply HR | apply HS]; assumption.
Qed.

Theorem compose_sums W V x y z : sums W x y -> sums V y z -> sums (compose W V) x z.
Proof.
  inversion 1; subst. inversion 1; subst. econstructor.
  - eapply compose_names; eassumption.
  - eexists; split; eassumption.
Qed.

(* Allocation commutes with joining comparisons exactly when the two middle
   configurations share their allocation counter. No choice of names or
   identification of different runs is assumed. *)
Theorem compose_allocation W V R S : right_size W = left_size V -> forall i,
  lookup (compose (extend W R) (extend V S)) i = lookup (extend (compose W V) (chain R S)) i.
Proof.
  intros H i. cbn; unfold compose_lookup. cbn.
  destruct (Nat.eqb i (left_size W)) eqn:E.
  - rewrite H, Nat.eqb_refl. reflexivity.
  - destruct (lookup W i) as [[j T]|] eqn:F; [|reflexivity].
    destruct (live _ _ _ _ F) as [_ Hj]. replace (j =? left_size V) with false by (symmetry; apply Nat.eqb_neq; lia).
    reflexivity.
Qed.

(* A single partial bijection need not be a transitive relation on the
   shared syntax of name literals. Two consecutive fresh pairs exhibit it. *)
Definition eq_payload : payload := eq.
Definition offset_world := extend (extend (vacant 0 1) eq_payload) eq_payload.
Lemma offset_names : names offset_world eq_payload 0 1 /\ names offset_world eq_payload 1 2 /\
                      ~ names offset_world eq_payload 0 2.
Proof.
  split; [exists eq_payload; split; [reflexivity | firstorder] |].
  split; [exists eq_payload; split; [reflexivity | firstorder] |].
  intros (? & H & _). discriminate.
Qed.

(* Even if all three worlds use the same name, a saved arbitrary value
   relation need not behave like an equality or a partial isomorphism. *)
Definition bent x y := x = VFls \/ y = VTru.
Definition single R := extend (vacant 0 0) R.
Lemma single_name R : names (single R) R 0 0.
Proof. exists R; split; [reflexivity | firstorder]. Qed.

Definition opaque (x : vl) := VInj (VName 0) x.
Lemma single_sum R x y : sums (single R) (opaque x) (opaque y) <-> R x y.
Proof.
  split.
  - inversion 1; subst. match goal with H : names _ _ _ _ |- _ =>
      destruct H as (T & E & Hrel); cbn in E; injection E as <-; apply Hrel; assumption end.
  - intros. econstructor; [apply single_name | assumption].
Qed.

Theorem arbitrary_payload_is_not_difunctional :
  sums (single bent) (opaque VTru) (opaque VTru) /\
  sums (single (converse bent)) (opaque VTru) (opaque VFls) /\
  sums (single bent) (opaque VFls) (opaque VFls) /\
  ~ sums (single bent) (opaque VTru) (opaque VFls).
Proof.
  rewrite !single_sum. unfold converse, bent. repeat split; intuition discriminate.
Qed.

Print Assumptions compose_sums.
Print Assumptions compose_allocation.
Print Assumptions arbitrary_payload_is_not_difunctional.
