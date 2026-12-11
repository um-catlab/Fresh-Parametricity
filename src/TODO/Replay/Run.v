(* Running the library on small programs, as a check of the code and the encoding.
   step and run compute the realizer machine (Realizers/Steps.v); run_observes says an
   answer from run is an observation. The examples compile an L_OSum program with the
   library, run it on a certified script, and get the native answer. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import Syntax.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO.Replay Require Import Code Script.
Import ListNotations.

(* ---------- The machine as a function ---------- *)

(* m = plug k h, with h not an application *)
Fixpoint unspine (m : uc) : uc * list uv :=
  match m with
  | UApp m v => let '(h, k) := unspine m in (h, k ++ [v])
  | _ => (m, [])
  end.

Lemma unspine_plug m : let '(h, k) := unspine m in plug k h = m.
Proof.
  induction m; cbn; try reflexivity.
  destruct (unspine m) as [h k]. rewrite plug_app. cbn. congruence.
Qed.

(* one step of the head h under the stack k *)
Definition head_step (s : script) (h : uc) (k : list uv) : option (script * uc) :=
  match h, k with
  | UForce (UThunk M), _ => Some (s, plug k M)
  | ULam M, v :: k => Some (s, plug k (usubst1 M v))
  | URecB UTru M N, _ => Some (s, plug k M)
  | URecB UFls M N, _ => Some (s, plug k N)
  | URecProd (UPair V W) M, _ => Some (s, plug k (usubst2 M V W))
  | URecNat UZero M N, _ => Some (s, plug k M)
  | URecNat (USucc V) M N, _ => Some (s, plug k (usubst1 N V))
  | UFix M, _ => Some (s, plug k (usubst1 M (UThunk (UFix M))))
  | UFixN (S n) M, _ => Some (s, plug k (usubst1 M (UThunk (UFixN n M))))
  | UFixN 0 M, _ => Some (s, plug k (UFixN 0 M))
  | UErr, _ :: k => Some (s, plug k UErr)
  | UCatch M, _ => Some (s, plug k (usubst1 M (escape k)))
  | UAbort M, _ => Some (s, M)
  | UChoose l r, _ => Some (advance s, plug k (select s l r))
  | _, _ => None
  end.

Definition step_fn (s : script) (m : uc) : option (script * uc) :=
  let '(h, k) := unspine m in head_step s h k.

Definition is_obs (m : uc) : bool :=
  match m with UHalt UTru | UHalt UFls | UErr => true | _ => false end.

Fixpoint run (fuel : nat) (s : script) (m : uc) : option uc :=
  match fuel with
  | 0 => None
  | S n => if is_obs m then Some m else
           match step_fn s m with Some (s', m') => run n s' m' | None => None end
  end.

Lemma pure_plug s k M M' : M ⤳ M' -> ⟪ s ∣ plug k M ⟫ ⟶ ⟪ s ∣ plug k M' ⟫.
Proof. intros H. apply S_Pure, plug_ustep, H. Qed.

Lemma effect_plug s k M s' N : estep s k M s' N -> ⟪ s ∣ plug k M ⟫ ⟶ ⟪ s' ∣ N ⟫.
Proof. intros H. apply S_Effect, estep_at, H. Qed.

Lemma head_step_sound s h k s' m' : head_step s h k = Some (s', m') -> ⟪ s ∣ plug k h ⟫ ⟶ ⟪ s' ∣ m' ⟫.
Proof.
  intros E. destruct h; cbn in E; try discriminate.
  all: repeat match type of E with
    | context [match ?x with _ => _ end] => destruct x; try discriminate
    end.
  all: injection E as E1 E2; subst s' m'.
  all: try solve [apply (pure_plug s k); constructor].
  all: try solve [apply (pure_plug s k (UApp _ _)); constructor].
  all: solve [apply (effect_plug s k); constructor].
Qed.

Lemma step_fn_sound s m s' m' : step_fn s m = Some (s', m') -> ⟪ s ∣ m ⟫ ⟶ ⟪ s' ∣ m' ⟫.
Proof.
  unfold step_fn. pose proof (unspine_plug m) as P. destruct (unspine m) as [h k].
  intros E. rewrite <- P. apply head_step_sound, E.
Qed.

Lemma is_obs_obs m : is_obs m = true -> obs m /\ uterm m.
Proof.
  destruct m; cbn; try discriminate; [| intros _; split; [right; right; reflexivity | constructor]].
  destruct u; try discriminate; intros _; (split; [unfold obs; auto | constructor]).
Qed.

Theorem run_observes n s m T : run n s m = Some T -> observes s m T /\ obs T.
Proof.
  revert s m. induction n as [|n IH]; intros s m E; cbn in E; [discriminate |].
  destruct (is_obs m) eqn:O.
  - injection E as <-. destruct (is_obs_obs _ O) as [HO HT]. split; [exists 0; constructor; exact HT | exact HO].
  - destruct (step_fn s m) as [[s' m']|] eqn:Hs; [| discriminate].
    destruct (IH _ _ E) as [[u X] HO]. split; [| exact HO].
    exists (S u). econstructor; [apply step_fn_sound, Hs | exact X].
Qed.

(* ---------- Examples ---------- *)

Definition compile (P : cm) : uc := compC (mkLib allocV (fun _ => UTru)) P.

(* new σ : Case 𝔹.  case inj σ true of σ x ⇒ halt x | _ ⇒ halt false      (native: true) *)
Definition ex_meet : cm :=
  New TBool (RecOSum (var_vl 0) (VInj (var_vl 0) VTru) (Halt (var_vl 0)) (Halt VFls)).

(* new σ. new τ.  case inj σ true of τ x ⇒ halt x | _ ⇒ halt false      (native: false) *)
Definition ex_miss : cm :=
  New TBool (New TBool (RecOSum (var_vl 0) (VInj (var_vl 1) VTru) (Halt (var_vl 0)) (Halt VFls))).

(* the meet, by saving the payload: create copy 0; at the match push it as copy 1 and
   revisit the allocation; at the same match, copy 1 delivers it *)
Definition w_push : list cmd := [create 0; push 0 1; deliver 1 1].

(* the meet, by saving the receiver: create copy 0; at the match pull the receiver into
   copy 1 and revisit; at the same match, copy 1 takes the payload to the saved receiver *)
Definition w_pull : list cmd := [create 0; pull 0 0 1; take 1].

Definition w_miss : list cmd := [create 0; create 1; miss 0 1].

Example run_push : run 1000 (encode w_push) (compile ex_meet) = Some (UHalt UTru).
Proof. vm_compute. reflexivity. Qed.

Example run_pull : run 1000 (encode w_pull) (compile ex_meet) = Some (UHalt UTru).
Proof. vm_compute. reflexivity. Qed.

Example run_miss : run 1000 (encode w_miss) (compile ex_miss) = Some (UHalt UFls).
Proof. vm_compute. reflexivity. Qed.

(* a lie loops: copy 0 claims a payload it does not carry *)
Example run_lie : run 1000 (encode [create 0; deliver 0 0]) (compile ex_meet) = None.
Proof. vm_compute. reflexivity. Qed.

(* one rule, at the state the previous one left *)
Ltac cert_step :=
  econstructor; [cbv [initial register next]; cbn; match goal with |- rule (State ?a ?d) _ _ =>
    first [ apply (r_create a d)
          | eapply (r_miss a d); [reflexivity | reflexivity | discriminate]
          | eapply (r_deliver a d); reflexivity
          | eapply (r_pull a d); reflexivity
          | eapply (r_push a d); reflexivity
          | eapply (r_take a d); reflexivity ] end |].

Example cert_push : certified (encode w_push).
Proof. exists w_push. split; [| reflexivity]. do 3 cert_step. constructor. Qed.

Example cert_pull : certified (encode w_pull).
Proof. exists w_pull. split; [| reflexivity]. do 3 cert_step. constructor. Qed.

Example cert_miss : certified (encode w_miss).
Proof. exists w_miss. split; [| reflexivity]. do 3 cert_step. constructor. Qed.

(* one name, two matches in a row:
     new σ : Case 𝔹.  case inj σ true of σ x ⇒ (case inj σ x of σ y ⇒ halt y | _ ⇒ halt false)
                                         | _ ⇒ halt false                     (native: true)
   Pushing at the second match revisits the allocation, and the replayed first match cannot
   use the payload saved for the second. So at the first match pull, and take: the saved
   receiver comes from the visit where σ's copy carries the payload of the second match. *)
Definition ex_twice : cm :=
  New TBool (RecOSum (var_vl 0) (VInj (var_vl 0) VTru)
    (RecOSum (var_vl 1) (VInj (var_vl 1) (var_vl 0)) (Halt (var_vl 0)) (Halt VFls))
    (Halt VFls)).

Definition w_twice : list cmd := [create 0; push 0 1; deliver 1 1; push 1 2; pull 2 2 3; take 3; deliver 2 2].

Example run_twice : run 3000 (encode w_twice) (compile ex_twice) = Some (UHalt UTru).
Proof. vm_compute. reflexivity. Qed.

Example cert_twice : certified (encode w_twice).
Proof. exists w_twice. split; [| reflexivity]. do 7 cert_step. constructor. Qed.

(* a payload that carries a name, and a match on that name:
     new τ : Case 𝔹.  new σ : Case (Case 𝔹).
       case inj σ τ of σ t ⇒ (case inj t true of τ x ⇒ halt x | _ ⇒ halt false)
                     | _ ⇒ halt false                                         (native: true)
   The first match pushes τ's copy 0 through σ. The second match then needs a copy of τ that
   carries true, so it pushes back to τ's allocation, and the replay allocates σ again. *)
Definition ex_carry : cm :=
  New TBool (New (TCase TBool)
    (RecOSum (var_vl 0) (VInj (var_vl 0) (var_vl 1))
      (RecOSum (var_vl 2) (VInj (var_vl 0) VTru) (Halt (var_vl 0)) (Halt VFls))
      (Halt VFls))).

Definition w_carry : list cmd :=
  [create 0; create 1; push 1 2; deliver 2 2; push 0 3; create 4; push 4 5; deliver 5 5; deliver 3 3].

Example run_carry : run 5000 (encode w_carry) (compile ex_carry) = Some (UHalt UTru).
Proof. vm_compute. reflexivity. Qed.

Example cert_carry : certified (encode w_carry).
Proof. exists w_carry. split; [| reflexivity]. do 9 cert_step. constructor. Qed.

(* so, for instance, the compiled program observes the native answer on a certified script *)
Example observes_push : certified (encode w_push) /\ observes (encode w_push) (compile ex_meet) (UHalt UTru).
Proof. split; [exact cert_push | exact (proj1 (run_observes _ _ _ _ run_push))]. Qed.
