(* Biorthogonality with public allocation. A pair of observation stacks must
   remain a legal test when private computations extend the world. Conversely,
   a computation must pass its tests in every future world. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate Derived FPLSubst OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Export CastDepth.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CurrentHeap.
Import ListNotations.

Record worlds := Worlds {
  state : Type;
  lhs : state -> list vty;
  rhs : state -> list vty;
  extends : state -> state -> Prop;
  ext_refl : forall w, extends w w;
  ext_trans : forall w j k, extends w j -> extends j k -> extends w k;
  left_grows : forall w j, extends w j -> length (lhs w) <= length (lhs j);
  right_grows : forall w j, extends w j -> length (rhs w) <= length (rhs j);
  link : state -> vty -> vty -> state;
  ext_link : forall w A B, extends w (link w A B);
  lhs_link : forall w A B, lhs (link w A B) = lhs w ++ [A];
  rhs_link : forall w A B, rhs (link w A B) = rhs w ++ [B]
}.

Section future_tests.
Context (W : worlds).
Local Abbreviation S := (state W).
Definition family (X : Type) := nat -> S -> X -> X -> Prop.
Definition persistent {X} (R : family X) := forall i j w v x y,
  j <= i -> extends W w v -> R i w x y -> R j v x y.
Definition legal L s := Forall strict s /\ supported_stack L s.
Lemma legal_future L J s : length L <= length J -> legal L s -> legal J s.
Proof. intros H [Hs Hl]. split; [assumption|eapply support_stack_grows; eassumption]. Qed.

Definition runs i w m n s t :=
  compare i (lhs W w) (execute s m) (rhs W w) (execute t n).
Definition tests (T : family stack) : family cm := fun i w m n =>
  forall j v s t, j <= i -> extends W w v -> legal (lhs W v) s -> legal (rhs W v) t ->
  T j v s t -> runs j v m n s t.
Definition terms (R : family cm) : family stack := fun i w s t =>
  forall j v m n, j <= i -> extends W w v -> R j v m n -> runs j v m n s t.

Lemma tests_persistent T : persistent (tests T).
Proof.
  intros i j w v m n Hij Hwv Hr k u s t Hk Hvu. apply (Hr k u s t); [lia|eapply ext_trans; eassumption].
Qed.
Lemma terms_persistent R : persistent (terms R).
Proof.
  intros i j w v m n Hij Hwv Hr k u s t Hk Hvu. apply (Hr k u s t); [lia|eapply ext_trans; eassumption].
Qed.
Lemma double_intro R : persistent R -> forall i w m n, R i w m n -> tests (terms R) i w m n.
Proof.
  intros P i w m n HR j v s t Hj Hv _ _ HT. apply (HT j v m n); [lia|apply ext_refl|].
  eapply P; eassumption.
Qed.
Lemma double_elim T : persistent T -> forall i w m n, tests (terms (tests T)) i w m n -> tests T i w m n.
Proof.
  intros P i w m n H j v s t Hj Hv Hs Ht HT. apply (H j v s t Hj Hv Hs Ht).
  intros k u a b Hk Hu Hab. apply (Hab k u s t); [lia|apply ext_refl| | |eapply P; eassumption].
  - eapply legal_future; [eapply left_grows,Hu|assumption].
  - eapply legal_future; [eapply right_grows,Hu|assumption].
Qed.

(* This rule allows the continuation to receive the newly allocated key.
   Its world is the public extension of the particular future chosen by the
   observing context. No locality condition on the body is needed. *)
Theorem public_allocation T i w A B m n : persistent T ->
  (forall j v, j <= i -> extends W w v ->
      tests T j (link W v A B)
        (vsubst1 m (VName (length (lhs W v)))) (vsubst1 n (VName (length (rhs W v))))) ->
  tests T i w (New A m) (New B n).
Proof.
  intros P HK j v s t Hj Hv Hs Ht Hst. specialize (HK j v Hj Hv).
  pose proof (ext_link W v A B) as Hext.
  assert (HL : legal (lhs W (link W v A B)) s) by (eapply legal_future; [eapply left_grows,Hext|exact Hs]).
  assert (HR : legal (rhs W (link W v A B)) t) by (eapply legal_future; [eapply right_grows,Hext|exact Ht]).
  specialize (HK j (link W v A B) s t ltac:(lia) (ext_refl W _) HL HR (P j j v (link W v A B) s t (Nat.le_refl _) Hext Hst)).
  unfold runs in *. rewrite lhs_link, rhs_link in HK. intros c Hc o.
  rewrite (after_silent _ _ _ _ (strict_step _ (proj1 Hs) _ _ _ _ (S_New _ _ _))).
  2: rewrite strict_cost by apply Hs; reflexivity.
  rewrite (after_silent _ _ _ _ (strict_step _ (proj1 Ht) _ _ _ _ (S_New _ _ _))).
  2: rewrite strict_cost by apply Ht; reflexivity.
  apply HK,Hc.
Qed.

Lemma silent_expansion T i w m n m' n' :
  (forall v, extends W w v -> path (lhs W v) m 0 (lhs W v) m') ->
  (forall v, extends W w v -> path (rhs W v) n 0 (rhs W v) n') ->
  tests T i w m' n' -> tests T i w m n.
Proof.
  intros Hl Hr H j v s t Hj Hext Hs Ht HT c Hc o.
  rewrite (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Hs) (Hl v Hext))).
  rewrite (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Ht) (Hr v Hext))).
  apply (H j v s t Hj Hext Hs Ht HT c Hc o).
Qed.

Definition sends (Y : family vl) (T : family stack) : family vl := fun i w k l =>
  forall j v x y, j <= i -> extends W w v -> Y j v x y ->
    tests T j v (App (Force k) x) (App (Force l) y).

Definition always_fresh (Y : family vl) A B := forall i w,
  Y i (link W w A B) (VName (length (lhs W w))) (VName (length (rhs W w))).

Definition call f Z k := App (TAppC f Z) k.
Definition factory k := New TBool (App (Force (ren_vl id id shift k)) (var_vl 0)).
Lemma expose k J Z : path J (call make_key Z k) 0 J (factory k).
Proof.
  unfold call,make_key,factory.
  match goal with |- path ?L ?M _ _ _ => eapply (path_more L M _ _ 0) end; [apply S_App,S_BetaC|]. cbn.
  match goal with |- path ?L ?M _ _ _ => eapply (path_more L M _ _ 0) end; [apply S_Beta|]. unfold vsubst1; cbn. asimpl. constructor.
Qed.
Lemma open_factory k p : vsubst1 (App (Force (ren_vl id id shift k)) (var_vl 0)) (VName p) = App (Force k) (VName p).
Proof. unfold vsubst1; asimpl; reflexivity. Qed.

Theorem new_producer Y T i w k l : persistent T -> always_fresh Y TBool TBool -> sends Y T i w k l ->
  tests T i w (factory k) (factory l).
Proof.
  intros P HF H. apply public_allocation; [assumption|]. intros j v Hji Hw. rewrite !open_factory.
  apply H; [lia|eapply ext_trans; [apply Hw|apply ext_link]|apply HF].
Qed.
Lemma exposed_wrapped J Z k :
  path J (call wrap_make_key Z k) 0 (J ++ [TBool]) (App (Force k) (VName (length J))).
Proof.
  unfold call, wrap_make_key, Wc, Wv, FTy, X, make_key.
  repeat first [apply path_done |
    match goal with |- path ?J ?M 0 _ _ =>
      eapply (path_more J M _ _ 0); [solve [repeat constructor]|]
    end; unfold vsubst1,tsubstC; cbn; asimpl].
Qed.

Theorem wrapped_producer Y T i w Z Z' k l :
  persistent T -> always_fresh Y TBool TBool -> sends Y T i w k l ->
  tests T i w (call wrap_make_key Z k) (call wrap_make_key Z' l).
Proof.
  intros HP HF H j v s t Hj Hv Hs Ht HT.
  set (u := link W v TBool TBool).
  assert (Hu : extends W v u) by apply ext_link.
  pose proof (H j u _ _ Hj (ext_trans W _ _ _ Hv Hu) (HF j v)) as HK.
  assert (Hs' : legal (lhs W u) s) by (eapply legal_future; [eapply left_grows,Hu|exact Hs]).
  assert (Ht' : legal (rhs W u) t) by (eapply legal_future; [eapply right_grows,Hu|exact Ht]).
  specialize (HK j u s t (Nat.le_refl _) (ext_refl W _) Hs' Ht' (HP j j v u s t (Nat.le_refl _) Hu HT)).
  unfold runs, u in *. rewrite lhs_link,rhs_link in HK. intros c Hc o.
  rewrite (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Hs) (exposed_wrapped _ _ _))).
  rewrite (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Ht) (exposed_wrapped _ _ _))).
  apply HK,Hc.
Qed.
End future_tests.

Print Assumptions wrapped_producer.

Print Assumptions public_allocation.
Print Assumptions new_producer.
