(* A source proof tests both programs in a common observation heap. Growing
   worlds may decrease the cast budget. Tests are ordinary strict elimination
   spines supported by the current heap. *)
From Stdlib Require Import List Lia.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Logic.Worlds Require Export CastDepth.
Import ListNotations.

Record site := Site {
  order : Predicates.frame;
  rank : point order -> nat;
  store : point order -> list vty;
  rank_decreases : forall w v, next w v -> rank v <= rank w;
  store_grows : forall w v, next w v -> length (store w) <= length (store v)
}.
Abbreviation world S := (point (order S)).
Definition property (S : site) (X : Type) := world S -> X -> X -> Prop.
Definition monotone {S X} (R : property S X) := forall w v x y, next w v -> R w x y -> R v x y.
Definition contain {S X} (R T : property S X) := forall w x y, R w x y -> T w x y.
Definition converse {S X} (R : property S X) : property S X := fun w x y => R w y x.
Definition support_pair {X} (p : X -> Prop) (x y : X) := p x /\ p y.
Definition sc (S : site) w := supported_c (store S w).
Definition sv (S : site) w := supported_v (store S w).
Definition legal (S : site) w s := Forall strict s /\ supported_stack (store S w) s.
Lemma legal_next S w v s : next w v -> legal S w s -> legal S v s.
Proof. intros H [Ht Hs]. split; [exact Ht|eapply support_stack_grows; [eapply store_grows,H|apply Hs]]. Qed.
Lemma sc_next S w v m : next w v -> sc S w m -> sc S v m.
Proof. intro H; eapply support_c_grows, store_grows,H. Qed.
Lemma sv_next S w v x : next w v -> sv S w x -> sv S v x.
Proof. intro H; eapply support_v_grows, store_grows,H. Qed.

Definition passes S w m n s t := compare (rank S w) (store S w) (execute s m) (store S w) (execute t n).
Definition perp {S} (R : property S cm) : property S stack := fun w s t =>
 forall v, next w v -> forall m n, R v m n -> passes S v m n s t.
Definition tests {S} (K : property S stack) : property S cm := fun w m n =>
 forall v, next w v -> forall s t, legal S v s -> legal S v t -> K v s t -> passes S v m n s t.
Definition stable {S} (P Q R : property S cm) : property S stack :=
 fun w s t => perp P w s s /\ perp Q w t t /\ perp R w s t.
Definition double {S} (P : property S cm) := tests (perp P).
Definition relative {S} (P Q R : property S cm) := tests (stable P Q R).
Definition closed {S} (P Q R : property S cm) :=
 forall w m n, P w m m -> Q w n n -> relative P Q R w m n -> R w m n.

Lemma perp_mono S (R : property S cm) : monotone (perp R).
Proof. intros w v s t H K u E. apply K. eapply follow; eassumption. Qed.
Lemma tests_mono S (K : property S stack) : monotone (tests K).
Proof. intros w v m n H J u E. apply J. eapply follow; eassumption. Qed.
Lemma double_intro S (R : property S cm) : monotone R -> contain R (double R).
Proof.
  intros HP w m n Hr v Hext s t _ _ HK. apply (HK v (stay v)). eapply HP; eassumption.
Qed.
Lemma relative_intro S (P Q R : property S cm) : monotone R -> contain R (relative P Q R).
Proof.
  intros HP w m n Hr v Hext s t _ _ [_ [_ HK]]. apply (HK v (stay v)). eapply HP; eassumption.
Qed.
Lemma from_double S (P Q R : property S cm) : contain (double R) (relative P Q R).
Proof. intros w m n H v Hv s t Hs Ht [_ [_ HK]]. eapply H; eassumption. Qed.

Lemma tests_sym S (K : property S stack) :
 (forall w, symmetric (K w)) -> forall w, symmetric (tests K w).
Proof. intros H w m n HM v Hv s t Hs Ht HK. apply compare_sym. apply HM; auto. apply H,HK. Qed.

Lemma tests_trans S (K : property S stack) :
 (forall w s t, K w s t -> K w t t) -> forall w, transitive (tests K w).
Proof.
  intros Hl w m n p Hmn Hnp v Hv s t Hs Ht HK. eapply compare_trans; [apply Hmn; eassumption|].
  eapply Hnp; eauto.
Qed.
Lemma rel_tests_sat S (P Q R : property S cm) :
 monotone P -> monotone Q -> forall w, saturated (P w) (Q w) (relative P Q R w).
Proof.
  intros HP HQ w. split; intros x y z H1 H2 v E s t Hs Ht HK; destruct HK as [Hl [Hr Hst]].
  - eapply compare_trans; [apply (Hl v (stay v)); eapply HP; eassumption|].
    apply (H2 v E s t Hs Ht). exact (conj Hl (conj Hr Hst)).
  - eapply compare_trans; [exact (H1 v E s t Hs Ht (conj Hl (conj Hr Hst)))|apply (Hr v (stay v)); eapply HQ; eassumption].
Qed.
Lemma double_refl_tests S (P : property S cm) :
 (forall w, symmetric (P w)) -> (forall w, transitive (P w)) ->
 forall w s t, perp P w s t -> perp P w s s /\ perp P w t t.
Proof.
  intros HS HT w s t HK; split; intros v E m n Hr.
  - eapply compare_trans; [eapply HK; eassumption|]. apply compare_sym. apply HK; [exact E|].
    eapply HT; [apply HS,Hr|exact Hr].
  - eapply compare_trans; [apply compare_sym; eapply HK; [exact E|apply HS,Hr]|].
    apply HK; [exact E|]. eapply HT; [apply HS,Hr|exact Hr].
Qed.
Lemma relative_id S (P : property S cm) : (forall w, symmetric (P w)) -> (forall w, transitive (P w)) ->
 contain (relative P P P) (double P).
Proof.
 intros HS HT w m n H v E s t Hs Ht HK. apply H; [exact E|exact Hs|exact Ht|].
 destruct (double_refl_tests _ P HS HT _ _ _ HK) as [Hl Hr]; exact (conj Hl (conj Hr HK)).
Qed.

Record vobject S := VObj {
 vrepr : vty; veq : property S vl; vmono : monotone veq;
 vsym : forall w, symmetric (veq w); vtrans : forall w, transitive (veq w);
 vsupport : forall w x y, veq w x y -> support_pair (sv S w) x y
}.
Record cobject S := CObj {
 crepr : cty; ceq : property S cm; cmono : monotone ceq;
 csym : forall w, symmetric (ceq w); ctrans : forall w, transitive (ceq w);
 csupport : forall w m n, ceq w m n -> support_pair (sc S w) m n;
 cclosed : forall w m n, sc S w m -> sc S w n -> double ceq w m n -> ceq w m n
}.
Arguments veq {_} _ _ _ _.
Arguments ceq {_} _ _ _ _.
Arguments vrepr {_} _.
Arguments crepr {_} _.
Definition vsat {S} (P Q : vobject S) (R : property S vl) := forall w, saturated (veq P w) (veq Q w) (R w).
Definition csat {S} (P Q : cobject S) (R : property S cm) := forall w, saturated (ceq P w) (ceq Q w) (R w).
Lemma vself S (P : vobject S) : vsat P P (veq P).
Proof. intro w; split; apply vtrans. Qed.
Lemma cself S (P : cobject S) : csat P P (ceq P).
Proof. intro w; split; apply ctrans. Qed.
Lemma cself_closed S (P : cobject S) : closed (ceq P) (ceq P) (ceq P).
Proof.
  intros w m n Hm Hn H. apply cclosed; [eapply csupport,Hm|eapply csupport,Hn|].
  eapply relative_id; [apply csym|apply ctrans|exact H].
Qed.
Print Assumptions cself_closed.
