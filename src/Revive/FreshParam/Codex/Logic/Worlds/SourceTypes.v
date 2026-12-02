(* Source types form Kripke PERs. The value universal exposes a strict
   type-application spine, followed by any already allocated name on each
   side. Its equality domain enforces independence of both supplied tags.
   Actual fresh application is treated as a program operation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Logic.Worlds Require Export SourceSite.
Import ListNotations.

Section semantics.
Context (S : site).
Record assignment := Assignment {
 vobj : nat -> vobject S;
 cobj : nat -> cobject S
}.
Record env := Env {
 left : assignment; right : assignment;
 vr : nat -> property S vl; cr : nat -> property S cm
}.
Definition diagonal a := Env a a (fun i => veq (vobj a i)) (fun i => ceq (cobj a i)).
Definition add_v P a := Assignment (scons P (vobj a)) (cobj a).
Definition add_c P a := Assignment (vobj a) (scons P (cobj a)).
Definition bind_v P Q R e := Env (add_v P (left e)) (add_v Q (right e)) (scons R (vr e)) (cr e).
Definition bind_c P Q R e := Env (add_c P (left e)) (add_c Q (right e)) (vr e) (scons R (cr e)).
Definition scoped {X} (s : world S->X->Prop) (R : property S X) : property S X :=
 fun w x y => s w x /\ s w y /\ R w x y.
Definition value_span P Q (R : property S vl) := monotone R /\ vsat P Q R.
Definition comp_span P Q (R : property S cm) := monotone R /\ csat P Q R /\ closed (ceq P) (ceq Q) R.
Definition at_name m A n := App (TAppV m A) (VName n).

(* A case exposes its physical name. A dynamic package exposes its tag;
   payloads remain independent until a typed extraction law is supplied. *)
Definition case_code x := match x with VName i => Some i | _ => None end.
Definition package_code x := match x with VInj s _ => case_code s | _ => None end.
Definition same_key (get : vl -> option nat) (x y : vl) :=
 exists i, get x=Some i /\ get y=Some i.
Lemma key_trans get : transitive (same_key get).
Proof. intros x y z (i & H & E) (j & F & K);rewrite E in F;injection F as <-;exists i;auto. Qed.
Lemma key_sym get : symmetric (same_key get).
Proof. intros x y (i & H & K);exists i;auto. Qed.

Fixpoint value (A : vty) (e : env) : property S vl := scoped (sv S) (fun w x y =>
 match A with
 | var_vty i => vr e i w x y
 | TBool => x=VTru /\ y=VTru \/ x=VFls /\ y=VFls
 | TProd P Q => exists a b c d, x=VPair a b /\ y=VPair c d /\ value P e w a c /\ value Q e w b d
 | TU B => exists m n, x=VThunk m /\ y=VThunk n /\ comp B e w m n
 | TCase _ => same_key case_code x y | TOSum => same_key package_code x y end)
with comp (B : cty) (e : env) : property S cm := scoped (sc S) (fun w m n =>
 match B with
 | var_cty i => cr e i w m n
 | TObs => forall u, next w u -> compare (rank S u) (store S u) m (store S u) n
 | TArr A B => forall u, next w u -> forall x y,
     value A (diagonal (left e)) u x x -> value A (diagonal (right e)) u y y ->
     value A e u x y -> comp B e u (App m x) (App n y)
 | TAllV B => forall u, next w u -> forall P Q R, value_span P Q R ->
     forall i j, i < length (store S u) -> j < length (store S u) ->
     comp B (bind_v P Q R e) u (at_name m (vrepr P) i) (at_name n (vrepr Q) j)
 | TAllC B => forall u, next w u -> forall P Q R, comp_span P Q R ->
     comp B (bind_c P Q R e) u (TAppC m (crepr P)) (TAppC n (crepr Q))
 end).

Lemma value_support A e w x y : value A e w x y -> support_pair (sv S w) x y.
Proof. destruct A; intros [H [H' _]]; exact (conj H H'). Qed.
Lemma comp_support B e w m n : comp B e w m n -> support_pair (sc S w) m n.
Proof. destruct B; intros [H [H' _]]; exact (conj H H'). Qed.
Definition future_env e := (forall i, monotone (vr e i)) /\ (forall i, monotone (cr e i)).
Lemma future_diag a : future_env (diagonal a).
Proof. split; intros; [apply vmono|apply cmono]. Qed.
Lemma future_v e P Q R : future_env e -> monotone R -> future_env (bind_v P Q R e).
Proof. intros [Hv Hc] H; split; [intros [|i]; first [exact H|apply Hv]|exact Hc]. Qed.
Lemma future_c e P Q R : future_env e -> monotone R -> future_env (bind_c P Q R e).
Proof. intros [Hv Hc] H; split; [exact Hv|intros [|i]; first [exact H|apply Hc]]. Qed.
Lemma interpretation_future :
 (forall A e, future_env e -> monotone (value A e)) /\
 (forall B e, future_env e -> monotone (comp B e)).
Proof.
  apply vty_cty_ind; cbn; unfold scoped; intros until e; intros HE w u x y E [Hx [Hy HH]].
  all: split; [eauto using sv_next,sc_next|]; split; [eauto using sv_next,sc_next|].
  - eapply (proj1 HE); eassumption.
  - assumption.
  - destruct HH as (a & b & c & d & -> & -> & HP & HQ). exists a,b,c,d. split; [reflexivity|]; split; [reflexivity|]; split; [eapply H|eapply H0]; eassumption.
  - destruct HH as (m & n & -> & -> & HB). exists m,n. split; [reflexivity|]; split; [reflexivity|]. eapply H; eassumption.
  - assumption.
  - assumption.
  - eapply (proj2 HE); eassumption.
  - intros t Et; apply HH; eapply follow; eassumption.
  - intros t Et; apply HH; eapply follow; eassumption.
  - intros t Et; apply HH; eapply follow; eassumption.
  - intros t Et; apply HH; eapply follow; eassumption.
Qed.

(* Extensionality is stated at every accessible future, as required by type
   application and by arrow tests created after name allocation. *)
Definition same_at e f w := left e=left f /\ right e=right f /\
 (forall u, next w u -> forall i x y, vr e i u x y <-> vr f i u x y) /\
 (forall u, next w u -> forall i x y, cr e i u x y <-> cr f i u x y).
Lemma same_next e f w u : next w u -> same_at e f w -> same_at e f u.
Proof. intros E [Hl [Hr [Hv Hc]]]. split; [assumption|split; [assumption|]].
 split; intros t F; [apply Hv|apply Hc]; eapply follow; eassumption. Qed.
Lemma same_v e f w P Q R : same_at e f w -> same_at (bind_v P Q R e) (bind_v P Q R f) w.
Proof. intros [Hl [Hr [Hv Hc]]]. split; [cbn;congruence|split;[cbn;congruence|]].
 split; [intros u E [|i] x y; [reflexivity|apply Hv,E]|exact Hc]. Qed.
Lemma same_c e f w P Q R : same_at e f w -> same_at (bind_c P Q R e) (bind_c P Q R f) w.
Proof. intros [Hl [Hr [Hv Hc]]]. split; [cbn;congruence|split;[cbn;congruence|]].
 split; [exact Hv|intros u E [|i] x y; [reflexivity|apply Hc,E]]. Qed.
Lemma interpretation_ext :
 (forall A e f w, same_at e f w -> equivalent (value A e w) (value A f w)) /\
 (forall B e f w, same_at e f w -> equivalent (comp B e w) (comp B f w)).
Proof.
  apply vty_cty_ind; cbn; unfold scoped; intros until w; intros Eq x y.
  all: apply and_iff_compat_l, and_iff_compat_l.
  - apply Eq,stay.
  - reflexivity.
  - split; intros (a & b & c & d & -> & -> & HP & HQ); exists a,b,c,d.
    all: split; [reflexivity|]; split; [reflexivity|]; split;
      first [apply (H _ _ _ Eq)|apply (H0 _ _ _ Eq)]; assumption.
  - split; intros (m & n & -> & -> & HP); exists m,n. all: split; [reflexivity|]; split; [reflexivity|];
      apply (H _ _ _ Eq); assumption.
  - reflexivity.
  - reflexivity.
  - apply Eq,stay.
  - reflexivity.
  - destruct Eq as [Hl [Hr HE]]. split; intros F u E a b H1 H2 Ha.
    all: pose proof (same_next _ _ _ _ E (conj Hl (conj Hr HE))) as EU;
      apply (H0 _ _ _ EU); apply F; rewrite ?Hl, ?Hr in *; try assumption; apply (H _ _ _ EU); assumption.
  - split; intros F u E P Q R HS i j Hi Hj; apply (H _ _ _ (same_v _ _ _ P Q R (same_next _ _ _ _ E Eq)));
      apply F; assumption.
  - split; intros F u E P Q R HS; apply (H _ _ _ (same_c _ _ _ P Q R (same_next _ _ _ _ E Eq)));
      apply F; assumption.
Qed.
Definition reflv P : value_span P P (veq P) := conj (vmono S P) (vself S P).
Definition reflc P : comp_span P P (ceq P) := conj (cmono S P) (conj (cself S P) (cself_closed S P)).
Lemma bind_diag_v a P w : same_at (bind_v P P (veq P) (diagonal a)) (diagonal (add_v P a)) w.
Proof. split; [reflexivity|split;[reflexivity|]]. split; intros u E [|i] x y; reflexivity. Qed.
Lemma bind_diag_c a P w : same_at (bind_c P P (ceq P) (diagonal a)) (diagonal (add_c P a)) w.
Proof. split; [reflexivity|split;[reflexivity|]]. split; intros u E [|i] x y; reflexivity. Qed.
Definition lawful e :=
  (forall i, value_span (vobj (left e) i) (vobj (right e) i) (vr e i)) /\
  (forall i, comp_span (cobj (left e) i) (cobj (right e) i) (cr e i)).
Lemma lawful_diag a : lawful (diagonal a).
Proof. split; intros i; [apply reflv|apply reflc]. Qed.
Lemma lawful_v e P Q R : lawful e -> value_span P Q R -> lawful (bind_v P Q R e).
Proof. intros [Hv Hc] HR. split; [intros [|i]; [exact HR|apply Hv]|exact Hc]. Qed.
Lemma lawful_c e P Q R : lawful e -> comp_span P Q R -> lawful (bind_c P Q R e).
Proof. intros [Hv Hc] HR. split; [exact Hv|intros [|i]; [exact HR|apply Hc]]. Qed.

Lemma interpretation_saturated :
 (forall A e, lawful e -> forall w, saturated (value A (diagonal (left e)) w)
   (value A (diagonal (right e)) w) (value A e w)) /\
 (forall B e, lawful e -> forall w, saturated (comp B (diagonal (left e)) w)
   (comp B (diagonal (right e)) w) (comp B e w)).
Proof.
  apply vty_cty_ind; cbn; unfold scoped; intros until e; intros HE w.
  all: split; intros x y z [Hx [_ HP]] [_ [Hz HQ]].
  all: split; [exact Hx|]; split; [exact Hz|].
  - eapply (proj1 (proj2 (proj1 HE _ ) _)); eassumption.
  - eapply (proj2 (proj2 (proj1 HE _ ) _)); eassumption.
  - destruct HP as [[-> ->]|[-> ->]], HQ as [[E ->]|[E ->]]; try discriminate; auto.
  - destruct HP as [[-> ->]|[-> ->]], HQ as [[E ->]|[E ->]]; try discriminate; auto.
  - destruct HP as (a & b & c & d & -> & -> & HP & HP'), HQ as (c' & d' & k & l & E & -> & HQ & HQ').
    injection E as <- <-. exists a,b,k,l. split; [reflexivity|]; split; [reflexivity|]. split.
    + eapply (proj1 (H _ HE _)); eassumption.
    + eapply (proj1 (H0 _ HE _)); eassumption.
  - destruct HP as (a & b & c & d & -> & -> & HP & HP'), HQ as (c' & d' & k & l & E & -> & HQ & HQ').
    injection E as <- <-. exists a,b,k,l. split; [reflexivity|]; split; [reflexivity|]. split.
    + eapply (proj2 (H _ HE _)); eassumption.
    + eapply (proj2 (H0 _ HE _)); eassumption.
  - destruct HP as (a & b & -> & -> & HP), HQ as (c1 & d & E & -> & HQ).
    injection E as <-. exists a,d. split; [reflexivity|]; split; [reflexivity|]. eapply (proj1 (H _ HE _)); eassumption.
  - destruct HP as (a & b & -> & -> & HP), HQ as (c1 & d & E & -> & HQ).
    injection E as <-. exists a,d. split; [reflexivity|]; split; [reflexivity|]. eapply (proj2 (H _ HE _)); eassumption.
  - eapply key_trans; eassumption.
  - eapply key_trans; eassumption.
  - eapply key_trans; eassumption.
  - eapply key_trans; eassumption.
  - eapply (proj1 (proj1 (proj2 (proj2 HE _)) _)); eassumption.
  - eapply (proj2 (proj1 (proj2 (proj2 HE _)) _)); eassumption.
  - intros u E; eapply compare_trans; [apply HP|apply HQ]; assumption.
  - intros u E; eapply compare_trans; [apply HP|apply HQ]; assumption.
  - intros u E a b Ha Hb Hab. eapply (proj1 (H0 e HE u)); [exact (HP u E a a Ha Ha Ha)|exact (HQ u E a b Ha Hb Hab)].
  - intros u E a b Ha Hb Hab. eapply (proj2 (H0 e HE u)); [exact (HP u E a b Ha Hb Hab)|exact (HQ u E b b Hb Hb Hb)].
  - intros u E P Q R HR i j Hi Hj. eapply (proj1 (H _ (lawful_v _ _ _ _ HE HR) u)).
    + apply (proj2 interpretation_ext _ _ _ _ (bind_diag_v _ _ _)). exact (HP u E P P (veq P) (reflv P) i i Hi Hi).
    + exact (HQ u E P Q R HR i j Hi Hj).
  - intros u E P Q R HR i j Hi Hj. eapply (proj2 (H _ (lawful_v _ _ _ _ HE HR) u)).
    + exact (HP u E P Q R HR i j Hi Hj).
    + apply (proj2 interpretation_ext _ _ _ _ (bind_diag_v _ _ _)). exact (HQ u E Q Q (veq Q) (reflv Q) j j Hj Hj).
  - intros u E P Q R HR. eapply (proj1 (H _ (lawful_c _ _ _ _ HE HR) u)).
    + apply (proj2 interpretation_ext _ _ _ _ (bind_diag_c _ _ _)), (HP u E P P (ceq P) (reflc P)).
    + apply (HQ u E P Q R HR).
  - intros u E P Q R HR. eapply (proj2 (H _ (lawful_c _ _ _ _ HE HR) u)).
    + apply (HP u E P Q R HR).
    + apply (proj2 interpretation_ext _ _ _ _ (bind_diag_c _ _ _)), (HQ u E Q Q (ceq Q) (reflc Q)).
Qed.

Lemma vspan_swap P Q R : value_span P Q R -> value_span Q P (converse R).
Proof.
  intros [HM HS]. split; [intros w u x y E H; apply (HM _ _ _ _ E H)|].
  intros w; destruct (HS w) as [HL HR]. split; intros x y z H1 H2.
  - eapply HR; [exact H2|apply vsym,H1].
  - eapply HL; [apply vsym,H2|exact H1].
Qed.
Lemma cspan_swap P Q R : comp_span P Q R -> comp_span Q P (converse R).
Proof.
  intros [HM [HS HC]]. split; [intros w u x y E H; apply (HM _ _ _ _ E H)|]. split.
  - intros w; destruct (HS w) as [HL HR]. split; intros x y z H1 H2.
    + eapply HR; [exact H2|apply csym,H1].
    + eapply HL; [apply csym,H2|exact H1].
  - intros w m n Hm Hn HT. apply HC; [exact Hn|exact Hm|].
    intros v E s t Hs Ht [HL [HR HK]]. apply compare_sym, HT; auto.
    split; [exact HR|split; [exact HL|]]. intros u Eu a b Hc. apply compare_sym, HK; assumption.
Qed.
Definition mirrors e f := left e=right f /\ right e=left f /\
 (forall w i x y, vr e i w x y <-> vr f i w y x) /\ (forall w i x y, cr e i w x y <-> cr f i w y x).
Lemma mirrors_inv e f : mirrors e f -> mirrors f e.
Proof. intros [Hl [Hr [Hv Hc]]]. split;[congruence|split;[congruence|]]. split; intros; symmetry; auto. Qed.
Lemma mirrors_v e f P Q R : mirrors e f -> mirrors (bind_v Q P (converse R) e) (bind_v P Q R f).
Proof. intros [Hl [Hr [Hv Hc]]]. split;[cbn;congruence|split;[cbn;congruence|]].
  split; [intros w [|i] x y; [reflexivity|apply Hv]|exact Hc]. Qed.
Lemma mirrors_c e f P Q R : mirrors e f -> mirrors (bind_c Q P (converse R) e) (bind_c P Q R f).
Proof. intros [Hl [Hr [Hv Hc]]]. split;[cbn;congruence|split;[cbn;congruence|]].
  split; [exact Hv|intros w [|i] x y; [reflexivity|apply Hc]]. Qed.
Lemma mirrors_diag a : mirrors (diagonal a) (diagonal a).
Proof. split; [reflexivity|split;[reflexivity|]]. split; intros; split; intro H; [apply vsym,H|apply vsym,H|apply csym,H|apply csym,H]. Qed.
Lemma interpretation_swap :
 (forall A e f, mirrors e f -> forall w x y, value A e w x y -> value A f w y x) /\
 (forall B e f, mirrors e f -> forall w x y, comp B e w x y -> comp B f w y x).
Proof.
  apply vty_cty_ind; cbn; unfold scoped; intros until f; intros HE w x y [Hx [Hy HM]].
  all: split;[exact Hy|split;[exact Hx|]].
  - apply HE,HM.
  - tauto.
  - destruct HM as (a & b & c & d & -> & -> & HP & HQ). exists c,d,a,b.
    split;[reflexivity|split;[reflexivity|]]. split; [eapply H|eapply H0]; eassumption.
  - destruct HM as (a & b & -> & -> & HC). exists b,a.
    split;[reflexivity|split;[reflexivity|]]. eapply H; eassumption.
  - apply key_sym,HM.
  - apply key_sym,HM.
  - apply HE,HM.
  - intros u E; apply compare_sym,HM,E.
  - intros u E a b Ha Hb HR. eapply (H0 _ _ HE). apply HM; [exact E| | |].
    + rewrite (proj1 HE); exact Hb.
    + rewrite (proj1 (proj2 HE)); exact Ha.
    + apply (H _ _ (mirrors_inv _ _ HE)), HR.
  - intros u E P Q R HS i j Hi Hj. apply (H _ _ (mirrors_v _ _ _ _ _ HE)).
    exact (HM u E Q P (converse R) (vspan_swap _ _ _ HS) j i Hj Hi).
  - intros u E P Q R HS. apply (H _ _ (mirrors_c _ _ _ _ _ HE)).
    exact (HM u E Q P (converse R) (cspan_swap _ _ _ HS)).
Qed.

Theorem value_per A a w : symmetric (value A (diagonal a) w) /\ transitive (value A (diagonal a) w).
Proof. split; [exact (proj1 interpretation_swap A _ _ (mirrors_diag a) w)|].
 exact (proj1 (proj1 interpretation_saturated A _ (lawful_diag a) w)). Qed.
Theorem comp_per B a w : symmetric (comp B (diagonal a) w) /\ transitive (comp B (diagonal a) w).
Proof. split; [exact (proj2 interpretation_swap B _ _ (mirrors_diag a) w)|].
 exact (proj1 (proj2 interpretation_saturated B _ (lawful_diag a) w)). Qed.
End semantics.

Print Assumptions comp_per.
