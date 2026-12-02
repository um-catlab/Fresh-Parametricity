(* A protected relational type interpretation over two unary worlds and a
   binary world. The equality domain at a universal quantifies over all
   saturated relations, including heterogeneous, non-symmetric ones. Its
   elimination is performed by the target code inserted by the translation. *)
From Stdlib Require Import List.
Require Import Revive.gen.core Revive.gen.unscoped.
Import ListNotations.
From Revive.FreshParam Require Import Translate.
From Revive.FreshParam.Codex.Logic.Worlds Require Export Testing.

Section interpretation.
Context (G : geometry).

Definition unary_rel X := unary G -> relation X.
Definition binary_rel X := binary G -> relation X.

Record vobject := VObj {
  value_repr : vty;
  veq : unary_rel vl;
  veq_sym : forall u, symmetric (veq u);
  veq_trans : forall u, transitive (veq u)
}.
Record cobject := CObj {
  comp_repr : cty;
  ceq : unary_rel cm;
  ceq_sym : forall u, symmetric (ceq u);
  ceq_trans : forall u, transitive (ceq u);
  ceq_closed : forall u m n, TT (heap G u) (heap G u) (ceq u) m n -> ceq u m n
}.
Definition vsat (P Q : vobject) (R : binary_rel vl) :=
  forall w, saturated (veq P (origin G w)) (veq Q (destination G w)) (R w).
Definition csat (P Q : cobject) (R : binary_rel cm) :=
  forall w, saturated (ceq P (origin G w)) (ceq Q (destination G w)) (R w).
Definition cclosed (P Q : cobject) (R : binary_rel cm) :=
  forall w, closed (heap G (origin G w)) (heap G (destination G w))
                (ceq P (origin G w)) (ceq Q (destination G w)) (R w).

(* An equality valuation must also specify its action between two unary
   worlds, because a polymorphic equality is itself tested heterogeneously. *)
Record assignment := Assignment {
  vobject_at : nat -> vobject;
  cobject_at : nat -> cobject
}.
Record valuation := Valuation {
  left_a : assignment;
  right_a : assignment;
  vr : nat -> binary_rel vl;
  cr : nat -> binary_rel cm
}.

(* The diagonal of an assignment is used only in an identity world, even
   after arbitrary relational instantiations of newly bound variables. *)
Definition diagonal (a : assignment) :=
  Valuation a a (fun i w => veq (vobject_at a i) (origin G w))
                (fun i w => ceq (cobject_at a i) (origin G w)).

Definition add_v P a := Assignment (scons P (vobject_at a)) (cobject_at a).
Definition add_c P a := Assignment (vobject_at a) (scons P (cobject_at a)).
Definition bind_v P Q R e := Valuation (add_v P (left_a e)) (add_v Q (right_a e))
                                       (scons R (vr e)) (cr e).
Definition bind_c P Q R e := Valuation (add_c P (left_a e)) (add_c Q (right_a e))
                                       (vr e) (scons R (cr e)).

Fixpoint value (A : vty) (e : valuation) (w : binary G) (a b : vl) : Prop :=
  match A with
  | var_vty i => vr e i w a b
  | TBool => (a = VTru /\ b = VTru) \/ (a = VFls /\ b = VFls)
  | TProd P Q => exists x y z t, a = VPair x y /\ b = VPair z t /\ value P e w x z /\ value Q e w y t
  | TU B => exists m n, a = VThunk m /\ b = VThunk n /\ computation B e w m n
  | TCase _ | TOSum => False
  end
with computation (B : cty) (e : valuation) (w : binary G) (m n : cm) : Prop :=
  match B with
  | var_cty i => cr e i w m n
  | TObs => observe (heap G (origin G w)) (heap G (destination G w)) m n
  | TArr A B' => forall a b, supported_v (heap G (origin G w)) a -> supported_v (heap G (destination G w)) b ->
      value A (diagonal (left_a e)) (identity G (origin G w)) a a ->
      value A (diagonal (right_a e)) (identity G (destination G w)) b b ->
      value A e w a b -> computation B' e w (App m a) (App n b)
  | TAllV B' => forall P Q R, vsat P Q R ->
      computation B' (bind_v P Q R e) w
        (perform (fresh_instance (value_repr P)) m) (perform (fresh_instance (value_repr Q)) n)
  | TAllC B' => forall P Q R, csat P Q R -> cclosed P Q R ->
      computation B' (bind_c P Q R e) w
        (TAppC m (comp_repr P)) (TAppC n (comp_repr Q))
  end.

(* Only the selected world and its two diagonal projections are ever needed
   in a structural proof. Formulating extensionality locally avoids imposing
   a heterogeneous interpretation on a unary assignment arbitrarily. *)
Definition agree_at e f w :=
  left_a e = left_a f /\ right_a e = right_a f /\
  (forall i, equivalent (vr e i w) (vr f i w)) /\
  (forall i, equivalent (cr e i w) (cr f i w)).
Lemma agree_v e f w P Q R : agree_at e f w -> agree_at (bind_v P Q R e) (bind_v P Q R f) w.
Proof.
  intros [Hl [Hr [Hv Hc]]]. repeat split; cbn; try congruence;
    intros; unfold scons in *; destruct i; cbn in *; firstorder.
Qed.
Lemma agree_c e f w P Q R : agree_at e f w -> agree_at (bind_c P Q R e) (bind_c P Q R f) w.
Proof.
  intros [Hl [Hr [Hv Hc]]]. repeat split; cbn; try congruence;
    intros; unfold scons in *; destruct i; cbn in *; firstorder.
Qed.

Lemma interpret_ext :
 (forall A e f w, agree_at e f w -> equivalent (value A e w) (value A f w)) /\
 (forall B e f w, agree_at e f w -> equivalent (computation B e w) (computation B f w)).
Proof.
  apply vty_cty_ind; cbn; intros.
  - apply H.
  - intros a b; reflexivity.
  - intros a b. split; intros (x & y & z & t & -> & -> & HX & HY); exists x,y,z,t.
    all: split; [reflexivity|]; split; [reflexivity|]; split.
    all: first [apply (H _ _ _ H1) | apply (H0 _ _ _ H1)]; assumption.
  - intros a b. split; intros (m & n & -> & -> & HX); exists m,n; repeat split;
      apply (H _ _ _ H0); assumption.
  - intros a b; reflexivity.
  - intros a b; reflexivity.
  - apply H.
  - intros a b; reflexivity.
  - intros m n. split; intros He a b La Lb Ha Hb Hab; destruct H1 as [Hl [Hr Hrel]].
    + rewrite <- Hl in Ha; rewrite <- Hr in Hb. apply (H0 _ _ _ (conj Hl (conj Hr Hrel))).
      apply He; try assumption. apply (H _ _ _ (conj Hl (conj Hr Hrel))); assumption.
    + rewrite Hl in Ha; rewrite Hr in Hb. apply (H0 _ _ _ (conj Hl (conj Hr Hrel))).
      apply He; try assumption. apply (H _ _ _ (conj Hl (conj Hr Hrel))); assumption.
  - intros m n. split; intros He P Q R HR; apply (H _ _ _ (agree_v _ _ _ P Q R H0)); apply He; assumption.
  - intros m n. split; intros He P Q R HR HC; apply (H _ _ _ (agree_c _ _ _ P Q R H0)); apply He; assumption.
Qed.

Definition turn {X} (R : binary_rel X) : binary_rel X := fun w a b => R (reverse G w) b a.
Lemma vsat_turn P Q R : vsat P Q R -> vsat Q P (turn R).
Proof.
  intros HR w. specialize (HR (reverse G w)). rewrite rev_src, rev_dst in HR.
  destruct HR as [Hl Hr]. split; unfold turn; intros.
  - eapply Hr; [eassumption|apply veq_sym; assumption].
  - eapply Hl; [apply veq_sym; eassumption|assumption].
Qed.
Lemma csat_turn P Q R : csat P Q R -> csat Q P (turn R).
Proof.
  intros HR w. specialize (HR (reverse G w)). rewrite rev_src, rev_dst in HR.
  destruct HR as [Hl Hr]. split; unfold turn; intros.
  - eapply Hr; [eassumption|apply ceq_sym; assumption].
  - eapply Hl; [apply ceq_sym; eassumption|assumption].
Qed.
Lemma cclosed_turn P Q R : cclosed P Q R -> cclosed Q P (turn R).
Proof.
  intros HR w. specialize (HR (reverse G w)). rewrite rev_src, rev_dst in HR.
  apply close_converse, HR.
Qed.

Definition mirror_at e f w :=
  left_a e = right_a f /\ right_a e = left_a f /\
  (forall i x y, vr e i w x y <-> vr f i (reverse G w) y x) /\
  (forall i x y, cr e i w x y <-> cr f i (reverse G w) y x).

Lemma mirror_v e f w P Q R : mirror_at e f w ->
  mirror_at (bind_v Q P (turn R) e) (bind_v P Q R f) w.
Proof.
  intros [Hl [Hr [Hv Hc]]]. split; [cbn; congruence|]. split; [cbn; congruence|].
  split; [intros [|i] x y; [reflexivity|apply Hv] | exact Hc].
Qed.
Lemma mirror_c e f w P Q R : mirror_at e f w ->
  mirror_at (bind_c Q P (turn R) e) (bind_c P Q R f) w.
Proof.
  intros [Hl [Hr [Hv Hc]]]. split; [cbn; congruence|]. split; [cbn; congruence|].
  split; [exact Hv | intros [|i] x y; [reflexivity|apply Hc]].
Qed.
Lemma mirror_inv e f w : mirror_at e f w -> mirror_at f e (reverse G w).
Proof.
  intros [Hl [Hr [Hv Hc]]]. unfold mirror_at. rewrite rev_rev. split; [auto|split; [auto|]].
  split; intros; symmetry; auto.
Qed.
Lemma mirror_v' e f w P Q R : mirror_at e f w ->
  mirror_at (bind_v P Q R e) (bind_v Q P (turn R) f) w.
Proof.
  intros H. pose proof (mirror_inv _ _ _ (mirror_v _ _ _ P Q R (mirror_inv _ _ _ H))) as F.
  rewrite rev_rev in F. exact F.
Qed.
Lemma mirror_c' e f w P Q R : mirror_at e f w ->
  mirror_at (bind_c P Q R e) (bind_c Q P (turn R) f) w.
Proof.
  intros H. pose proof (mirror_inv _ _ _ (mirror_c _ _ _ P Q R (mirror_inv _ _ _ H))) as F.
  rewrite rev_rev in F. exact F.
Qed.

Lemma interpret_converse :
 (forall A e f w, mirror_at e f w -> forall x y, value A e w x y <-> value A f (reverse G w) y x) /\
 (forall B e f w, mirror_at e f w -> forall m n, computation B e w m n <-> computation B f (reverse G w) n m).
Proof.
  apply vty_cty_ind; cbn; intros.
  - apply H.
  - tauto.
  - split; intros (a & b & c & d & -> & -> & Ha & Hb); exists c,d,a,b.
    all: split; [reflexivity|]; split; [reflexivity|]; split.
    all: first [apply (H _ _ _ H1) | apply (H0 _ _ _ H1)]; assumption.
  - split; intros (m & n & -> & -> & Hm); exists n,m; repeat split; apply (H _ _ _ H0); assumption.
  - reflexivity.
  - reflexivity.
  - apply H.
  - rewrite rev_src, rev_dst. split; apply obs_sym.
  - rewrite rev_src, rev_dst. destruct H1 as [Hl [Hr Hrest]].
    split; intros F a b La Lb Ha Hb Hab; apply (H0 _ _ _ (conj Hl (conj Hr Hrest)));
      apply F; try apply (H _ _ _ (conj Hl (conj Hr Hrest)));
      rewrite ?Hl, ?Hr in *; assumption.
  - split; intros F P Q R HR.
    + apply (H _ _ _ (mirror_v _ _ _ P Q R H0)), F, vsat_turn, HR.
    + apply (H _ _ _ (mirror_v' _ _ _ P Q R H0)), F, vsat_turn, HR.
  - split; intros F P Q R HR HC.
    + apply (H _ _ _ (mirror_c _ _ _ P Q R H0)), F; [apply csat_turn | apply cclosed_turn]; assumption.
    + apply (H _ _ _ (mirror_c' _ _ _ P Q R H0)), F; [apply csat_turn | apply cclosed_turn]; assumption.
Qed.

Definition diag_choice {X} (P : unary_rel X) : binary_rel X :=
  fun w x y => origin G w = destination G w -> P (origin G w) x y.
Lemma diag_v_sat P : vsat P P (diag_choice (veq P)).
Proof. intros w. unfold diag_choice. split; intros x y z Hxy Hyz Eq;
  eapply veq_trans; [exact Hxy | apply Hyz, Eq | apply Hxy, Eq | rewrite Eq; exact Hyz]. Qed.
Lemma diag_c_sat P : csat P P (diag_choice (ceq P)).
Proof. intros w. unfold diag_choice. split; intros x y z Hxy Hyz Eq;
  eapply ceq_trans; [exact Hxy | apply Hyz, Eq | apply Hxy, Eq | rewrite Eq; exact Hyz]. Qed.
Lemma diag_c_closed P : cclosed P P (diag_choice (ceq P)).
Proof.
  intros w m n Hm Hn HR Eq. apply ceq_closed, relative_identity; [apply ceq_sym|apply ceq_trans|].
  intros s t Hs Ht [HP [HQ Hst]] o. unfold diag_choice in HR. rewrite <- Eq in HR. apply HR; try assumption. split; [exact HP| split; [exact HQ|]].
  intros x y Hxy. apply Hst, Hxy, eq_refl.
Qed.

Lemma diag_eval {X} (P : unary_rel X) u x y :
  diag_choice P (identity G u) x y <-> P u x y.
Proof. unfold diag_choice; rewrite id_src, id_dst. tauto. Qed.
Lemma bind_diag_v a P u :
  agree_at (bind_v P P (diag_choice (veq P)) (diagonal a)) (diagonal (add_v P a)) (identity G u).
Proof.
  split; [reflexivity|split; [reflexivity|]]. split.
  - intros [|i] x y; [cbn; rewrite diag_eval, id_src; reflexivity|reflexivity].
  - intros i x y; reflexivity.
Qed.
Lemma bind_diag_c a P u :
  agree_at (bind_c P P (diag_choice (ceq P)) (diagonal a)) (diagonal (add_c P a)) (identity G u).
Proof.
  split; [reflexivity|split; [reflexivity|]]. split; [intros i x y; reflexivity|].
  intros [|i] m n; [cbn; rewrite diag_eval, id_src; reflexivity|reflexivity].
Qed.

Definition valid_at e w :=
  (forall i, saturated (veq (vobject_at (left_a e) i) (origin G w))
                       (veq (vobject_at (right_a e) i) (destination G w)) (vr e i w)) /\
  (forall i, saturated (ceq (cobject_at (left_a e) i) (origin G w))
                       (ceq (cobject_at (right_a e) i) (destination G w)) (cr e i w)).
Lemma valid_bind_v e w P Q R : valid_at e w -> vsat P Q R -> valid_at (bind_v P Q R e) w.
Proof. intros [Hv Hc] HR. split; [intros [|i]; [apply HR|apply Hv] | exact Hc]. Qed.
Lemma valid_bind_c e w P Q R : valid_at e w -> csat P Q R -> valid_at (bind_c P Q R e) w.
Proof. intros [Hv Hc] HR. split; [exact Hv |intros [|i]; [apply HR|apply Hc]]. Qed.

Lemma interpret_saturation :
 (forall A e w, valid_at e w ->
  saturated (value A (diagonal (left_a e)) (identity G (origin G w)))
            (value A (diagonal (right_a e)) (identity G (destination G w))) (value A e w)) /\
 (forall B e w, valid_at e w ->
  saturated (computation B (diagonal (left_a e)) (identity G (origin G w)))
            (computation B (diagonal (right_a e)) (identity G (destination G w))) (computation B e w)).
Proof.
  apply vty_cty_ind; cbn; intros.
  - rewrite !id_src. apply H.
  - split; intros x y z Hxy Hyz; destruct Hxy as [[-> ->]|[-> ->]]; destruct Hyz as [[E ->]|[E ->]]; try discriminate; auto.
  - destruct (H _ _ H1) as [Hl Hr]. destruct (H0 _ _ H1) as [H'l H'r].
    split; intros x y z (a & b & c & d & -> & -> & Hac & Hbd)
                        (c' & d' & e' & f' & E & -> & Hce & Hdf).
    all: injection E as <- <-; exists a,b,e',f'; split; [reflexivity|]; split; [reflexivity|]; split;
         eauto.
  - destruct (H _ _ H0) as [Hl Hr].
    split; intros x y z (m & n & -> & -> & Hm) (n' & p & Eq & -> & Hn); injection Eq as <-;
      exists m,p.
    all: split; [reflexivity|]; split; [reflexivity|]; eauto.
  - firstorder.
  - firstorder.
  - rewrite !id_src. apply H.
  - rewrite !id_src, !id_dst. split; intros; eapply obs_trans; eassumption.
  - destruct (H0 _ _ H1) as [Hl Hr]. rewrite !id_src, !id_dst. cbn.
    split; intros m n p Hm Hn a b La Lb Ha Hb Hab.
    + eapply Hl; [exact (Hm a a La La Ha Ha Ha) | exact (Hn a b La Lb Ha Hb Hab)].
    + eapply Hr; [exact (Hm a b La Lb Ha Hb Hab) | exact (Hn b b Lb Lb Hb Hb Hb)].
  - split; intros m n p Hm Hn P Q R HR;
      destruct (H _ _ (valid_bind_v _ _ _ _ _ H0 HR)) as [Hl Hr].
    + eapply Hl; [|apply Hn, HR]. apply (proj2 interpret_ext _ _ _ _ (bind_diag_v _ _ _)).
      apply Hm, diag_v_sat.
    + eapply Hr; [apply Hm, HR |]. apply (proj2 interpret_ext _ _ _ _ (bind_diag_v _ _ _)).
      apply Hn, diag_v_sat.
  - split; intros m n p Hm Hn P Q R HR HC;
      destruct (H _ _ (valid_bind_c _ _ _ _ _ H0 HR)) as [Hl Hr].
    + eapply Hl; [|apply Hn; assumption]. apply (proj2 interpret_ext _ _ _ _ (bind_diag_c _ _ _)).
      apply Hm; [apply diag_c_sat | apply diag_c_closed].
    + eapply Hr; [apply Hm; assumption|]. apply (proj2 interpret_ext _ _ _ _ (bind_diag_c _ _ _)).
      apply Hn; [apply diag_c_sat | apply diag_c_closed].
Qed.

Lemma valid_diag a u : valid_at (diagonal a) (identity G u).
Proof.
  unfold valid_at; cbn. rewrite id_src, id_dst. split; intros i; split;
    first [apply veq_trans|apply ceq_trans].
Qed.
Lemma mirror_diag a u : mirror_at (diagonal a) (diagonal a) (identity G u).
Proof.
  unfold mirror_at; cbn. rewrite rev_id. repeat split; intros;
    first [eapply veq_sym; eassumption|eapply ceq_sym; eassumption].
Qed.

Theorem value_per A a u : symmetric (value A (diagonal a) (identity G u)) /\
                           transitive (value A (diagonal a) (identity G u)).
Proof.
  split.
  - intros x y H. apply (proj1 interpret_converse _ _ _ _ (mirror_diag a u) x y) in H.
    rewrite rev_id in H. exact H.
  - pose proof (proj1 (proj1 interpret_saturation A _ _ (valid_diag a u))) as H.
    cbn in H. rewrite id_src in H. exact H.
Qed.
Theorem computation_per B a u : symmetric (computation B (diagonal a) (identity G u)) /\
                                 transitive (computation B (diagonal a) (identity G u)).
Proof.
  split.
  - intros x y H. apply (proj2 interpret_converse _ _ _ _ (mirror_diag a u) x y) in H.
    rewrite rev_id in H. exact H.
  - pose proof (proj1 (proj2 interpret_saturation B _ _ (valid_diag a u))) as H.
    cbn in H. rewrite id_src in H. exact H.
Qed.
Lemma diag_all_v B a u m n : computation (TAllV B) (diagonal a) (identity G u) m n -> forall P,
  computation B (diagonal (add_v P a)) (identity G u)
      (perform (fresh_instance (value_repr P)) m) (perform (fresh_instance (value_repr P)) n).
Proof.
  intros H P. apply (proj2 interpret_ext B _ _ _ (bind_diag_v a P u)).
  apply (H P P _ (diag_v_sat P)).
Qed.
Lemma diag_all_c B a u m n : computation (TAllC B) (diagonal a) (identity G u) m n -> forall P,
  computation B (diagonal (add_c P a)) (identity G u)
      (perform (comp_instance (comp_repr P)) m) (perform (comp_instance (comp_repr P)) n).
Proof.
  intros H P. apply (proj2 interpret_ext B _ _ _ (bind_diag_c a P u)).
  apply (H P P _ (diag_c_sat P) (diag_c_closed P)).
Qed.
Lemma left_domain B a u x y : computation B (diagonal a) (identity G u) x y ->
  computation B (diagonal a) (identity G u) x x.
Proof. intros H. destruct (computation_per B a u) as [Hs Ht]. eapply Ht; [exact H | apply Hs,H]. Qed.
Lemma right_domain B a u x y : computation B (diagonal a) (identity G u) x y ->
  computation B (diagonal a) (identity G u) y y.
Proof. intros H. destruct (computation_per B a u) as [Hs Ht]. eapply Ht; [apply Hs,H|exact H]. Qed.

Definition domains_closed_at e w := forall i,
  closed (heap G (origin G w)) (heap G (destination G w))
    (ceq (cobject_at (left_a e) i) (origin G w)) (ceq (cobject_at (right_a e) i) (destination G w)) (cr e i w).
Lemma closed_bind_v e w P Q R : domains_closed_at e w -> domains_closed_at (bind_v P Q R e) w.
Proof. exact (fun H => H). Qed.
Lemma closed_bind_c e w P Q R : domains_closed_at e w -> cclosed P Q R -> domains_closed_at (bind_c P Q R e) w.
Proof. intros H HR [|i]; [apply HR | apply H]. Qed.
Lemma closed_diag a u : domains_closed_at (diagonal a) (identity G u).
Proof.
  intros i; cbn; rewrite id_src,id_dst. intros m n _ _ HM.
  apply ceq_closed,relative_identity; [apply ceq_sym|apply ceq_trans|exact HM].
Qed.

Definition full_closure B := forall a u m n,
  TT (heap G u) (heap G u) (computation B (diagonal a) (identity G u)) m n ->
  computation B (diagonal a) (identity G u) m n.
Definition relative_closure B := forall e w, domains_closed_at e w ->
  closed (heap G (origin G w)) (heap G (destination G w))
    (computation B (diagonal (left_a e)) (identity G (origin G w)))
    (computation B (diagonal (right_a e)) (identity G (destination G w))) (computation B e w).

Lemma obs_closed L K : closed L K (observe L L) (observe K K) (observe L K).
Proof.
  intros m n _ _ H. apply (H [] []); [constructor|constructor|].
  split; [|split]; intros x y; auto.
Qed.

Theorem computation_closure B : full_closure B /\ relative_closure B.
Proof.
  induction B as [i| |A B [IH IR]|B [IH IR]|B [IH IR]].
  - split.
    + intros a u m n H. cbn in *. rewrite id_src in *. apply ceq_closed, H.
    + intros e w H. cbn. rewrite !id_src. apply H.
  - split.
    + intros a u m n H. cbn in *. rewrite id_src, id_dst in *. apply (H [] []); [constructor|constructor|]. intros r s Hrs; exact Hrs.
    + intros e w H. cbn. rewrite !id_src, !id_dst. apply obs_closed.
  - split.
    + intros a u m n HT x y Hx Hy Tx Ty Hxy. cbn in Hx, Hy, Tx, Ty, Hxy; rewrite ?id_src, ?id_dst in *.
      apply IH. eapply (double_frame _ _ _ _ (argument x) (argument y)); [exact Hx|exact Hy| |exact HT].
      intros r s Hrs. apply Hrs; rewrite ?id_src, ?id_dst; assumption.
    + intros e w H m n Hm Hn HT x y Hx Hy Tx Ty Hxy. eapply (IR e w H).
      * apply Hm; rewrite ?id_src, ?id_dst; assumption.
      * apply Hn; rewrite ?id_src, ?id_dst; assumption.
      * eapply (relative_frame _ _ _ _ _ _ _ _ (argument x) (argument y)); [exact Hx|exact Hy| | | |exact HT].
        all: intros r s Hrs; apply Hrs; rewrite ?id_src, ?id_dst; assumption.
  - split.
    + intros a u m n HT P Q R HR.
      eapply (IR (bind_v P Q R (diagonal a)) (identity G u) (closed_bind_v _ _ _ _ _ (closed_diag a u))).
      * cbn; rewrite id_src. eapply left_domain, IH.
        eapply (double_frame _ _ _ _ (fresh_instance (value_repr P)) (fresh_instance (value_repr P)));
          [exact I|exact I| |exact HT]. intros r s Hrs; apply diag_all_v, Hrs.
      * cbn; rewrite id_dst. eapply right_domain, IH.
        eapply (double_frame _ _ _ _ (fresh_instance (value_repr Q)) (fresh_instance (value_repr Q)));
          [exact I|exact I| |exact HT]. intros r s Hrs; apply diag_all_v, Hrs.
      * rewrite id_src, id_dst. apply double_relative.
        eapply (double_frame _ _ _ _ (fresh_instance (value_repr P)) (fresh_instance (value_repr Q)));
          [exact I|exact I| |exact HT]. intros r s Hrs; apply Hrs, HR.
    + intros e w H m n Hm Hn HT P Q R HR.
      eapply (IR (bind_v P Q R e) w (closed_bind_v _ _ _ _ _ H)).
      * apply diag_all_v, Hm.
      * apply diag_all_v, Hn.
      * eapply (relative_frame _ _ _ _ _ _ _ _ (fresh_instance (value_repr P)) (fresh_instance (value_repr Q)));
          [exact I|exact I|intros r s Hrs; apply diag_all_v,Hrs|intros r s Hrs; apply diag_all_v,Hrs| |exact HT].
        intros r s Hrs; apply Hrs, HR.
  - split.
    + intros a u m n HT P Q R HR HC.
      eapply (IR (bind_c P Q R (diagonal a)) (identity G u) (closed_bind_c _ _ _ _ _ (closed_diag a u) HC)).
      * cbn; rewrite id_src. eapply left_domain, IH.
        eapply (double_frame _ _ _ _ (comp_instance (comp_repr P)) (comp_instance (comp_repr P)));
          [exact I|exact I| |exact HT]. intros r s Hrs; apply diag_all_c, Hrs.
      * cbn; rewrite id_dst. eapply right_domain, IH.
        eapply (double_frame _ _ _ _ (comp_instance (comp_repr Q)) (comp_instance (comp_repr Q)));
          [exact I|exact I| |exact HT]. intros r s Hrs; apply diag_all_c, Hrs.
      * rewrite id_src, id_dst. apply double_relative.
        eapply (double_frame _ _ _ _ (comp_instance (comp_repr P)) (comp_instance (comp_repr Q)));
          [exact I|exact I| |exact HT]. intros r s Hrs; apply Hrs; assumption.
    + intros e w H m n Hm Hn HT P Q R HR HC.
      eapply (IR (bind_c P Q R e) w (closed_bind_c _ _ _ _ _ H HC)).
      * apply diag_all_c, Hm.
      * apply diag_all_c, Hn.
      * eapply (relative_frame _ _ _ _ _ _ _ _ (comp_instance (comp_repr P)) (comp_instance (comp_repr Q)));
          [exact I|exact I|intros r s Hrs; apply diag_all_c,Hrs|intros r s Hrs; apply diag_all_c,Hrs| |exact HT].
        intros r s Hrs; apply Hrs; assumption.
Qed.

End interpretation.

Print Assumptions interpret_saturation.
Print Assumptions computation_per.
Print Assumptions computation_closure.
