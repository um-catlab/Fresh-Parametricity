(* Labels: each name gets a natural number, read from the script.
   The script writes the number n as 1ⁿ0 (n ones, then a zero).
     chk n u       the script must say n next: read it and force u; on anything else, loop
     tag n         thunk (λu. chk n u), the tag of the name labelled n
     readLabel k   read a number n from the script and call k with tag n
   A tag is a value of Tag = U(∀X̲. U X̲ → X̲): it passes control on, after checking the
   script. Both sides of a relation read the same script, so they check the same thing:
   tag n is in the PER of Tag (tag_rel), and readLabel in the PER of U(F Tag)
   (readLabel_rel). *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Import ToL.
From Revive.FreshParam.Model Require Import Fundamental.
Import ListNotations.

Fixpoint numeral (n : nat) : uv := match n with 0 => UZero | S n => USucc (numeral n) end.
Notation "⌜ n ⌝" := (numeral n) (format "⌜ n ⌝").

Lemma numeral_subst n σ : subst_uv σ ⌜n⌝ = ⌜n⌝.
Proof. induction n; cbn; congruence. Qed.

Lemma numeral_ren n ξ : ren_uv ξ ⌜n⌝ = ⌜n⌝.
Proof. induction n; cbn; congruence. Qed.

(* the loop: fix₀ steps to itself *)
Definition Ω : uc := UFixN 0 (UForce (var_uv 0)).

Lemma Ω_no_observes h s T : ~ observes s (plug h Ω) T.
Proof. apply fix0_no_observes. Qed.

(* ---------- Reading the script ---------- *)

(* strip n s: what is left of s after it says n, if it does. An exhausted script reads 0. *)
Fixpoint strip (n : nat) (s : script) : option script :=
  match n, s with
  | 0, [] => Some []
  | 0, false :: s' => Some s'
  | S n, true :: s' => strip n s'
  | _, _ => None
  end.

(* parse s: the number s starts with, and what is left *)
Fixpoint parse (s : script) : nat * script :=
  match s with
  | true :: s' => (S (fst (parse s')), snd (parse s'))
  | false :: s' => (0, s')
  | [] => (0, [])
  end.

(* the script s says n first *)
Definition enc (n : nat) : script := repeat true n ++ [false].

Lemma strip_enc n s : strip n (enc n ++ s) = Some s.
Proof. induction n; cbn; auto. Qed.

Lemma parse_enc n s : parse (enc n ++ s) = (n, s).
Proof. unfold enc. induction n; cbn; [reflexivity |]. rewrite IHn. reflexivity. Qed.

(* ---------- chk ---------- *)

(* chk = fix f. λn. λu. rec_ℕ n { choose (force u) Ω | x. choose Ω (force f x u) } *)
Definition chk : uc :=
  UFix (ULam (ULam (URecNat (var_uv 1)
    (UChoose (UForce (var_uv 0)) Ω)
    (UChoose Ω (UApp (UApp (UForce (var_uv 3)) (var_uv 0)) (var_uv 1)))))).

Lemma chk_closed σ : subst_uc σ chk = chk.
Proof. reflexivity. Qed.

Lemma subst_shift1 v w : subst_uv (scons w var_uv) (ren_uv shift v) = v.
Proof. rewrite renSubst_uv. apply instId'_uv. Qed.

(* one pure step, then compute the substitution it made *)
Ltac ustep_by H := eapply USt_step; [H | unfold usubst1, usubst2; cbn].

Lemma chk_zero u : UApp (UApp chk UZero) u ⤳* UChoose (UForce u) Ω.
Proof.
  ustep_by ltac:(apply US_App, US_App, US_Fix).
  ustep_by ltac:(apply US_App, US_Beta).
  ustep_by ltac:(apply US_Beta).
  ustep_by ltac:(apply US_RecZ). asimpl. constructor.
Qed.

Lemma chk_succ x u :
  UApp (UApp chk (USucc x)) u ⤳* UChoose Ω (UApp (UApp (UForce (UThunk chk)) x) u).
Proof.
  ustep_by ltac:(apply US_App, US_App, US_Fix).
  ustep_by ltac:(apply US_App, US_Beta).
  ustep_by ltac:(apply US_Beta).
  ustep_by ltac:(apply US_RecS). rewrite !subst_shift1. constructor.
Qed.

Lemma chk_observes h m u s T :
  observes s (plug h (UApp (UApp chk ⌜m⌝) u)) T <->
  exists s', strip m s = Some s' /\ observes s' (plug h (UForce u)) T.
Proof.
  revert s. induction m as [|m IH]; intros s.
  - rewrite (usteps_observes _ _ _ (plug_usteps h _ _ (chk_zero u))), choose_observes.
    destruct s as [|[|] s]; cbn [select hd advance tl strip].
    + split; [intros H; eexists; split; [reflexivity | exact H] | intros (s' & E & H); injection E as <-; exact H].
    + split; [intros H; exfalso; exact (Ω_no_observes _ _ _ H) | intros (s' & E & _); discriminate].
    + split; [intros H; eexists; split; [reflexivity | exact H] | intros (s' & E & H); injection E as <-; exact H].
  - change ⌜S m⌝ with (USucc ⌜m⌝).
    rewrite (usteps_observes _ _ _ (plug_usteps h _ _ (chk_succ _ u))), choose_observes.
    destruct s as [|[|] s]; cbn [select hd advance tl strip].
    + split; [intros H; exfalso; exact (Ω_no_observes _ _ _ H) | intros (s' & E & _); discriminate].
    + rewrite (usteps_observes _ _ _ (plug_usteps h _ _ (ustep1 _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))))).
      apply IH.
    + split; [intros H; exfalso; exact (Ω_no_observes _ _ _ H) | intros (s' & E & _); discriminate].
Qed.

(* two checks of the same label agree when what they pass control to does *)
Lemma chk_obsEq h h' m u u' :
  plug h (UForce u) ∼ plug h' (UForce u') ->
  plug h (UApp (UApp chk ⌜m⌝) u) ∼ plug h' (UApp (UApp chk ⌜m⌝) u').
Proof.
  intros H s T HT. rewrite !chk_observes.
  split; intros (s' & E & O); exists s'; split; try exact E; apply (H s' T HT), O.
Qed.

(* ---------- Tags ---------- *)

Definition tagBody (m : uv) : uc := ULam (UApp (UApp chk (ren_uv shift m)) (var_uv 0)).
Definition tag (m : uv) : uv := UThunk (tagBody m).

Lemma up_shift σ m : subst_uv (up_uv_uv σ) (ren_uv shift m) = ren_uv shift (subst_uv σ m).
Proof. rewrite renSubst_uv, substRen_uv. apply ext_uv. intros n. reflexivity. Qed.

Lemma subst_tag σ m : subst_uv σ (tag m) = tag (subst_uv σ m).
Proof. unfold tag, tagBody. cbn [subst_uv subst_uc]. rewrite chk_closed, up_shift. reflexivity. Qed.

Lemma tag_closed m σ : subst_uv σ (tag ⌜m⌝) = tag ⌜m⌝.
Proof. rewrite subst_tag, numeral_subst. reflexivity. Qed.

Lemma tagBody_steps m u : UApp (tagBody ⌜m⌝) u ⤳* UApp (UApp chk ⌜m⌝) u.
Proof.
  apply ustep1. replace (UApp (UApp chk ⌜m⌝) u) with (usubst1 (UApp (UApp chk (ren_uv shift ⌜m⌝)) (var_uv 0)) u).
  - apply US_Beta.
  - unfold usubst1. cbn [subst_uc subst_uv]. rewrite chk_closed, numeral_ren, numeral_subst. reflexivity.
Qed.

Lemma tag_force h m u : plug h (UApp (UForce (tag ⌜m⌝)) u) ⤳* plug h (UApp (UApp chk ⌜m⌝) u).
Proof. apply plug_usteps. econstructor; [apply US_App, US_Force | apply tagBody_steps]. Qed.

(* a relation that its own tests cannot separate contains what they cannot separate *)
Lemma closed_by_tests (P Q : CPER) (R : crel) x y :
  closedR P Q R ->
  (forall h h', perp P h h' -> plug h x ∼ plug h' x) ->
  (forall h h', perp Q h h' -> plug h y ∼ plug h' y) ->
  (forall h h', dperp P Q R h h' -> plug h x ∼ plug h' y) -> R x y.
Proof.
  intros HC H1 H2 H3. apply HC; [apply cper_closed; exact H1 | apply cper_closed; exact H2 | exact H3].
Qed.

(* the thunks related at U X̲ force to related computations, under related stacks *)
Lemma force_thunk_obsEq h h' c d : plug h c ∼ plug h' d -> plug h (UForce (UThunk c)) ∼ plug h' (UForce (UThunk d)).
Proof.
  intros H. eapply obsEq_trans; [apply usteps_obsEq, ustep1, US_Force |].
  eapply obsEq_trans; [exact H | apply obsEq_sym, usteps_obsEq, ustep1, US_Force].
Qed.

(* applied to related thunks, a tag's body runs related, after checking the same label *)
Lemma tagBody_obsEq h h' m c d :
  plug h c ∼ plug h' d ->
  plug h (UApp (tagBody ⌜m⌝) (UThunk c)) ∼ plug h' (UApp (tagBody ⌜m⌝) (UThunk d)).
Proof.
  intros H s T HT.
  rewrite (usteps_observes _ _ _ (plug_usteps h _ _ (tagBody_steps m (UThunk c)))),
          (usteps_observes _ _ _ (plug_usteps h' _ _ (tagBody_steps m (UThunk d)))).
  apply (chk_obsEq h h' m _ _ (force_thunk_obsEq h h' c d H)), HT.
Qed.

Lemma Tag_ren ξ ζ : ren_vty ξ ζ Tag = Tag.
Proof. reflexivity. Qed.

Theorem tag_rel m ρ : wf ρ -> ⟦ Tag ⟧ᵛ ρ (tag ⌜m⌝) (tag ⌜m⌝).
Proof.
  intros Hρ. cbn. do 2 eexists. split; [reflexivity | split; [reflexivity |]].
  intros P Q R HR HC v w Hv Hw Hvw. cbn in *.
  destruct Hvw as (c & d & -> & -> & Hcd).
  destruct Hv as (c1 & c2 & E1 & E2 & Hc). injection E1 as <-. injection E2 as <-.
  destruct Hw as (d1 & d2 & F1 & F2 & Hd). injection F1 as <-. injection F2 as <-.
  apply (closed_by_tests P Q R); [exact HC | | |].
  - intros h h' Hk. apply tagBody_obsEq, Hk, Hc.
  - intros h h' Hk. apply tagBody_obsEq, Hk, Hd.
  - intros h h' (_ & _ & Hk). apply tagBody_obsEq, Hk, Hcd.
Qed.

(* ---------- Reading a label ---------- *)

(* rd = fix r. λacc. λk. choose (force k (tag acc)) (force r (succ acc) k)
   reads ones, counting from acc, until a zero; then passes the tag of the count to k *)
Definition rd : uc :=
  UFix (ULam (ULam (UChoose (UApp (UForce (var_uv 0)) (tag (var_uv 1)))
                            (UApp (UApp (UForce (var_uv 2)) (USucc (var_uv 1))) (var_uv 0))))).

Definition readLabel : uv := UThunk (UApp rd UZero).

Lemma rd_closed σ : subst_uc σ rd = rd.
Proof. reflexivity. Qed.

Lemma readLabel_closed σ : subst_uv σ readLabel = readLabel.
Proof. reflexivity. Qed.

Lemma rd_unfold n k :
  UApp (UApp rd ⌜n⌝) k ⤳* UChoose (UApp (UForce k) (tag ⌜n⌝)) (UApp (UApp (UForce (UThunk rd)) ⌜S n⌝) k).
Proof.
  ustep_by ltac:(apply US_App, US_App, US_Fix).
  ustep_by ltac:(apply US_App, US_Beta).
  ustep_by ltac:(apply US_Beta).
  unfold tag, tagBody. rewrite ?numeral_ren, ?numeral_subst. constructor.
Qed.

Lemma rd_observes h n k s T :
  observes s (plug h (UApp (UApp rd ⌜n⌝) k)) T <->
  observes (snd (parse s)) (plug h (UApp (UForce k) (tag ⌜n + fst (parse s)⌝))) T.
Proof.
  revert n. induction s as [|b s IH]; intros n.
  all: rewrite (usteps_observes _ _ _ (plug_usteps h _ _ (rd_unfold n k))), choose_observes.
  - cbn. rewrite Nat.add_0_r. reflexivity.
  - destruct b; cbn [select hd advance tl parse fst snd].
    + rewrite (usteps_observes _ _ _ (plug_usteps h _ _ (ustep1 _ _ (US_App _ _ _ (US_App _ _ _ (US_Force _)))))).
      rewrite IH, Nat.add_succ_r. reflexivity.
    + rewrite Nat.add_0_r. reflexivity.
Qed.

(* two label reads agree when their continuations agree on every tag *)
Lemma rd_obsEq h h' c d :
  (forall m, plug h (UApp c (tag ⌜m⌝)) ∼ plug h' (UApp d (tag ⌜m⌝))) ->
  plug h (UApp (UApp rd UZero) (UThunk c)) ∼ plug h' (UApp (UApp rd UZero) (UThunk d)).
Proof.
  intros H s T HT. change UZero with ⌜0⌝. rewrite !rd_observes.
  rewrite !(usteps_observes _ _ _ (plug_usteps _ _ _ (ustep1 _ _ (US_App _ _ _ (US_Force _))))).
  apply H, HT.
Qed.

Theorem readLabel_rel ρ : wf ρ -> ⟦ TU (FTy Tag) ⟧ᵛ ρ readLabel readLabel.
Proof.
  intros Hρ. unfold FTy. rewrite Tag_ren. cbn -[Tag].
  do 2 eexists. split; [reflexivity | split; [reflexivity |]].
  intros P Q R HR HC v w Hv Hw Hvw. unfold vdom in *. cbn -[Tag] in Hv, Hw, Hvw |- *.
  destruct Hvw as (c & d & -> & -> & Hcd).
  destruct Hv as (c1 & c2 & E1 & E2 & Hc). injection E1 as <-. injection E2 as <-.
  destruct Hw as (d1 & d2 & F1 & F2 & Hd). injection F1 as <-. injection F2 as <-.
  assert (TL : forall m, ⟦ Tag ⟧ᵛᵖ (extPerC P (envL ρ)) (tag ⌜m⌝) (tag ⌜m⌝))
    by (intros m; apply diag_domV, tag_rel, wf_diag).
  assert (TR : forall m, ⟦ Tag ⟧ᵛᵖ (extPerC Q (envR ρ)) (tag ⌜m⌝) (tag ⌜m⌝))
    by (intros m; apply diag_domV, tag_rel, wf_diag).
  assert (TB : forall m, ⟦ Tag ⟧ᵛ (ρ ,ᶜ (P, Q, R)) (tag ⌜m⌝) (tag ⌜m⌝))
    by (intros m; apply tag_rel, wf_extC; assumption).
  apply (closed_by_tests P Q R); [exact HC | | |].
  - intros h h' Hk. apply rd_obsEq. intros m. apply Hk, Hc; [apply TL | apply TL | apply TL].
  - intros h h' Hk. apply rd_obsEq. intros m. apply Hk, Hd; [apply TR | apply TR | apply TR].
  - intros h h' (_ & _ & Hk). apply rd_obsEq. intros m. apply Hk, Hcd; [apply TL | apply TR | apply TB].
Qed.
