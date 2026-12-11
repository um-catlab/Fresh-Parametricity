(* Realizer states as compiled copy-labelled native terms.
   A run uses one table D of copies, fixed for the whole run: copy k was made with saved
   items wait and pay, at an allocation whose stack was here and whose rest of the program
   was λk. body. Its dictionary is dictAt D k. A copy-labelled native term M (Copies.v)
   compiles against the table to compC (copyLib D) M. This file says what each command does
   to such a state, in native terms: the lemmas of Match.v, through the compiler. *)

From Stdlib Require Import List Lia.
Require Import core unscoped.
From Revive.FreshParam.Model Require Import Compile.
From Revive.FreshParam.TODO.Replay Require Import Code Script Methods Match Lies Follow Copies.
Import ListNotations.

Record copyInfo := Copy' { cwait : uv; cpay : uv; chere : list uv; cbody : uc }.

Definition dictAt (D : nat -> copyInfo) (k : nat) : uv :=
  dictOf k (cwait (D k)) (cpay (D k)) (escape (chere (D k))) (UThunk (ULam (cbody (D k)))).

Definition copyLib (D : nat -> copyInfo) : lib := mkLib allocV (dictAt D).

(* ---------- The table is closed ---------- *)

(* the code of a copy uses only its own scope *)
Lemma sendV_scope a0 a1 a2 a3 a4 a5 σ :
  subst_uv (scons a0 (scons a1 (scons a2 (scons a3 (scons a4 (scons a5 σ)))))) sendV =
  subst_uv (scons a0 (scons a1 (scons a2 (scons a3 (scons a4 (scons a5 var_uv)))))) sendV.
Proof. reflexivity. Qed.

Lemma recvV_scope a0 a1 a2 a3 a4 a5 σ :
  subst_uv (scons a0 (scons a1 (scons a2 (scons a3 (scons a4 (scons a5 σ)))))) recvV =
  subst_uv (scons a0 (scons a1 (scons a2 (scons a3 (scons a4 (scons a5 var_uv)))))) recvV.
Proof. reflexivity. Qed.

Lemma runC_scope a0 a1 σ :
  subst_uc (scons a0 (scons a1 σ)) runC = subst_uc (scons a0 (scons a1 var_uv)) runC.
Proof. reflexivity. Qed.

Lemma runIn_closed here κ : closed_v here -> closed_v κ -> forall σ, subst_uc σ (runIn here κ) = runIn here κ.
Proof.
  intros Hh Hk σ. unfold runIn. rewrite substSubst_uc.
  rewrite (ext_uc _ (scons here (scons κ σ))) by (intros [|[|n]]; cbn; [apply Hh | apply Hk | reflexivity]).
  apply runC_scope.
Qed.

Lemma dictOf_closed p wait pay here κ :
  closed_v wait -> closed_v pay -> closed_v here -> closed_v κ -> closed_v (dictOf p wait pay here κ).
Proof.
  intros Hw Hp Hh Hk σ. unfold dictOf, sendOf, recvOf. cbn [subst_uv]. rewrite !substSubst_uv.
  assert (E : forall n, funcomp (subst_uv σ) (denv p wait pay here κ) n =
    scons (tag ⌜p⌝) (scons wait (scons pay (scons (UThunk (runIn here κ)) (scons here (scons κ σ))))) n).
  { intros [|[|[|[|[|[|n]]]]]]; unfold funcomp, denv; cbn [scons];
      [apply tag_closed | apply Hw | apply Hp | cbn [subst_uv]; rewrite runIn_closed by assumption; reflexivity
      | apply Hh | apply Hk | reflexivity]. }
  rewrite !(ext_uv _ _ E), sendV_scope, recvV_scope. reflexivity.
Qed.

Lemma escape_closed h : Forall closed_v h -> closed_v (escape h).
Proof.
  intros Hh σ. unfold escape. cbn [subst_uv subst_uc]. rewrite subst_plug. cbn [subst_uc subst_uv]. f_equal. f_equal. f_equal.
  rewrite map_map. f_equal. apply map_ext_in. intros v Hv. rewrite Forall_forall in Hh.
  rewrite (closed_ren v shift (Hh v Hv)). apply (Hh v Hv).
Qed.

(* an entry of the table is closed: its saved items, its stack, and its rest of the program *)
Definition entry_closed (e : copyInfo) : Prop :=
  closed_v (cwait e) /\ closed_v (cpay e) /\ Forall closed_v (chere e) /\
  forall σ, subst_uc (up_uv_uv σ) (cbody e) = cbody e.

Lemma copyLib_closed D : (forall k, entry_closed (D k)) -> lib_closed (copyLib D).
Proof.
  intros HD. split; [intros σ; apply allocV_closed |]. intros k. cbn [lcase copyLib]. unfold dictAt.
  destruct (HD k) as (Hw & Hp & Hh & Hb).
  apply dictOf_closed; [exact Hw | exact Hp | apply escape_closed, Hh |].
  intros σ. cbn [subst_uv subst_uc]. rewrite Hb. reflexivity.
Qed.
(* ---------- The compiled redexes ---------- *)

Lemma comp_match D q p V M N :
  compC (copyLib D) (RecOSum (VCase q) (VInj (VCase p) V) M N) =
  matchOf q p (cwait (D q)) (cpay (D q)) (escape (chere (D q))) (UThunk (ULam (cbody (D q))))
              (cwait (D p)) (cpay (D p)) (escape (chere (D p))) (UThunk (ULam (cbody (D p))))
              (compV (copyLib D) V) (compC (copyLib D) M) (compC (copyLib D) N).
Proof. reflexivity. Qed.

Lemma comp_new D A M : compC (copyLib D) (New A M) = newU allocV (compC (copyLib D) M).
Proof. reflexivity. Qed.

(* ---------- Each command, on a state ---------- *)

Section Commands.
Variable D : nat -> copyInfo.
Hypothesis HD : lib_closed (copyLib D).
Notation cV := (compV (copyLib D)).
Notation cC := (compC (copyLib D)).
Notation cH := (compH (copyLib D)).

(* miss: the match falls through *)
Lemma state_miss H q p V M N a b rest T :
  observes (bits (miss a b) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ b = q /\ observes rest (cC (nplug H N)) T.
Proof. rewrite !comp_nplug, comp_match. apply match_miss. Qed.

(* deliver: the receiver's copy carries the compiled value W; the match succeeds with it *)
Lemma state_deliver H q p V W M N a b rest T :
  cpay (D q) = single (cV W) ->
  observes (bits (deliver a b) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ b = q /\ observes rest (cC (nplug H (vsubst1 M W))) T.
Proof.
  intros E. rewrite !comp_nplug, comp_match, E, match_deliver, (comp_vsubst1 _ HD). reflexivity.
Qed.

(* take: the sender's copy holds a receiver λx. M0 with stack h0; it runs there with V *)
Lemma state_take H q p V M N h0 M0 a rest T : obs T ->
  cwait (D p) = waiterOf (escape h0) (UThunk (ULam M0)) ->
  observes (bits (take a) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ observes rest (plug h0 (usubst1 M0 (cV V))) T.
Proof. intros HT E. rewrite !comp_nplug, comp_match, E. apply match_take, HT. Qed.

(* push: back to the sender's allocation, as copy c, which carries V *)
Lemma state_push H q p V M N a c rest T : obs T ->
  observes (bits (push a c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ observes rest
    (plug (chere (D p)) (usubst1 (cbody (D p))
      (dictOf c emptyWait (single (cV V)) (escape (chere (D p))) (UThunk (ULam (cbody (D p))))))) T.
Proof. intros HT. rewrite !comp_nplug, comp_match. apply match_push, HT. Qed.

(* pull: back to the receiver's allocation, as copy c, which holds this receiver *)
Lemma state_pull H q p V M N a b c rest T : obs T ->
  observes (bits (pull a b c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ b = q /\ observes rest
    (plug (chere (D q)) (usubst1 (cbody (D q))
      (dictOf c (waiterOf (escape (cH H)) (UThunk (ULam (cC M)))) emptyPay
              (escape (chere (D q))) (UThunk (ULam (cbody (D q))))))) T.
Proof. intros HT. rewrite !comp_nplug, comp_match. apply match_pull, HT. Qed.

(* create: an allocation, as copy c, which holds nothing *)
Lemma state_create H A M c rest T : obs T ->
  observes (bits (create c) ++ rest) (cC (nplug H (New A M))) T <->
  observes rest (plug (cH H) (usubst1 (cC M)
    (dictOf c emptyWait emptyPay (escape (cH H)) (UThunk (ULam (cC M)))))) T.
Proof. intros HT. rewrite !comp_nplug, comp_new. apply new_create, HT. Qed.

(* ---------- The wrong kind of command loops ---------- *)

Lemma state_alloc_only_create H A M c rest T :
  observes (bits c ++ rest) (cC (nplug H (New A M))) T -> exists p, c = create p.
Proof. rewrite comp_nplug, comp_new. apply alloc_only_create. Qed.

Lemma state_match_no_create H q p V M N c rest T :
  ~ observes (bits (create c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T.
Proof. rewrite comp_nplug, comp_match. intros HO. exact (match_no_create _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HO). Qed.

Lemma state_alloc_exhausted H A M T : ~ observes [] (cC (nplug H (New A M))) T.
Proof. rewrite comp_nplug, comp_new. apply alloc_exhausted. Qed.

Lemma state_match_exhausted H q p V M N T :
  ~ observes [] (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T.
Proof. rewrite comp_nplug, comp_match. apply match_exhausted. Qed.

(* when the table records copy c as made here, the allocation is the native step to copy c *)
Lemma state_create_copy H A M c rest T : obs T ->
  D c = Copy' emptyWait emptyPay (compH (copyLib D) H) (compC (copyLib D) M) ->
  observes (bits (create c) ++ rest) (compC (copyLib D) (nplug H (New A M))) T <->
  observes rest (compC (copyLib D) (nplug H (vsubst1 M (VCase c)))) T.
Proof.
  intros HT E. rewrite state_create by exact HT.
  rewrite comp_nplug, (comp_vsubst1 _ HD). cbn [compV lcase copyLib]. unfold dictAt. rewrite E. reflexivity.
Qed.

(* and when the table records copy c as made by a push here, the revisit is the native state
   just after the allocation, as copy c *)
Lemma state_push_copy H q p V M N a c rest T : obs T ->
  D c = Copy' emptyWait (single (cV V)) (chere (D p)) (cbody (D p)) ->
  observes (bits (push a c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ observes rest (plug (chere (D p)) (usubst1 (cbody (D p)) (cV (VCase c)))) T.
Proof.
  intros HT E. rewrite state_push by exact HT. cbn [compV lcase copyLib]. unfold dictAt. rewrite E. reflexivity.
Qed.

Lemma state_pull_copy H q p V M N a b c rest T : obs T ->
  D c = Copy' (waiterOf (escape (cH H)) (UThunk (ULam (cC M)))) emptyPay (chere (D q)) (cbody (D q)) ->
  observes (bits (pull a b c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ b = q /\ observes rest (plug (chere (D q)) (usubst1 (cbody (D q)) (cV (VCase c)))) T.
Proof.
  intros HT E. rewrite state_pull by exact HT. cbn [compV lcase copyLib]. unfold dictAt. rewrite E. reflexivity.
Qed.

(* copy k was made at the native allocation nplug H0 (New A M0) *)
Definition made_at (k : nat) (H0 : list nframe) (M0 : cm) : Prop :=
  chere (D k) = cH H0 /\ cbody (D k) = cC M0.

(* a revisit of k's allocation, as copy c, is that native state with copy c *)
Lemma revisit k H0 M0 c : made_at k H0 M0 ->
  plug (chere (D k)) (usubst1 (cbody (D k)) (cV (VCase c))) = cC (nplug H0 (vsubst1 M0 (VCase c))).
Proof. intros [E1 E2]. rewrite E1, E2, comp_nplug, (comp_vsubst1 _ HD). reflexivity. Qed.

(* so a push, on a table that records it, goes back to the native state after the allocation *)
Lemma state_push_native H q p V M N a c rest T H0 M0 : obs T -> made_at p H0 M0 ->
  D c = Copy' emptyWait (single (cV V)) (chere (D p)) (cbody (D p)) ->
  observes (bits (push a c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ observes rest (cC (nplug H0 (vsubst1 M0 (VCase c)))) T.
Proof. intros HT Hm E. rewrite (state_push_copy H q p V M N a c rest T HT E), (revisit p H0 M0 c Hm). reflexivity. Qed.

Lemma state_pull_native H q p V M N a b c rest T H0 M0 : obs T -> made_at q H0 M0 ->
  D c = Copy' (waiterOf (escape (cH H)) (UThunk (ULam (cC M)))) emptyPay (chere (D q)) (cbody (D q)) ->
  observes (bits (pull a b c) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ b = q /\ observes rest (cC (nplug H0 (vsubst1 M0 (VCase c)))) T.
Proof.
  intros HT Hm E. rewrite (state_pull_copy H q p V M N a b c rest T HT E), (revisit q H0 M0 c Hm). reflexivity.
Qed.

(* and a take, from a copy that holds the receiver of the native match nplug H0 (case … M0 …),
   resumes that native match with V *)
Lemma state_take_native H q p V M N H0 M0 a rest T : obs T ->
  cwait (D p) = waiterOf (escape (cH H0)) (UThunk (ULam (cC M0))) ->
  observes (bits (take a) ++ rest) (cC (nplug H (RecOSum (VCase q) (VInj (VCase p) V) M N))) T <->
  a = p /\ observes rest (cC (nplug H0 (vsubst1 M0 V))) T.
Proof.
  intros HT E. rewrite (state_take H q p V M N (cH H0) (cC M0) a rest T HT E).
  rewrite comp_nplug, (comp_vsubst1 _ HD). reflexivity.
Qed.

End Commands.

(* ---------- Growing the table ---------- *)

(* the copies a term names are all below n *)
Fixpoint belowV (n : nat) (V : vl) : Prop :=
  match V with
  | var_vl _ | VTru | VFls => True
  | VPair V W | VInj V W => belowV n V /\ belowV n W
  | VThunk M => belowC n M
  | VCase k => k < n
  end
with belowC (n : nat) (M : cm) : Prop :=
  match M with
  | Force V | Halt V => belowV n V
  | Lam _ M | TLamV M | TLamC M | TAppV M _ | TAppC M _ | Fix _ M | New _ M => belowC n M
  | App M V | RecProd V M => belowC n M /\ belowV n V
  | RecB V M N => belowV n V /\ belowC n M /\ belowC n N
  | Err => True
  | RecOSum s V M N => belowV n s /\ belowV n V /\ belowC n M /\ belowC n N
  end.

(* a table that agrees below n compiles such a term the same; so does an erasure *)
Lemma comp_below D D' n :
  (forall k, k < n -> D k = D' k) ->
  (forall V, belowV n V -> compV (copyLib D) V = compV (copyLib D') V) /\
  (forall M, belowC n M -> compC (copyLib D) M = compC (copyLib D') M).
Proof.
  intros E. apply vl_cm_ind_e; intros; cbn [belowV belowC compV compC lcase lalloc copyLib] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try reflexivity; try (f_equal; auto; fail).
  all: try (unfold dictAt; rewrite E by assumption; reflexivity).
  all: auto.
Qed.

Lemma map_below f f' n :
  (forall k, k < n -> f k = f' k) ->
  (forall V, belowV n V -> mapV f V = mapV f' V) /\
  (forall M, belowC n M -> mapC f M = mapC f' M).
Proof.
  intros E. apply vl_cm_ind_e; intros; cbn [belowV belowC mapV mapC] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try reflexivity; try (f_equal; auto; fail).
Qed.

(* ---------- Steps keep the copies a term names ---------- *)

Lemma below_ren n :
  (forall V ξv ξc ξx, belowV n (ren_vl ξv ξc ξx V) = belowV n V) /\
  (forall M ξv ξc ξx, belowC n (ren_cm ξv ξc ξx M) = belowC n M).
Proof.
  apply vl_cm_ind_e; intros; cbn [ren_vl ren_cm belowV belowC]; try reflexivity;
    repeat match goal with H : forall _ _ _, _ = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

Lemma below_subst n :
  (forall V τv τc σ, (forall k, belowV n (σ k)) -> belowV n V -> belowV n (subst_vl τv τc σ V)) /\
  (forall M τv τc σ, (forall k, belowV n (σ k)) -> belowC n M -> belowC n (subst_cm τv τc σ M)).
Proof.
  assert (Up : forall σ, (forall k, belowV n (σ k)) -> forall k, belowV n (up_vl_vl σ k)).
  { intros σ H [|k]; cbn; [exact I |]. unfold funcomp. rewrite (proj1 (below_ren n)). apply H. }
  assert (UpV : forall σ, (forall k, belowV n (σ k)) -> forall k, belowV n (up_vty_vl σ k)).
  { intros σ H k. unfold up_vty_vl, funcomp. rewrite (proj1 (below_ren n)). apply H. }
  assert (UpC : forall σ, (forall k, belowV n (σ k)) -> forall k, belowV n (up_cty_vl σ k)).
  { intros σ H k. unfold up_cty_vl, funcomp. rewrite (proj1 (below_ren n)). apply H. }
  apply vl_cm_ind_e; intros; cbn [subst_vl subst_cm belowV belowC] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; auto.
Qed.

Lemma below_vsubst1 n M V : belowC n M -> belowV n V -> belowC n (vsubst1 M V).
Proof. intros HM HV. apply (proj2 (below_subst n)); [intros [|k]; cbn; [exact HV | exact I] | exact HM]. Qed.

Lemma below_vsubst2 n M V W : belowC n M -> belowV n V -> belowV n W -> belowC n (vsubst2 M V W).
Proof. intros HM HV HW. apply (proj2 (below_subst n)); [intros [|[|k]]; cbn; auto | exact HM]. Qed.

Lemma below_tsubstV n M A : belowC n M -> belowC n (tsubstV M A).
Proof. intros HM. apply (proj2 (below_subst n)); [intros k; exact I | exact HM]. Qed.

Lemma below_tsubstC n M B : belowC n M -> belowC n (tsubstC M B).
Proof. intros HM. apply (proj2 (below_subst n)); [intros k; exact I | exact HM]. Qed.

(* a step that touches no name names no new copy *)
Lemma below_step n Σ M Σ' M' : ⟨Σ ∣ M⟩ ↦ ⟨Σ' ∣ M'⟩ -> ~ at_name M -> belowC n M -> belowC n M'.
Proof.
  induction 1; intros HN HB; cbn [belowC belowV] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    try (exfalso; apply HN; constructor; fail).
  - exact HB.
  - apply below_vsubst1; assumption.
  - apply below_tsubstV; assumption.
  - apply below_tsubstC; assumption.
  - assumption.
  - assumption.
  - apply below_vsubst2; assumption.
  - apply below_vsubst1; [assumption | cbn; assumption].
  - split; [apply IHstep; [intros Ha; apply HN; constructor; exact Ha | assumption] | assumption].
  - apply IHstep; [intros Ha; apply HN; constructor; exact Ha | assumption].
  - apply IHstep; [intros Ha; apply HN; constructor; exact Ha | assumption].
  - exact I.
  - exact I.
  - exact I.
Qed.

(* ---------- Moving facts to a grown table ---------- *)

Lemma below_mono n m : n <= m ->
  (forall V, belowV n V -> belowV m V) /\ (forall M, belowC n M -> belowC m M).
Proof.
  intros Hle. apply vl_cm_ind_e; intros; cbn [belowV belowC] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; auto; lia.
Qed.

Fixpoint belowH (n : nat) (H : list nframe) : Prop :=
  match H with [] => True | FApp V :: H => belowV n V /\ belowH n H | _ :: H => belowH n H end.

Lemma below_mono_H n m H : n <= m -> belowH n H -> belowH m H.
Proof.
  intros Hle. induction H as [|[V|A|B] H IH]; cbn [belowH]; auto.
  intros [HV HH]. split; [apply (proj1 (below_mono n m Hle)), HV | auto].
Qed.

Lemma below_nplug n H M : belowC n (nplug H M) <-> belowH n H /\ belowC n M.
Proof.
  revert M. induction H as [|[V|A|B] H IH]; intros M; cbn [nplug belowH]; [tauto | ..];
    rewrite IH; cbn [belowC]; tauto.
Qed.

Lemma compH_below D D' n H : (forall k, k < n -> D k = D' k) -> belowH n H ->
  compH (copyLib D) H = compH (copyLib D') H.
Proof.
  intros E. induction H as [|[V|A|B] H IH]; cbn [belowH compH]; intros Hb; auto.
  destruct Hb as [HV HH]. rewrite (proj1 (comp_below D D' n E) V HV), IH by exact HH. reflexivity.
Qed.

(* a term below n compiles and erases the same against tables and maps that agree below n *)
Lemma moved_comp D D' n M : (forall k, k < n -> D k = D' k) -> belowC n M ->
  compC (copyLib D) M = compC (copyLib D') M.
Proof. intros E HM. exact (proj2 (comp_below D D' n E) M HM). Qed.

Lemma moved_map f f' n M : (forall k, k < n -> f k = f' k) -> belowC n M -> mapC f M = mapC f' M.
Proof. intros E HM. exact (proj2 (map_below f f' n E) M HM). Qed.

(* ---------- Scoping: closed terms, without types ---------- *)

(* the free term variables of a term are below m *)
Fixpoint scV (m : nat) (V : vl) : Prop :=
  match V with
  | var_vl n => n < m
  | VTru | VFls | VCase _ => True
  | VPair V W | VInj V W => scV m V /\ scV m W
  | VThunk M => scC m M
  end
with scC (m : nat) (M : cm) : Prop :=
  match M with
  | Force V | Halt V => scV m V
  | Lam _ M | Fix _ M | New _ M => scC (S m) M
  | TLamV M | TLamC M | TAppV M _ | TAppC M _ => scC m M
  | App M V => scC m M /\ scV m V
  | RecB V M N => scV m V /\ scC m M /\ scC m N
  | RecProd V M => scV m V /\ scC (S (S m)) M
  | Err => True
  | RecOSum s V M N => scV m s /\ scV m V /\ scC (S m) M /\ scC m N
  end.

(* erasing copies keeps scoping *)
Lemma sc_map f :
  (forall V m, scV m (mapV f V) = scV m V) /\ (forall M m, scC m (mapC f M) = scC m M).
Proof.
  apply vl_cm_ind_e; intros; cbn [mapV mapC scV scC]; try reflexivity;
    repeat match goal with H : forall _, _ = _ |- _ => rewrite H; clear H end; reflexivity.
Qed.

(* a typed term is scoped by its context *)
Lemma typed_sc ℓ :
  (forall Σ Γ V A, ℓ ∣ Σ ∣ Γ ⊢v V : A -> scV (length Γ) V) /\
  (forall Σ Γ M B, ℓ ∣ Σ ∣ Γ ⊢c M : B -> scC (length Γ) M).
Proof.
  apply (typed_ind ℓ); intros; cbn [scV scC length] in *; repeat split; auto.
  all: try (apply nth_error_Some; congruence).
  all: unfold shiftV, shiftC in *; rewrite ?length_map in *; assumption.
Qed.

(* a scoped term compiles to a realizer that a substitution fixing its variables leaves alone *)
Lemma comp_sc l : lib_closed l ->
  (forall V m σ, scV m V -> (forall n, n < m -> σ n = var_uv n) -> subst_uv σ (compV l V) = compV l V) /\
  (forall M m σ, scC m M -> (forall n, n < m -> σ n = var_uv n) -> subst_uc σ (compC l M) = compC l M).
Proof.
  intros [Ha Hc]. apply vl_cm_ind_e; intros; cbn [scV scC compV compC] in *;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    rewrite ?subst_injU, ?subst_newU, ?subst_recOSumU by exact Ha; cbn [subst_uv subst_uc];
    try (f_equal; eauto 6 using up_fix; fail); auto.
  apply Hc.
Qed.

Lemma comp_sc_closed l V : lib_closed l -> scV 0 V -> closed_v (compV l V).
Proof. intros Hl HV σ. apply (proj1 (comp_sc l Hl) V 0 σ HV). lia. Qed.
