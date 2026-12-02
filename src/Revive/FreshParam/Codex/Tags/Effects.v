(* Name generation and identity tests have uniform result types. The key is
   abstract in source clients. Both operations may occur inside an arbitrary
   impredicative client, including under recursive or higher-order callbacks. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests Derived.
From Revive.FreshParam.Codex.Ground Require Import Simulation.
From Revive.FreshParam.Codex.Kripke Require Import Predicates Sound.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Tags Require Export Site.
Import ListNotations.
Local Abbreviation H := finite_heaps.

(* A pair of computations reached after the same primitive operation is
   tested by the future answer relation. This also applies to a relation
   chosen by a client at an impredicative answer-type instantiation. *)
Definition proceeds w m n (R : property H cm) :=
 forall v, next w v -> forall s t, legal H v s -> legal H v t -> perp R v s t -> passes H v m n s t.
Lemma result_at (P Q : cobject H) R w m n :
 comp_span H P Q R -> sc H w m -> sc H w n ->
 proceeds w m m (ceq P) -> proceeds w n n (ceq Q) -> proceeds w m n R -> triple H P Q R w m n.
Proof.
 intros [_ [_ HC]] Sm Sn Hp Hq Hr.
 assert (EP : ceq P w m m) by (apply cclosed;assumption).
 assert (EQ : ceq Q w n n) by (apply cclosed;assumption).
 split;[exact EP|split;[exact EQ|]]. apply HC; [assumption|assumption|].
 intros v E s t Hs Ht [_ [_ K]]. eapply Hr; eassumption.
Qed.

Definition alloc_case := TLamC (Lam (TU (TArr (TCase TBool) (var_cty 0)))
 (New TBool (App (Force (var_vl 1)) (var_vl 0)))).
Definition compare_case := TLamC (Lam (TCase TBool) (Lam (TCase TBool)
 (Lam (TU (var_cty 0)) (Lam (TU (var_cty 0))
  (RecOSum (var_vl 3) (VInj (var_vl 2) VTru) (Force (var_vl 2)) (Force (var_vl 0))))))).
Definition alloc_type := TU (TAllC (TArr (TU (TArr (var_vty 0) (var_cty 0))) (var_cty 0))).
Definition compare_type := TU (TAllC (TArr (var_vty 0) (TArr (var_vty 0)
 (TArr (TU (var_cty 0)) (TArr (TU (var_cty 0)) (var_cty 0)))))).
Definition call_alloc B k := App (TAppC alloc_case B) (VThunk k).
Definition call_cmp B i j m n := App (App (App (App (TAppC compare_case B) (VName i)) (VName j)) (VThunk m)) (VThunk n).
Definition branch_by i j (m n : cm) := if Nat.eq_dec i j then m else n.

(* First contract the pure prefix; the continuation itself can be open. *)
Lemma alloc_prefix B k L :
 path L (call_alloc B k) 0 (L++[TBool]) (App k (VName (length L))).
Proof.
 unfold call_alloc,alloc_case. do 4 (lazymatch goal with |- path ?J ?m _ _ _ => eapply (path_more J m _ _ 0) end; [solve [apply S_App,S_BetaC|apply S_Beta|apply S_New|apply S_App,S_Force]|cbn [tsubstC vsubst1 subst_cm subst_vl subst_vty subst_cty up_vl_vl up_vl_vty up_vl_cty funcomp scons]]).
 change (path (L++[TBool]) (App (vsubst1 (ren_cm id id shift k) (VName (length L))) (VName (length L))) 0 (L++[TBool]) (App k (VName (length L)))). rewrite Simulation.drop_shift;constructor.
Qed.

Definition check_case i j (m n : cm) :=
 RecOSum (VName i) (VInj (VName j) VTru)
   (Force (ren_vl id id shift (VThunk m))) (Force (VThunk n)).
Lemma cmp_prefix B i j m n : silent (call_cmp B i j m n) (check_case i j m n).
Proof.
 intro L. unfold call_cmp,compare_case,check_case.
 do 5 (lazymatch goal with |- path ?J ?p _ _ _ => eapply (path_more J p _ _ 0) end;
  [solve [repeat apply S_App; apply S_BetaC | repeat first [apply S_Beta|apply S_App]]
  |cbn [tsubstC vsubst1 subst_cm subst_vl subst_vty subst_cty up_vl_vl up_vl_vty up_vl_cty funcomp scons]]).
 change (path L (RecOSum (VName i) (VInj (VName j) VTru)
   (Force (VThunk (subst_cm var_vty var_cty (up_vl_vl (scons (VThunk n) var_vl))
     (ren_cm id id shift (ren_cm id id shift m))))) (Force (VThunk n))) 0 L (check_case i j m n)).
 rewrite !renSubst_cm. unfold check_case.
 replace (subst_cm _ _ _ m) with (ren_cm id id shift m); [constructor|].
 rewrite rinstInst'_cm;apply ext_cm;reflexivity.
Qed.
Lemma cmp_step L i j m n :
 step L (check_case i j m n) L (Force (VThunk (branch_by i j m n))).
Proof.
 unfold branch_by,check_case. destruct (Nat.eq_dec i j) as [->|E]; [|apply S_NoMatch,E].
 replace (Force (VThunk m)) with (vsubst1 (Force (ren_vl id id shift (VThunk m))) VTru).
 - apply S_Match.
 - unfold vsubst1;asimpl;reflexivity.
Qed.
Lemma alloc_pass (R : property H cm) (w : world H) B C k l :
 (forall v, @next stages w v -> forall i, i<snd v -> R v (App k (VName i)) (App l (VName i))) ->
 proceeds w (call_alloc B k) (call_alloc C l) R.
Proof.
 intros HR v E s t Hs Ht Ks. destruct v as [r h]. pose (u := (r,S h)).
 assert (E' : @next stages (r,h) u) by (change (r<=r /\ h<=S h);lia).
 pose proof (Ks _ E' _ _ (HR u (follow _ _ _ E E') h ltac:(unfold u;cbn;lia))) as HC.
 unfold passes in *. cbn [finite_heaps store rank fst snd] in *.
 intros c Hc o. rewrite (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Hs) (alloc_prefix B k _))),
   (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Ht) (alloc_prefix C l _))),repeat_length.
 assert (HL : length (repeat TBool h ++ [TBool]) = length (store H u)).
 { change (length (repeat TBool h ++ [TBool]) = length (repeat TBool (S h))). rewrite length_app,!repeat_length;cbn;lia. }
 apply (iff_trans (same_size r (repeat TBool h ++ [TBool]) (store H u) _ HL c Hc o)).
 rewrite (HC c Hc o). symmetry. apply (same_size r _ _ _ HL c Hc o).
Qed.
Lemma cmp_pass (R : property H cm) (w : world H) B C i j m n p q :
 (forall v, @next stages w v -> R v (branch_by i j m n) (branch_by i j p q)) ->
 proceeds w (call_cmp B i j m n) (call_cmp C i j p q) R.
Proof.
 intros HR [r h] E s t Hs Ht Ks. unfold passes. cbn [rank store finite_heaps fst snd].
 eapply compare_trans with (K:=repeat TBool h) (N:=execute s (check_case i j m n)); [intros c _ o;apply silent_prefix,under_strict; [apply Hs|apply cmp_prefix]|].
 eapply compare_trans with (K:=repeat TBool h) (N:=execute t (check_case i j p q)); [|apply compare_sym;intros c _ o;apply silent_prefix,under_strict;[apply Ht|apply cmp_prefix]].
 destruct r as [|r];[apply zero|]. eapply guard.
 - apply strict_step;[apply Hs|apply cmp_step].
 - apply strict_step;[apply Ht|apply cmp_step].
 - rewrite strict_cost by apply Hs;reflexivity.
 - rewrite strict_cost by apply Ht;reflexivity.
 - assert (F : @next stages (S r,h) (r,h)) by (change (r <= S r /\ h<=h);lia).
   pose proof (Ks _ F _ _ (HR (r,h) (follow _ _ _ E F))) as HC.
   intros c Hc o. rewrite (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Hs) (silent_force _ _))),
      (silent_prefix _ _ _ _ (under_strict _ _ _ _ _ _ (proj1 Ht) (silent_force _ _))). apply HC,Hc.
Qed.

Definition chosen (a : assignment H) := vobj H a 0 = atom.
Lemma at_key e w x y : vr H e 0 = atom_eq -> value H (var_vty 0) e w x y ->
 exists i, i<snd w /\ x=VName i /\ y=VName i.
Proof. intros E [_ [_ R]]. change (vr H e 0 w x y) in R. now rewrite E in R. Qed.
Lemma equal_atom w i : i<snd w -> forall e, vr H e 0 = atom_eq ->
 value H (var_vty 0) e w (VName i) (VName i).
Proof. intros Hi e E;split;[apply live,Hi|split;[apply live,Hi|]].
 change (vr H e 0 w (VName i) (VName i)); rewrite E;exists i;auto. Qed.
Lemma weak_atom w u i : @next stages w u -> i<snd w -> i<snd u.
Proof. intros [_ Hh] Hi;lia. Qed.
Lemma closed_alloc w : sc H w alloc_case.
Proof. intros f F;reflexivity. Qed.
Lemma closed_cmp w : sc H w compare_case.
Proof. intros f F;reflexivity. Qed.
Lemma alloc_realizes a w : chosen a -> eq_v H a alloc_type w (VThunk alloc_case) (VThunk alloc_case).
Proof.
 intro Key. apply eq_thunks. split; [apply closed_alloc|split;[apply closed_alloc|]].
 intros v E P Q R HR. split; [apply typed_sub_tc,closed_alloc|split;[apply typed_sub_tc,closed_alloc|]].
 intros u F x y Hx Hy Hxy.
 destruct (val_force H _ _ _ _ _ (conj Hx (conj Hy Hxy))) as (k & l & -> & -> & HL & HQ & HK).
 assert (K : vr H (bind_c H P Q R (diagonal H a)) 0 = atom_eq).
 { change (veq (vobj H a 0)=atom_eq). now rewrite Key. }
 assert (K1 : vr H (diagonal H (left H (bind_c H P Q R (diagonal H a)))) 0 = atom_eq) by exact K.
 assert (K2 : vr H (diagonal H (right H (bind_c H P Q R (diagonal H a)))) 0 = atom_eq) by exact K.
 assert (Sl : sc H u (call_alloc (crepr P) k)).
 { apply named_app_support;[apply typed_sub_tc,closed_alloc|apply Hx]. }
 assert (Sr : sc H u (call_alloc (crepr Q) l)).
 { apply named_app_support;[apply typed_sub_tc,closed_alloc|apply Hy]. }
 split; [exact Sl|split; [exact Sr|]].
 unshelve refine (proj2 (proj2 (result_at P Q R u _ _ HR Sl Sr _ _ _))).
 Unshelve.
 - apply alloc_pass. intros z Ez i Hi.
   exact (proj2 (proj2 (proj2 (proj2 HL) z Ez _ _ (equal_atom _ _ Hi _ K1)
     (equal_atom _ _ Hi _ K1) (equal_atom _ _ Hi _ K1)))).
 - apply alloc_pass. intros z Ez i Hi.
   exact (proj2 (proj2 (proj2 (proj2 HQ) z Ez _ _ (equal_atom _ _ Hi _ K2)
     (equal_atom _ _ Hi _ K2) (equal_atom _ _ Hi _ K2)))).
 - apply alloc_pass. intros z Ez i Hi.
   exact (proj2 (proj2 (proj2 (proj2 HK) z Ez _ _ (equal_atom _ _ Hi _ K1)
     (equal_atom _ _ Hi _ K2) (equal_atom _ _ Hi _ K)))).
Qed.
Print Assumptions alloc_realizes.

Lemma compare_realizes a w : chosen a -> eq_v H a compare_type w (VThunk compare_case) (VThunk compare_case).
Proof.
 intro Key. apply eq_thunks;split;[apply closed_cmp|split;[apply closed_cmp|]].
 intros v E P Q R HR. set (e:=bind_c H P Q R (diagonal H a)).
 assert (K : vr H e 0 = atom_eq) by (change (veq (vobj H a 0)=atom_eq);now rewrite Key).
 split;[apply typed_sub_tc,closed_cmp|split;[apply typed_sub_tc,closed_cmp|]].
 intros u F x y Hx Hy Hxy. destruct (at_key e _ _ _ K Hxy) as (i & Hi & -> & ->).
 split;[apply named_app_support;[apply typed_sub_tc,closed_cmp|apply live,Hi]|split;[apply named_app_support;[apply typed_sub_tc,closed_cmp|apply live,Hi]|]].
 intros z G c d Hc Hd Hcd. destruct (at_key e _ _ _ K Hcd) as (j & Hj & -> & ->).
 assert (A : forall B, sc H z (App (App (TAppC compare_case B) (VName i)) (VName j))).
 { intro;repeat apply named_app_support;[apply typed_sub_tc,closed_cmp|apply live; eapply weak_atom; eassumption|apply live,Hj]. }
 split; [apply A|split;[apply A|]].
 intros t I x y Hx' Hy' Hxy'. destruct (val_force H e _ _ _ _ (conj Hx' (conj Hy' Hxy'))) as (m & p & -> & -> & HM & HP & HMP).
 assert (Al : sc H t (App (App (App (TAppC compare_case (crepr P)) (VName i)) (VName j)) (VThunk m))) by
   (apply named_app_support; [eapply sc_next;[exact I|apply A]|apply Hx']).
 assert (Ar : sc H t (App (App (App (TAppC compare_case (crepr Q)) (VName i)) (VName j)) (VThunk p))) by
   (apply named_app_support; [eapply sc_next;[exact I|apply A]|apply Hy']).
 split; [exact Al|split;[exact Ar|]].
 intros y J b d Hb Hd' Hbd. destruct (val_force H e _ _ _ _ (conj Hb (conj Hd' Hbd))) as (n & q & -> & -> & HN & HQ & HNQ).
 assert (Sl : sc H y (call_cmp (crepr P) i j m n)) by (apply named_app_support;[eapply sc_next; eassumption|apply Hb]).
 assert (Sr : sc H y (call_cmp (crepr Q) i j p q)) by (apply named_app_support;[eapply sc_next; eassumption|apply Hd']).
 split;[exact Sl|split;[exact Sr|]].
 unshelve refine (proj2 (proj2 (result_at P Q R y _ _ HR Sl Sr _ _ _))).
 all: apply cmp_pass; intros z' E'; unfold branch_by;destruct (Nat.eq_dec i j).
 - eapply (cmono H P);[exact (follow _ _ _ J E')|exact (proj2 (proj2 HM))].
 - eapply (cmono H P);[exact E'|apply HN].
 - eapply (cmono H Q);[exact (follow _ _ _ J E')|exact (proj2 (proj2 HP))].
 - eapply (cmono H Q);[exact E'|apply HQ].
 - eapply (proj1 HR);[exact (follow _ _ _ J E')|exact (proj2 (proj2 HMP))].
 - eapply (proj1 HR);[exact E'|apply HNQ].
Qed.
Print Assumptions compare_realizes.
