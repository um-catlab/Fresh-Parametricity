(* Coordinates of ordinary redexes, allocations and sum inspections. A
   successful projection has two sources for its names: the resumed branch
   and its caller's payload. The interval [2,2+size(payload)) distinguishes
   these two sources in the numbered input term. *)
From Stdlib Require Import List PeanoNat Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import OblTests.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
From Revive.FreshParam.Codex.Logic.Worlds Require Import CastDepth.
From Revive.FreshParam.Codex.Logic.Pull Require Import Traces.
From Revive.FreshParam.Codex.Logic.State Require Export Occurrences.
Import ListNotations.

Lemma atoms_id : (forall v, atomsV id v=v) /\ (forall m, atomsC id m=m).
Proof. apply atom_ind;cbn;intros; f_equal; auto; reflexivity. Qed.
Lemma map_fixed (f:nat->nat) xs : map f xs=xs -> forall j, In j xs -> f j=j.
Proof. induction xs;cbn;intros E j I; [contradiction|]. injection E as H E.
 destruct I as [<-|I]; auto. Qed.
Lemma in_labelsC m j : In j (labelsC m) <->
 forall f, atomsC f m=m -> f j=j.
Proof.
 split;[intros I f E;eapply map_fixed;[rewrite <-(proj2 (labels_map f)),E;reflexivity|assumption]|].
 intro T. destruct (in_dec Nat.eq_dec j (labelsC m)) as [H|N];[assumption|].
 set (f:=update id j (S j)). assert (G:atomsC f m=m).
 { replace m with (atomsC id m) at 2 by (apply (proj2 atoms_id)).
   apply (proj2 (atoms_on _ _));intros q I; unfold f; apply update_other;congruence. }
 specialize (T f G);unfold f in T;rewrite update_same in T;lia.
Qed.
Definition bounded m b := forall j, In j (labelsC m) -> j<b.
Definition fixes_below b (f:nat->nat) := forall j, j<b -> f j=j.
Lemma bounded_iff m b : bounded m b <-> forall f, fixes_below b f -> atomsC f m=m.
Proof.
 pose proof (proj2 atoms_id) as Id.
 split.
 - intros H f F;rewrite <-(Id m) at 2;apply (proj2 (atoms_on _ _));intros j I;apply F,H,I.
 - intros H j I;destruct (Nat.lt_ge_cases j b) as [OK|N];[assumption|].
   set (g:=update id j (S j));pose proof (proj1 (in_labelsC _ _) I g (H g ltac:(intros q D;apply update_other;lia))) as E.
   unfold g in E;rewrite update_same in E;lia.
Qed.
Lemma bounded_number m : bounded (enumerate m) (length (labelsC m)).
Proof. intros j H;unfold enumerate in H;rewrite (proj2 labels_number) in H;apply in_seq in H;lia. Qed.
Lemma owner_bound m k i : bounded m k -> i<length (labelsC m) -> owner m i<k.
Proof. intros B I;apply B,nth_In,I. Qed.
Lemma owner_map f m i : i<length (labelsC m) -> owner (atomsC f m) i=f (owner m i).
Proof.
 intro H;unfold owner;rewrite (proj2 (labels_map _)).
 replace (nth i (map f (labelsC m)) 0) with (nth i (map f (labelsC m)) (f 0)) by
 (apply nth_indep;rewrite map_length;assumption). apply map_nth.
Qed.
Lemma recolor_result f m h :
 paintC (atomsC f m) (fun j=>h (owner m j))=atomsC h m.
Proof. rewrite recolorC,<-(paintC_map m (owner m) h),paintC_owner;reflexivity. Qed.

Lemma ordinary_reflect f m n : ordinary (atomsC f m) n ->
 exists q, ordinary m q /\ atomsC f q=n.
Proof.
 intros [D K]. rewrite atoms_cost in K. pose proof (step_ready _ _ _ _ D) as R.
 rewrite renaming_ready in R. destruct (ready_step [] m R) as (L & q & S).
 assert (Same: forall L0 x J y, step L0 x J y -> cast_cost x=0 ->
    forall g, exists y', step L0 (atomsC g x) J y').
 { intros L0 x J y E;induction E;intros Z g;cbn in Z |- *;try discriminate;
     try solve [eexists;first [apply S_Force | apply S_Beta | apply S_BetaV | apply S_BetaC | apply S_RecTrue | apply S_RecFalse | apply S_RecProd | apply S_Fix | apply S_New | apply S_ErrApp | apply S_ErrAppV | apply S_ErrAppC]];
     destruct (IHE Z g) as [u Next];eexists;first [apply S_App | apply S_AppV | apply S_AppC];exact Next. }
 destruct (Same _ _ _ _ S K f) as [q0 A]. destruct (step_det _ _ _ _ D _ _ A) as [<- _].
 exists q;split;[exact (conj S K)|]. apply (proj2 (step_det _ _ _ _ (ordinary_under f m q (conj S K) []) _ _ D)).
Qed.
Lemma ordinary_bounded m n b : ordinary m n -> bounded m b -> bounded n b.
Proof.
 intros O B;apply bounded_iff;intros f F. pose proof (ordinary_under f m n O []) as S.
 rewrite (proj1 (bounded_iff _ _) B f F) in S. eapply (proj2 (step_det _ _ _ _ S _ _ (proj1 O))).
Qed.

Lemma ordinary_positions m n : ordinary m n ->
 exists q, ordinary (enumerate m) q /\ atomsC (owner m) q=n /\ bounded q (length (labelsC m)).
Proof.
 intro H;rewrite <- (recoverC m) in H at 1.
 destruct (ordinary_reflect _ _ _ H) as [q [K E]]. exists q;repeat split; try apply K; try exact E.
 exact (ordinary_bounded _ _ _ K (bounded_number m)).
Qed.

Definition labels_frame k := match k with argument v=>labelsV v | _=>[] end.
Definition number_frame i k := match k with argument v=>argument (numberV i v) | _=>k end.
Fixpoint labels_spine (s:stack) : list nat := match s with
 | []=>[] | k::s=>labels_frame k++labels_spine s end.
Fixpoint number_spine i (s:stack) : stack := match s with
 | []=>[] | k::s=>number_frame i k::number_spine (i+length (labels_frame k)) s end.
Lemma strict_number_frame i k : strict k -> strict (number_frame i k).
Proof. destruct k;simpl;auto. Qed.
Lemma strict_number_spine s : Forall strict s -> forall i, Forall strict (number_spine i s).
Proof. induction 1;cbn;constructor;auto using strict_number_frame. Qed.
Lemma labels_perform k m : strict k -> labelsC (perform k m)=labelsC m++labels_frame k.
Proof. destruct k;cbn;intros H;contradiction || (rewrite ?app_nil_r;reflexivity). Qed.
Lemma number_perform k m i : strict k -> numberC i (perform k m)=
 perform (number_frame (i+length (labelsC m)) k) (numberC i m).
Proof. destruct k;cbn;intro H;contradiction || reflexivity. Qed.
Lemma labels_execute s : Forall strict s -> forall m, labelsC (execute s m)=labelsC m++labels_spine s.
Proof.
 induction 1;intro m;cbn;[rewrite app_nil_r;reflexivity|].
 rewrite IHForall,labels_perform by assumption;symmetry;apply app_assoc.
Qed.
Lemma number_execute s : Forall strict s -> forall i m,
 numberC i (execute s m)=execute (number_spine (i+length (labelsC m)) s) (numberC i m).
Proof.
 induction 1;intros i m;cbn;[reflexivity|].
 rewrite IHForall,number_perform,labels_perform by assumption.
 rewrite length_app,Nat.add_assoc;reflexivity.
Qed.
Lemma labels_number_frame i k : labels_frame (number_frame i k)=seq i (length (labels_frame k)).
Proof. destruct k;try reflexivity;apply (proj1 labels_number). Qed.
Lemma labels_number_spine s : forall i, labels_spine (number_spine i s)=seq i (length (labels_spine s)).
Proof. induction s;cbn;intro i;[reflexivity|]. rewrite length_app,seq_app,IHs,labels_number_frame;reflexivity. Qed.
Lemma rename_frame_on f g k : same_on f g (labels_frame k) -> rename_frame f k=rename_frame g k.
Proof. destruct k;intro H;cbn;try reflexivity;f_equal;apply (proj1 (atoms_on _ _)),H. Qed.
Lemma rename_spine_on f g s : same_on f g (labels_spine s) -> map (rename_frame f) s=map (rename_frame g) s.
Proof. induction s;cbn;intro H;[reflexivity|]. f_equal;eauto using rename_frame_on,same_on_left,same_on_right. Qed.
Lemma spine_ext k s f g : (forall j, k<=j<k+length (labels_spine s) -> f j=g j) ->
 map (rename_frame f) (number_spine k s)=map (rename_frame g) (number_spine k s).
Proof. intro H;apply rename_spine_on;intros j J;rewrite labels_number_spine in J;apply in_seq in J;apply H,J. Qed.
Lemma cm_ext k m f g : (forall j, k<=j<k+length (labelsC m) -> f j=g j) ->
 atomsC f (numberC k m)=atomsC g (numberC k m).
Proof. intro H;apply (proj2 (atoms_on _ _));intros j J;rewrite (proj2 labels_number) in J;apply in_seq in J;apply H,J. Qed.
Lemma vl_ext k v f g : (forall j, k<=j<k+length (labelsV v) -> f j=g j) ->
 atomsV f (numberV k v)=atomsV g (numberV k v).
Proof. intro H;apply (proj1 (atoms_on _ _));intros j J;rewrite (proj1 labels_number) in J;apply in_seq in J;apply H,J. Qed.

Definition number_birth c := Creation (created c) (old_heap c)
 (number_spine (length (labelsC (body c))) (before_new c)) (payload_type c) (enumerate (body c)).
Lemma birth_number c : Forall strict (before_new c) -> enumerate (create_redex c)=create_redex (number_birth c).
Proof.
 intros H;unfold enumerate,create_redex;rewrite number_execute by assumption. reflexivity.
Qed.
Lemma numbered_birth_strict c : Forall strict (before_new c) -> Forall strict (before_new (number_birth c)).
Proof. intro S;apply strict_number_spine,S. Qed.
Definition birth_at c f := rename_birth f (number_birth c).
Lemma birth_draw c f : Forall strict (before_new c) -> create_redex (birth_at c f)=paintC (create_redex c) f.
Proof. intros H;unfold paintC,birth_at;rewrite birth_number,at_birth by auto using numbered_birth_strict;reflexivity. Qed.

Definition after_payload t := 2+length (labelsV (payload t)).
Definition after_yes t := after_payload t+length (labelsC (success t)).
Definition after_no t := after_yes t+length (labelsC (failure t)).
Definition number_test t := Inspection (inspected t) (test_heap t)
 (number_spine (after_no t) (before_cast t)) 0 1 (numberV 2 (payload t))
 (numberC (after_payload t) (success t)) (numberC (after_yes t) (failure t)).
Lemma test_number t : Forall strict (before_cast t) -> enumerate (cast_redex t)=cast_redex (number_test t).
Proof.
 intros H;unfold enumerate,cast_redex;rewrite number_execute by assumption.
 unfold number_test,after_no,after_yes,after_payload;cbn; rewrite !length_app,?Nat.add_assoc;reflexivity.
Qed.
Lemma numbered_test_strict t : Forall strict (before_cast t) -> Forall strict (before_cast (number_test t)).
Proof. intro S;apply strict_number_spine,S. Qed.
Definition test_at t f := rename_test f (number_test t).
Lemma test_draw t f : Forall strict (before_cast t) -> cast_redex (test_at t f)=paintC (cast_redex t) f.
Proof. intros H;unfold paintC,test_at;rewrite test_number,at_cast by auto using numbered_test_strict;reflexivity. Qed.

Definition in_payload t j := andb (2<=?j) (j <? after_payload t).
Definition merged t (f g:nat->nat) j := if in_payload t j then g j else f j.
Lemma from_payload t j : in_payload t j = true <-> 2<=j<after_payload t.
Proof. unfold in_payload;rewrite Bool.andb_true_iff,Nat.leb_le,Nat.ltb_lt;reflexivity. Qed.
Lemma payload_coords t f g :
 payload (test_at t (merged t f g))=payload (test_at t g).
Proof.
 unfold test_at,rename_test,number_test; cbn [payload].
 apply vl_ext;intros j J;unfold merged;rewrite (proj2 (from_payload _ _) J);reflexivity.
Qed.
Lemma branch_coords t f g :
 success (test_at t (merged t f g))=success (test_at t f).
Proof.
 unfold test_at,rename_test,number_test; cbn [success].
 apply cm_ext;intros j J;unfold merged;destruct (in_payload t j) eqn:E;[apply from_payload in E;lia|reflexivity].
Qed.
Lemma spine_coords t f g :
 before_cast (test_at t (merged t f g))=before_cast (test_at t f).
Proof.
 unfold test_at,rename_test,number_test; cbn [before_cast].
 apply spine_ext;intros j J;unfold merged;destruct (in_payload t j) eqn:E;[apply from_payload in E;unfold after_no,after_yes in J;lia|reflexivity].
Qed.
Lemma resume_merge t f g : Forall strict (before_cast t) ->
 resume (test_at t f) (payload (test_at t g))=
 atomsC (merged t f g) (resume (number_test t) (payload (number_test t))).
Proof.
 intro S;unfold test_at at 1 2;rewrite on_success by auto using numbered_test_strict.
 change (resume (test_at t f) (payload (test_at t g))=
         resume (test_at t (merged t f g)) (payload (test_at t (merged t f g)))).
 unfold resume;rewrite payload_coords,branch_coords,spine_coords;reflexivity.
Qed.

Lemma spine_length s : forall i, length (number_spine i s)=length s.
Proof. induction s;cbn;intros;auto. Qed.
Lemma split_spines s : Forall strict s -> forall t, Forall strict t -> length s=length t ->
 forall m n, execute s m=execute t n -> m=n /\ s=t.
Proof.
 induction 1 as [|r s Sr Ss IH]; intros t T Lt m n E;destruct t as [|q t];cbn in *;try discriminate;[auto|].
 inversion T as [|r' t' Sq St];subst.
 destruct (IH t St ltac:(lia) _ _ E) as [K ->]. destruct r,q;cbn in *;try contradiction;congruence || (split;congruence).
Qed.
Lemma birth_static a b : created a=created b -> old_heap a=old_heap b ->
 Forall strict (before_new a) -> Forall strict (before_new b) -> length (before_new a)=length (before_new b) ->
 create_redex a=create_redex b -> a=b.
Proof.
 intros Cr Heap A B Len E;apply (split_spines _ A _ B Len) in E. destruct a,b;cbn in *;intuition congruence.
Qed.
Lemma test_static a b : inspected a=inspected b -> test_heap a=test_heap b ->
 Forall strict (before_cast a) -> Forall strict (before_cast b) -> length (before_cast a)=length (before_cast b) ->
 cast_redex a=cast_redex b -> a=b.
Proof.
 intros Cr Heap A B Len E;apply (split_spines _ A _ B Len) in E. destruct a,b;cbn in *;intuition congruence.
Qed.
Lemma birth_strict c f : Forall strict (before_new c) -> Forall strict (before_new (birth_at c f)).
Proof. intro H;apply renamed_strict,numbered_birth_strict,H. Qed.
Lemma test_strict t f : Forall strict (before_cast t) -> Forall strict (before_cast (test_at t f)).
Proof. intro H;apply renamed_strict,numbered_test_strict,H. Qed.
Lemma birth_spine_length c f : length (before_new (birth_at c f))=length (before_new c).
Proof. unfold birth_at,rename_birth,number_birth;cbn;rewrite map_length,spine_length;reflexivity. Qed.
Lemma test_spine_length t f : length (before_cast (test_at t f))=length (before_cast t).
Proof. unfold test_at,rename_test,number_test;cbn;rewrite map_length,spine_length;reflexivity. Qed.
Lemma original_birth c : Forall strict (before_new c) -> birth_at c (owner (create_redex c))=c.
Proof.
 intro S;apply birth_static;try reflexivity;auto using birth_strict,birth_spine_length. rewrite birth_draw,paintC_owner;auto.
Qed.
Lemma original_test t : Forall strict (before_cast t) -> test_at t (owner (cast_redex t))=t.
Proof.
 intro S;apply test_static;try reflexivity;auto using test_strict,test_spine_length. rewrite test_draw,paintC_owner;auto.
Qed.
Lemma birth_extends c f g : Forall strict (before_new c) ->
 (forall j, j<length (labelsC (create_redex c)) -> f j=g j) -> birth_at c f=birth_at c g.
Proof.
 intros S E;apply birth_static;try reflexivity;auto using birth_strict;[rewrite !birth_spine_length;reflexivity|].
 rewrite !birth_draw by assumption;apply paintC_ext,E.
Qed.
Lemma test_extends t f g : Forall strict (before_cast t) ->
 (forall j, j<length (labelsC (cast_redex t)) -> f j=g j) -> test_at t f=test_at t g.
Proof.
 intros S E;apply test_static;try reflexivity;auto using test_strict;[rewrite !test_spine_length;reflexivity|].
 rewrite !test_draw by assumption;apply paintC_ext,E.
Qed.
Lemma identity_spine s : map (rename_frame id) s=s.
Proof. induction s;cbn;[reflexivity|]. rewrite IHs. destruct a;cbn;rewrite ?(proj1 atoms_id);reflexivity. Qed.
Lemma identity_birth c : birth_at c id=number_birth c.
Proof. unfold birth_at, rename_birth;rewrite identity_spine,(proj2 atoms_id);destruct (number_birth c);reflexivity. Qed.
Lemma identity_test t : test_at t id=number_test t.
Proof.
 unfold test_at,rename_test;rewrite identity_spine,(proj1 atoms_id),!(proj2 atoms_id);destruct (number_test t);reflexivity.
Qed.

Definition old_width c := length (labelsC (create_redex c)).
Definition newborn c := give (number_birth c) (old_width c).
Definition extend_birth c f p := update f (old_width c) p.
Lemma birth_polynomial c f p : Forall strict (before_new c) ->
 atomsC (extend_birth c f p) (newborn c) = give (birth_at c f) p.
Proof.
 intro S;unfold newborn. rewrite after_birth by auto using numbered_birth_strict.
 change (give (birth_at c (extend_birth c f p)) (extend_birth c f p (old_width c))=give (birth_at c f) p).
 unfold extend_birth;rewrite update_same;f_equal. apply birth_extends; [exact S|intros;apply update_other;unfold old_width;lia].
Qed.
Lemma newborn_bounded c : Forall strict (before_new c) -> bounded (newborn c) (S (old_width c)).
Proof.
 intro St;apply bounded_iff;intros f F;unfold newborn. rewrite after_birth by auto using numbered_birth_strict.
 unfold fixes_below in F;rewrite F by lia. change (give (birth_at c f) (old_width c)=give (number_birth c) (old_width c)).
 rewrite <-(identity_birth c). f_equal;apply birth_extends;[exact St|intros j J;change (f j=j);apply F;unfold old_width in *;lia].
Qed.
Lemma newborn_native c : Forall strict (before_new c) ->
 atomsC (extend_birth c (owner (create_redex c)) (length (old_heap c))) (newborn c) =
 give c (length (old_heap c)).
Proof. intro S;rewrite birth_polynomial,original_birth by assumption;reflexivity. Qed.

Definition missed t := execute (before_cast (number_test t)) (failure (number_test t)).
Definition opened t := resume (number_test t) (payload (number_test t)).
Lemma miss_polynomial t f : Forall strict (before_cast t) -> atomsC f (missed t)=
 execute (before_cast (test_at t f)) (failure (test_at t f)).
Proof. intro S;unfold missed;rewrite rename_spine by auto using numbered_test_strict;reflexivity. Qed.
Lemma open_polynomial t f : Forall strict (before_cast t) -> atomsC f (opened t)=
 resume (test_at t f) (payload (test_at t f)).
Proof. intro S;unfold opened;rewrite on_success by auto using numbered_test_strict;reflexivity. Qed.
Lemma miss_native t : Forall strict (before_cast t) ->
 atomsC (owner (cast_redex t)) (missed t)=execute (before_cast t) (failure t).
Proof. intro S;rewrite miss_polynomial,original_test by assumption;reflexivity. Qed.
Lemma open_native t : Forall strict (before_cast t) ->
 atomsC (owner (cast_redex t)) (opened t)=resume t (payload t).
Proof. intro S;rewrite open_polynomial,original_test by assumption;reflexivity. Qed.
Lemma miss_bounded t : Forall strict (before_cast t) -> bounded (missed t) (length (labelsC (cast_redex t))).
Proof.
 intro St;apply bounded_iff;intros f F. rewrite miss_polynomial by assumption. rewrite (test_extends _ f id St F),identity_test;reflexivity.
Qed.
Lemma open_bounded t : Forall strict (before_cast t) -> bounded (opened t) (length (labelsC (cast_redex t))).
Proof.
 intro St;apply bounded_iff;intros f F. rewrite open_polynomial by assumption. rewrite (test_extends _ f id St F),identity_test;reflexivity.
Qed.
Lemma receiver_label t : Forall strict (before_cast t) -> owner (cast_redex t) 0=receiver t.
Proof. intro S;change (receiver (test_at t (owner (cast_redex t)))=receiver t);rewrite original_test by assumption;reflexivity. Qed.
Lemma sender_label t : Forall strict (before_cast t) -> owner (cast_redex t) 1=sender t.
Proof. intro S;change (sender (test_at t (owner (cast_redex t)))=sender t);rewrite original_test by assumption;reflexivity. Qed.
Lemma two_labels t : Forall strict (before_cast t) -> 1<length (labelsC (cast_redex t)).
Proof. intro S;unfold cast_redex;rewrite labels_execute by assumption;cbn;lia. Qed.
