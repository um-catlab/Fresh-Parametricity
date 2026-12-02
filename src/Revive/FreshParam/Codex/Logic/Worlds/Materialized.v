(* When a Church encoder and its decoder are both already available, a single
   PER for their common dynamic carrier cannot realize all payload relations.
   The obstruction uses the actual F encoding and concrete FPL name casts.
   It does not assume that every F computation returns a pair of methods. *)
From Stdlib Require Import List Lia.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLRules Derived Translate OblTests.
From Revive.FreshParam.Codex.Kripke Require Import Predicates.
From Revive.FreshParam.Codex.Logic.Worlds Require Import SourceFundamental.
From Revive.FreshParam.Codex.Nominal Require Import Replay.
Import ListNotations.

Definition enc i := Lam TBool (ret TOSum (VInj (VName i) (var_vl 0))).
Definition dec i := Lam TOSum (RecOSum (VName i) (var_vl 0) (ret TBool (var_vl 0)) Err).
Local Definition D := var_vty 0.
Definition use_dec := bind D TObs (Force (var_vl 0))
  (bind TBool TObs (App (Force (var_vl 2)) (var_vl 0)) (Halt (var_vl 0))).
Lemma use_dec_typed : [TU (FTy D);TU (TArr D (FTy TBool))] ⊢PLc use_dec : TObs.
Proof. tc. Qed.

Section argument.
Context (S : site) (HA : allocatable S) (a : assignment S).
Local Abbreviation home := (diagonal S a).
Local Definition B := value_object S a TBool.
Local Definition total : property S vl := fun _ _ _ => True.
Local Definition cross_env := bind_v S B B total home.
Definition encode_type := TArr (var_vty 0) (FTy (var_vty 1)).

Lemma bool_args w x y : (x=VTru \/ x=VFls) -> (y=VTru \/ y=VFls) ->
 domains S cross_env w (var_vty 0) x y.
Proof. intros [-> | ->] [-> | ->]; repeat first [split|left; split;reflexivity|right; split;reflexivity|intros;reflexivity|exact I]. Qed.
Lemma collapsed w i f :
 comp S encode_type cross_env w (enc i) f ->
 comp S (FTy D) home w (App (enc i) VTru) (App (enc i) VFls).
Proof.
 intros [_ [_ E]]. assert (K : forall x, (x=VTru \/ x=VFls) ->
   comp S (FTy D) home w (App (enc i) x) (App f VTru)).
 { intros x Hx. destruct (bool_args w x VTru Hx (or_introl eq_refl)) as [L [R H]].
   pose proof (E w (stay w) x VTru L R H) as C.
   exact (proj1 (proj2 (ren_types S) (FTy D) shift id _ _ (drop_v S home B B total) w _ _) C). }
 destruct (comp_per S (FTy D) a w) as [HS HT]. eapply HT; [apply K;auto|apply HS,K;auto].
Qed.
Definition args i c := scons (VThunk c) (scons (VThunk (dec i)) var_vl).
Lemma test_equal w i c c' :
 comp S (TArr D (FTy TBool)) home w (dec i) (dec i) ->
 comp S (FTy D) home w c c' ->
 comp S TObs home w (cc S a (args i c) use_dec) (cc S a (args i c') use_dec).
Proof.
 intros HD HC. apply (proj2 (fundamental S HA) [] _ _ _ use_dec_typed home w (args i c) (args i c') (lawful_diag S a)).
 intros [|[|i']] A E; cbn in E; try (destruct i'; discriminate); injection E as <-; apply return_thunk; unfold complete.
 - destruct (comp_per S (FTy D) a w) as [HS HT]. split; [eapply HT;[exact HC|apply HS,HC]|split;[eapply HT;[apply HS,HC|exact HC]|exact HC]].
 - exact (conj HD (conj HD HD)).
Qed.

Definition native_test i (b : bool) := cc S a (args i (App (enc i) (if b then VTru else VFls))) use_dec.
Lemma native_run L i b :
 path L (native_test i b) 1 L (if b then Halt VTru else Halt VFls).
Proof.
 destruct b; unfold native_test,cc,args,use_dec,enc,dec,bind,ret,tv,tc; cbn; asimpl.
 all: repeat match goal with
 | |- path ?L ?M ?n ?L ?T => first [apply path_done|replace n with (cast_cost M + (n-cast_cost M)) by reflexivity;
    eapply path_more; [solve [repeat econstructor]|cbn; asimpl]]
 end.
Qed.

Theorem no_materialized_methods w i f : 1 < rank S w ->
 ~ (comp S encode_type cross_env w (enc i) f /\
    comp S (TArr D (FTy TBool)) home w (dec i) (dec i)).
Proof.
 intros Hrank [HE HD]. pose proof (test_equal w i _ _ HD (collapsed w i f HE)) as [_ [_ T]].
 specialize (T w (stay w) 1 Hrank yes). destruct (proj1 T (ex_intro _ _ (native_run (store S w) i true))) as [L H].
 discriminate (steps_halt_det _ _ _ _ (forget_cost _ _ _ _ _ H) _ _
    (forget_cost _ _ _ _ _ (native_run (store S w) i false))).
Qed.
End argument.
Print Assumptions no_materialized_methods.
