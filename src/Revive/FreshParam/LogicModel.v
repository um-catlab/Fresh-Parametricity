(* The PL logic in the realizer model.
   A logical type τ has a kind (Prop, value →, logical →); a term is interpreted at a kind,
   and a use at the wrong kind gives a dummy (False at Prop). A value type gives its PER:
     V =_A W   ↦  ⟦A⟧ (γ V) (γ W)            ∀x:A. φ   ↦  every x in the domain of ⟦A⟧
     ∀X. φ     ↦  every value PER             ∀X̲. φ     ↦  every computation PER
     ∀p:τ. φ   ↦  every p respecting the PERs of τ
     Adm(R)    ↦  R, on thunks, restricted to the two domains, is closed. *)

From Stdlib Require Import List Eqdep_dec.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic.
From Revive.FreshParam Require Export Fundamental.
Import ListNotations.

(* ---------- Kinds and their carriers ---------- *)

Inductive lsk := KProp | KArrV (s : lsk) | KArrL (s t : lsk).

Definition lsk_eq_dec (s t : lsk) : {s = t} + {s <> t}.
Proof. decide equality. Defined.

Fixpoint sk (τ : lty) : lsk :=
  match τ with LProp => KProp | LArrV _ τ => KArrV (sk τ) | LArrL τ σ => KArrL (sk τ) (sk σ) end.

Fixpoint lsem (s : lsk) : Type :=
  match s with KProp => Prop | KArrV s => uv -> lsem s | KArrL s t => lsem s -> lsem t end.

Fixpoint dflt (s : lsk) : lsem s :=
  match s with KProp => False | KArrV s => fun _ => dflt s | KArrL s t => fun _ => dflt t end.

Definition cast (s t : lsk) (x : lsem s) : lsem t :=
  match lsk_eq_dec s t with left E => eq_rect s lsem x t E | right _ => dflt t end.

Definition senv : Type := nat -> {s : lsk & lsem s}.
Definition sorts (δ : senv) : nat -> lsk := fun i => projT1 (δ i).
Definition dcons (s : lsk) (x : lsem s) (δ : senv) : senv := scons (existT lsem s x) δ.

(* the kind of a term, from the kinds of its logical variables *)
Fixpoint skof (ks : nat -> lsk) (e : ltm) : lsk :=
  match e with
  | var_ltm i => ks i
  | LLamV _ e => KArrV (skof ks e)
  | LAppV e _ => match skof ks e with KArrV s => s | _ => KProp end
  | LLamL τ e => KArrL (sk τ) (skof (scons (sk τ) ks) e)
  | LAppL e _ => match skof ks e with KArrL _ u => u | _ => KProp end
  | _ => KProp
  end.

(* equality of meanings at a kind: logical equivalence, extended pointwise *)
Fixpoint resp (s : lsk) : lsem s -> lsem s -> Prop :=
  match s with
  | KProp => fun p q => p <-> q
  | KArrV s => fun f g => forall v, resp s (f v) (g v)
  | KArrL s t => fun f g => forall x y, resp s x y -> resp t (f x) (g y)
  end.

(* the PER of a logical type, at a kind (empty at the wrong kind) *)
Fixpoint lperS (τ : lty) (η : penv) (s : lsk) {struct τ} : lsem s -> lsem s -> Prop :=
  match τ with
  | LProp => match s as s0 return lsem s0 -> lsem s0 -> Prop with
             | KProp => fun p q => p <-> q | _ => fun _ _ => False end
  | LArrV A τ => match s as s0 return lsem s0 -> lsem s0 -> Prop with
             | KArrV s' => fun f g => forall v w, tPV (semV A) η v w -> lperS τ η s' (f v) (g w)
             | _ => fun _ _ => False end
  | LArrL τ σ => match s as s0 return lsem s0 -> lsem s0 -> Prop with
             | KArrL s1 s2 => fun f g => forall x y, lperS τ η s1 x y -> lperS σ η s2 (f x) (g y)
             | _ => fun _ _ => False end
  end.

Definition restrict (P Q S : crel) : crel := fun c d => P c c /\ Q d d /\ S c d.

(* ---------- The interpretation ---------- *)

Fixpoint den (η : penv) (γ : nat -> uv) (δ : senv) (e : ltm) (s : lsk) {struct e} : lsem s :=
  match e with
  | var_ltm i => cast (projT1 (δ i)) s (projT2 (δ i))
  | LLamV _ e => match s as s0 return lsem s0 with
                 | KArrV u => fun v => den η (scons v γ) δ e u | s0 => dflt s0 end
  | LAppV e V => den η γ δ e (KArrV s) (subst_uv γ (erv V))
  | LLamL τ e => match s as s0 return lsem s0 with
                 | KArrL t u => match lsk_eq_dec t (sk τ) with
                                | left _ => fun x => den η γ (dcons t x δ) e u
                                | right _ => dflt (KArrL t u) end
                 | s0 => dflt s0 end
  | LAppL e e' => den η γ δ e (KArrL (skof (sorts δ) e') s) (den η γ δ e' (skof (sorts δ) e'))
  | PEq A V W => match s as s0 return lsem s0 with
                 | KProp => tPV (semV A) η (subst_uv γ (erv V)) (subst_uv γ (erv W)) | s0 => dflt s0 end
  | PImp φ ψ => match s as s0 return lsem s0 with
                | KProp => den η γ δ φ KProp -> den η γ δ ψ KProp | s0 => dflt s0 end
  | PAllV A φ => match s as s0 return lsem s0 with
                 | KProp => forall v, tPV (semV A) η v v -> den η (scons v γ) δ φ KProp | s0 => dflt s0 end
  | PAllL τ φ => match s as s0 return lsem s0 with
                 | KProp => forall t (x : lsem t), t = sk τ -> resp t x x -> lperS τ η t x x -> den η γ (dcons t x δ) φ KProp
                 | s0 => dflt s0 end
  | PAllTV φ => match s as s0 return lsem s0 with
                | KProp => forall P : VPER, den (pconsV P η) γ δ φ KProp | s0 => dflt s0 end
  | PAllTC φ => match s as s0 return lsem s0 with
                | KProp => forall P : CPER, den (pconsC P η) γ δ φ KProp | s0 => dflt s0 end
  | PAdm B B' R => match s as s0 return lsem s0 with
                   | KProp => closedR (tPC (semC B) η) (tPC (semC B') η)
                                (restrict (tPC (semC B) η) (tPC (semC B') η)
                                   (fun c d => den η γ δ R (KArrV (KArrV KProp)) (UThunk c) (UThunk d)))
                   | s0 => dflt s0 end
  end.

Definition holds η γ δ φ : Prop := den η γ δ φ KProp.

(* ---------- Casts and equality of meanings ---------- *)

Lemma cast_id s (x : lsem s) : cast s s x = x.
Proof.
  unfold cast. destruct (lsk_eq_dec s s) as [E | N]; [| contradiction].
  rewrite (UIP_dec lsk_eq_dec E eq_refl). reflexivity.
Qed.

Lemma cast_neq s t x : s <> t -> cast s t x = dflt t.
Proof. intros N. unfold cast. destruct (lsk_eq_dec s t); [contradiction | reflexivity]. Qed.

Lemma resp_sym s : forall x y, resp s x y -> resp s y x.
Proof.
  induction s as [| s IH | s1 IH1 s2 IH2]; cbn; intros x y H.
  - tauto.
  - intros v. apply IH, H.
  - intros a b Hab. apply IH2, H, IH1, Hab.
Qed.

Lemma resp_trans s : forall x y z, resp s x y -> resp s y z -> resp s x z.
Proof.
  induction s as [| s IH | s1 IH1 s2 IH2]; cbn; intros x y z H1 H2.
  - tauto.
  - intros v. eapply IH; [apply H1 | apply H2].
  - intros a b Hab. eapply IH2; [apply H1, Hab |]. apply H2.
    eapply IH1; [apply IH1 with a; [apply resp_sym, Hab | exact Hab] |]. apply resp_sym, resp_sym, (IH1 _ _ _ (resp_sym _ _ _ Hab) Hab).
Qed.

Lemma resp_refl_l s x y : resp s x y -> resp s x x.
Proof. intros H. exact (resp_trans _ _ _ _ H (resp_sym _ _ _ H)). Qed.
Lemma resp_refl_r s x y : resp s x y -> resp s y y.
Proof. intros H. exact (resp_trans _ _ _ _ (resp_sym _ _ _ H) H). Qed.

Lemma dflt_resp s : resp s (dflt s) (dflt s).
Proof. induction s; cbn; [tauto | auto | auto]. Qed.

Lemma resp_cast s t x y : resp s x y -> resp t (cast s t x) (cast s t y).
Proof.
  intros H. destruct (lsk_eq_dec s t) as [<- | N]; [rewrite !cast_id; exact H |].
  rewrite !cast_neq by exact N. apply dflt_resp.
Qed.

Lemma cast_arrV k u (f : lsem (KArrV k)) :
  resp (KArrV k) f f -> resp (KArrV u) (cast (KArrV k) (KArrV u) f) (fun v => cast k u (f v)).
Proof.
  intros H. destruct (lsk_eq_dec k u) as [<- | N].
  - rewrite cast_id. intros v. rewrite cast_id. apply H.
  - rewrite cast_neq by congruence. intros v. cbn. rewrite cast_neq by exact N. apply dflt_resp.
Qed.

Lemma cast_arrL t k u (f : lsem (KArrL t k)) :
  resp (KArrL t k) f f -> resp (KArrL t u) (cast (KArrL t k) (KArrL t u) f) (fun x => cast k u (f x)).
Proof.
  intros H. destruct (lsk_eq_dec k u) as [<- | N].
  - rewrite cast_id. intros x y Hxy. rewrite cast_id. apply H, Hxy.
  - rewrite cast_neq by congruence. intros x y _. cbn. rewrite cast_neq by exact N. apply dflt_resp.
Qed.

(* ---------- Kinds under renaming and substitution ---------- *)

Lemma sk_ren τ ξv ξc : sk (ren_lty ξv ξc τ) = sk τ.
Proof. induction τ; cbn; congruence. Qed.

Lemma sk_subst τ τv τc : sk (subst_lty τv τc τ) = sk τ.
Proof. induction τ; cbn; congruence. Qed.

Lemma skof_ext e : forall ks ks', (forall i, ks i = ks' i) -> skof ks e = skof ks' e.
Proof.
  induction e; intros ks ks' H; cbn; try reflexivity.
  - apply H.
  - f_equal. apply IHe, H.
  - rewrite (IHe ks ks' H). reflexivity.
  - f_equal. apply IHe. intros [|i]; [reflexivity | apply H].
  - rewrite (IHe1 ks ks' H). reflexivity.
Qed.

Lemma skof_ren e : forall ξv ξc ξx ξl ks, skof ks (ren_ltm ξv ξc ξx ξl e) = skof (funcomp ks ξl) e.
Proof.
  induction e; intros ξv ξc ξx ξl ks; cbn; try reflexivity.
  - f_equal. apply IHe.
  - rewrite IHe. reflexivity.
  - rewrite sk_ren, IHe. f_equal. apply skof_ext. intros [|i]; reflexivity.
  - rewrite IHe1. reflexivity.
Qed.

Lemma skof_subst e : forall τv τc σ θ ks,
  skof ks (subst_ltm τv τc σ θ e) = skof (fun i => skof ks (θ i)) e.
Proof.
  induction e; intros τv τc σ θ ks; cbn; try reflexivity.
  - f_equal. rewrite IHe. apply skof_ext. intros i. unfold up_vl_ltm, funcomp. rewrite skof_ren. reflexivity.
  - rewrite IHe. reflexivity.
  - rewrite sk_subst, IHe. f_equal. apply skof_ext. intros [|i]; [reflexivity |].
    unfold up_ltm_ltm, funcomp. cbn. rewrite skof_ren. reflexivity.
  - rewrite IHe1. reflexivity.
Qed.

(* ---------- Iff lemmas ---------- *)

Lemma closedR_iff (P P' Q Q' S S' : crel) :
  crel_iff P P' -> crel_iff Q Q' -> crel_iff S S' -> (closedR P Q S <-> closedR P' Q' S').
Proof.
  intros E1 E2 E3. split; intros H c d Hc Hd HT; apply E3, H;
    first [apply E1, Hc | apply E2, Hd | apply E1; exact Hc | apply E2; exact Hd | idtac].
  - apply (TTr_iff _ _ _ _ _ _ (fun x y => iff_sym (E1 x y)) (fun x y => iff_sym (E2 x y)) (fun x y => iff_sym (E3 x y))), HT.
  - apply (TTr_iff _ _ _ _ _ _ E1 E2 E3), HT.
Qed.

Lemma restrict_iff (P P' Q Q' S S' : crel) :
  crel_iff P P' -> crel_iff Q Q' -> crel_iff S S' -> crel_iff (restrict P Q S) (restrict P' Q' S').
Proof. intros E1 E2 E3 c d. unfold restrict. rewrite (E1 c c), (E2 d d), (E3 c d). reflexivity. Qed.

Lemma lperS_ren τ : forall ξv ξc η1 η2 s x y, peq (penv_ren ξv ξc η1) η2 ->
  (lperS (ren_lty ξv ξc τ) η1 s x y <-> lperS τ η2 s x y).
Proof.
  induction τ as [| A τ IH | τ1 IH1 τ2 IH2]; intros ξv ξc η1 η2 s x y Hη; destruct s; cbn; try tauto.
  - split; intros H v w Hvw; apply (IH _ _ _ _ _ _ _ Hη), H;
      [apply (sem_renP_V A ξv ξc η1 v w), (tPV_ext _ _ _ Hη) | apply (tPV_ext _ _ _ Hη), (sem_renP_V A ξv ξc η1 v w)];
      exact Hvw.
  - split; intros H a b Hab; apply (IH2 _ _ _ _ _ _ _ Hη), H, (IH1 _ _ _ _ _ _ _ Hη), Hab.
Qed.

(* ---------- Renaming ---------- *)

Definition erel (p q : {s : lsk & lsem s}) : Prop :=
  exists s x y, p = existT lsem s x /\ q = existT lsem s y /\ resp s x y.

Lemma val_ren ξv ξc ξx (γ1 γ2 : nat -> uv) V :
  (forall n, γ2 n = γ1 (ξx n)) -> subst_uv γ1 (erv (ren_vl ξv ξc ξx V)) = subst_uv γ2 (erv V).
Proof.
  intros H. rewrite (proj1 erase_ren), renSubst_uv. apply ext_uv. intros n. unfold funcomp. symmetry. apply H.
Qed.

Lemma peq_upV ξv ξc η1 η2 P : peq (penv_ren ξv ξc η1) η2 -> peq (penv_ren (up_ren ξv) ξc (pconsV P η1)) (pconsV P η2).
Proof. intros [H1 H2]. split; [intros [|n]; [intros ? ?; reflexivity | apply H1] | apply H2]. Qed.
Lemma peq_upC ξv ξc η1 η2 P : peq (penv_ren ξv ξc η1) η2 -> peq (penv_ren ξv (up_ren ξc) (pconsC P η1)) (pconsC P η2).
Proof. intros [H1 H2]. split; [apply H1 | intros [|n]; [intros ? ?; reflexivity | apply H2]]. Qed.

Lemma tPV_ren A ξv ξc η1 η2 v w : peq (penv_ren ξv ξc η1) η2 ->
  (tPV (semV (ren_vty ξv ξc A)) η1 v w <-> tPV (semV A) η2 v w).
Proof. intros H. rewrite (sem_renP_V A ξv ξc η1 v w). apply (tPV_ext _ _ _ H). Qed.
Lemma tPC_ren B ξv ξc η1 η2 c d : peq (penv_ren ξv ξc η1) η2 ->
  (tPC (semC (ren_cty ξv ξc B)) η1 c d <-> tPC (semC B) η2 c d).
Proof. intros H. rewrite (sem_renP_C B ξv ξc η1 c d). apply (tPC_ext _ _ _ H). Qed.

Lemma den_ren e : forall ξv ξc ξx ξl η1 η2 γ1 γ2 δ1 δ2,
  peq (penv_ren ξv ξc η1) η2 -> (forall n, γ2 n = γ1 (ξx n)) -> (forall i, erel (δ1 (ξl i)) (δ2 i)) ->
  forall s, resp s (den η1 γ1 δ1 (ren_ltm ξv ξc ξx ξl e) s) (den η2 γ2 δ2 e s).
Proof.
  induction e; intros ξv ξc ξx ξl η1 η2 γ1 γ2 δ1 δ2 Hη Hγ Hδ s; cbn.
  - (* var *) destruct (Hδ n) as (k & x & y & E1 & E2 & Hxy). rewrite E1, E2. cbn. apply resp_cast, Hxy.
  - (* λx:A *) destruct s; try exact (dflt_resp _); cbn. intros u.
    apply IHe; [exact Hη | intros [|n]; [reflexivity | apply Hγ] | exact Hδ].
  - (* e V *) rewrite (val_ren _ _ _ _ _ _ Hγ). exact (IHe _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ (KArrV s) _).
  - (* λp:τ *) destruct s; try exact (dflt_resp _); cbn. rewrite sk_ren.
    destruct (lsk_eq_dec s1 (sk l)); [| intros; apply dflt_resp]. intros x y Hxy.
    apply IHe; [exact Hη | exact Hγ |]. intros [|i]; [exists s1, x, y; auto | apply Hδ].
  - (* e e' *) rewrite skof_ren.
    assert (Ek : skof (funcomp (sorts δ1) ξl) e2 = skof (sorts δ2) e2).
    { apply skof_ext. intros i. unfold funcomp, sorts. destruct (Hδ i) as (k & x & y & E1 & E2 & _).
      rewrite E1, E2. reflexivity. }
    rewrite Ek. apply (IHe1 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ (KArrL _ s)).
    exact (IHe2 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ _).
  - (* = *) destruct s; try exact (dflt_resp _); cbn. rewrite !(val_ren _ _ _ _ _ _ Hγ). apply tPV_ren, Hη.
  - (* ⇒ *) destruct s; try exact (dflt_resp _); cbn.
    pose proof (IHe1 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ KProp). pose proof (IHe2 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ KProp).
    cbn in *. tauto.
  - (* ∀x:A *) destruct s; try exact (dflt_resp _); cbn.
    assert (Hγ' : forall u, forall n, scons u γ2 n = scons u γ1 (up_ren ξx n)) by (intros u [|n]; [reflexivity | apply Hγ]).
    split; intros H u Hu.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ Hη (Hγ' u) Hδ KProp). apply H. apply (tPV_ren _ _ _ _ _ _ _ Hη), Hu.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ Hη (Hγ' u) Hδ KProp). apply H. apply (tPV_ren _ _ _ _ _ _ _ Hη), Hu.
  - (* ∀p:τ *) destruct s; try exact (dflt_resp _); cbn.
    assert (Hδ' : forall t x, resp t x x -> forall i, erel (dcons t x δ1 (up_ren ξl i)) (dcons t x δ2 i))
      by (intros t x Hx [|i]; [exists t, x, x; auto | apply Hδ]).
    split; intros H t x Ht Hx Hl.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ Hη Hγ (Hδ' t x Hx) KProp). apply H; [rewrite sk_ren; exact Ht | exact Hx |].
      apply (lperS_ren _ _ _ _ _ _ _ _ Hη), Hl.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ Hη Hγ (Hδ' t x Hx) KProp). apply H; [rewrite <- (sk_ren _ ξv ξc); exact Ht | exact Hx |].
      apply (lperS_ren _ _ _ _ _ _ _ _ Hη), Hl.
  - (* ∀X *) destruct s; try exact (dflt_resp _); cbn.
    split; intros H P; apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_upV _ _ _ _ P Hη) Hγ Hδ KProp), H.
  - (* ∀X̲ *) destruct s; try exact (dflt_resp _); cbn.
    split; intros H P; apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_upC _ _ _ _ P Hη) Hγ Hδ KProp), H.
  - (* Adm *) destruct s; try exact (dflt_resp _); cbn.
    pose proof (IHe _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ (KArrV (KArrV KProp))) as HR. cbn in HR.
    apply closedR_iff; [intros c1 d1; apply tPC_ren, Hη | intros c1 d1; apply tPC_ren, Hη |].
    apply restrict_iff; [intros c1 d1; apply tPC_ren, Hη | intros c1 d1; apply tPC_ren, Hη | intros c1 d1; apply HR].
Qed.

Definition Dwf (δ : senv) : Prop := forall i, resp (projT1 (δ i)) (projT2 (δ i)) (projT2 (δ i)).

Lemma Dwf_erel δ : Dwf δ -> forall i, erel (δ i) (δ i).
Proof. intros H i. specialize (H i). destruct (δ i) as [k x]. exists k, x, x. auto. Qed.

Lemma Dwf_dcons t x δ : resp t x x -> Dwf δ -> Dwf (dcons t x δ).
Proof. intros Hx H [|i]; [exact Hx | apply H]. Qed.

Lemma den_cong e η1 η2 γ1 γ2 δ1 δ2 s :
  peq η1 η2 -> (forall n, γ2 n = γ1 n) -> (forall i, erel (δ1 i) (δ2 i)) ->
  resp s (den η1 γ1 δ1 e s) (den η2 γ2 δ2 e s).
Proof.
  intros Hη Hγ Hδ. pose proof (den_ren e id id id id η1 η2 γ1 γ2 δ1 δ2 Hη Hγ Hδ s) as H.
  rewrite rinstId'_ltm in H. exact H.
Qed.

Lemma den_W e η γ δ s : Dwf δ -> resp s (den η γ δ e s) (den η γ δ e s).
Proof. intros H. apply den_cong; [apply peq_refl | reflexivity | apply Dwf_erel, H]. Qed.

Lemma cast_dflt a b : cast a b (dflt a) = dflt b.
Proof. destruct (lsk_eq_dec a b) as [<- | N]; [apply cast_id | apply cast_neq, N]. Qed.

Lemma to_dflt a b x y : resp b x (dflt b) -> resp a y (dflt a) -> resp b x (cast a b y).
Proof.
  intros H1 H2. eapply resp_trans; [exact H1 |]. rewrite <- (cast_dflt a b). apply resp_cast, resp_sym, H2.
Qed.

Lemma resp_dflt_neq a b y : a <> b -> resp b (dflt b) (cast a b y).
Proof. intros N. rewrite cast_neq by exact N. apply dflt_resp. Qed.

(* a term means something only at its own kind: elsewhere it is the dummy *)
Lemma den_kind e : forall η γ δ s, Dwf δ ->
  resp s (den η γ δ e s) (cast (skof (sorts δ) e) s (den η γ δ e (skof (sorts δ) e))).
Proof.
  induction e; intros η γ δ s Hw; cbn [den skof].
  - (* var *) unfold sorts. rewrite cast_id. apply resp_cast, Hw.
  - (* λx:A *) destruct s; try (apply resp_dflt_neq; discriminate).
    eapply resp_trans; [| apply resp_sym, cast_arrV; intros u; apply den_W, Hw].
    intros u. apply IHe, Hw.
  - (* e V *) set (w := subst_uv γ (erv v)).
    pose proof (IHe η γ δ (KArrV s) Hw) as H1.
    destruct (skof (sorts δ) e) as [| u | a b] eqn:Ek.
    + rewrite cast_neq in H1 by discriminate.
      pose proof (IHe η γ δ (KArrV KProp) Hw) as H2. rewrite Ek, cast_neq in H2 by discriminate.
      apply to_dflt; [apply H1 | apply H2].
    + pose proof (resp_trans _ _ _ _ H1 (cast_arrV u s _ (den_W _ _ _ _ _ Hw))) as H3. apply H3.
    + rewrite cast_neq in H1 by discriminate.
      pose proof (IHe η γ δ (KArrV KProp) Hw) as H2. rewrite Ek, cast_neq in H2 by discriminate.
      apply to_dflt; [apply H1 | apply H2].
  - (* λp:τ *) destruct s as [| s | t u]; try (apply resp_dflt_neq; discriminate).
    cbn [den]. destruct (lsk_eq_dec (sk l) (sk l)) as [E | N]; [| contradiction].
    destruct (lsk_eq_dec t (sk l)) as [-> | N]; [| apply resp_dflt_neq; congruence].
    eapply resp_trans; [| apply resp_sym, cast_arrL; intros x y Hxy; apply den_cong;
                          [apply peq_refl | reflexivity | intros [|i]; [exists (sk l), x, y; auto | exact (Dwf_erel _ Hw i)]]].
    intros x y Hxy.
    assert (Hk : skof (sorts (dcons (sk l) x δ)) e = skof (scons (sk l) (sorts δ)) e)
      by (apply skof_ext; intros [|i]; reflexivity).
    eapply resp_trans; [apply IHe, Dwf_dcons; [apply (resp_refl_l _ _ _ Hxy) | exact Hw] |].
    rewrite Hk. apply resp_cast. apply den_cong; [apply peq_refl | reflexivity |].
    intros [|i]; [exists (sk l), x, y; auto | exact (Dwf_erel _ Hw i)].
  - (* e e' *) set (t := skof (sorts δ) e2).
    pose proof (IHe1 η γ δ (KArrL t s) Hw) as H1.
    assert (Ha : resp t (den η γ δ e2 t) (den η γ δ e2 t)) by (apply den_W, Hw).
    destruct (skof (sorts δ) e1) as [| u | a u] eqn:Ek.
    + rewrite cast_neq in H1 by discriminate.
      pose proof (IHe1 η γ δ (KArrL t KProp) Hw) as H2. rewrite Ek, cast_neq in H2 by discriminate.
      apply to_dflt; [exact (H1 _ _ Ha) | exact (H2 _ _ Ha)].
    + rewrite cast_neq in H1 by discriminate.
      pose proof (IHe1 η γ δ (KArrL t KProp) Hw) as H2. rewrite Ek, cast_neq in H2 by discriminate.
      apply to_dflt; [exact (H1 _ _ Ha) | exact (H2 _ _ Ha)].
    + destruct (lsk_eq_dec a t) as [-> | N].
      * pose proof (resp_trans _ _ _ _ H1 (cast_arrL t u s _ (den_W _ _ _ _ _ Hw))) as H3. exact (H3 _ _ Ha).
      * rewrite cast_neq in H1 by congruence.
        pose proof (IHe1 η γ δ (KArrL t u) Hw) as H2. rewrite Ek, cast_neq in H2 by congruence.
        apply to_dflt; [exact (H1 _ _ Ha) | exact (H2 _ _ Ha)].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
  - destruct s; [rewrite cast_id; cbn; tauto | apply resp_dflt_neq; discriminate | apply resp_dflt_neq; discriminate].
Qed.

(* ---------- Substitution ---------- *)

Lemma sem_substP_V A τv τc η : vrel_iff (tPV (semV (subst_vty τv τc A)) η) (tPV (semV A) (penv_subst τv τc η)).
Proof. apply tPV_via. intros x y. rewrite (proj1 sem_subst A τv τc (diag η) x y). apply (tRV_ext _ _ _ (renv_subst_diag _ _ _)). Qed.
Lemma sem_substP_C B τv τc η : crel_iff (tPC (semC (subst_cty τv τc B)) η) (tPC (semC B) (penv_subst τv τc η)).
Proof. apply tPC_via. intros x y. rewrite (proj2 sem_subst B τv τc (diag η) x y). apply (tRC_ext _ _ _ (renv_subst_diag _ _ _)). Qed.

Lemma tPV_subst A τv τc η1 η2 v w : peq (penv_subst τv τc η1) η2 ->
  (tPV (semV (subst_vty τv τc A)) η1 v w <-> tPV (semV A) η2 v w).
Proof. intros H. rewrite (sem_substP_V A τv τc η1 v w). apply (tPV_ext _ _ _ H). Qed.
Lemma tPC_subst B τv τc η1 η2 c d : peq (penv_subst τv τc η1) η2 ->
  (tPC (semC (subst_cty τv τc B)) η1 c d <-> tPC (semC B) η2 c d).
Proof. intros H. rewrite (sem_substP_C B τv τc η1 c d). apply (tPC_ext _ _ _ H). Qed.

Lemma lperS_subst τ : forall τv τc η1 η2 s x y, peq (penv_subst τv τc η1) η2 ->
  (lperS (subst_lty τv τc τ) η1 s x y <-> lperS τ η2 s x y).
Proof.
  induction τ as [| A τ IH | τ1 IH1 τ2 IH2]; intros τv τc η1 η2 s x y Hη; destruct s; cbn; try tauto.
  - split; intros H v w Hvw; apply (IH _ _ _ _ _ _ _ Hη), H; apply (tPV_subst _ _ _ _ _ _ _ Hη); exact Hvw.
  - split; intros H a b Hab; apply (IH2 _ _ _ _ _ _ _ Hη), H, (IH1 _ _ _ _ _ _ _ Hη), Hab.
Qed.

Lemma val_subst τv τc σ (γ1 γ2 : nat -> uv) V :
  (forall n, γ2 n = subst_uv γ1 (erv (σ n))) ->
  subst_uv γ1 (erv (subst_vl τv τc σ V)) = subst_uv γ2 (erv V).
Proof.
  intros H. rewrite (proj1 erase_subst), substSubst_uv. apply ext_uv. intros n. unfold funcomp. symmetry. apply H.
Qed.

Lemma peq_subst_id τv τc η1 η2 : peq (penv_subst τv τc η1) η2 ->
  peq (penv_subst (funcomp (ren_vty id id) τv) (funcomp (ren_cty id id) τc) η1) η2.
Proof.
  intros [H1 H2]. split; intros n; unfold funcomp; cbn; [rewrite rinstId'_vty; apply H1 | rewrite rinstId'_cty; apply H2].
Qed.

Lemma peq_subst_upV τv τc η1 η2 P : peq (penv_subst τv τc η1) η2 ->
  peq (penv_subst (up_vty_vty τv) (up_vty_cty τc) (pconsV P η1)) (pconsV P η2).
Proof.
  intros [H1 H2]. split; intros [|n] a b; cbn; try reflexivity; unfold funcomp.
  - rewrite (shiftV_P (τv n) P η1 a b). apply H1.
  - rewrite (shiftV_PC (τc 0) P η1 a b). apply H2.
  - rewrite (shiftV_PC (τc (S n)) P η1 a b). apply H2.
Qed.

Lemma peq_subst_upC τv τc η1 η2 P : peq (penv_subst τv τc η1) η2 ->
  peq (penv_subst (up_cty_vty τv) (up_cty_cty τc) (pconsC P η1)) (pconsC P η2).
Proof.
  intros [H1 H2]. split; intros [|n] a b; cbn; try reflexivity; unfold funcomp.
  - rewrite (shiftC_P (τv 0) P η1 a b). apply H1.
  - rewrite (shiftC_P (τv (S n)) P η1 a b). apply H1.
  - rewrite (shiftC_PC (τc n) P η1 a b). apply H2.
Qed.

(* δ₂ i is the meaning of θ i, at its kind *)
Definition serel η γ δ (t : ltm) (p : {s : lsk & lsem s}) : Prop :=
  exists x, p = existT lsem (skof (sorts δ) t) x /\ resp _ (den η γ δ t (skof (sorts δ) t)) x.

Lemma serel_ren η1 η2 γ1 γ2 δ1 δ2 ξv ξc ξx ξl t p :
  peq (penv_ren ξv ξc η1) η2 -> (forall n, γ2 n = γ1 (ξx n)) -> (forall i, erel (δ1 (ξl i)) (δ2 i)) ->
  serel η2 γ2 δ2 t p -> serel η1 γ1 δ1 (ren_ltm ξv ξc ξx ξl t) p.
Proof.
  intros Hη Hγ Hδ (x & -> & Hx).
  assert (Ek : skof (sorts δ1) (ren_ltm ξv ξc ξx ξl t) = skof (sorts δ2) t).
  { rewrite skof_ren. apply skof_ext. intros i. unfold funcomp, sorts.
    destruct (Hδ i) as (k & a & b & E1 & E2 & _). rewrite E1, E2. reflexivity. }
  unfold serel. rewrite Ek. exists x. split; [reflexivity |].
  eapply resp_trans; [apply (den_ren t ξv ξc ξx ξl η1 η2 γ1 γ2 δ1 δ2 Hη Hγ Hδ) | exact Hx].
Qed.

Lemma den_subst e : forall τv τc σ θ η1 η2 γ1 γ2 δ1 δ2,
  peq (penv_subst τv τc η1) η2 -> (forall n, γ2 n = subst_uv γ1 (erv (σ n))) ->
  (forall i, serel η1 γ1 δ1 (θ i) (δ2 i)) -> Dwf δ1 ->
  forall s, resp s (den η1 γ1 δ1 (subst_ltm τv τc σ θ e) s) (den η2 γ2 δ2 e s).
Proof.
  induction e; intros τv τc σ θ η1 η2 γ1 γ2 δ1 δ2 Hη Hγ Hδ Hw s; cbn [subst_ltm den].
  - (* var *) destruct (Hδ n) as (x & E & Hx). rewrite E. cbn.
    eapply resp_trans; [apply den_kind, Hw | apply resp_cast, Hx].
  - (* λx:A *) destruct s; try exact (dflt_resp _). intros u.
    apply IHe; [apply peq_subst_id, Hη | | | exact Hw].
    + intros [|n]; [reflexivity |]. cbn. unfold funcomp. rewrite (proj1 erase_ren), renSubst_uv, Hγ.
      apply ext_uv. reflexivity.
    + intros i. unfold up_vl_ltm, funcomp. apply (serel_ren _ η1 _ γ1 _ δ1 id id shift id); try reflexivity;
        [exact (peq_refl η1) | apply Dwf_erel, Hw | apply Hδ].
  - (* e V *) rewrite (val_subst _ _ _ _ _ _ Hγ). exact (IHe _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ Hw (KArrV s) _).
  - (* λp:τ *) destruct s as [| s | t u]; try exact (dflt_resp _). rewrite sk_subst.
    destruct (lsk_eq_dec t (sk l)); [| intros; apply dflt_resp]. intros x y Hxy.
    apply IHe; [apply peq_subst_id, Hη | | | apply Dwf_dcons; [apply (resp_refl_l _ _ _ Hxy) | exact Hw]].
    + intros n. unfold up_ltm_vl, funcomp. rewrite Hγ, (proj1 erase_ren), rinstId'_uv. reflexivity.
    + intros [|i].
      * exists y. split; [reflexivity |]. cbn. rewrite cast_id. exact Hxy.
      * unfold up_ltm_ltm, funcomp. cbn.
        apply (serel_ren _ η1 _ γ1 _ δ1 id id id shift); try reflexivity; [exact (peq_refl η1) | | apply Hδ].
        intros j. exact (Dwf_erel _ Hw j).
  - (* e e' *)
    assert (Ek : skof (sorts δ1) (subst_ltm τv τc σ θ e2) = skof (sorts δ2) e2).
    { rewrite skof_subst. apply skof_ext. intros i. unfold sorts. destruct (Hδ i) as (x & -> & _). reflexivity. }
    rewrite Ek. apply (IHe1 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ Hw (KArrL _ s)).
    pose proof (IHe2 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ Hw (skof (sorts δ1) (subst_ltm τv τc σ θ e2))) as H.
    rewrite Ek in H. exact H.
  - (* = *) destruct s; try exact (dflt_resp _). cbn. rewrite !(val_subst _ _ _ _ _ _ Hγ). apply tPV_subst, Hη.
  - (* ⇒ *) destruct s; try exact (dflt_resp _). cbn.
    pose proof (IHe1 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ Hw KProp). pose proof (IHe2 _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ Hw KProp).
    cbn in *. tauto.
  - (* ∀x:A *) destruct s; try exact (dflt_resp _). cbn.
    assert (Hγ' : forall u n, scons u γ2 n = subst_uv (scons u γ1) (erv (up_vl_vl σ n))).
    { intros u [|n]; [reflexivity |]. cbn. unfold funcomp. rewrite (proj1 erase_ren), renSubst_uv, Hγ.
      apply ext_uv. reflexivity. }
    assert (Hδ' : forall u i, serel η1 (scons u γ1) δ1 (up_vl_ltm θ i) (δ2 i)).
    { intros u i. unfold up_vl_ltm, funcomp. apply (serel_ren _ η1 _ γ1 _ δ1 id id shift id); try reflexivity;
        [exact (peq_refl η1) | apply Dwf_erel, Hw | apply Hδ]. }
    split; intros H u Hu.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_id _ _ _ _ Hη) (Hγ' u) (Hδ' u) Hw KProp).
      apply H. apply (tPV_subst _ _ _ _ _ _ _ Hη), Hu.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_id _ _ _ _ Hη) (Hγ' u) (Hδ' u) Hw KProp).
      apply H. apply (tPV_subst _ _ _ _ _ _ _ Hη), Hu.
  - (* ∀p:τ *) destruct s; try exact (dflt_resp _). cbn.
    assert (Hγ' : forall n, γ2 n = subst_uv γ1 (erv (up_ltm_vl σ n))).
    { intros n. unfold up_ltm_vl, funcomp. rewrite Hγ, (proj1 erase_ren), rinstId'_uv. reflexivity. }
    assert (Hδ' : forall t x, resp t x x -> forall i, serel η1 γ1 (dcons t x δ1) (up_ltm_ltm θ i) (dcons t x δ2 i)).
    { intros t x Hx [|i].
      - exists x. split; [reflexivity |]. cbn. rewrite cast_id. exact Hx.
      - unfold up_ltm_ltm, funcomp. cbn.
        apply (serel_ren _ η1 _ γ1 _ δ1 id id id shift); try reflexivity; [exact (peq_refl η1) | | apply Hδ].
        intros j. exact (Dwf_erel _ Hw j). }
    split; intros H t x Ht Hx Hl.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_id _ _ _ _ Hη) Hγ' (Hδ' t x Hx) (Dwf_dcons _ _ _ Hx Hw) KProp).
      apply H; [rewrite sk_subst; exact Ht | exact Hx | apply (lperS_subst _ _ _ _ _ _ _ _ Hη), Hl].
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_id _ _ _ _ Hη) Hγ' (Hδ' t x Hx) (Dwf_dcons _ _ _ Hx Hw) KProp).
      apply H; [rewrite <- (sk_subst _ τv τc); exact Ht | exact Hx | apply (lperS_subst _ _ _ _ _ _ _ _ Hη), Hl].
  - (* ∀X *) destruct s; try exact (dflt_resp _). cbn.
    assert (Hγ' : forall n, γ2 n = subst_uv γ1 (erv (up_vty_vl σ n))).
    { intros n. unfold up_vty_vl, funcomp. rewrite Hγ, (proj1 erase_ren), rinstId'_uv. reflexivity. }
    assert (Hδ' : forall P i, serel (pconsV P η1) γ1 δ1 (up_vty_ltm θ i) (δ2 i)).
    { intros P i. unfold up_vty_ltm, funcomp. apply (serel_ren _ η1 _ γ1 _ δ1 shift id id id); try reflexivity;
        [exact (peq_refl η1) | apply Dwf_erel, Hw | apply Hδ]. }
    split; intros H P.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_upV _ _ _ _ P Hη) Hγ' (Hδ' P) Hw KProp), H.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_upV _ _ _ _ P Hη) Hγ' (Hδ' P) Hw KProp), H.
  - (* ∀X̲ *) destruct s; try exact (dflt_resp _). cbn.
    assert (Hγ' : forall n, γ2 n = subst_uv γ1 (erv (up_cty_vl σ n))).
    { intros n. unfold up_cty_vl, funcomp. rewrite Hγ, (proj1 erase_ren), rinstId'_uv. reflexivity. }
    assert (Hδ' : forall P i, serel (pconsC P η1) γ1 δ1 (up_cty_ltm θ i) (δ2 i)).
    { intros P i. unfold up_cty_ltm, funcomp. apply (serel_ren _ η1 _ γ1 _ δ1 id shift id id); try reflexivity;
        [exact (peq_refl η1) | apply Dwf_erel, Hw | apply Hδ]. }
    split; intros H P.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_upC _ _ _ _ P Hη) Hγ' (Hδ' P) Hw KProp), H.
    + apply (IHe _ _ _ _ _ _ _ _ _ _ (peq_subst_upC _ _ _ _ P Hη) Hγ' (Hδ' P) Hw KProp), H.
  - (* Adm *) destruct s; try exact (dflt_resp _). cbn.
    pose proof (IHe _ _ _ _ _ _ _ _ _ _ Hη Hγ Hδ Hw (KArrV (KArrV KProp))) as HR. cbn in HR.
    apply closedR_iff; [intros c1 d1; apply tPC_subst, Hη | intros c1 d1; apply tPC_subst, Hη |].
    apply restrict_iff; [intros c1 d1; apply tPC_subst, Hη | intros c1 d1; apply tPC_subst, Hη | intros c1 d1; apply HR].
Qed.

(* ---------- Well-formed terms respect the PERs ---------- *)

Definition GrelP η (Γ : list vty) (γ γ' : nat -> uv) : Prop :=
  forall x A, nth_error Γ x = Some A -> tPV (semV A) η (γ x) (γ' x).

Definition DrelP η (Δ : list lty) (δ δ' : senv) : Prop :=
  forall i τ, nth_error Δ i = Some τ ->
    exists x y, δ i = existT lsem (sk τ) x /\ δ' i = existT lsem (sk τ) y /\ lperS τ η (sk τ) x y.

Lemma GrelP_Grel η Γ γ γ' : GrelP η Γ γ γ' -> Grel (diag η) Γ γ γ'.
Proof.
  intros H x A E. pose proof (H x A E) as Hx. cbn.
  split; [apply (tRV_id (semV A)), Hx | split; [exact (vdom_l _ _ _ Hx) | exact (vdom_r _ _ _ Hx)]].
Qed.

Lemma fund_val Γ V A η γ γ' : Γ ⊢PLv V : A -> GrelP η Γ γ γ' ->
  tPV (semV A) η (subst_uv γ (erv V)) (subst_uv γ' (erv V)).
Proof. intros HV HG. apply (tRV_id (semV A)). exact (proj1 fundamental _ _ _ _ HV _ _ _ (wf_diag η) (GrelP_Grel _ _ _ _ HG)). Qed.

Lemma fund_comp Γ M B η γ γ' : Γ ⊢PLc M : B -> GrelP η Γ γ γ' ->
  tPC (semC B) η (subst_uc γ (erc M)) (subst_uc γ' (erc M)).
Proof. intros HM HG. apply (tRC_id (semC B)). exact (proj2 fundamental _ _ _ _ HM _ _ _ (wf_diag η) (GrelP_Grel _ _ _ _ HG)). Qed.

Lemma per_iffV (P : VPER) a a' b b' : P a a' -> P b b' -> (P a b <-> P a' b').
Proof.
  intros H1 H2. split; intros H.
  - exact (vper_trans P _ _ _ (vper_trans P _ _ _ (vper_sym P _ _ H1) H) H2).
  - exact (vper_trans P _ _ _ (vper_trans P _ _ _ H1 H) (vper_sym P _ _ H2)).
Qed.

Lemma thunk_dom B η c : tPC (semC B) η c c -> tPV (semV (TU B)) η (UThunk c) (UThunk c).
Proof. intros H. exists c, c. auto. Qed.

Lemma skof_typed Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ ->
  forall ks, (forall i τ', nth_error Δ i = Some τ' -> ks i = sk τ') -> skof ks e = sk τ.
Proof.
  induction 1; intros ks Hk; cbn; try reflexivity.
  - apply Hk, H.
  - rewrite IHltyped; auto.
  - rewrite (IHltyped ks Hk). reflexivity.
  - rewrite IHltyped; [reflexivity |]. intros [|i] τ' E; cbn in E; [injection E as <-; reflexivity | apply Hk, E].
  - rewrite (IHltyped1 ks Hk). reflexivity.
Qed.

Lemma DrelP_sorts η Δ δ δ' : DrelP η Δ δ δ' ->
  (forall i τ, nth_error Δ i = Some τ -> sorts δ i = sk τ) /\ (forall i τ, nth_error Δ i = Some τ -> sorts δ' i = sk τ).
Proof. intros H. split; intros i τ E; destruct (H i τ E) as (x & y & E1 & E2 & _); unfold sorts; rewrite ?E1, ?E2; reflexivity. Qed.

Lemma GrelP_cons η Γ γ γ' A v w : GrelP η Γ γ γ' -> tPV (semV A) η v w -> GrelP η (A :: Γ) (scons v γ) (scons w γ').
Proof. intros H Hv [|x] B E; cbn in E; [injection E as <-; exact Hv | apply H, E]. Qed.

Lemma DrelP_cons η Δ δ δ' τ x y : DrelP η Δ δ δ' -> lperS τ η (sk τ) x y ->
  DrelP η (τ :: Δ) (dcons (sk τ) x δ) (dcons (sk τ) y δ').
Proof. intros H Hx [|i] σ E; cbn in E; [injection E as <-; exists x, y; auto | apply H, E]. Qed.

Lemma GrelP_shiftV η Γ γ γ' P : GrelP η Γ γ γ' -> GrelP (pconsV P η) (shiftV Γ) γ γ'.
Proof.
  intros H x A' E. unfold shiftV in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  apply (shiftV_P A P η), H, EA.
Qed.
Lemma GrelP_shiftC η Γ γ γ' P : GrelP η Γ γ γ' -> GrelP (pconsC P η) (shiftC Γ) γ γ'.
Proof.
  intros H x A' E. unfold shiftC in E. rewrite nth_error_map in E.
  destruct (nth_error Γ x) as [A|] eqn:EA; [| discriminate]. injection E as <-.
  apply (shiftC_P A P η), H, EA.
Qed.

Lemma DrelP_shiftV η Δ δ δ' P : DrelP η Δ δ δ' -> DrelP (pconsV P η) (shiftLV Δ) δ δ'.
Proof.
  intros H i τ' E. unfold shiftLV in E. rewrite nth_error_map in E.
  destruct (nth_error Δ i) as [τ|] eqn:Eτ; [| discriminate]. injection E as <-.
  destruct (H i τ Eτ) as (x & y & E1 & E2 & Hxy). rewrite sk_ren. exists x, y. split; [exact E1 | split; [exact E2 |]].
  apply (lperS_ren _ _ _ _ η); [exact (peq_refl η) | exact Hxy].
Qed.
Lemma DrelP_shiftC η Δ δ δ' P : DrelP η Δ δ δ' -> DrelP (pconsC P η) (shiftLC Δ) δ δ'.
Proof.
  intros H i τ' E. unfold shiftLC in E. rewrite nth_error_map in E.
  destruct (nth_error Δ i) as [τ|] eqn:Eτ; [| discriminate]. injection E as <-.
  destruct (H i τ Eτ) as (x & y & E1 & E2 & Hxy). rewrite sk_ren. exists x, y. split; [exact E1 | split; [exact E2 |]].
  apply (lperS_ren _ _ _ _ η); [exact (peq_refl η) | exact Hxy].
Qed.

Theorem den_lper Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ ->
  forall η γ γ' δ δ', GrelP η Γ γ γ' -> DrelP η Δ δ δ' ->
  lperS τ η (sk τ) (den η γ δ e (sk τ)) (den η γ' δ' e (sk τ)).
Proof.
  induction 1; intros η γ γ' δ δ' HG HD; cbn [den sk].
  - (* var *) destruct (HD i τ H) as (x & y & E1 & E2 & Hxy). rewrite E1, E2. cbn. rewrite !cast_id. exact Hxy.
  - (* λx:A *) cbn. intros v w Hvw. apply IHltyped; [apply GrelP_cons | ]; assumption.
  - (* e V *) apply (IHltyped _ _ _ _ _ HG HD). apply (fund_val _ _ _ _ _ _ H0 HG).
  - (* λp:τ *) destruct (lsk_eq_dec (sk τ) (sk τ)) as [E | N]; [| contradiction]. cbn.
    intros x y Hxy. apply IHltyped; [exact HG | apply DrelP_cons; assumption].
  - (* e e' *) destruct (DrelP_sorts _ _ _ _ HD) as [S1 S2].
    rewrite (skof_typed _ _ _ _ H0 _ S1), (skof_typed _ _ _ _ H0 _ S2).
    apply (IHltyped1 _ _ _ _ _ HG HD). apply (IHltyped2 _ _ _ _ _ HG HD).
  - (* = *) cbn. apply per_iffV; [exact (fund_val _ _ _ _ _ _ H HG) | exact (fund_val _ _ _ _ _ _ H0 HG)].
  - (* ⇒ *) cbn. pose proof (IHltyped1 _ _ _ _ _ HG HD). pose proof (IHltyped2 _ _ _ _ _ HG HD). cbn in *. tauto.
  - (* ∀x:A *) cbn. split; intros Hφ v Hv; apply (IHltyped _ _ _ _ _ (GrelP_cons _ _ _ _ _ _ _ HG Hv) HD); apply Hφ, Hv.
  - (* ∀p:τ *) cbn. split; intros Hφ t x Ht Hx Hl; subst t;
      apply (IHltyped _ _ _ _ _ HG (DrelP_cons _ _ _ _ _ _ _ HD Hl)); apply Hφ; auto.
  - (* ∀X *) cbn. split; intros Hφ P;
      apply (IHltyped _ _ _ _ _ (GrelP_shiftV _ _ _ _ P HG) (DrelP_shiftV _ _ _ _ P HD)); apply Hφ.
  - (* ∀X̲ *) cbn. split; intros Hφ P;
      apply (IHltyped _ _ _ _ _ (GrelP_shiftC _ _ _ _ P HG) (DrelP_shiftC _ _ _ _ P HD)); apply Hφ.
  - (* Adm *) cbn. pose proof (IHltyped _ _ _ _ _ HG HD) as HR. cbn in HR.
    apply closedR_iff; [intros ? ?; reflexivity | intros ? ?; reflexivity |].
    intros c d. unfold restrict. split; intros (Hc & Hd & Hr); (split; [exact Hc | split; [exact Hd |]]);
      [apply (HR _ _ (thunk_dom _ _ _ Hc) _ _ (thunk_dom _ _ _ Hd)) | apply (HR _ _ (thunk_dom _ _ _ Hc) _ _ (thunk_dom _ _ _ Hd))];
      exact Hr.
Qed.

(* ---------- The encoded connectives ---------- *)

Lemma holds_lift η γ δ t x φ : Dwf δ -> (holds η γ (dcons t x δ) (lift_ltm φ) <-> holds η γ δ φ).
Proof.
  intros Hw. unfold holds, lift_ltm.
  exact (den_ren φ id id id shift η η γ γ (dcons t x δ) δ (peq_refl η) (fun _ => eq_refl) (Dwf_erel _ Hw) KProp).
Qed.

Lemma holds_lift_v η γ u δ t x φ : Dwf δ -> (holds η (scons u γ) (dcons t x δ) (lift_ltm φ) <-> holds η (scons u γ) δ φ).
Proof. apply holds_lift. Qed.

Ltac kprop_intro := intros t x Ht Hx Hl; subst t; cbn [cast] in *; rewrite ?cast_id in *.

Lemma holds_PAnd η γ δ φ ψ : Dwf δ -> (holds η γ δ (PAnd φ ψ) <-> holds η γ δ φ /\ holds η γ δ ψ).
Proof.
  intros Hw. unfold PAnd, holds. cbn [den]. split.
  - intros H. split.
    + pose proof (H KProp (holds η γ δ φ) eq_refl ltac:(cbn; tauto) ltac:(cbn; tauto)) as H1.
      cbn [den dcons scons projT1 projT2] in H1. repeat rewrite cast_id in H1. apply H1. intros H2 _. apply (holds_lift _ _ _ _ _ _ Hw) in H2. exact H2.
    + pose proof (H KProp (holds η γ δ ψ) eq_refl ltac:(cbn; tauto) ltac:(cbn; tauto)) as H1.
      cbn [den dcons scons projT1 projT2] in H1. repeat rewrite cast_id in H1. apply H1. intros _ H2. apply (holds_lift _ _ _ _ _ _ Hw) in H2. exact H2.
  - intros [H1 H2] t x Ht Hx Hl. subst t. cbn [den dcons scons projT1 projT2]. repeat rewrite cast_id. intros H. apply H.
    + apply (holds_lift _ _ _ _ _ _ Hw), H1.
    + apply (holds_lift _ _ _ _ _ _ Hw), H2.
Qed.

Lemma holds_PIff η γ δ φ ψ : Dwf δ -> (holds η γ δ (PIff φ ψ) <-> (holds η γ δ φ <-> holds η γ δ ψ)).
Proof. intros Hw. unfold PIff. rewrite (holds_PAnd _ _ _ _ _ Hw). unfold holds. cbn [den]. tauto. Qed.

Lemma holds_PFalse η γ δ : ~ holds η γ δ PFalse.
Proof. unfold holds, PFalse. cbn [den]. intros H. pose proof (H KProp False eq_refl ltac:(cbn; tauto) ltac:(cbn; tauto)) as H1. cbn [den dcons scons projT1 projT2] in H1. repeat rewrite cast_id in H1. exact H1. Qed.

Lemma holds_PExV η γ δ A φ : Dwf δ ->
  (holds η γ δ (PExV A φ) <-> exists v, tPV (semV A) η v v /\ holds η (scons v γ) δ φ).
Proof.
  intros Hw. unfold PExV, holds. cbn [den]. split.
  - intros H. pose proof (H KProp (exists v, tPV (semV A) η v v /\ holds η (scons v γ) δ φ) eq_refl
                            ltac:(cbn; tauto) ltac:(cbn; tauto)) as H1.
    cbn [den dcons scons projT1 projT2] in H1. repeat rewrite cast_id in H1. apply H1. intros v Hv H2.
    exists v. split; [exact Hv | exact (proj1 (holds_lift η (scons v γ) δ _ _ φ Hw) H2)].
  - intros (v & Hv & H1) t x Ht Hx Hl. subst t. cbn [den dcons scons projT1 projT2]. repeat rewrite cast_id. intros H.
    apply (H v Hv). exact (proj2 (holds_lift η (scons v γ) δ _ _ φ Hw) H1).
Qed.

(* ---------- Model relations matter only on the domains ---------- *)

Definition ragree (ρ1 ρ2 : renv) : Prop :=
  peq (eL ρ1) (eL ρ2) /\ peq (eR ρ1) (eR ρ2) /\
  (forall n v w, pV (eL ρ1) n v v -> pV (eR ρ1) n w w -> (rV ρ1 n v w <-> rV ρ2 n v w)) /\
  (forall n c d, pC (eL ρ1) n c c -> pC (eR ρ1) n d d -> (rC ρ1 n c d <-> rC ρ2 n c d)).

Lemma ragree_V ρ1 ρ2 P Q R : ragree ρ1 ρ2 -> ragree (rconsV P Q R ρ1) (rconsV P Q R ρ2).
Proof.
  intros ([L1 L2] & [R1 R2] & HV & HC). split; [| split; [| split]].
  - split; [intros [|n]; cbn; [intros ? ?; reflexivity | apply L1] | intros n; apply L2].
  - split; [intros [|n]; cbn; [intros ? ?; reflexivity | apply R1] | intros n; apply R2].
  - intros [|n] v w Hv Hw; cbn; [reflexivity | apply HV; assumption].
  - intros n c d Hc Hd. apply HC; assumption.
Qed.

Lemma ragree_C ρ1 ρ2 P Q R : ragree ρ1 ρ2 -> ragree (rconsC P Q R ρ1) (rconsC P Q R ρ2).
Proof.
  intros ([L1 L2] & [R1 R2] & HV & HC). split; [| split; [| split]].
  - split; [intros n; apply L1 | intros [|n]; cbn; [intros ? ?; reflexivity | apply L2]].
  - split; [intros n; apply R1 | intros [|n]; cbn; [intros ? ?; reflexivity | apply R2]].
  - intros n v w Hv Hw. apply HV; assumption.
  - intros [|n] c d Hc Hd; cbn; [reflexivity | apply HC; assumption].
Qed.

Lemma allV_dom F η P c d : allVC F η c d -> tPC F (pconsV P η) c c.
Proof.
  intros H. pose proof (cdom_l _ _ _ H P P P (vsat_per P)) as H1.
  apply (tRC_ext F _ _ (rconsV_diag P η)), (tRC_id F) in H1. exact H1.
Qed.
Lemma allC_dom F η P c d : allCC F η c d -> tPC F (pconsC P η) c c.
Proof.
  intros H. pose proof (cdom_l _ _ _ H P P P (csat_per P) (closedR_per P)) as H1.
  apply (tRC_ext F _ _ (rconsC_diag P η)), (tRC_id F) in H1. exact H1.
Qed.

Lemma dom_irr :
  (forall A ρ1 ρ2 v w, ragree ρ1 ρ2 -> tPV (semV A) (eL ρ1) v v -> tPV (semV A) (eR ρ1) w w ->
     (tRV (semV A) ρ1 v w <-> tRV (semV A) ρ2 v w)) /\
  (forall B ρ1 ρ2 c d, ragree ρ1 ρ2 -> tPC (semC B) (eL ρ1) c c -> tPC (semC B) (eR ρ1) d d ->
     (tRC (semC B) ρ1 c d <-> tRC (semC B) ρ2 c d)).
Proof.
  apply vty_cty_ind; intros; cbn in *; try reflexivity.
  - destruct H as (_ & _ & HV & _). apply HV; assumption.
  - (* × *) destruct H2 as (a1 & a2 & b1 & b2 & -> & E1 & Ha1 & Ha2). injection E1 as <- <-.
    destruct H3 as (c1 & c2 & d1 & d2 & -> & E2 & Hc1 & Hc2). injection E2 as <- <-.
    split; intros (x1 & x2 & y1 & y2 & E3 & E4 & H4 & H5); injection E3 as <- <-; injection E4 as <- <-;
      exists a1, a2, c1, c2; (split; [reflexivity | split; [reflexivity | split]]);
      [apply (H _ _ _ _ H1 Ha1 Hc1) | apply (H0 _ _ _ _ H1 Ha2 Hc2) | apply (H _ _ _ _ H1 Ha1 Hc1) | apply (H0 _ _ _ _ H1 Ha2 Hc2)];
      assumption.
  - (* U *) destruct H1 as (a & b & -> & E1 & Ha). injection E1 as <-.
    destruct H2 as (c1 & d1 & -> & E2 & Hc). injection E2 as <-.
    split; intros (x & y & E3 & E4 & H3); injection E3 as <-; injection E4 as <-;
      exists a, c1; repeat split; [apply (H _ _ _ _ H0) | apply (H _ _ _ _ H0)]; try eassumption;
      first [exact (cdom_l _ _ _ Ha) | exact (cdom_l _ _ _ Hc)].
  - destruct H as (_ & _ & _ & HC). apply HC; assumption.
  - (* → *) pose proof H1 as ([L1 L2] & [R1 R2] & _).
    unfold arrR. split; intros Hcd u w Hu Hw Hr.
    + apply (H0 _ _ _ _ H1); [apply H2; apply (tPV_ext _ _ _ (conj L1 L2)); exact Hu | apply H3; apply (tPV_ext _ _ _ (conj R1 R2)); exact Hw |].
      apply Hcd; [apply (tPV_ext _ _ _ (conj L1 L2)); exact Hu | apply (tPV_ext _ _ _ (conj R1 R2)); exact Hw |].
      apply (H _ _ _ _ H1); [apply (tPV_ext _ _ _ (conj L1 L2)); exact Hu | apply (tPV_ext _ _ _ (conj R1 R2)); exact Hw | exact Hr].
    + apply (H0 _ _ _ _ H1); [apply H2; exact Hu | apply H3; exact Hw |].
      apply Hcd; [apply (tPV_ext _ _ _ (conj L1 L2)); exact Hu | apply (tPV_ext _ _ _ (conj R1 R2)); exact Hw |].
      apply (H _ _ _ _ H1); [exact Hu | exact Hw | exact Hr].
  - (* ∀X *) split; intros Hcd P Q R HR; apply (H _ _ _ _ (ragree_V _ _ P Q R H0));
      first [exact (allV_dom _ _ P _ _ H1) | exact (allV_dom _ _ Q _ _ H2) | apply Hcd, HR].
  - (* ∀X̲ *) split; intros Hcd P Q R HR HC; apply (H _ _ _ _ (ragree_C _ _ P Q R H0));
      first [exact (allC_dom _ _ P _ _ H1) | exact (allC_dom _ _ Q _ _ H2) | apply Hcd; assumption].
Qed.

(* ---------- The model environment of a syntactic relational environment ---------- *)

Abbreviation K2 := (KArrV (KArrV KProp)).

Definition restrictV (P Q S : vrel) : vrel := fun v w => P v v /\ Q w w /\ S v w.

(* each type variable: its two sides at η, and its relation, restricted to the domains *)
Definition srenv η γ δ (ρ : PLLogic.renv) : renv :=
  REnv (penv_subst (vL ρ) (cL ρ) η) (penv_subst (vR ρ) (cR ρ) η)
    (fun X => restrictV (tPV (semV (vL ρ X)) η) (tPV (semV (vR ρ X)) η) (den η γ δ (vRel ρ X) K2))
    (fun X => restrict (tPC (semC (cL ρ X)) η) (tPC (semC (cR ρ X)) η)
                (fun c d => den η γ δ (cRel ρ X) K2 (UThunk c) (UThunk d))).

Lemma vsat_iff (P P' Q Q' : VPER) R R' :
  vrel_iff P P' -> vrel_iff Q Q' -> vrel_iff R R' -> vsat P Q R -> vsat P' Q' R'.
Proof.
  intros E1 E2 E3 [H1 H2]. split.
  - intros v v' w Hp Hr. apply E3. apply (H1 v v' w); [apply E1, Hp | apply E3, Hr].
  - intros v w w' Hr Hq. apply E3. apply (H2 v w w'); [apply E3, Hr | apply E2, Hq].
Qed.

Lemma csat_iff (P P' Q Q' : CPER) R R' :
  crel_iff P P' -> crel_iff Q Q' -> crel_iff R R' -> csat P Q R -> csat P' Q' R'.
Proof.
  intros E1 E2 E3 [H1 H2]. split.
  - intros v v' w Hp Hr. apply E3. apply (H1 v v' w); [apply E1, Hp | apply E3, Hr].
  - intros v w w' Hr Hq. apply E3. apply (H2 v w w'); [apply E3, Hr | apply E2, Hq].
Qed.

Lemma wf_req ρ σ : req ρ σ -> wf ρ -> wf σ.
Proof.
  intros ([L1 L2] & [R1 R2] & E1 & E2) [H1 H2]. split.
  - intros n. exact (vsat_iff _ _ _ _ _ _ (L1 n) (R1 n) (E1 n) (H1 n)).
  - intros n. destruct (H2 n) as [Hs Hc]. split; [exact (csat_iff _ _ _ _ _ _ (L2 n) (R2 n) (E2 n) Hs) |].
    apply (closedR_iff _ _ _ _ _ _ (L2 n) (R2 n) (E2 n)), Hc.
Qed.

Lemma rc_reduce B ρ M N M' N' :
  wf ρ -> M ⤳* N -> M' ⤳* N' -> tPC (semC B) (eL ρ) N N -> tPC (semC B) (eR ρ) N' N' ->
  tRC (semC B) ρ M M' -> tRC (semC B) ρ N N'.
Proof.
  intros Hρ H H' HN HN' HM. apply (tRC_closed _ ρ Hρ); [exact HN | exact HN' |].
  intros k k' Hk O HO. pose proof (obsEq_steps k _ _ H O HO). pose proof (obsEq_steps k' _ _ H' O HO).
  pose proof (TTr_incl _ _ _ _ _ HM k k' Hk O HO). tauto.
Qed.

Lemma restrictV_iff (P P' Q Q' S S' : vrel) :
  vrel_iff P P' -> vrel_iff Q Q' -> vrel_iff S S' -> vrel_iff (restrictV P Q S) (restrictV P' Q' S').
Proof. intros E1 E2 E3 v w. unfold restrictV. rewrite (E1 v v), (E2 w w), (E3 v w). reflexivity. Qed.

Lemma srenv_envV η γ γ' δ k ρ : Dwf δ -> (forall n, γ' (k + n) = γ n) ->
  req (srenv η γ' δ (envV k ρ)) (srenv η γ δ ρ).
Proof.
  intros Hw Hγ.
  assert (HR : forall e, resp K2 (den η γ' δ (lift_vln k e) K2) (den η γ δ e K2)).
  { intros e. exact (den_ren e id id (fun m => k + m) id η η γ' γ δ δ (peq_refl η)
                       (fun m => eq_sym (Hγ m)) (Dwf_erel _ Hw) K2). }
  split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]].
  - intros n. apply restrictV_iff; [intros ? ?; reflexivity | intros ? ?; reflexivity | intros a b; apply (HR _ a b)].
  - intros n. apply restrict_iff; [intros ? ?; reflexivity | intros ? ?; reflexivity | intros a b; apply (HR _ _ _)].
Qed.

Lemma srenv_extV η γ δ ρ (P Q : VPER) (x : lsem K2) : Dwf δ ->
  req (srenv (pconsV Q (pconsV P η)) γ (dcons K2 x δ) (extV ρ)) (rconsV P Q (restrictV P Q x) (srenv η γ δ ρ)).
Proof.
  intros Hw.
  assert (HR : forall e, resp K2 (den (pconsV Q (pconsV P η)) γ (dcons K2 x δ) (ren_ltm sh2 id id shift e) K2) (den η γ δ e K2)).
  { intros e. exact (den_ren e sh2 id id shift (pconsV Q (pconsV P η)) η γ γ (dcons K2 x δ) δ (peq_refl η) (fun m => eq_refl) (Dwf_erel _ Hw) K2). }
  split; [| split; [| split]].
  - split; [intros [|n] a b; cbn; [reflexivity | apply tPV_ren; exact (peq_refl η)] |
            intros n a b; cbn; apply tPC_ren; exact (peq_refl η)].
  - split; [intros [|n] a b; cbn; [reflexivity | apply tPV_ren; exact (peq_refl η)] |
            intros n a b; cbn; apply tPC_ren; exact (peq_refl η)].
  - intros [|n] a b.
    + cbn. tauto.
    + cbn [srenv rV rconsV extV scons]. apply restrictV_iff;
        [intros ? ?; apply tPV_ren; exact (peq_refl η) | intros ? ?; apply tPV_ren; exact (peq_refl η) | intros c d; apply (HR _ c d)].
  - intros n. cbn [srenv rC rconsV extV]. apply restrict_iff;
      [intros ? ?; apply tPC_ren; exact (peq_refl η) | intros ? ?; apply tPC_ren; exact (peq_refl η) | intros c d; apply (HR _ _ _)].
Qed.

Lemma srenv_extC η γ δ ρ (P Q : CPER) (x : lsem K2) : Dwf δ ->
  req (srenv (pconsC Q (pconsC P η)) γ (dcons K2 x δ) (extC ρ))
      (rconsC P Q (restrict P Q (fun c d => x (UThunk c) (UThunk d))) (srenv η γ δ ρ)).
Proof.
  intros Hw.
  assert (HR : forall e, resp K2 (den (pconsC Q (pconsC P η)) γ (dcons K2 x δ) (ren_ltm id sh2 id shift e) K2) (den η γ δ e K2)).
  { intros e. exact (den_ren e id sh2 id shift (pconsC Q (pconsC P η)) η γ γ (dcons K2 x δ) δ (peq_refl η) (fun m => eq_refl) (Dwf_erel _ Hw) K2). }
  split; [| split; [| split]].
  - split; [intros n a b; cbn; apply tPV_ren; exact (peq_refl η) |
            intros [|n] a b; cbn; [reflexivity | apply tPC_ren; exact (peq_refl η)]].
  - split; [intros n a b; cbn; apply tPV_ren; exact (peq_refl η) |
            intros [|n] a b; cbn; [reflexivity | apply tPC_ren; exact (peq_refl η)]].
  - intros n. cbn [srenv rV rconsC extC]. apply restrictV_iff;
      [intros ? ?; apply tPV_ren; exact (peq_refl η) | intros ? ?; apply tPV_ren; exact (peq_refl η) | intros c d; apply (HR _ c d)].
  - intros [|n] a b.
    + cbn. tauto.
    + cbn [srenv rC rconsC extC scons]. apply restrict_iff;
        [intros ? ?; apply tPC_ren; exact (peq_refl η) | intros ? ?; apply tPC_ren; exact (peq_refl η) | intros c d; apply (HR _ _ _)].
Qed.

Lemma srenv_eqEnv η γ δ : req (srenv η γ δ eqEnv) (diag η).
Proof.
  split; [split; intros n a b; reflexivity | split; [split; intros n a b; reflexivity | split]].
  - intros n a b. cbn. unfold restrictV. split; [tauto |].
    intros H. exact (conj (vdom_l _ _ _ H) (conj (vdom_r _ _ _ H) H)).
  - intros n a b. cbn. unfold restrict. split.
    + intros (_ & _ & c1 & d1 & E1 & E2 & H). injection E1 as <-. injection E2 as <-. exact H.
    + intros H. split; [exact (cdom_l _ _ _ H) | split; [exact (cdom_r _ _ _ H) |]]. exists a, b. auto.
Qed.

(* ---------- Restricted relations ---------- *)

Lemma restrictV_vsat (P Q : VPER) (x : vrel) :
  (forall v v' w w', P v v' -> Q w w' -> (x v w <-> x v' w')) -> vsat P Q (restrictV P Q x).
Proof.
  intros H. split.
  - intros v v' w Hp (H1 & H2 & H3). split; [exact (vdom_l _ _ _ Hp) | split; [exact H2 |]].
    apply (H v v' w w Hp H2), H3.
  - intros v w w' (H1 & H2 & H3) Hq. split; [exact H1 | split; [exact (vdom_r _ _ _ Hq) |]].
    apply (H v v w w' H1 (vper_sym _ _ _ Hq)), H3.
Qed.

Lemma restrict_csat (P Q : CPER) (x : crel) :
  (forall c c' d d', P c c' -> Q d d' -> (x c d <-> x c' d')) -> csat P Q (restrict P Q x).
Proof.
  intros H. split.
  - intros c c' d Hp (H1 & H2 & H3). split; [exact (cdom_l _ _ _ Hp) | split; [exact H2 |]].
    apply (H c c' d d Hp H2), H3.
  - intros c d d' (H1 & H2 & H3) Hq. split; [exact H1 | split; [exact (cdom_r _ _ _ Hq) |]].
    apply (H c c d d' H1 (cper_sym _ _ _ Hq)), H3.
Qed.

Lemma restrictV_resp (P Q : VPER) R : vsat P Q R ->
  forall v v' w w', P v v' -> Q w w' -> (restrictV P Q R v w <-> restrictV P Q R v' w').
Proof.
  intros [Hl Hr] v v' w w' Hp Hq. unfold restrictV. split; intros (H1 & H2 & H3).
  - split; [exact (vdom_r _ _ _ Hp) | split; [exact (vdom_r _ _ _ Hq) |]].
    apply (Hr _ _ w); [| exact Hq]. apply (Hl _ v); [apply vper_sym, Hp | exact H3].
  - split; [exact (vdom_l _ _ _ Hp) | split; [exact (vdom_l _ _ _ Hq) |]].
    apply (Hr _ _ w'); [| apply vper_sym, Hq]. apply (Hl _ v'); [exact Hp | exact H3].
Qed.

Lemma restrict_resp (P Q : CPER) R : csat P Q R ->
  forall c c' d d', P c c' -> Q d d' -> (restrict P Q R c d <-> restrict P Q R c' d').
Proof.
  intros [Hl Hr] c c' d d' Hp Hq. unfold restrict. split; intros (H1 & H2 & H3).
  - split; [exact (cdom_r _ _ _ Hp) | split; [exact (cdom_r _ _ _ Hq) |]].
    apply (Hr _ _ d); [| exact Hq]. apply (Hl _ c); [apply cper_sym, Hp | exact H3].
  - split; [exact (cdom_l _ _ _ Hp) | split; [exact (cdom_l _ _ _ Hq) |]].
    apply (Hr _ _ d'); [| apply cper_sym, Hq]. apply (Hl _ c'); [exact Hp | exact H3].
Qed.

Lemma restrict_closed (P Q R : crel) : closedR P Q R -> closedR P Q (restrict P Q R).
Proof.
  intros H c d Hc Hd HT. split; [exact Hc | split; [exact Hd |]]. apply H; [exact Hc | exact Hd |].
  revert HT. apply TTr_mono. intros a b (_ & _ & Hab). exact Hab.
Qed.

Lemma ragree_restrictV σ (P Q : VPER) R : ragree (rconsV P Q (restrictV P Q R) σ) (rconsV P Q R σ).
Proof.
  split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]].
  - intros [|n] v w Hv Hw; cbn; [unfold restrictV; tauto | reflexivity].
  - intros n c d _ _. reflexivity.
Qed.

Lemma ragree_restrict σ (P Q : CPER) R : ragree (rconsC P Q (restrict P Q R) σ) (rconsC P Q R σ).
Proof.
  split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]].
  - intros n v w _ _. reflexivity.
  - intros [|n] c d Hc Hd; cbn; [unfold restrict; tauto | reflexivity].
Qed.

Lemma force_step c : UForce (UThunk c) ⤳* c.
Proof. apply ustep1. constructor. Qed.

Lemma app_force_step c v : UApp (UForce (UThunk c)) v ⤳* UApp c v.
Proof. apply ustep1. constructor. constructor. Qed.

(* ---------- The relational interpretation agrees with the model ---------- *)

Definition AgV (A : vty) : Prop :=
  forall ρ η γ δ v w, Dwf δ -> wf (srenv η γ δ ρ) ->
    tPV (semV A) (eL (srenv η γ δ ρ)) v v -> tPV (semV A) (eR (srenv η γ δ ρ)) w w ->
    (den η γ δ (relV A ρ) K2 v w <-> tRV (semV A) (srenv η γ δ ρ) v w).

Definition AgC (B : cty) : Prop :=
  forall ρ η γ δ c d, Dwf δ -> wf (srenv η γ δ ρ) ->
    tPC (semC B) (eL (srenv η γ δ ρ)) c c -> tPC (semC B) (eR (srenv η γ δ ρ)) d d ->
    (den η γ δ (relC B ρ) K2 (UThunk c) (UThunk d) <-> tRC (semC B) (srenv η γ δ ρ) c d).

Lemma ag_var n : AgV (var_vty n).
Proof. intros ρ η γ δ v w _ _ Hv Hw. cbn in *. unfold restrictV. tauto. Qed.

Lemma ag_bool : AgV TBool.
Proof. intros ρ η γ δ v w _ _ _ _. cbn. reflexivity. Qed.

Lemma ag_case A : AgV (TCase A).
Proof. intros ρ η γ δ v w _ _ _ _. cbn. reflexivity. Qed.

Lemma ag_osum : AgV TOSum.
Proof. intros ρ η γ δ v w _ _ _ _. cbn. reflexivity. Qed.

Lemma ag_U B : AgC B -> AgV (TU B).
Proof.
  intros IH ρ η γ δ v w Hw Hρ Hv Hw'.
  destruct Hv as (c & c' & -> & E1 & Hc). injection E1 as <-.
  destruct Hw' as (d & d' & -> & E2 & Hd). injection E2 as <-.
  cbn [relV]. rewrite (IH ρ η γ δ c d Hw Hρ Hc Hd). cbn.
  split; [intros H; exists c, d; auto | intros (c1 & d1 & E1 & E2 & H); injection E1 as <-; injection E2 as <-; exact H].
Qed.

Lemma ag_cvar n : AgC (var_cty n).
Proof. intros ρ η γ δ c d _ _ Hc Hd. cbn in *. unfold restrict. tauto. Qed.

Lemma ag_obs : AgC TObs.
Proof.
  intros ρ η γ δ c d _ _ _ _. cbn [relC eqR den]. cbn.
  split; [intros (c1 & d1 & E1 & E2 & H); injection E1 as <-; injection E2 as <-; exact H | intros H; exists c, d; auto].
Qed.

(* the relation of a component, under the six variables bound by the product relation *)
Lemma ag_comp A ρ η γ δ (u : list uv) v w :
  AgV A -> Dwf δ -> wf (srenv η γ δ ρ) -> length u = 6 ->
  tPV (semV A) (eL (srenv η γ δ ρ)) v v -> tPV (semV A) (eR (srenv η γ δ ρ)) w w ->
  (den η (fold_right scons γ u) δ (relV A (envV 6 ρ)) K2 v w <-> tRV (semV A) (srenv η γ δ ρ) v w).
Proof.
  intros IH Hw Hρ Hu Hv Hw'.
  assert (E : req (srenv η (fold_right scons γ u) δ (envV 6 ρ)) (srenv η γ δ ρ)).
  { apply srenv_envV; [exact Hw |]. intros n.
    destruct u as [|a [|b [|c [|d [|e [|f [|g u]]]]]]]; try discriminate. reflexivity. }
  rewrite (IH (envV 6 ρ) η _ δ v w Hw (wf_req _ _ (req_sym _ _ E) Hρ) Hv Hw'). apply (tRV_ext _ _ _ E).
Qed.

Lemma ag_prod A1 A2 : AgV A1 -> AgV A2 -> AgV (TProd A1 A2).
Proof.
  intros IH1 IH2 ρ η γ δ v w Hw Hρ Hv Hw'.
  set (σ := srenv η γ δ ρ) in *.
  assert (EX : forall γ' A φ, holds η γ' δ (PExV A φ) <-> exists u, tPV (semV A) η u u /\ holds η (scons u γ') δ φ)
    by (intros; apply holds_PExV, Hw).
  assert (AN : forall γ' φ ψ, holds η γ' δ (PAnd φ ψ) <-> holds η γ' δ φ /\ holds η γ' δ ψ)
    by (intros; apply holds_PAnd, Hw).
  assert (DL : forall A u1 u2, tPV (semV (tLV ρ A)) η u1 u2 <-> tPV (semV A) (eL σ) u1 u2)
    by (intros; apply (sem_substP_V A (vL ρ) (cL ρ) η)).
  assert (DR : forall A u1 u2, tPV (semV (PLLogic.tRV ρ A)) η u1 u2 <-> tPV (semV A) (eR σ) u1 u2)
    by (intros; apply (sem_substP_V A (vR ρ) (cR ρ) η)).
  destruct (tRV_sat (semV A1) σ Hρ) as [S1l S1r]. destruct (tRV_sat (semV A2) σ Hρ) as [S2l S2r].
  change (holds η (scons w (scons v γ)) δ
            (∃ᵥ tLV ρ A1, ∃ᵥ tLV ρ A2, ∃ᵥ PLLogic.tRV ρ A1, ∃ᵥ PLLogic.tRV ρ A2,
               (var_vl 5 =[tLV ρ (TProd A1 A2)] VPair (var_vl 3) (var_vl 2)) ∧
               (var_vl 4 =[PLLogic.tRV ρ (TProd A1 A2)] VPair (var_vl 1) (var_vl 0)) ∧
               app2 (relV A1 (envV 6 ρ)) (var_vl 3) (var_vl 1) ∧
               app2 (relV A2 (envV 6 ρ)) (var_vl 2) (var_vl 0))
          <-> tRV (semV (TProd A1 A2)) σ v w).
  split.
  - intros H.
    destruct (proj1 (EX _ _ _) H) as (x1 & Hx1 & H1). destruct (proj1 (EX _ _ _) H1) as (x2 & Hx2 & H2).
    destruct (proj1 (EX _ _ _) H2) as (y1 & Hy1 & H3). destruct (proj1 (EX _ _ _) H3) as (y2 & Hy2 & H4).
    destruct (proj1 (AN _ _ _) H4) as [Hp H5]. destruct (proj1 (AN _ _ _) H5) as [Hq H6].
    destruct (proj1 (AN _ _ _) H6) as [Hr1 Hr2].
    apply DL in Hx1, Hx2. apply DR in Hy1, Hy2.
    assert (Hp' : tPV (semV (TProd A1 A2)) (eL σ) v (UPair x1 x2)) by (apply DL; exact Hp).
    assert (Hq' : tPV (semV (TProd A1 A2)) (eR σ) w (UPair y1 y2)) by (apply DR; exact Hq).
    destruct Hp' as (a1 & a2 & b1 & b2 & -> & E & Ha1 & Ha2). injection E as <- <-.
    destruct Hq' as (c1 & c2 & d1 & d2 & -> & E & Hc1 & Hc2). injection E as <- <-.
    pose proof (proj1 (ag_comp A1 ρ η γ δ [y2; y1; x2; x1; UPair c1 c2; UPair a1 a2] x1 y1 IH1 Hw Hρ eq_refl Hx1 Hy1) Hr1) as T1.
    pose proof (proj1 (ag_comp A2 ρ η γ δ [y2; y1; x2; x1; UPair c1 c2; UPair a1 a2] x2 y2 IH2 Hw Hρ eq_refl Hx2 Hy2) Hr2) as T2.
    exists a1, a2, c1, c2. split; [reflexivity | split; [reflexivity | split]].
    + apply (S1r _ _ y1); [apply (S1l _ x1); assumption | apply vper_sym; assumption].
    + apply (S2r _ _ y2); [apply (S2l _ x2); assumption | apply vper_sym; assumption].
  - intros (a1 & a2 & c1 & c2 & -> & -> & T1 & T2).
    pose proof Hv as (a1' & a2' & b1 & b2 & E1 & E2 & Da1 & Da2). injection E1 as <- <-. injection E2 as <- <-.
    pose proof Hw' as (c1' & c2' & d1 & d2 & E1 & E2 & Dc1 & Dc2). injection E1 as <- <-. injection E2 as <- <-.
    apply (proj2 (EX _ _ _)). exists a1. split; [apply DL, Da1 |].
    apply (proj2 (EX _ _ _)). exists a2. split; [apply DL, Da2 |].
    apply (proj2 (EX _ _ _)). exists c1. split; [apply DR, Dc1 |].
    apply (proj2 (EX _ _ _)). exists c2. split; [apply DR, Dc2 |].
    apply (proj2 (AN _ _ _)). split; [apply DL; exact Hv |].
    apply (proj2 (AN _ _ _)). split; [apply DR; exact Hw' |].
    apply (proj2 (AN _ _ _)). split.
    + exact (proj2 (ag_comp A1 ρ η γ δ [c2; c1; a2; a1; UPair c1 c2; UPair a1 a2] a1 c1 IH1 Hw Hρ eq_refl Da1 Dc1) T1).
    + exact (proj2 (ag_comp A2 ρ η γ δ [c2; c1; a2; a1; UPair c1 c2; UPair a1 a2] a2 c2 IH2 Hw Hρ eq_refl Da2 Dc2) T2).
Qed.

Lemma fold_scons (γ : nat -> uv) u n : fold_right scons γ u (length u + n) = γ n.
Proof. induction u; [reflexivity | exact IHu]. Qed.

(* the relation of a part, under k bound value variables *)
Lemma ag_compV A ρ η γ δ (u : list uv) v w :
  AgV A -> Dwf δ -> wf (srenv η γ δ ρ) ->
  tPV (semV A) (eL (srenv η γ δ ρ)) v v -> tPV (semV A) (eR (srenv η γ δ ρ)) w w ->
  (den η (fold_right scons γ u) δ (relV A (envV (length u) ρ)) K2 v w <-> tRV (semV A) (srenv η γ δ ρ) v w).
Proof.
  intros IH Hw Hρ Hv Hw'.
  assert (E : req (srenv η (fold_right scons γ u) δ (envV (length u) ρ)) (srenv η γ δ ρ))
    by (apply srenv_envV; [exact Hw | intros n; apply fold_scons]).
  rewrite (IH (envV (length u) ρ) η _ δ v w Hw (wf_req _ _ (req_sym _ _ E) Hρ) Hv Hw'). apply (tRV_ext _ _ _ E).
Qed.

Lemma ag_compC B ρ η γ δ (u : list uv) c d :
  AgC B -> Dwf δ -> wf (srenv η γ δ ρ) ->
  tPC (semC B) (eL (srenv η γ δ ρ)) c c -> tPC (semC B) (eR (srenv η γ δ ρ)) d d ->
  (den η (fold_right scons γ u) δ (relC B (envV (length u) ρ)) K2 (UThunk c) (UThunk d) <-> tRC (semC B) (srenv η γ δ ρ) c d).
Proof.
  intros IH Hw Hρ Hc Hd.
  assert (E : req (srenv η (fold_right scons γ u) δ (envV (length u) ρ)) (srenv η γ δ ρ))
    by (apply srenv_envV; [exact Hw | intros n; apply fold_scons]).
  rewrite (IH (envV (length u) ρ) η _ δ c d Hw (wf_req _ _ (req_sym _ _ E) Hρ) Hc Hd). apply (tRC_ext _ _ _ E).
Qed.

Lemma ag_arr A B : AgV A -> AgC B -> AgC (TArr A B).
Proof.
  intros IHA IHB ρ η γ δ c d Hw Hρ Hc Hd.
  set (σ := srenv η γ δ ρ) in *.
  assert (DL : forall u1 u2, tPV (semV (tLV ρ A)) η u1 u2 <-> tPV (semV A) (eL σ) u1 u2)
    by (intros; apply (sem_substP_V A (vL ρ) (cL ρ) η)).
  assert (DR : forall u1 u2, tPV (semV (PLLogic.tRV ρ A)) η u1 u2 <-> tPV (semV A) (eR σ) u1 u2)
    by (intros; apply (sem_substP_V A (vR ρ) (cR ρ) η)).
  assert (Dc : forall u, tPV (semV A) (eL σ) u u -> tPC (semC B) (eL σ) (UApp c u) (UApp c u))
    by (intros u Hu; exact (Hc u u Hu Hu Hu)).
  assert (Dd : forall u, tPV (semV A) (eR σ) u u -> tPC (semC B) (eR σ) (UApp d u) (UApp d u))
    by (intros u Hu; exact (Hd u u Hu Hu Hu)).
  change ((forall u, tPV (semV (tLV ρ A)) η u u -> forall u', tPV (semV (PLLogic.tRV ρ A)) η u' u' ->
            den η (fold_right scons γ [u'; u; UThunk d; UThunk c]) δ (relV A (envV 4 ρ)) K2 u u' ->
            den η (fold_right scons γ [u'; u; UThunk d; UThunk c]) δ (relC B (envV 4 ρ)) K2
              (UThunk (UApp (UForce (UThunk c)) u)) (UThunk (UApp (UForce (UThunk d)) u')))
          <-> tRC (semC (TArr A B)) σ c d).
  split.
  - intros H u u' Hu Hu' Hr.
    assert (Hu1 : tPV (semV A) (eL σ) u u) by exact Hu. assert (Hu2 : tPV (semV A) (eR σ) u' u') by exact Hu'.
    pose proof (H u (proj2 (DL u u) Hu1) u' (proj2 (DR u' u') Hu2)
                  (proj2 (ag_compV A ρ η γ δ [u'; u; UThunk d; UThunk c] u u' IHA Hw Hρ Hu1 Hu2) Hr)) as H1.
    pose proof (proj1 (ag_compC B ρ η γ δ [u'; u; UThunk d; UThunk c] _ _ IHB Hw Hρ
                  (per_expand _ _ _ _ _ (app_force_step c u) (app_force_step c u) (Dc u Hu1))
                  (per_expand _ _ _ _ _ (app_force_step d u') (app_force_step d u') (Dd u' Hu2))) H1) as H2.
    exact (rc_reduce B σ _ _ _ _ Hρ (app_force_step c u) (app_force_step d u') (Dc u Hu1) (Dd u' Hu2) H2).
  - intros H u Hu u' Hu' Hr. apply DL in Hu. apply DR in Hu'.
    pose proof (proj1 (ag_compV A ρ η γ δ [u'; u; UThunk d; UThunk c] u u' IHA Hw Hρ Hu Hu') Hr) as T.
    pose proof (H u u' Hu Hu' T) as H2.
    pose proof (rc_expand B σ _ _ _ _ Hρ (app_force_step c u) (app_force_step d u') (Dc u Hu) (Dd u' Hu') H2) as H3.
    exact (proj2 (ag_compC B ρ η γ δ [u'; u; UThunk d; UThunk c] _ _ IHB Hw Hρ
             (per_expand _ _ _ _ _ (app_force_step c u) (app_force_step c u) (Dc u Hu))
             (per_expand _ _ _ _ _ (app_force_step d u') (app_force_step d u') (Dd u' Hu'))) H3).
Qed.

Lemma ragree_rV σ (P Q : VPER) R1 R2 :
  (forall v w, P v v -> Q w w -> (R1 v w <-> R2 v w)) -> ragree (rconsV P Q R1 σ) (rconsV P Q R2 σ).
Proof.
  intros H. split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]].
  - intros [|n] v w Hv Hw; cbn; [apply H; assumption | reflexivity].
  - intros n c d _ _. reflexivity.
Qed.

Lemma ragree_rC σ (P Q : CPER) R1 R2 :
  (forall c d, P c c -> Q d d -> (R1 c d <-> R2 c d)) -> ragree (rconsC P Q R1 σ) (rconsC P Q R2 σ).
Proof.
  intros H. split; [exact (peq_refl _) | split; [exact (peq_refl _) | split]].
  - intros n v w _ _. reflexivity.
  - intros [|n] c d Hc Hd; cbn; [apply H; assumption | reflexivity].
Qed.

Lemma ag_allV B : AgC B -> AgC (TAllV B).
Proof.
  intros IH ρ η γ δ c d Hw Hρ Hc Hd.
  set (σ := srenv η γ δ ρ) in *.
  set (γ2 := fold_right scons γ [UThunk d; UThunk c]).
  assert (E : forall (P Q : VPER) (x : lsem K2),
            req (srenv (pconsV Q (pconsV P η)) γ2 (dcons K2 x δ) (extV (envV 2 ρ))) (rconsV P Q (restrictV P Q x) σ)).
  { intros P Q x. eapply req_trans; [apply srenv_extV, Hw |].
    apply rconsV_eq. apply srenv_envV; [exact Hw | intros n; reflexivity]. }
  change ((forall P Q : VPER, forall t (x : lsem t), t = sk (Rel (var_vty 1) (var_vty 0)) -> resp t x x ->
             lperS (Rel (var_vty 1) (var_vty 0)) (pconsV Q (pconsV P η)) t x x ->
             den (pconsV Q (pconsV P η)) γ2 (dcons t x δ) (relC B (extV (envV 2 ρ))) K2
               (UThunk (UForce (UThunk c))) (UThunk (UForce (UThunk d))))
          <-> tRC (semC (TAllV B)) σ c d).
  assert (Dom : forall (P Q : VPER) (x : lsem K2),
            tPC (semC B) (eL (srenv (pconsV Q (pconsV P η)) γ2 (dcons K2 x δ) (extV (envV 2 ρ)))) (UForce (UThunk c)) (UForce (UThunk c)) /\
            tPC (semC B) (eR (srenv (pconsV Q (pconsV P η)) γ2 (dcons K2 x δ) (extV (envV 2 ρ)))) (UForce (UThunk d)) (UForce (UThunk d))).
  { intros P Q x. destruct (E P Q x) as (EL & ER & _). split.
    - apply (tPC_ext _ _ _ EL). exact (per_expand _ _ _ _ _ (force_step c) (force_step c) (allV_dom _ _ P _ _ Hc)).
    - apply (tPC_ext _ _ _ ER). exact (per_expand _ _ _ _ _ (force_step d) (force_step d) (allV_dom _ _ Q _ _ Hd)). }
  split.
  - intros H P Q R HR.
    set (x := restrictV P Q R : lsem K2).
    assert (Hx : resp K2 x x) by (intros v w; reflexivity).
    assert (Hl : lperS (Rel (var_vty 1) (var_vty 0)) (pconsV Q (pconsV P η)) K2 x x)
      by (intros v v' Hv w w' Hw'; exact (restrictV_resp P Q R HR v v' w w' Hv Hw')).
    pose proof (H P Q K2 x eq_refl Hx Hl) as H1.
    assert (Hwf : wf (rconsV P Q (restrictV P Q x) σ))
      by (apply wf_rconsV; [apply restrictV_vsat; intros v v' w w' Hv Hw'; exact (restrictV_resp P Q R HR v v' w w' Hv Hw') | exact Hρ]).
    destruct (Dom P Q x) as [D1 D2].
    pose proof (proj1 (IH _ _ _ _ _ _ (Dwf_dcons _ _ _ Hx Hw) (wf_req _ _ (req_sym _ _ (E P Q x)) Hwf) D1 D2) H1) as H2.
    pose proof (proj1 (tRC_ext _ _ _ (E P Q x) _ _) H2) as H3.
    pose proof (rc_reduce B _ _ _ _ _ Hwf (force_step c) (force_step d) (allV_dom _ _ P _ _ Hc) (allV_dom _ _ Q _ _ Hd) H3) as H4.
    refine (proj1 (proj2 dom_irr B (rconsV P Q (restrictV P Q x) σ) (rconsV P Q R σ) c d _ (allV_dom _ _ P _ _ Hc) (allV_dom _ _ Q _ _ Hd)) H4).
    apply ragree_rV. intros v w Hv Hw'. unfold x, restrictV. tauto.
  - intros H P Q t x Ht Hx Hl. subst t.
    assert (HR : vsat P Q (restrictV P Q x)) by (apply restrictV_vsat; intros v v' w w' Hv Hw'; exact (Hl v v' Hv w w' Hw')).
    assert (Hwf : wf (rconsV P Q (restrictV P Q x) σ)) by (apply wf_rconsV; assumption).
    pose proof (H P Q _ HR) as H1.
    pose proof (rc_expand B _ _ _ _ _ Hwf (force_step c) (force_step d) (allV_dom _ _ P _ _ Hc) (allV_dom _ _ Q _ _ Hd) H1) as H2.
    pose proof (proj2 (tRC_ext _ _ _ (E P Q x) _ _) H2) as H3.
    destruct (Dom P Q x) as [D1 D2].
    exact (proj2 (IH _ _ _ _ _ _ (Dwf_dcons _ _ _ Hx Hw) (wf_req _ _ (req_sym _ _ (E P Q x)) Hwf) D1 D2) H3).
Qed.

Definition hatT (x : lsem K2) : crel := fun c d => x (UThunk c) (UThunk d).

Lemma holds_CompRel0 η (P Q : CPER) γ δ (x : lsem K2) : Dwf δ -> resp K2 x x ->
  (holds (pconsC Q (pconsC P η)) γ (dcons K2 x δ) (CompRel (var_cty 1) (var_cty 0) (var_ltm 0)) <->
   x (UThunk UErr) (UThunk UErr) /\ closedR P Q (restrict P Q (hatT x))).
Proof.
  intros Hw Hx. unfold CompRel. rewrite (holds_PAnd _ _ _ _ _ (Dwf_dcons _ _ _ Hx Hw)).
  unfold Pointed, appC, app2, holds, hatT. cbn. reflexivity.
Qed.

(* thunks of a computation relation *)
Definition thunkR (R : crel) : lsem K2 := fun v w => exists c d, v = UThunk c /\ w = UThunk d /\ R c d.

Lemma hatT_thunkR R c d : hatT (thunkR R) c d <-> R c d.
Proof.
  unfold hatT, thunkR. split; [intros (c1 & d1 & E1 & E2 & H); injection E1 as <-; injection E2 as <-; exact H |].
  intros H. exists c, d. auto.
Qed.

Lemma ag_allC B : AgC B -> AgC (TAllC B).
Proof.
  intros IH ρ η γ δ c d Hw Hρ Hc Hd.
  set (σ := srenv η γ δ ρ) in *.
  set (γ2 := fold_right scons γ [UThunk d; UThunk c]).
  assert (E : forall (P Q : CPER) (x : lsem K2),
            req (srenv (pconsC Q (pconsC P η)) γ2 (dcons K2 x δ) (extC (envV 2 ρ))) (rconsC P Q (restrict P Q (hatT x)) σ)).
  { intros P Q x. eapply req_trans; [apply srenv_extC, Hw |].
    apply rconsC_eq. apply srenv_envV; [exact Hw | intros n; reflexivity]. }
  change ((forall P Q : CPER, forall t (x : lsem t), t = sk (CRel (var_cty 1) (var_cty 0)) -> resp t x x ->
             lperS (CRel (var_cty 1) (var_cty 0)) (pconsC Q (pconsC P η)) t x x ->
             holds (pconsC Q (pconsC P η)) γ2 (dcons t x δ) (CompRel (var_cty 1) (var_cty 0) (var_ltm 0)) ->
             den (pconsC Q (pconsC P η)) γ2 (dcons t x δ) (relC B (extC (envV 2 ρ))) K2
               (UThunk (UForce (UThunk c))) (UThunk (UForce (UThunk d))))
          <-> tRC (semC (TAllC B)) σ c d).
  assert (Dom : forall (P Q : CPER) (x : lsem K2),
            tPC (semC B) (eL (srenv (pconsC Q (pconsC P η)) γ2 (dcons K2 x δ) (extC (envV 2 ρ)))) (UForce (UThunk c)) (UForce (UThunk c)) /\
            tPC (semC B) (eR (srenv (pconsC Q (pconsC P η)) γ2 (dcons K2 x δ) (extC (envV 2 ρ)))) (UForce (UThunk d)) (UForce (UThunk d))).
  { intros P Q x. destruct (E P Q x) as (EL & ER & _). split.
    - apply (tPC_ext _ _ _ EL). exact (per_expand _ _ _ _ _ (force_step c) (force_step c) (allC_dom _ _ P _ _ Hc)).
    - apply (tPC_ext _ _ _ ER). exact (per_expand _ _ _ _ _ (force_step d) (force_step d) (allC_dom _ _ Q _ _ Hd)). }
  (* a respecting relation on thunks gives a respecting relation on computations *)
  assert (Resp : forall (P Q : CPER) (x : lsem K2),
            lperS (CRel (var_cty 1) (var_cty 0)) (pconsC Q (pconsC P η)) K2 x x ->
            forall c1 c1' d1 d1', P c1 c1' -> Q d1 d1' -> (hatT x c1 d1 <-> hatT x c1' d1')).
  { intros P Q x Hl c1 c1' d1 d1' Hp Hq. apply Hl; [exists c1, c1'; auto | exists d1, d1'; auto]. }
  split.
  - intros H P Q R HR HC.
    set (x := thunkR (restrict P Q R)).
    assert (Ex : forall c1 d1, hatT x c1 d1 <-> restrict P Q R c1 d1) by (intros; apply hatT_thunkR).
    assert (Hx : resp K2 x x) by (intros v w; reflexivity).
    assert (Hl : lperS (CRel (var_cty 1) (var_cty 0)) (pconsC Q (pconsC P η)) K2 x x).
    { intros v v' (a & a' & -> & -> & Ha) w w' (b & b' & -> & -> & Hb).
      change (hatT x a b <-> hatT x a' b'). rewrite !Ex. exact (restrict_resp P Q R HR a a' b b' Ha Hb). }
    assert (Hclosed : closedR P Q (restrict P Q (hatT x))).
    { apply (closedR_iff P P Q Q (restrict P Q (restrict P Q R))); [intros ? ?; reflexivity | intros ? ?; reflexivity | |].
      - intros a b. unfold restrict at 1 3. rewrite Ex. reflexivity.
      - apply restrict_closed, restrict_closed, HC. }
    assert (Hpt : x (UThunk UErr) (UThunk UErr)).
    { apply (Ex UErr UErr). split; [apply per_err | split; [apply per_err |]].
      exact (closedR_err _ _ _ HC (per_err P) (per_err Q)). }
    pose proof (H P Q K2 x eq_refl Hx Hl (proj2 (holds_CompRel0 _ _ _ _ _ _ Hw Hx) (conj Hpt Hclosed))) as H1.
    assert (Hwf : wf (rconsC P Q (restrict P Q (hatT x)) σ))
      by (apply wf_rconsC; [apply restrict_csat, (Resp P Q x Hl) | exact Hclosed | exact Hρ]).
    destruct (Dom P Q x) as [D1 D2].
    pose proof (proj1 (IH _ _ _ _ _ _ (Dwf_dcons _ _ _ Hx Hw) (wf_req _ _ (req_sym _ _ (E P Q x)) Hwf) D1 D2) H1) as H2.
    pose proof (proj1 (tRC_ext _ _ _ (E P Q x) _ _) H2) as H3.
    pose proof (rc_reduce B _ _ _ _ _ Hwf (force_step c) (force_step d) (allC_dom _ _ P _ _ Hc) (allC_dom _ _ Q _ _ Hd) H3) as H4.
    refine (proj1 (proj2 dom_irr B (rconsC P Q (restrict P Q (hatT x)) σ) (rconsC P Q R σ) c d _
                   (allC_dom _ _ P _ _ Hc) (allC_dom _ _ Q _ _ Hd)) H4).
    apply ragree_rC. intros a b Ha Hb. unfold restrict at 1. rewrite Ex. unfold restrict. tauto.
  - intros H P Q t x Ht Hx Hl HCR. subst t.
    destruct (proj1 (holds_CompRel0 _ _ _ _ _ _ Hw Hx) HCR) as [_ Hclosed].
    assert (Hs : csat P Q (restrict P Q (hatT x))) by (apply restrict_csat, (Resp P Q x Hl)).
    assert (Hwf : wf (rconsC P Q (restrict P Q (hatT x)) σ)) by (apply wf_rconsC; assumption).
    pose proof (H P Q _ Hs Hclosed) as H1.
    pose proof (rc_expand B _ _ _ _ _ Hwf (force_step c) (force_step d) (allC_dom _ _ P _ _ Hc) (allC_dom _ _ Q _ _ Hd) H1) as H2.
    pose proof (proj2 (tRC_ext _ _ _ (E P Q x) _ _) H2) as H3.
    destruct (Dom P Q x) as [D1 D2].
    exact (proj2 (IH _ _ _ _ _ _ (Dwf_dcons _ _ _ Hx Hw) (wf_req _ _ (req_sym _ _ (E P Q x)) Hwf) D1 D2) H3).
Qed.

Theorem agree : (forall A, AgV A) /\ (forall B, AgC B).
Proof.
  apply vty_cty_ind;
    auto using ag_var, ag_bool, ag_prod, ag_U, ag_case, ag_osum, ag_cvar, ag_obs, ag_arr, ag_allV, ag_allC.
Qed.
