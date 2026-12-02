(* The higher-order propositions of PL can be interpreted over growing
   worlds. A proposition persists to future worlds. Its logical function
   spaces respect the program PER at every future at which an argument is
   supplied. No comparison between two adjacent binary name stores is used
   for Leibniz substitution in this construction. *)
From Stdlib Require Import List Eqdep_dec.
Require Import Revive.gen.core Revive.gen.unscoped.
From Revive.FreshParam Require Import PLLogic LogicModel.
Import ListNotations.

Record frame := Frame {
  point : Type;
  next : point -> point -> Prop;
  stay : forall i, next i i;
  follow : forall i j k, next i j -> next j k -> next i k
}.
Arguments next {_} _ _.
Arguments stay {_} _.
Arguments follow {_} _ _ _ _ _.

Record truth (F : frame) := Truth {
  at_point :> point F -> Prop;
  persists : forall i j, next i j -> at_point i -> at_point j
}.
Arguments Truth {_} _ _.
Arguments persists {_} _ _ _ _ _.
Definition absurd {F} : truth F := Truth (fun _ => False) (fun i j h p => p).
Definition imply {F} (p q : truth F) : truth F :=
  Truth (fun w => forall u, next w u -> p u -> q u)
        (fun i j h p u hu => p u (follow _ _ _ h hu)).
Definition all_future {F X} (domain : point F -> X -> Prop) (body : X -> truth F) : truth F :=
  Truth (fun w => forall u, next w u -> forall x, domain u x -> body x u)
        (fun i j h p u hu => p u (follow _ _ _ h hu)).
Definition equiv_after {F} (w : point F) (p q : truth F) :=
  forall u, next w u -> (p u <-> q u).

(* Primitive data of a PL interpretation. Its admissibility predicate is on
   thunks, so its local extensionality hypothesis can be restricted to the
   domains of the two computation types. *)
Record basis (F : frame) := Basis {
  valuation : Type;
  value_object : Type;
  comp_object : Type;
  add_value : value_object -> valuation -> valuation;
  add_comp : comp_object -> valuation -> valuation;
  vequal : valuation -> vty -> vl -> vl -> truth F;
  meaning : valuation -> (nat -> vl) -> vl -> vl;
  admissible : valuation -> cty -> cty -> (vl -> vl -> truth F) -> truth F
}.
Arguments valuation {_} _.
Arguments value_object {_} _.
Arguments comp_object {_} _.
Arguments add_value {_} _ _ _.
Arguments add_comp {_} _ _ _.
Arguments vequal {_} _ _ _ _ _.
Arguments meaning {_} _ _ _ _.
Arguments admissible {_} _ _ _ _ _.

Section predicates.
Context {F : frame} (I : basis F).
Fixpoint carrier (s : lsk) : Type :=
  match s with KProp => truth F | KArrV t => vl -> carrier t | KArrL t r => carrier t -> carrier r end.
Fixpoint default (s : lsk) : carrier s :=
  match s with KProp => absurd | KArrV t => fun _ => default t | KArrL _ t => fun _ => default t end.
Definition transport s t (x : carrier s) : carrier t :=
  match lsk_eq_dec s t with left E => eq_rect s carrier x t E | right _ => default t end.
Lemma transport_id s (x : carrier s) : transport s s x = x.
Proof. unfold transport. destruct (lsk_eq_dec s s) as [E|N]; [|contradiction].
  replace E with (@eq_refl lsk s) by apply (UIP_dec lsk_eq_dec). reflexivity. Qed.
Definition logical_env := nat -> { s : lsk & carrier s }.
Definition kinds (δ : logical_env) i := projT1 (δ i).
Definition add_logical t (x : carrier t) (δ : logical_env) := scons (existT carrier t x) δ.

(* Kind-level extensional equality also covers untyped conversion in PL.
   Equality at the logical type, below, is local to the typed domains. *)
Fixpoint same (s : lsk) : carrier s -> carrier s -> Prop :=
  match s with
  | KProp => fun p q => forall w, p w <-> q w
  | KArrV t => fun f g => forall v, same t (f v) (g v)
  | KArrL t r => fun f g => forall x y, same t x y -> same r (f x) (g y)
  end.
Fixpoint respects (τ : lty) (η : valuation I) (w : point F) (s : lsk) {struct τ} :
    carrier s -> carrier s -> Prop :=
  match τ with
  | LProp => match s as k return carrier k -> carrier k -> Prop with
      | KProp => equiv_after w | _ => fun _ _ => False end
  | LArrV A υ => match s as k return carrier k -> carrier k -> Prop with
      | KArrV t => fun f g => forall u, next w u -> forall x y, vequal I η A x y u ->
                         respects υ η u t (f x) (g y) | _ => fun _ _ => False end
  | LArrL τ' υ => match s as k return carrier k -> carrier k -> Prop with
      | KArrL t r => fun f g => forall u, next w u -> forall x y, respects τ' η u t x y ->
                         respects υ η u r (f x) (g y) | _ => fun _ _ => False end
  end.
Lemma respects_future τ η w u s x y : next w u -> respects τ η w s x y -> respects τ η u s x y.
Proof.
  intros H. destruct τ,s; cbn; try tauto; unfold equiv_after;
  intros K j Hj; eapply K, follow; eassumption.
Qed.
Definition programs η w Γ (γ γ' : nat -> vl) :=
  forall i A, nth_error Γ i = Some A -> vequal I η A (γ i) (γ' i) w.
Definition logicals η w Δ (δ δ' : logical_env) := forall i τ, nth_error Δ i = Some τ ->
   exists x y : carrier (sk τ), δ i = existT carrier _ x /\ δ' i = existT carrier _ y /\ respects τ η w (sk τ) x y.
Lemma programs_future η w u Γ γ γ' : next w u -> programs η w Γ γ γ' -> programs η u Γ γ γ'.
Proof. intros H K i A Hi. eapply persists; [exact H|apply K, Hi]. Qed.
Lemma logicals_future η w u Δ δ δ' : next w u -> logicals η w Δ δ δ' -> logicals η u Δ δ δ'.
Proof. intros H K i τ E. destruct (K _ _ E) as (x & y & E1 & E2 & Hr).
  exists x,y; repeat split; try assumption. eapply respects_future; eassumption. Qed.
Lemma programs_add η w Γ γ γ' A x y : programs η w Γ γ γ' -> vequal I η A x y w ->
  programs η w (A :: Γ) (scons x γ) (scons y γ').
Proof. intros H Hx [|i] B E; cbn in E; [injection E as <-; exact Hx|now apply H]. Qed.
Lemma logicals_add η w Δ δ δ' τ x y : logicals η w Δ δ δ' -> respects τ η w (sk τ) x y ->
  logicals η w (τ :: Δ) (add_logical _ x δ) (add_logical _ y δ').
Proof. intros H Hr [|i] υ E; cbn in E; [injection E as <-; exists x,y; auto|eapply H,E]. Qed.
Lemma kinds_typed η w Δ δ δ' : logicals η w Δ δ δ' ->
  (forall i τ, nth_error Δ i = Some τ -> kinds δ i = sk τ) /\
  (forall i τ, nth_error Δ i = Some τ -> kinds δ' i = sk τ).
Proof. intros H; split; intros i τ E; destruct (H _ _ E) as (x & y & El & Er & _); unfold kinds; [rewrite El|rewrite Er]; reflexivity. Qed.

Definition good_logical τ η w (x : { s : lsk & carrier s }) :=
  projT1 x = sk τ /\ same _ (projT2 x) (projT2 x) /\ respects τ η w _ (projT2 x) (projT2 x).
Fixpoint denote (η : valuation I) (γ : nat -> vl) (δ : logical_env) (e : ltm) (s : lsk) {struct e} : carrier s :=
  match e with
  | var_ltm i => transport (projT1 (δ i)) s (projT2 (δ i))
  | LLamV _ e => match s as k return carrier k with
      | KArrV t => fun v => denote η (scons v γ) δ e t | _ => default _ end
  | LAppV e V => denote η γ δ e (KArrV s) (meaning I η γ V)
  | LLamL τ e => match s as k return carrier k with
      | KArrL t r => if lsk_eq_dec t (sk τ) then fun x => denote η γ (add_logical t x δ) e r
                     else default (KArrL t r) | _ => default _ end
  | LAppL e e' => denote η γ δ e (KArrL (skof (kinds δ) e') s) (denote η γ δ e' (skof (kinds δ) e'))
  | PEq A V W => match s as k return carrier k with
      | KProp => vequal I η A (meaning I η γ V) (meaning I η γ W) | _ => default _ end
  | PImp φ ψ => match s as k return carrier k with
      | KProp => imply (denote η γ δ φ KProp) (denote η γ δ ψ KProp) | _ => default _ end
  | PAllV A φ => match s as k return carrier k with
      | KProp => all_future (fun u v => vequal I η A v v u) (fun v => denote η (scons v γ) δ φ KProp)
      | _ => default _ end
  | PAllL τ φ => match s as k return carrier k with
      | KProp => all_future (good_logical τ η)
                    (fun x => denote η γ (add_logical (projT1 x) (projT2 x) δ) φ KProp)
      | _ => default _ end
  | PAllTV φ => match s as k return carrier k with
      | KProp => all_future (fun _ _ => True) (fun P => denote (add_value I P η) γ δ φ KProp)
      | _ => default _ end
  | PAllTC φ => match s as k return carrier k with
      | KProp => all_future (fun _ _ => True) (fun P => denote (add_comp I P η) γ δ φ KProp)
      | _ => default _ end
  | PAdm B B' R => match s as k return carrier k with
      | KProp => admissible I η B B' (denote η γ δ R (KArrV (KArrV KProp))) | _ => default _ end
  end.
Definition forcing η γ δ φ w := denote η γ δ φ KProp w.

(* The following assumptions involve only the program interpretation and the
   choice of admissible computation relations. *)
Record extensional_basis := ExtensionalBasis {
  value_sym : forall η A x y w, vequal I η A x y w -> vequal I η A y x w;
  value_trans : forall η A x y z w, vequal I η A x y w -> vequal I η A y z w -> vequal I η A x z w;
  fundamental_value : forall Γ V A, Γ ⊢PLv V : A -> forall η w γ γ', programs η w Γ γ γ' ->
      vequal I η A (meaning I η γ V) (meaning I η γ' V) w;
  weakened_v : forall P η A x y w,
     vequal I (add_value I P η) (ren_vty shift id A) x y w <-> vequal I η A x y w;
  weakened_c : forall P η A x y w,
     vequal I (add_comp I P η) (ren_vty id shift A) x y w <-> vequal I η A x y w;
  adm_extensional : forall η B B' (R S : vl -> vl -> truth F) w,
    (forall u, next w u -> forall x y, vequal I η (TU B) x x u -> vequal I η (TU B') y y u ->
       (R x y u <-> S x y u)) ->
    (admissible I η B B' R w <-> admissible I η B B' S w)
}.
Context (ext : extensional_basis).
Lemma per_exchange η A x x' y y' w : vequal I η A x x' w -> vequal I η A y y' w ->
  (vequal I η A x y w <-> vequal I η A x' y' w).
Proof.
  intros X Y; split; intro H.
  - eapply value_trans; [exact ext|eapply value_sym; eassumption|]. eapply value_trans; eassumption.
  - eapply value_trans; [exact ext|exact X|]. eapply value_trans; [exact ext|exact H|eapply value_sym; eassumption].
Qed.
Lemma ren_logical ξv ξc η' η :
  (forall A x y w, vequal I η' (ren_vty ξv ξc A) x y w <-> vequal I η A x y w) ->
  forall τ w s x y, respects (ren_lty ξv ξc τ) η' w s x y <-> respects τ η w s x y.
Proof.
  intro E. induction τ; intros w s x y; destruct s; cbn; try tauto.
  - split; intros H u Hu a b Hab; apply IHτ; apply H; try exact Hu; apply E, Hab.
  - split; intros H u Hu a b Hab; apply IHτ2; apply H; try exact Hu; apply IHτ1, Hab.
Qed.
Lemma shift_programs ξv ξc η' η w Γ γ γ' :
  (forall A x y w, vequal I η' (ren_vty ξv ξc A) x y w <-> vequal I η A x y w) ->
  programs η w Γ γ γ' -> programs η' w (map (ren_vty ξv ξc) Γ) γ γ'.
Proof.
  intros E H i A Hi. rewrite nth_error_map in Hi. destruct (nth_error Γ i) as [T|] eqn:Ht; try discriminate.
  injection Hi as <-. apply E, H, Ht.
Qed.
Lemma shift_logicals ξv ξc η' η w Δ δ δ' :
  (forall A x y w, vequal I η' (ren_vty ξv ξc A) x y w <-> vequal I η A x y w) ->
  logicals η w Δ δ δ' -> logicals η' w (map (ren_lty ξv ξc) Δ) δ δ'.
Proof.
  intros E H i τ Hi. rewrite nth_error_map in Hi. destruct (nth_error Δ i) as [T|] eqn:Ht; try discriminate.
  injection Hi as <-. destruct (H _ _ Ht) as (x & y & Ex & Ey & Hr). rewrite sk_ren.
  exists x,y; split; [assumption|split;[assumption|]]. exact (proj2 (ren_logical _ _ _ _ E _ _ _ _ _) Hr).
Qed.

Theorem logical_fundamental Γ Δ e τ : Γ ⨾ Δ ⊢ₗ e : τ -> forall η w γ γ' δ δ',
  programs η w Γ γ γ' -> logicals η w Δ δ δ' ->
  respects τ η w (sk τ) (denote η γ δ e (sk τ)) (denote η γ' δ' e (sk τ)).
Proof.
  induction 1; intros η w γ γ' δ δ' HG HD; cbn [denote sk].
  - destruct (HD _ _ H) as (x & y & Ex & Ey & Hr). rewrite Ex,Ey. cbn. now rewrite !transport_id.
  - intros u Hu a b Hab. apply IHltyped; [apply programs_add;[eapply programs_future|]|eapply logicals_future]; eassumption.
  - apply (IHltyped _ w _ _ _ _ HG HD w (stay w)). eapply fundamental_value; eassumption.
  - destruct (lsk_eq_dec (sk τ) (sk τ)); [|contradiction]. intros u Hu a b Hab.
    apply IHltyped; [eapply programs_future|apply logicals_add;[eapply logicals_future|]]; eassumption.
  - destruct (kinds_typed _ _ _ _ _ HD) as [E1 E2].
    rewrite (skof_typed _ _ _ _ H0 _ E1), (skof_typed _ _ _ _ H0 _ E2).
    apply (IHltyped1 _ w _ _ _ _ HG HD w (stay w)). apply IHltyped2; assumption.
  - intros u Hu. apply per_exchange; eapply (fundamental_value ext); try eassumption; eapply programs_future; eassumption.
  - intros u Hu. cbn. split; intros Himp v Hv Hp;
    pose proof (follow _ _ _ Hu Hv) as Hw;
    pose proof (IHltyped1 _ w _ _ _ _ HG HD v Hw) as H1;
    pose proof (IHltyped2 _ w _ _ _ _ HG HD v Hw) as H2; apply H2; apply Himp; try exact Hv; apply H1,Hp.
  - intros u Hu. split; intros Hφ v Hv a Ha;
      apply (IHltyped _ v _ _ _ _ (programs_add _ _ _ _ _ _ _ _ (programs_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HG) Ha)
             (logicals_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HD) v (stay v)); apply Hφ; assumption.
  - intros u Hu. split; intros Hφ v Hv [s a] [Hs [Hsame Ha]]; cbn in Hs; subst s; cbn in Hsame,Ha;
      apply (IHltyped _ v _ _ _ _ (programs_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HG)
        (logicals_add _ _ _ _ _ _ _ _ (logicals_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HD) Ha) v (stay v));
      eapply (Hφ v Hv (existT _ _ a)); split; auto.
  - intros u Hu. split; intros Hφ v Hv P _;
      apply (IHltyped (add_value I P η) v γ γ' δ δ'
        (shift_programs _ _ _ _ _ _ _ _ (weakened_v ext P η) (programs_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HG))
        (shift_logicals _ _ _ _ _ _ _ _ (weakened_v ext P η) (logicals_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HD)) v (stay v));
      apply Hφ; trivial.
  - intros u Hu. split; intros Hφ v Hv P _;
      apply (IHltyped (add_comp I P η) v γ γ' δ δ'
        (shift_programs _ _ _ _ _ _ _ _ (weakened_c ext P η) (programs_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HG))
        (shift_logicals _ _ _ _ _ _ _ _ (weakened_c ext P η) (logicals_future _ _ _ _ _ _ (follow _ _ _ Hu Hv) HD)) v (stay v));
      apply Hφ; trivial.
  - intros u Hu. eapply adm_extensional; [exact ext|]. intros v Hv a b Ha Hb.
    exact (IHltyped _ w _ _ _ _ HG HD v (follow _ _ _ Hu Hv) a a Ha v (stay v) b b Hb v (stay v)).
Qed.

Corollary leibniz_body Γ Δ A φ : A :: Γ ⨾ Δ ⊢ₗ φ : LProp ->
  forall η w γ γ' δ δ' x y,
   programs η w Γ γ γ' -> logicals η w Δ δ δ' -> vequal I η A x y w ->
   (forcing η (scons x γ) δ φ w <-> forcing η (scons y γ') δ' φ w).
Proof.
  intros H η w γ γ' δ δ' x y HG HD Hxy.
  exact (logical_fundamental _ _ _ _ H η w _ _ _ _ (programs_add _ _ _ _ _ _ _ _ HG Hxy) HD w (stay w)).
Qed.
End predicates.

Print Assumptions leibniz_body.
