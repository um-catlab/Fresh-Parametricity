(* The translation of L_OSum terms into L terms with one free variable, alloc : Alloc.
   L_OSum is L plus a free alloc: the types go through ⦇−⦈ (ToL.v), and the terms through
   the relation of this file,
     Γ ⊢ M ⇝[ξ] M' : B̲        M' : ⦇B̲⦈ in ⦇Γ⦈, alloc : Alloc, placed at the renaming ξ
   The relation is on typing derivations, not on terms: new and rec_OSum carry no types,
   and their L code needs two, the payload type A and the result type B̲, which only the
   derivation gives. Programs and contexts contain no run-time case names, so there is no
   rule for σₙ.
   Three rules do real work (snd, rcv are the dictionary's two halves; t is a tag):
     inj s V              ⇝  thunk (rec_× s' {snd, rcv. (force snd) V'})
     new A. M             ⇝  (force alloc) [⦇A⦈] [⦇B̲⦈] (thunk (λd : Dict ⦇A⦈. M'))
     rec_OSum s, V {x. M | N}
                          ⇝  rec_× s' {snd, rcv. (force V') [⦇B̲⦈] (thunk (λt : Tag.
                               (force rcv) t [⦇B̲⦈] (thunk (λx : ⦇A⦈. M')) (thunk N')))}
   Every other rule copies the term and maps its type annotations through ⦇−⦈.

   The renaming ξ. With ξ = id, M' lives in ⦇Γ⦈ ++ [Alloc]: Γ keeps its indices and alloc is
   variable length Γ. The three rules put V', M', N' under new binders (snd, rcv, t), so
   those are translated at a shifted ξ, instead of being renamed afterwards. This keeps
   plugging exact: a context's hole sits under no renaming, so C[M] ⇝ C'[M'] (ToLCtx.v).
   In general, source variable n becomes ξ n, and alloc is ξ (length Γ).
   The lemmas:
     toL_exists   every typed L_OSum term has a translation, at every ξ;
     toL_typed    the translation is a typed L term, in any context that ξ embeds ⦇Γ⦈, Alloc in;
     toL_L        an L term translates to itself, renamed by ξ.
   Erasing a translation gives the compilation of Model/Compile.v (Model/ToLErase.v). *)

From Stdlib Require Import List Lia PeanoNat.
Require Import core unscoped.
From Revive.FreshParam.Language Require Export ToL.
Import ListNotations.

(* ---------- The library code ---------- *)

(* the two halves of a dictionary *)
Definition SendTy (A : vty) : vty := TU (TArr A (FTy Tag)).
Definition RecvTy (A : vty) : vty := TU (TArr Tag (Opt A)).

(* (force snd) V;  snd is variable 1 *)
Definition sendT (V : vl) : cm := App (Force (var_vl 1)) V.

(* thunk (rec_× s {snd, rcv. (force snd) V});  V is under snd, rcv *)
Definition injT (s V : vl) : vl := VThunk (RecProd s (sendT V)).

(* (force a) [A] [B̲] *)
Definition allocT (a : vl) (A : vty) (B : cty) : cm := TAppC (TAppV (Force a) A) B.

(* (force a) [A] [B̲] (thunk (λd : Dict A. M)) *)
Definition newT (a : vl) (A : vty) (B : cty) (M : cm) : cm :=
  App (allocT a A B) (VThunk (Lam (Dict A) M)).

(* (force rcv) t [B̲];  rcv and t are variables 1 and 0 *)
Definition optT (B : cty) : cm := TAppC (App (Force (var_vl 1)) (var_vl 0)) B.

(* (force rcv) t [B̲] (thunk (λx : A. M)) (thunk N) *)
Definition recvT (A : vty) (B : cty) (M N : cm) : cm :=
  App (App (optT B) (VThunk (Lam A M))) (VThunk N).

(* thunk (λt : Tag. recvT) *)
Definition contT (A : vty) (B : cty) (M N : cm) : vl := VThunk (Lam Tag (recvT A B M N)).

(* (force V) [B̲] *)
Definition tagT (V : vl) (B : cty) : cm := TAppC (Force V) B.

(* rec_× s {snd, rcv. (force V) [B̲] contT};  V is under snd, rcv *)
Definition matchBodyT (V : vl) (A : vty) (B : cty) (M N : cm) : cm := App (tagT V B) (contT A B M N).
Definition matchT (s V : vl) (A : vty) (B : cty) (M N : cm) : cm := RecProd s (matchBodyT V A B M N).

(* ---------- The translation ---------- *)

Reserved Notation "Γ ⊢v V ⇝[ ξ ] V' : A"
  (at level 70, V at next level, ξ at next level, V' at next level).
Reserved Notation "Γ ⊢c M ⇝[ ξ ] M' : B"
  (at level 70, M at next level, ξ at next level, M' at next level).

Inductive vtr : (nat -> nat) -> list vty -> vl -> vl -> vty -> Prop :=
| TR_Var ξ Γ n A :
    nth_error Γ n = Some A ->
    Γ ⊢v var_vl n ⇝[ξ] var_vl (ξ n) : A
| TR_True ξ Γ :  Γ ⊢v VTru ⇝[ξ] VTru : TBool
| TR_False ξ Γ : Γ ⊢v VFls ⇝[ξ] VFls : TBool
| TR_Pair ξ Γ V V' W W' A A' :
    Γ ⊢v V ⇝[ξ] V' : A -> Γ ⊢v W ⇝[ξ] W' : A' ->
    Γ ⊢v VPair V W ⇝[ξ] VPair V' W' : TProd A A'
| TR_Thunk ξ Γ M M' B :
    Γ ⊢c M ⇝[ξ] M' : B ->
    Γ ⊢v VThunk M ⇝[ξ] VThunk M' : TU B
| TR_Inj ξ Γ s s' V V' A :
    Γ ⊢v s ⇝[ξ] s' : TCase A -> Γ ⊢v V ⇝[funcomp sh2 ξ] V' : A ->
    Γ ⊢v VInj s V ⇝[ξ] injT s' V' : TOSum
with ctr : (nat -> nat) -> list vty -> cm -> cm -> cty -> Prop :=
| TR_Force ξ Γ V V' B :
    Γ ⊢v V ⇝[ξ] V' : TU B ->
    Γ ⊢c Force V ⇝[ξ] Force V' : B
| TR_Lam ξ Γ A M M' B :
    A :: Γ ⊢c M ⇝[up_ren ξ] M' : B ->
    Γ ⊢c Lam A M ⇝[ξ] Lam ⦇A⦈ᵛ M' : TArr A B
| TR_App ξ Γ M M' V V' A B :
    Γ ⊢c M ⇝[ξ] M' : TArr A B -> Γ ⊢v V ⇝[ξ] V' : A ->
    Γ ⊢c App M V ⇝[ξ] App M' V' : B
| TR_TLamV ξ Γ M M' B :
    shiftV Γ ⊢c M ⇝[ξ] M' : B ->
    Γ ⊢c TLamV M ⇝[ξ] TLamV M' : TAllV B
| TR_TAppV ξ Γ M M' B A :
    Γ ⊢c M ⇝[ξ] M' : TAllV B ->
    Γ ⊢c TAppV M A ⇝[ξ] TAppV M' ⦇A⦈ᵛ : vinst B A
| TR_TLamC ξ Γ M M' B :
    shiftC Γ ⊢c M ⇝[ξ] M' : B ->
    Γ ⊢c TLamC M ⇝[ξ] TLamC M' : TAllC B
| TR_TAppC ξ Γ M M' B B' :
    Γ ⊢c M ⇝[ξ] M' : TAllC B ->
    Γ ⊢c TAppC M B' ⇝[ξ] TAppC M' ⦇B'⦈ᶜ : cinst B B'
| TR_RecB ξ Γ V V' M M' N N' B :
    Γ ⊢v V ⇝[ξ] V' : TBool -> Γ ⊢c M ⇝[ξ] M' : B -> Γ ⊢c N ⇝[ξ] N' : B ->
    Γ ⊢c RecB V M N ⇝[ξ] RecB V' M' N' : B
| TR_RecProd ξ Γ V V' M M' A A' B :
    Γ ⊢v V ⇝[ξ] V' : TProd A A' -> A' :: A :: Γ ⊢c M ⇝[up_ren (up_ren ξ)] M' : B ->
    Γ ⊢c RecProd V M ⇝[ξ] RecProd V' M' : B
| TR_Halt ξ Γ V V' :
    Γ ⊢v V ⇝[ξ] V' : TBool ->
    Γ ⊢c Halt V ⇝[ξ] Halt V' : TObs
| TR_Err ξ Γ B :
    Γ ⊢c Err ⇝[ξ] Err : B
| TR_Fix ξ Γ B M M' :
    TU B :: Γ ⊢c M ⇝[up_ren ξ] M' : B ->
    Γ ⊢c Fix B M ⇝[ξ] Fix ⦇B⦈ᶜ M' : B
| TR_New ξ Γ A M M' B :
    TCase A :: Γ ⊢c M ⇝[up_ren ξ] M' : B ->
    Γ ⊢c New A M ⇝[ξ] newT (var_vl (ξ (length Γ))) ⦇A⦈ᵛ ⦇B⦈ᶜ M' : B
| TR_RecOSum ξ Γ s s' V V' M M' N N' A B :
    Γ ⊢v s ⇝[ξ] s' : TCase A -> Γ ⊢v V ⇝[funcomp sh2 ξ] V' : TOSum ->
    A :: Γ ⊢c M ⇝[up_ren (funcomp sh3 ξ)] M' : B -> Γ ⊢c N ⇝[funcomp sh3 ξ] N' : B ->
    Γ ⊢c RecOSum s V M N ⇝[ξ] matchT s' V' ⦇A⦈ᵛ ⦇B⦈ᶜ M' N' : B
where "Γ ⊢v V ⇝[ ξ ] V' : A" := (vtr ξ Γ V V' A)
  and "Γ ⊢c M ⇝[ ξ ] M' : B" := (ctr ξ Γ M M' B).

Scheme vtr_ind' := Induction for vtr Sort Prop
  with ctr_ind' := Induction for ctr Sort Prop.
Combined Scheme tr_ind from vtr_ind', ctr_ind'.

(* ---------- Existence ---------- *)

Theorem toL_exists :
  (forall Σ Γ V A, L_OSum ∣ Σ ∣ Γ ⊢v V : A -> Σ = [] -> forall ξ, exists V', Γ ⊢v V ⇝[ξ] V' : A) /\
  (forall Σ Γ M B, L_OSum ∣ Σ ∣ Γ ⊢c M : B -> Σ = [] -> forall ξ, exists M', Γ ⊢c M ⇝[ξ] M' : B).
Proof.
  apply typed_ind; intros; subst;
    (* the premises' translations, at the ξ each rule asks for *)
    repeat match goal with
    | IH : [] = [] -> forall ξ, exists _, _ |- _ => specialize (IH eq_refl)
    | IH : shiftV [] = [] -> forall ξ, exists _, _ |- _ => specialize (IH eq_refl)
    | IH : shiftC [] = [] -> forall ξ, exists _, _ |- _ => specialize (IH eq_refl)
    end.
  - (* var *) eexists. constructor. eassumption.
  - (* true *) eexists. constructor.
  - (* false *) eexists. constructor.
  - (* pair *) destruct (H ξ), (H0 ξ). eexists. econstructor; eassumption.
  - (* thunk *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* inj *) destruct (H ξ), (H0 (funcomp sh2 ξ)). eexists. econstructor; eassumption.
  - (* σₙ: none in programs *) destruct n; discriminate.
  - (* force *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* λ *) destruct (H (up_ren ξ)). eexists. econstructor; eassumption.
  - (* app *) destruct (H ξ), (H0 ξ). eexists. econstructor; eassumption.
  - (* ΛX *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* M[A] *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* ΛX̲ *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* M[B̲] *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* rec_𝔹 *) destruct (H ξ), (H0 ξ), (H1 ξ). eexists. econstructor; eassumption.
  - (* rec_× *) destruct (H ξ), (H0 (up_ren (up_ren ξ))). eexists. econstructor; eassumption.
  - (* halt *) destruct (H ξ). eexists. econstructor; eassumption.
  - (* ℧ *) eexists. constructor.
  - (* fix *) destruct (H (up_ren ξ)). eexists. econstructor; eassumption.
  - (* new *) destruct (H (up_ren ξ)). eexists. econstructor; eassumption.
  - (* rec_OSum *)
    destruct (H ξ), (H0 (funcomp sh2 ξ)), (H1 (up_ren (funcomp sh3 ξ))), (H2 (funcomp sh3 ξ)).
    eexists. econstructor; eassumption.
Qed.

(* ---------- Where the translation lives ---------- *)

(* ξ places ⦇Γ⦈, alloc : Alloc in Δ: variable x of ⦇Γ⦈ ++ [Alloc] is variable ξ x of Δ *)
Definition embeds (ξ : nat -> nat) (Γ Δ : list vty) : Prop :=
  forall x A, nth_error (map toLV Γ ++ [Alloc]) x = Some A -> nth_error Δ (ξ x) = Some A.

Lemma embeds_var ξ Γ Δ n A : embeds ξ Γ Δ -> nth_error Γ n = Some A -> nth_error Δ (ξ n) = Some ⦇A⦈ᵛ.
Proof.
  intros H E. apply H. assert (n < length Γ) by (apply nth_error_Some; congruence).
  rewrite nth_error_app1 by (rewrite length_map; exact H0). rewrite nth_error_map, E. reflexivity.
Qed.

Lemma embeds_alloc ξ Γ Δ : embeds ξ Γ Δ -> nth_error Δ (ξ (length Γ)) = Some Alloc.
Proof.
  intros H. apply H. rewrite nth_error_app2 by (rewrite length_map; lia).
  rewrite length_map, Nat.sub_diag. reflexivity.
Qed.

(* under a term binder *)
Lemma embeds_up ξ Γ Δ A : embeds ξ Γ Δ -> embeds (up_ren ξ) (A :: Γ) (⦇A⦈ᵛ :: Δ).
Proof. intros H [|x] B E; cbn in *; [exact E | apply H, E]. Qed.

(* past a variable of the library code *)
Lemma embeds_skip ξ Γ Δ A : embeds ξ Γ Δ -> embeds (funcomp shift ξ) Γ (A :: Δ).
Proof. intros H x B E. apply H, E. Qed.

Lemma embeds_sh2 ξ Γ Δ A A' : embeds ξ Γ Δ -> embeds (funcomp sh2 ξ) Γ (A :: A' :: Δ).
Proof. intros H. exact (embeds_skip _ _ _ _ (embeds_skip _ _ _ _ H)). Qed.

Lemma embeds_sh3 ξ Γ Δ A A' A'' : embeds ξ Γ Δ -> embeds (funcomp sh3 ξ) Γ (A :: A' :: A'' :: Δ).
Proof. intros H. exact (embeds_skip _ _ _ _ (embeds_sh2 _ _ _ _ _ H)). Qed.

(* a closed program: alloc is its only variable *)
Lemma embeds_closed : embeds id [] [Alloc].
Proof. intros x A E. exact E. Qed.

Lemma Alloc_ren ξv ξc : ren_vty ξv ξc Alloc = Alloc.
Proof. reflexivity. Qed.

Lemma embeds_ren ξv ξc ξ Γ Δ :
  embeds ξ Γ Δ -> embeds ξ (map (ren_vty ξv ξc) Γ) (map (ren_vty ξv ξc) Δ).
Proof.
  intros H x A' E.
  replace (map toLV (map (ren_vty ξv ξc) Γ) ++ [Alloc]) with (map (ren_vty ξv ξc) (map toLV Γ ++ [Alloc])) in E
    by (rewrite map_app, !map_map; f_equal; apply map_ext; intros; symmetry; apply (proj1 toL_ren)).
  rewrite nth_error_map in E. rewrite nth_error_map.
  destruct (nth_error (map toLV Γ ++ [Alloc]) x) as [A |] eqn:EA; [| discriminate].
  rewrite (H x A EA). exact E.
Qed.

(* under a type binder *)
Lemma embeds_shiftV ξ Γ Δ : embeds ξ Γ Δ -> embeds ξ (shiftV Γ) (shiftV Δ).
Proof. apply embeds_ren. Qed.

Lemma embeds_shiftC ξ Γ Δ : embeds ξ Γ Δ -> embeds ξ (shiftC Γ) (shiftC Δ).
Proof. apply embeds_ren. Qed.

(* ---------- The library code is typed ---------- *)

Lemma T_AllocT Δ a A B :
  nth_error Δ a = Some Alloc -> A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ Δ ⊢c allocT (var_vl a) A B : TArr (TU (TArr (Dict A) B)) B.
Proof.
  intros E HA HB.
  assert (H : L ∣ [] ∣ Δ ⊢c TAppV (Force (var_vl a)) A : FTy (Dict A)).
  { rewrite <- Alloc_inst. apply T_TAppV; [exact HA |]. constructor. constructor. exact E. }
  rewrite <- (FTy_inst (Dict A) B). apply T_TAppC; [exact HB | exact H].
Qed.

Lemma T_NewT Δ a A B M :
  nth_error Δ a = Some Alloc -> A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ Dict A :: Δ ⊢c M : B ->
  L ∣ [] ∣ Δ ⊢c newT (var_vl a) A B M : B.
Proof.
  intros E HA HB HM. eapply T_App; [exact (T_AllocT _ _ _ _ E HA HB) |].
  constructor. constructor; [apply Dict_ok, HA | exact HM].
Qed.

Lemma T_SendT Δ V A :
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : A -> L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢c sendT V : FTy Tag.
Proof. intros HV. eapply T_App; [constructor; constructor; reflexivity | exact HV]. Qed.

Lemma T_InjT Δ s V A :
  L ∣ [] ∣ Δ ⊢v s : Dict A -> L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : A ->
  L ∣ [] ∣ Δ ⊢v injT s V : TU (FTy Tag).
Proof. intros Hs HV. constructor. eapply T_RecProd; [exact Hs | apply T_SendT, HV]. Qed.

(* in Tag :: RecvTy A :: _, where t and rcv are variables 0 and 1 *)
Lemma T_OptT Δ A B :
  B ∈ᶜ L -> L ∣ [] ∣ Tag :: RecvTy A :: Δ ⊢c optT B : TArr (TU (TArr A B)) (TArr (TU B) B).
Proof.
  intros HB. unfold optT. rewrite <- (Opt_inst A B). apply T_TAppC; [exact HB |].
  eapply T_App; [constructor; constructor; reflexivity | constructor; reflexivity].
Qed.

Lemma T_RecvT Δ A B M N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: Δ ⊢c M : B -> L ∣ [] ∣ Tag :: RecvTy A :: Δ ⊢c N : B ->
  L ∣ [] ∣ Tag :: RecvTy A :: Δ ⊢c recvT A B M N : B.
Proof.
  intros HA HB HM HN. eapply T_App; [eapply T_App; [exact (T_OptT _ _ _ HB) |] |].
  - constructor. constructor; assumption.
  - constructor. exact HN.
Qed.

Lemma T_TagT Δ V B :
  B ∈ᶜ L -> L ∣ [] ∣ Δ ⊢v V : TU (FTy Tag) -> L ∣ [] ∣ Δ ⊢c tagT V B : TArr (TU (TArr Tag B)) B.
Proof. intros HB HV. unfold tagT. rewrite <- (FTy_inst Tag B). apply T_TAppC; [exact HB |]. constructor. exact HV. Qed.

Lemma T_ContT Δ A B M N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: Δ ⊢c M : B -> L ∣ [] ∣ Tag :: RecvTy A :: Δ ⊢c N : B ->
  L ∣ [] ∣ RecvTy A :: Δ ⊢v contT A B M N : TU (TArr Tag B).
Proof. intros HA HB HM HN. constructor. constructor; [apply Tag_ok | apply T_RecvT; assumption]. Qed.

Lemma T_MatchBodyT Δ V A B M N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : TU (FTy Tag) ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: SendTy A :: Δ ⊢c M : B ->
  L ∣ [] ∣ Tag :: RecvTy A :: SendTy A :: Δ ⊢c N : B ->
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢c matchBodyT V A B M N : B.
Proof.
  intros HA HB HV HM HN. eapply T_App; [exact (T_TagT _ _ _ HB HV) | apply T_ContT; assumption].
Qed.

Lemma T_MatchT Δ s V A B M N :
  A ∈ᵛ L -> B ∈ᶜ L ->
  L ∣ [] ∣ Δ ⊢v s : Dict A ->
  L ∣ [] ∣ RecvTy A :: SendTy A :: Δ ⊢v V : TU (FTy Tag) ->
  L ∣ [] ∣ A :: Tag :: RecvTy A :: SendTy A :: Δ ⊢c M : B ->
  L ∣ [] ∣ Tag :: RecvTy A :: SendTy A :: Δ ⊢c N : B ->
  L ∣ [] ∣ Δ ⊢c matchT s V A B M N : B.
Proof. intros HA HB Hs HV HM HN. eapply T_RecProd; [exact Hs | apply T_MatchBodyT; assumption]. Qed.

(* ---------- The translation is typed ---------- *)

Theorem toL_typed :
  (forall ξ Γ V V' A, Γ ⊢v V ⇝[ξ] V' : A -> forall Δ, embeds ξ Γ Δ -> L ∣ [] ∣ Δ ⊢v V' : ⦇A⦈ᵛ) /\
  (forall ξ Γ M M' B, Γ ⊢c M ⇝[ξ] M' : B -> forall Δ, embeds ξ Γ Δ -> L ∣ [] ∣ Δ ⊢c M' : ⦇B⦈ᶜ).
Proof.
  apply tr_ind; intros; cbn [toLV toLC].
  - (* var *) constructor. eapply embeds_var; eassumption.
  - (* true *) constructor.
  - (* false *) constructor.
  - (* pair *) constructor; auto.
  - (* thunk *) constructor; auto.
  - (* inj *) apply (T_InjT _ _ _ ⦇A⦈ᵛ); [apply H | apply H0, embeds_sh2]; assumption.
  - (* force *) constructor. apply H; assumption.
  - (* λ *) constructor; [apply (proj1 toL_ok) | apply H, embeds_up; assumption].
  - (* app *) econstructor; [apply H | apply H0]; assumption.
  - (* ΛX *) constructor. apply H, embeds_shiftV; assumption.
  - (* M[A] *) rewrite toL_vinst. constructor; [apply (proj1 toL_ok) | apply H; assumption].
  - (* ΛX̲ *) constructor. apply H, embeds_shiftC; assumption.
  - (* M[B̲] *) rewrite toL_cinst. constructor; [apply (proj2 toL_ok) | apply H; assumption].
  - (* rec_𝔹 *) constructor; auto.
  - (* rec_× *) econstructor; [apply H | apply H0, embeds_up, embeds_up]; eassumption.
  - (* halt *) constructor. apply H; assumption.
  - (* ℧ *) constructor. apply (proj2 toL_ok).
  - (* fix *) constructor; [apply (proj2 toL_ok) | apply H, embeds_up; assumption].
  - (* new *)
    apply T_NewT; [eapply embeds_alloc; eassumption | apply (proj1 toL_ok) | apply (proj2 toL_ok) |].
    apply H, embeds_up; assumption.
  - (* rec_OSum *)
    apply T_MatchT; [apply (proj1 toL_ok) | apply (proj2 toL_ok) | apply H | apply H0, embeds_sh2
                    | apply H1, embeds_up, embeds_sh3 | apply H2, embeds_sh3]; assumption.
Qed.

(* ---------- L terms translate to themselves ---------- *)

Lemma ren_cm_upV ξ M : ren_cm (up_ren id) id ξ M = ren_cm id id ξ M.
Proof. apply extRen_cm; [intros [|n] | intros n | intros n]; reflexivity. Qed.

Lemma ren_cm_upC ξ M : ren_cm id (up_ren id) ξ M = ren_cm id id ξ M.
Proof. apply extRen_cm; [intros n | intros [|n] | intros n]; reflexivity. Qed.

Theorem toL_L :
  (forall Σ Γ V A, L ∣ Σ ∣ Γ ⊢v V : A -> forall ξ, Γ ⊢v V ⇝[ξ] ren_vl id id ξ V : A) /\
  (forall Σ Γ M B, L ∣ Σ ∣ Γ ⊢c M : B -> forall ξ, Γ ⊢c M ⇝[ξ] ren_cm id id ξ M : B).
Proof.
  apply typed_ind; intros; try discriminate; cbn [ren_vl ren_cm]; unfold_ups;
    rewrite ?rinstId'_vty, ?rinstId'_cty.
  - (* var *) constructor. assumption.
  - (* true *) constructor.
  - (* false *) constructor.
  - (* pair *) constructor; auto.
  - (* thunk *) constructor; auto.
  - (* force *) constructor; auto.
  - (* λ *) pose proof (TR_Lam ξ Γ A M _ B (H (up_ren ξ))) as T. rewrite (proj1 toL_id A o) in T. exact T.
  - (* app *) econstructor; auto.
  - (* ΛX *) rewrite ren_cm_upV. constructor. auto.
  - (* M[A] *) pose proof (TR_TAppV ξ Γ M _ B A (H ξ)) as T. rewrite (proj1 toL_id A o) in T. exact T.
  - (* ΛX̲ *) rewrite ren_cm_upC. constructor. auto.
  - (* M[B̲] *) pose proof (TR_TAppC ξ Γ M _ B B' (H ξ)) as T. rewrite (proj2 toL_id B' o) in T. exact T.
  - (* rec_𝔹 *) constructor; auto.
  - (* rec_× *) econstructor; auto.
  - (* halt *) constructor; auto.
  - (* ℧ *) constructor.
  - (* fix *) pose proof (TR_Fix ξ Γ B M _ (H (up_ren ξ))) as T. rewrite (proj2 toL_id B o) in T. exact T.
Qed.
