(* Notation for types and terms, in L_scope, bound to vty, cty, vl and cm: an argument of
   one of these types is read in L_scope without a %L. Variables are de Bruijn indices,
   so a binder names no variable: in λ A, M the bound variable is #0.

     types         𝔹    A × A'    U B̲    Obs    A → B̲    ∀ᵛ B̲    ∀ᶜ B̲    #ᵛ n    #ᶜ n
     values        # n    ⦅ V , W ⦆    thunk M
     computations  force V    λ A, M    M · V    Λᵛ M    M ·ᵛ A    Λᶜ M    M ·ᶜ B̲
                   ifᵇ V then M else N    unpair V in M    halt V    ℧    μ B̲, M
                   new A, M
     substitution  M.[V/𝑥]ᶜ    M.[V, W/𝑥, 𝑦]ᶜ    M.[A/𝑋]ᶜ    M.[B̲/𝑋̲]ᶜ    B̲.[A/𝑋]    B̲.[B̲'/𝑋̲]
     weakening     M.[↑𝑥]ᶜ    M.[↑𝑋]ᶜ    M.[↑𝑋̲]ᶜ    V.[↑𝑥]ᵛ    V.[↑𝑥, 𝑦]ᵛ

   Not part of Syntax.v: U, Obs, thunk, force, halt, new and unpair become keywords, as
   do the math-italic 𝑥, 𝑦, 𝑋, 𝑋̲ (not the ASCII letters), so a file that names a variable
   with one of them leaves this file out. *)

Require Import core unscoped.
From Revive.FreshParam.Language Require Import Syntax.

Declare Scope L_scope.
Delimit Scope L_scope with L.
Bind Scope L_scope with vty cty vl cm.

(* variables *)
Notation "# n" := (var_vl n) (at level 0, n at level 0, format "# n") : L_scope.
Notation "#ᵛ n" := (var_vty n) (at level 0, n at level 0, format "#ᵛ n") : L_scope.
Notation "#ᶜ n" := (var_cty n) (at level 0, n at level 0, format "#ᶜ n") : L_scope.

(* types *)
Notation "'𝔹'" := TBool (at level 0) : L_scope.
Notation "'Obs'" := TObs (at level 0) : L_scope.
Notation "A × A'" := (TProd A A') (at level 40, left associativity) : L_scope.
Notation "'U' B" := (TU B) (at level 10, B at level 9) : L_scope.
Notation "A → B" := (TArr A B) (at level 99, right associativity) : L_scope.
Notation "'∀ᵛ' B" := (TAllV B) (at level 200, B at level 200) : L_scope.
Notation "'∀ᶜ' B" := (TAllC B) (at level 200, B at level 200) : L_scope.

(* values *)
Notation "⦅ V , W ⦆" := (VPair V W) (at level 0, V at level 200, W at level 200) : L_scope.
Notation "'thunk' M" := (VThunk M) (at level 10, M at level 9) : L_scope.

(* computations *)
Notation "'force' V" := (Force V) (at level 10, V at level 9) : L_scope.
Notation "'λ' A , M" := (Lam A M) (at level 200, A at level 200, M at level 200) : L_scope.
Notation "M · V" := (App M V) (at level 10, left associativity, V at level 9) : L_scope.
Notation "'Λᵛ' M" := (TLamV M) (at level 200, M at level 200) : L_scope.
Notation "M ·ᵛ A" := (TAppV M A) (at level 10, left associativity, A at level 9) : L_scope.
Notation "'Λᶜ' M" := (TLamC M) (at level 200, M at level 200) : L_scope.
Notation "M ·ᶜ B" := (TAppC M B) (at level 10, left associativity, B at level 9) : L_scope.
Notation "'ifᵇ' V 'then' M 'else' N" := (RecB V M N) (at level 200, V at level 200, M at level 200, N at level 200) : L_scope.
Notation "'unpair' V 'in' M" := (RecProd V M) (at level 200, V at level 200, M at level 200) : L_scope.
Notation "'halt' V" := (Halt V) (at level 10, V at level 9) : L_scope.
Notation "℧" := Err (at level 0) : L_scope.
Notation "'μ' B , M" := (Fix B M) (at level 200, B at level 200, M at level 200) : L_scope.
Notation "'new' A , M" := (New A M) (at level 200, A at level 200, M at level 200) : L_scope.

(* substitution for the innermost variable, written as in the paper with a dot before the
   bracket (a bare M[…] would clash with list literals). The superscript says what is
   substituted into: ᶜ a computation; none, a computation type. In M.[V, W/𝑥, 𝑦]ᶜ, 𝑥 is
   #1 and 𝑦 is #0, as bound by unpair. *)
Notation "M .[ V / '𝑥' ]ᶜ" := (vsubst1 M V)
  (at level 2, left associativity, V at level 30, format "M .[ V / 𝑥 ]ᶜ") : L_scope.
Notation "M .[ V , W / '𝑥' , '𝑦' ]ᶜ" := (vsubst2 M V W)
  (at level 2, left associativity, V at level 30, W at level 30, format "M .[ V ,  W / 𝑥 , 𝑦 ]ᶜ") : L_scope.
Notation "M .[ A / '𝑋' ]ᶜ" := (tsubstV M A)
  (at level 2, left associativity, A at level 30, format "M .[ A / 𝑋 ]ᶜ") : L_scope.
Notation "M .[ B / '𝑋̲' ]ᶜ" := (tsubstC M B)
  (at level 2, left associativity, B at level 30, format "M .[ B / 𝑋̲ ]ᶜ") : L_scope.
Notation "B .[ A / '𝑋' ]" := (vinst B A)
  (at level 2, left associativity, A at level 30, format "B .[ A / 𝑋 ]") : L_scope.
Notation "B .[ B' / '𝑋̲' ]" := (cinst B B')
  (at level 2, left associativity, B' at level 30, format "B .[ B' / 𝑋̲ ]") : L_scope.

(* weakening: shift past one new variable 𝑥, 𝑋 or 𝑋̲ (or two, 𝑥 and 𝑦, for a value) *)
Notation "M .[ ↑ '𝑥' ]ᶜ" := (ren_cm id id shift M)
  (at level 2, left associativity, format "M .[ ↑ 𝑥 ]ᶜ") : L_scope.
Notation "M .[ ↑ '𝑋' ]ᶜ" := (ren_cm shift id id M)
  (at level 2, left associativity, format "M .[ ↑ 𝑋 ]ᶜ") : L_scope.
Notation "M .[ ↑ '𝑋̲' ]ᶜ" := (ren_cm id shift id M)
  (at level 2, left associativity, format "M .[ ↑ 𝑋̲ ]ᶜ") : L_scope.
Notation "V .[ ↑ '𝑥' ]ᵛ" := (ren_vl id id shift V)
  (at level 2, left associativity, format "V .[ ↑ 𝑥 ]ᵛ") : L_scope.
Notation "V .[ ↑ '𝑥' , '𝑦' ]ᵛ" := (ren_vl id id sh2 V)
  (at level 2, left associativity, format "V .[ ↑ 𝑥 , 𝑦 ]ᵛ") : L_scope.
