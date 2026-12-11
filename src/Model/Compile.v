(* Compiling L_OSum into the realizers.
   L_OSum is L plus a name library, alloc : Alloc (Language/ToL.v):
     Tag     := U (F 1)
     Opt A   := F (A + 1)
     Dict A  := U (A → F Tag) × U (Tag → Opt A)      (send, recv) for one case name
     Alloc   := U (∀X. F (Dict X))                   a fresh case name, for any payload type X
   The compilation extends erasure (Erase.v) with a library: a realizer for alloc, and a
   realizer for each run-time case name σₙ, both closed. Every construct of L is erased as
   before. Each construct of L_OSum becomes the erasure of its library code below; type
   applications erase to nothing, so the code needs no types:
     ⌊σₙ⌋⁺                       = cₙ
     ⌊inj s V⌋⁺                  erases  thunk (unpair s as (snd, rcv) in (force snd) V)
     ⌊new_A k. M⌋⁺               erases  (force alloc) [A] [B̲] (thunk (λk : Dict A. M))
     ⌊rec_OSum s, V {x. M | N}⌋⁺ erases  unpair s as (snd, rcv) in
                                           (force V) [B̲] (thunk (λt : Tag.
                                             (force rcv) t [B̲] (thunk (λx : A. M)) (thunk N)))
   where s : Case A and the construct has type B̲. The library code is that of the typed
   translation of L_OSum into L with a free alloc (Language/ToLTerm.v), so compiling is
   translating and then erasing, with alloc's variable read as the library's alloc
   (ToLErase.v). The compilation itself is kept for the states of Replay/, which hold
   run-time case names. *)

From Stdlib Require Import List.
Require Import core unscoped.
From Revive.FreshParam.Model Require Export Erase.
Import ListNotations.

(* the name library: a realizer for alloc, and one for each run-time case name *)
Record lib := mkLib { lalloc : uv; lcase : nat -> uv }.

(* the library code, erased *)

(* thunk (rec_× s {snd, rcv. (force snd) V}) *)
Definition injU (s V : uv) : uv := UThunk (URecProd s (UApp (UForce (var_uv 1)) (ren_uv sh2 V))).

(* (force alloc) (thunk (λk. M)) *)
Definition newU (a : uv) (M : uc) : uc := UApp (UForce a) (UThunk (ULam M)).

(* rec_× s {snd, rcv. (force V) (thunk (λt. (force rcv) t (thunk (λx. M)) (thunk N)))} *)
Definition recOSumU (s V : uv) (M N : uc) : uc :=
  URecProd s
    (UApp (UForce (ren_uv sh2 V))
          (UThunk (ULam (UApp (UApp (UApp (UForce (var_uv 1)) (var_uv 0))
                                     (UThunk (ULam (ren_uc (up_ren sh3) M))))
                               (UThunk (ren_uc sh3 N)))))).

Fixpoint compV (l : lib) (V : vl) : uv :=
  match V with
  | var_vl n => var_uv n
  | VTru => UTru
  | VFls => UFls
  | VPair V W => UPair (compV l V) (compV l W)
  | VThunk M => UThunk (compC l M)
  | VCase n => lcase l n
  | VInj s V => injU (compV l s) (compV l V)
  end
with compC (l : lib) (M : cm) : uc :=
  match M with
  | Force V => UForce (compV l V)
  | Lam _ M => ULam (compC l M)
  | App M V => UApp (compC l M) (compV l V)
  | TLamV M | TLamC M => compC l M
  | TAppV M _ => compC l M
  | TAppC M _ => compC l M
  | RecB V M N => URecB (compV l V) (compC l M) (compC l N)
  | RecProd V M => URecProd (compV l V) (compC l M)
  | Halt V => UHalt (compV l V)
  | Err => UErr
  | Fix _ M => UFix (compC l M)
  | New _ M => newU (lalloc l) (compC l M)
  | RecOSum s V M N => recOSumU (compV l s) (compV l V) (compC l M) (compC l N)
  end.
