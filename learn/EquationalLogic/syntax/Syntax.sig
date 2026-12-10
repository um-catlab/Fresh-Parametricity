-- Pure Polymorphic CBPV 
-- A := X | Unit | A * A | U B | A + A
-- B := A -> B | \forall X . B | F A

vty : Type
cty : Type
vl  : Type
cm  : Type

-- value types
TUnit : vty
TProd : vty -> vty -> vty
TU    : cty -> vty
TSum  : vty -> vty -> vty

-- computation types
TArr  : vty -> cty -> cty
TAllV : (bind vty in cty) -> cty
TF : vty -> cty

-- values
VUnit  : vl
VPair  : vl -> vl -> vl
VThunk : cm -> vl
VInl   : vl -> vl
VInr   : vl -> vl

-- computations
Force   : vl -> cm
Lam     : vty -> (bind vl in cm) -> cm
App     : cm -> vl -> cm
TLamV   : (bind vty in cm) -> cm
TAppV   : cm -> vty -> cm
Ret     : vl -> cm
Bind    : cm -> (bind vl in cm) -> cm
RecProd : vl -> (bind vl,vl in cm) -> cm
Case    : vl -> (bind vl in cm) -> (bind vl in cm) -> cm

-- ---------- A simple higher-order logic over the language ----------
-- Logical types:  τ ::= Prop | A → τ | τ → τ
-- Propositions are logical terms of type Prop. Computations enter the
-- logic as thunks: M =_B N := thunk M =_{U B} thunk N.
-- The other connectives (⊥, ⊤, ¬, ∧, ∨, ⇔, ∃) are defined from ∀p:Prop.

lty : Type
ltm : Type

-- logical types
LProp : lty
LArrV : vty -> lty -> lty
LArrL : lty -> lty -> lty

-- logical terms: λ and application over values and over logical terms
LLamV : vty -> (bind vl in ltm) -> ltm
LAppV : ltm -> vl -> ltm
LLamL : lty -> (bind ltm in ltm) -> ltm
LAppL : ltm -> ltm -> ltm

-- propositions: equality, implication, and ∀ over values, logical terms
-- and value types
PEq   : vty -> vl -> vl -> ltm
PImp  : ltm -> ltm -> ltm
PAllV : vty -> (bind vl in ltm) -> ltm
PAllL : lty -> (bind ltm in ltm) -> ltm
PAllT : (bind vty in ltm) -> ltm
