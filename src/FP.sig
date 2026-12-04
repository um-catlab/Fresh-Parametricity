-- L is polymorphic CBPV with error and recursion. L_OSum extends L with Case, OSum, and new.
-- Both languages share this syntax. Typing.v selects the language. The logic for L (PLLogic.v) is at the end.
-- Variable sorts: vty (value type variables X), cty (computation type variables X̲), vl (term variables x).
-- Case names are runtime constants (VName n), not variables.

nat : Type

vty : Type
cty : Type
vl  : Type
cm  : Type

-- value types
TBool : vty
TProd : vty -> vty -> vty
TU    : cty -> vty
TCase : vty -> vty
TOSum : vty
TEx   : (bind vty in vty) -> vty

-- computation types
TObs  : cty
TArr  : vty -> cty -> cty
TAllV : (bind vty in cty) -> cty
TAllC : (bind cty in cty) -> cty

-- values
VTru   : vl
VFls   : vl
VPair  : vl -> vl -> vl
VThunk : cm -> vl
VInj   : vl -> vl -> vl
VName  : nat -> vl
-- pack⟨A', V⟩ at ∃X. A: the ∃ body A, the witness A', the contents V
VPack  : (bind vty in vty) -> vty -> vl -> vl

-- computations
Force   : vl -> cm
Lam     : vty -> (bind vl in cm) -> cm
App     : cm -> vl -> cm
TLamV   : (bind vty in cm) -> cm
TAppV   : cm -> vty -> cm
TLamC   : (bind cty in cm) -> cm
TAppC   : cm -> cty -> cm
RecB    : vl -> cm -> cm -> cm
RecProd : vl -> (bind vl,vl in cm) -> cm
Halt    : vl -> cm
Err     : cm
Fix     : cty -> (bind vl in cm) -> cm
New     : vty -> (bind vl in cm) -> cm
RecOSum : vl -> vl -> (bind vl in cm) -> cm -> cm
-- unpack V as ⟨X, x⟩ in M, annotated with the ∃ body A of V : ∃X. A and the result type B̲ (X ∉ B̲)
Unpack  : (bind vty in vty) -> cty -> vl -> (bind vty,vl in cm) -> cm

-- ---------- The parametricity logic for L ----------
-- Variable sorts added: ltm (logical variables). Computations enter the logic as thunks.

lty : Type
ltm : Type

-- logical types:  τ ::= Prop | A → τ | τ → τ
LProp : lty
LArrV : vty -> lty -> lty
LArrL : lty -> lty -> lty

-- logical terms; propositions are logical terms of type Prop
LLamV  : vty -> (bind vl in ltm) -> ltm
LAppV  : ltm -> vl -> ltm
LLamL  : lty -> (bind ltm in ltm) -> ltm
LAppL  : ltm -> ltm -> ltm
PEq    : vty -> vl -> vl -> ltm
PImp   : ltm -> ltm -> ltm
PAllV  : vty -> (bind vl in ltm) -> ltm
PAllL  : lty -> (bind ltm in ltm) -> ltm
PAllTV : (bind vty in ltm) -> ltm
PAllTC : (bind cty in ltm) -> ltm
-- admissibility of a computation relation R : CRel(B̲, B̲'), a primitive predicate:
-- type formers preserve it, and it licenses fixpoint induction
PAdm   : cty -> cty -> ltm -> ltm
