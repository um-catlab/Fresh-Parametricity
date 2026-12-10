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
