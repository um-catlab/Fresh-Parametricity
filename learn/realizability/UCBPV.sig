-- Untyped CBPV
uvl : Type
ucm : Type

-- values
UUnit  : uvl
UPair  : uvl -> uvl -> uvl
UThunk : ucm -> uvl
UInl   : uvl -> uvl
UInr   : uvl -> uvl

-- computations
UForce : uvl -> ucm
ULam   : (bind uvl in ucm) -> ucm
UApp   : ucm -> uvl -> ucm
URet   : uvl -> ucm
UBind  : ucm -> (bind uvl in ucm) -> ucm
URecProd : uvl -> (bind uvl,uvl in ucm) -> ucm
UCase    : uvl -> (bind uvl in ucm) -> (bind uvl in ucm) -> ucm
