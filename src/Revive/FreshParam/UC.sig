-- Untyped CBPV with booleans, pairs, error and recursion: the realizers of the PL model.
-- PL terms are realized by erasing their types (ΛX. M and M[A] erase to M).
-- Variable sort: uv (value variables).

nat : Type

uv : Type
uc : Type

UTru   : uv
UFls   : uv
UPair  : uv -> uv -> uv
UThunk : uc -> uv

UForce   : uv -> uc
ULam     : (bind uv in uc) -> uc
UApp     : uc -> uv -> uc
URecB    : uv -> uc -> uc -> uc
URecProd : uv -> (bind uv,uv in uc) -> uc
UHalt    : uv -> uc
UErr     : uc
UFix     : (bind uv in uc) -> uc
-- recursion unfolded at most n times (n = 0 loops): the approximants of UFix, for unwinding
UFixN    : nat -> (bind uv in uc) -> uc
