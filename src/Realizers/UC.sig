-- The realizers: untyped CBPV with booleans, pairs, natural numbers, error, recursion, undelimited control and a
-- scripted binary choice. L terms are realized by erasing their types (ΛX. M and M[A] erase to M).
-- Variable sort: uv (value variables).

nat : Type

uv : Type
uc : Type

-- values
UTru   : uv
UFls   : uv
UPair  : uv -> uv -> uv
-- natural numbers: data for the name library (L programs never use them)
UZero  : uv
USucc  : uv -> uv
UThunk : uc -> uv

-- computations
UForce   : uv -> uc
ULam     : (bind uv in uc) -> uc
UApp     : uc -> uv -> uc
URecB    : uv -> uc -> uc -> uc
URecProd : uv -> (bind uv,uv in uc) -> uc
URecNat  : uv -> uc -> (bind uv in uc) -> uc
UHalt    : uv -> uc
UErr     : uc
UFix     : (bind uv in uc) -> uc
-- recursion unfolded at most n times (n = 0 loops): the approximants of UFix, for unwinding
UFixN    : nat -> (bind uv in uc) -> uc

-- control: catch x. M binds x to an escape for the current stack and runs M under that stack;
-- abort M discards the whole stack and runs M
UCatch   : (bind uv in uc) -> uc
UAbort   : uc -> uc

-- choice: choose M N reads the next bit of the script, taking N on true and M on false or when
-- the script is exhausted
UChoose  : uc -> uc -> uc
