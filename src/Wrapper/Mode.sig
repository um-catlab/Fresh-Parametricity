-- Modes: the interface at which the simulation relates a left and a right term.
-- A mode is a type of L_OSum with two extra forms: MPend κ (the left term takes an extra,
-- ignored case argument before it behaves at κ) and its use under ∀ as the junk universal.

md : Type
mc : Type

MBool : md
MProd : md -> md -> md
MU    : mc -> md
MCase : md -> md
MOSum : md

MObs  : mc
MArr  : md -> mc -> mc
MAll  : (bind md in mc) -> mc
MAllC : (bind mc in mc) -> mc
MPend : mc -> mc
