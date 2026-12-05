import Mathlib

/-! Source: https://mathoverflow.net/questions/292725 -/

open Polynomial

namespace OMA.S_mo_292725

/-- Over an integrally closed domain, an irreducible polynomial that takes
a unit value at an element of the domain remains irreducible over its
fraction field, without a condition on the leading coefficient. -/
theorem main : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] (f : R[X]) (a : R),
    Irreducible f → IsUnit (f.eval a) → Irreducible (f.map (algebraMap R K)) := by sorry

end OMA.S_mo_292725
