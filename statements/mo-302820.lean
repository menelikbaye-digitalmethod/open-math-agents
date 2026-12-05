import Mathlib

/-!
The question asks which quadratic function fields have norm-Euclidean or principal rings of
integers. This file states the base case those rings extend: the polynomial ring K[X] over a field
K is a principal ideal ring.

Source: https://mathoverflow.net/questions/302820
-/

namespace OMA.S_mo_302820

/-- K[X] is a principal ideal ring. -/
theorem main : ∀ (K : Type) [Field K], IsPrincipalIdealRing (Polynomial K) := by
  sorry

end OMA.S_mo_302820
