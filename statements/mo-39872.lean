import Mathlib

/-!
The question asks whether Dependent Choice is equivalent to the statement that every principal ideal
domain is factorial. This file states that statement itself, as a theorem: every principal ideal
domain is a unique factorization domain.

Source: https://mathoverflow.net/questions/39872
-/

namespace OMA.S_mo_39872

/-- Every principal ideal domain is a unique factorization domain. -/
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R], UniqueFactorizationMonoid R := by
  sorry

end OMA.S_mo_39872
