import Mathlib

/-!
The question asks for criteria that recognize Dedekind domains. This file states the basic example
such criteria are tested on: the ring of integers of every number field is a Dedekind domain.

Source: https://mathoverflow.net/questions/265564
-/

namespace OMA.S_mo_265564

/-- The ring of integers of a number field is a Dedekind domain. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], IsDedekindDomain (NumberField.RingOfIntegers K) := by
  sorry

end OMA.S_mo_265564
