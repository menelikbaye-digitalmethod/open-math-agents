import Mathlib

/-!
The question asks about multiplicative groups inside field extensions. This file states the
classical fact about finite ones: every finite subgroup of the multiplicative group of a field is
cyclic.

Source: https://mathoverflow.net/questions/131174
-/

namespace OMA.S_mo_131174

/-- A finite subgroup of the multiplicative group of a field is cyclic. -/
theorem main : ∀ (K : Type) [Field K] (S : Subgroup Kˣ) [Finite S], IsCyclic S := by
  sorry

end OMA.S_mo_131174
