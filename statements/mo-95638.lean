import Mathlib

/-!
The question asks for the function field analogue of the discriminant of a number field. This file
states the number field theorem whose analogue is sought, Minkowski's: every number field K ≠ ℚ has
|disc K| > 2.

Source: https://mathoverflow.net/questions/95638
-/

namespace OMA.S_mo_95638

/-- Minkowski: a number field of degree n > 1 has |disc K| > 2. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], 1 < Module.finrank ℚ K →
    2 < |NumberField.discr K| := by
  sorry

end OMA.S_mo_95638
