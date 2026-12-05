import Mathlib

/-!
The question asks how the class number of a number field relates to that of its Galois closure.
This file states the classical fact that makes class numbers defined: the ideal class group of the
ring of integers of a number field is finite.

Source: https://mathoverflow.net/questions/250094
-/

namespace OMA.S_mo_250094

/-- The class group of a number field is finite. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], Finite (ClassGroup (NumberField.RingOfIntegers K)) := by
  sorry

end OMA.S_mo_250094
