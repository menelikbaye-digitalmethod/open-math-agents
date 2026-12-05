import Mathlib

/-!
The question asks for the fastest ways to compute the class number of a number field. This file
states the theorem that makes the class number a well-defined finite number: the ideal class group
of the ring of integers of a number field is finite.

Source: https://mathoverflow.net/questions/298906
-/

namespace OMA.S_mo_298906

/-- The class group of the ring of integers of a number field is finite. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], Finite (ClassGroup (NumberField.RingOfIntegers K)) := by
  sorry

end OMA.S_mo_298906
