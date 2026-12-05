import Mathlib
/-! # Functions with null derivative
https://mathoverflow.net/questions/105715
-/
namespace OMA.S_mo_105715
/-- A compatible real normed algebra structure is sufficient: restrict the differential
 to the real scalars and use the real mean value inequality. -/
theorem main : ∀ (K : Type*) [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    (f : K → K), (∀ x, HasDerivAt f 0 x) → ∀ x y, f x = f y := by sorry
end OMA.S_mo_105715
