import Mathlib

/-! # Regularization of the area under hyperbola
https://mathoverflow.net/questions/389694
-/

namespace OMA.S_mo_389694

open Filter MeasureTheory
open scoped Topology

/-- The Hadamard finite part with the upper cutoff in the horizontal coordinate. -/
theorem main :
    Tendsto (fun R : ℝ =>
      (∫ x in (1 : ℝ)..R, Real.sqrt (x ^ 2 - 1)) - R ^ 2 / 2 + Real.log R / 2)
      atTop (𝓝 (-(1 : ℝ) / 4 - Real.log 2 / 2)) := by sorry

end OMA.S_mo_389694
