import Mathlib

/-!
# A disk landing completely on a square cloth

Source: https://math.stackexchange.com/questions/2908755

Use the diameter of one centimeter given in the question body. Place the cloth at
the square with both coordinates between zero and two. The closed disk fits
exactly when both center coordinates are between one half and three halves.
The question specifies no probability law for the center. Its possible answers,
over all Borel probability laws for that center, constitute the interval [0, 1].
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mse_2908755

/-- Centers of disks of radius one half wholly contained in the cloth. -/
def favorableCenters : Set (ℝ × ℝ) :=
  Set.Icc (1 / 2) (3 / 2) ×ˢ Set.Icc (1 / 2) (3 / 2)

theorem main : ∀ p : ℝ≥0∞,
    (∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧ μ favorableCenters = p) ↔ p ≤ 1 := by
  sorry

end OMA.S_mse_2908755
