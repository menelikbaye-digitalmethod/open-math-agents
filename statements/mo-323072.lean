import Mathlib

/-!
The question asks how small the discriminant of a number field of degree d with Galois group S_d
can be. This file states the classical general lower bound, Minkowski's: a number field K of degree
n > 1 has |disc K| ≥ (4/9)(3π/4)ⁿ.

Source: https://mathoverflow.net/questions/323072
-/

namespace OMA.S_mo_323072

/-- Minkowski's lower bound for the discriminant of a number field. -/
theorem main : ∀ (K : Type) [Field K] [NumberField K], 1 < Module.finrank ℚ K →
    (4 / 9 : ℝ) * (3 * Real.pi / 4) ^ Module.finrank ℚ K ≤ |NumberField.discr K| := by
  sorry

end OMA.S_mo_323072
