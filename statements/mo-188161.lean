import Mathlib

/-!
# Almost-equilateral sets in Banach spaces of logarithmic dimension

Source: https://mathoverflow.net/questions/188161.
The constant depends only on the tolerance. The points are indexed by
Fin n, and the positive lower distance bound forces them to be distinct.
-/

namespace OMA.S_mo_188161

theorem main :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
          [CompleteSpace X] [FiniteDimensional ℝ X],
          C * Real.log (n : ℝ) ≤ (Module.finrank ℝ X : ℝ) →
          ∃ x : Fin n → X, ∀ i j : Fin n, i ≠ j →
            1 - ε ≤ ‖x i - x j‖ ∧ ‖x i - x j‖ ≤ 1 + ε := by
  sorry

end OMA.S_mo_188161
