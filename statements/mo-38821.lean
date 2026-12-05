import Mathlib

namespace OMA.S_mo_38821

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-- Density of the excess over the base rate, on the positive half-line. -/
noncomputable def rateDensity (k r : ℝ) (n : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ k * Gamma (n : ℝ) / (Gamma k * Gamma ((n : ℝ) - k)) *
    y ^ ((n : ℝ) - k - 1) / (r + y) ^ (n : ℝ))

theorem main : ∀ (k r : ℝ), 0 < k → 0 < r → (∀ j : ℕ, k ≠ (j : ℝ)) →
    let n := ⌊k⌋₊ + 1
    (∫⁻ y : ℝ in Ioi 0, rateDensity k r n y) = 1 ∧
    ∀ x : ℝ, 0 < x →
      (∫⁻ y : ℝ in Ioi 0, rateDensity k r n y * gammaPDF (n : ℝ) (r + y) x)
        = gammaPDF k r x := by
  sorry

end OMA.S_mo_38821
