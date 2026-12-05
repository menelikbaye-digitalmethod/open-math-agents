import Mathlib

/-!
# A uniform discrete Sobolev bound for centered differences

Source: https://mathoverflow.net/questions/330944
Credit: @marcusbuffett

The cell values are indexed starting at zero. At internal cells the
centered difference is n / 2 times the difference of the two neighbors.
The estimate uses only these interior differences, so any squared
boundary contributions may also be included in the norm.
-/

namespace OMA.S_mo_330944

noncomputable def discreteNormSq (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((∑ j ∈ Finset.range n, (f j) ^ 2) +
    (n : ℝ) ^ 2 / 4 * ∑ j ∈ Finset.range (n - 2), (f (j + 2) - f j) ^ 2) / n

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (f : ℕ → ℝ) (i : ℕ), i < n →
      |f i| ≤ C * Real.sqrt (discreteNormSq n f) := by sorry

end OMA.S_mo_330944
