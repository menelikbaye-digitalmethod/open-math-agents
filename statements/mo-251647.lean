import Mathlib

namespace OMA.S_mo_251647

/-- MathOverflow 251647 asks for a bounded plane sequence with a lower
bound on the product of the two coordinate differences for every pair. -/
theorem main :
    ∃ (B : ℝ) (x y : ℕ → ℝ),
      0 < B ∧ (∀ n, |x n| ≤ B ∧ |y n| ≤ B) ∧
      ∀ n m : ℕ, n ≠ m →
        1 / |(n : ℝ) - (m : ℝ)| ≤ |x n - x m| * |y n - y m| := by
  sorry

end OMA.S_mo_251647
