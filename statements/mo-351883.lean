import Mathlib

/-! MathOverflow question 351883: https://mathoverflow.net/questions/351883 -/

namespace OMA.S_mo_351883

open PowerSeries Finset

/-- The recurrence relates positive indices to the preceding row and column.
Only the origin is prescribed, so the formula retains both free boundary rows. -/
theorem main : ∀ a : ℕ → ℕ → ℝ, a 0 0 = 0 →
    (∀ n k, a (n+1) (k+1) = ∑ i ∈ range (n+1),
      ((n.factorial : ℝ) / i.factorial) * a i k) →
    ∀ n, PowerSeries.mk (a n) =
      (∏ j ∈ range n, (C (j : ℝ) + X)) * PowerSeries.mk (a 0) +
      ∑ i ∈ range n, C (a (i+1) 0 - i * a i 0) *
        ∏ j ∈ Ico (i+1) n, (C (j : ℝ) + X) := by sorry

end OMA.S_mo_351883
