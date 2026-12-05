import Mathlib

namespace OMA.S_arxiv_2501_15866

noncomputable def partialTheta (q : ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℕ, (q : ℂ) ^ (j * (j + 1) / 2) * z ^ j

/-- Theorem 1 locates the nonreal zeros in the closed right half-plane. -/
theorem main :
    ∀ (q : ℝ), 0 < q → q < 1 → ∀ z : ℂ,
      z.im ≠ 0 → 0 ≤ z.re → partialTheta q z = 0 →
      1 < ‖z‖ ∧ ‖z‖ < 5 := by
  sorry

end OMA.S_arxiv_2501_15866
