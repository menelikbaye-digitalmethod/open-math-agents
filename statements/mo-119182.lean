import Mathlib

/-! Source: https://mathoverflow.net/questions/119182 -/

namespace OMA.S_mo_119182

noncomputable def a (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | p + 1 => 1 + ((p : ℝ) + 1) / q * a q p

noncomputable def b (q : ℝ) : ℕ → ℝ
  | 0 => 2 / q
  | p + 1 => 2 / q * a q (p + 1) + ((p : ℝ) + 1) / q * b q p

/-- An exact formula for M(n-1) in the coupled recurrences, using coefficients that depend only on n. -/
theorem main : ∀ (n : ℕ) (M N : ℕ → ℝ), 2 ≤ n →
  (N 0 = 1 + ((n : ℝ) - 1) / n * M (n - 1)) →
  (M 1 = 1 + ((n : ℝ) - 2) / n * M (n - 1) + (2 : ℝ) / n * N 0) →
  (∀ p : ℕ, 1 ≤ p → p ≤ n - 2 →
    N p = 1 + ((n : ℝ) - p - 1) / n * M (n - 1) + (p : ℝ) / n * N (p - 1)) →
  (∀ p : ℕ, 2 ≤ p → p ≤ n - 1 →
    M p = 1 + ((n : ℝ) - p - 1) / n * M (n - 1) +
      (2 : ℝ) / n * N (p - 1) + ((p : ℝ) - 1) / n * M (p - 1)) →
  M (n - 1) = (n : ℝ) * (1 + a n (n - 2) / b n (n - 2)) := by sorry

end OMA.S_mo_119182
