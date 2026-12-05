import OMAReductions.R_oeis_a227760_R1
import Mathlib

-- Reduction oeis-a227760.R1.H1.R1: an almost perfect number (sigma(k) = 2k - 1) is a power of 2.
-- Since 2k - 1 is odd, sigma(k) must be odd. Writing k = 2^a * m with m odd, sigma(2^a) is odd, so
-- sigma(m) is odd, which forces the odd number m to be a square; hence k is a square or twice a
-- square. So every k that is neither a square nor twice a square is excluded outright (H1,
-- elementary), and the open core is the squares and twice-squares (H2).

namespace OMA.R_oeis_a227760_R1_H1_R1

/-- An almost perfect `k ≥ 2` that is neither a square nor twice a square is a power of `2`
(vacuously: none exists). -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ArithmeticFunction.sigma 1 k = 2 * k - 1 → ¬ IsSquare k →
    (¬ ∃ r : ℕ, k = 2 * r ^ 2) → ∃ q : ℕ, k = 2 ^ q

/-- An almost perfect `k ≥ 2` that is a square or twice a square is a power of `2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ArithmeticFunction.sigma 1 k = 2 * k - 1 →
    (IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2) → ∃ q : ℕ, k = 2 ^ q

theorem main : H1 → H2 → OMA.R_oeis_a227760_R1.H1 := by
  intro h1 h2 k hk hs
  by_cases hc : IsSquare k ∨ ∃ r : ℕ, k = 2 * r ^ 2
  · exact h2 k hk hs hc
  · push_neg at hc
    exact h1 k hk hs hc.1 (by push_neg; exact hc.2)

end OMA.R_oeis_a227760_R1_H1_R1
