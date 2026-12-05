import OMAReductions.R_SkewesNumber_skewes_crossover_known_bounds_R2
import Mathlib

-- Reduction of SkewesNumber.skewes_crossover_known_bounds.R2.H1
-- Credit: @vantawhiteout
-- Splits the bounded prime range at 10^10 into a smaller and a larger part.

namespace OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p → p ≤ 10 ^ 10 → Chebyshev.theta p ≤ p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 10 < p → p ≤ 10 ^ 19 → Chebyshev.theta p ≤ p

theorem main : H1 → H2 → OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2.H1 := by
  intro h1 h2 p hp hlo hhi
  by_cases h : p ≤ 10 ^ 10
  · exact h1 p hp hlo h
  · exact h2 p hp (by omega) hhi

end OMA.R_SkewesNumber_skewes_crossover_known_bounds_R2_H1_R1
