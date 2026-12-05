import Mathlib

/-!
# The quantitative Goldbach conjecture in OEIS A152451

Source: https://oeis.org/A152451
Credit: @Mob1K7105

Every even integer at least six has a Goldbach partition whose smaller prime
is bounded by a constant times `(log n)^2 * log (log n)`. The logarithmic factor
is positive on this range, so one constant can absorb the finite initial range
of the asymptotic bound in the source.
-/

namespace OMA.S_oeis_a152451

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n → Even n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p + q = n ∧
        (p : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a152451
