import Mathlib

/-!
# A309498: Least k > 0 such that 4 * p^2 * k^2 + 1 is prime, for p = prime(n)

Source: https://oeis.org/A309498

The Generalized Dickson Conjecture implies that every positive integer `k` occurs infinitely many
times as the least positive integer with `4 * p^2 * k^2 + 1` prime.
-/

namespace OMA.S_oeis_a309498

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      {p : ℕ | p.Prime ∧ (4 * p ^ 2 * k ^ 2 + 1).Prime ∧
        ∀ j : ℕ, 1 ≤ j → j < k → ¬ (4 * p ^ 2 * j ^ 2 + 1).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a309498
