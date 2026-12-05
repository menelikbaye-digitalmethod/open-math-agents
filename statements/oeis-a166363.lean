import Mathlib

/-!
# OEIS A166363: a base-two logarithm upper bound on prime gaps

Source: https://oeis.org/A166363
Credit: Hal M. Switkay

The entry counts primes in intervals built from the natural logarithm. Its
August 2023 comment conjectures the concrete upper bound `(log₂ p)^2` on the
gap from a prime `p` to its successor. The base-two logarithm is written as a
quotient of natural logarithms.
-/

namespace OMA.S_oeis_a166363

/-- The conjectured bound for every pair of consecutive primes. -/
theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (q : ℝ) - p ≤ (Real.log p / Real.log 2) ^ 2 := by
  sorry

end OMA.S_oeis_a166363
