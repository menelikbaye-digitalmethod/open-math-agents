import Mathlib

/-!
# OEIS A073751: Ratios of consecutive colossally abundant numbers

Source: https://oeis.org/A073751
Credit: Sudharsan Rajendiran

A073751 lists the primes that, multiplied in order, yield the colossally abundant numbers
A004490 (`2, 6, 12, 60, 120, 360, 2520, ...`), i.e. the ratios of consecutive colossally abundant
numbers. The entry notes that this assumes the ratio of consecutive colossally abundant numbers is
always prime, which is implied by a conjecture mentioned in Lagarias's paper (it follows from the
four exponentials conjecture); Alaoglu and Erdős proved that the ratio is a prime or a product of
two distinct primes, and the ratio is prime for at least the first `10^7` terms. We state the
conjecture that the ratio is always a prime.

Conventions: following A004490, `m` is colossally abundant if `m > 1` and there is a real
`ε > 0` with `σ(m) / m^(1+ε) ≥ σ(k) / k^(1+ε)` for all `k > 1` (`σ` = `ArithmeticFunction.sigma 1`,
real powers `Real.rpow`). Consecutive means that no colossally abundant number lies strictly
between them. (A numerical check of this definition, with `k` up to `2 * 10^5`, gives exactly
`2, 6, 12, 60, 120, 360, 2520, 5040` below 6000.)
-/

namespace OMA.S_oeis_a073751

open ArithmeticFunction

/-- `m` is a colossally abundant number (A004490). -/
def IsCA (m : ℕ) : Prop :=
  1 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, 1 < k →
    (sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤ (sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε)

/-- Conjecture: the quotient of two consecutive colossally abundant numbers is a prime. -/
theorem main : ∀ m n : ℕ, IsCA m → IsCA n → m < n → (∀ k, m < k → k < n → ¬ IsCA k) →
    ∃ p : ℕ, p.Prime ∧ n = m * p := by
  sorry

end OMA.S_oeis_a073751
