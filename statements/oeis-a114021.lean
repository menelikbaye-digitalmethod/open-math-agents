import Mathlib

/-!
# A114021: semiprimes in short intervals

Source: https://oeis.org/A114021

The entry counts semiprimes `m` satisfying `n < m < n + sqrt(n)` and
conjectures that this count is positive for every `n > 37`.  The theorem
below states the existence formulation directly; it makes no uniform
choice of the semiprime.
-/

namespace OMA.S_oeis_a114021

/-- A semiprime is a product of two primes, repetitions allowed. -/
def IsSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q

/-- Every interval `(n, n + sqrt(n))` with `n > 37` contains a semiprime. -/
theorem main : ∀ n : ℕ, 37 < n →
    ∃ m : ℕ, IsSemiprime m ∧ (n : ℝ) < m ∧ (m : ℝ) < n + Real.sqrt n := by
  sorry

end OMA.S_oeis_a114021
