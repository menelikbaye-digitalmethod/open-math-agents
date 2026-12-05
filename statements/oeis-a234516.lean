import Mathlib

/-!
# OEIS A234516: composite numbers sorted by decreasing alpha-deviation from primality

Source: https://oeis.org/A234516
Credit: Sudharsan Rajendiran

A234516 lists the composite numbers n sorted by decreasing values of
alpha(n) = log_n(sigma(n)) - log_n(n+1) = log_n(sigma(n)/(n+1)), where sigma is the sum of divisors
(A000203). The entry conjectures that every composite number n has a unique value of alpha(n),
i.e. alpha is injective on the composite numbers. We state this conjecture. (The entry's second
conjecture, comparing A234517 with the records of this sequence, is the conjecture of A234517 and
is not stated here.)

Conventions: alpha(n) = log(sigma(n)/(n+1)) / log(n) over ℝ; a composite number is an n >= 2 that
is not prime.
-/

namespace OMA.S_oeis_a234516

/-- alpha(n) = log_n(sigma(n)/(n+1)). -/
noncomputable def alpha (n : ℕ) : ℝ :=
  Real.log ((ArithmeticFunction.sigma 1 n : ℝ) / ((n : ℝ) + 1)) / Real.log n

theorem main :
    ∀ m n : ℕ, 2 ≤ m → ¬ m.Prime → 2 ≤ n → ¬ n.Prime → m ≠ n → alpha m ≠ alpha n := by
  sorry

end OMA.S_oeis_a234516
