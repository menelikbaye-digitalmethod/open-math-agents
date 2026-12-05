import Mathlib

/-!
# A388012: numbers k with sigma(k)/k >= 5/3

Source: https://oeis.org/A388012
Credit: @jarrettbranch

A388012 lists the numbers `k` with `sigma(k)/k >= 5/3`. The entry records: *It is not known
whether sigma(k)/k = 5/3 for any k, so conjecturally, these are all numbers k such that
sigma(k)/k > 5/3. However, if such a k exists, then it must by necessity be an odd square that is a
multiple of 3, but not a multiple of 5 ... Furthermore, 5*k is then an odd perfect number.*

Conventions:
* `sigma` is `ArithmeticFunction.sigma 1`. `sigma(k)/k = 5/3` is `3 * sigma(k) = 5 * k`, for
  positive `k`.
* `main` states the conjecture that no positive `k` has abundancy index exactly `5/3`.
-/

namespace OMA.S_oeis_a388012

/-- OEIS A388012 conjecture: no positive integer `k` has `sigma(k)/k = 5/3`. -/
theorem main : ¬ ∃ k : ℕ, 1 ≤ k ∧ 3 * ArithmeticFunction.sigma 1 k = 5 * k := by
  sorry

end OMA.S_oeis_a388012
