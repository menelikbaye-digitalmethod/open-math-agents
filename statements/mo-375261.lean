import Mathlib

/-!
# Iterating σ on an odd square forever

Source: https://mathoverflow.net/questions/375261
Credit: @jarrettbranch

The question: *Does there exist a natural number m such that σ^{(k)}((2m+1)^2) is an odd square
number for all k ≥ 0?* (`f^{(k)}` is the `k`-th iterate, `σ` the sum of divisors.)

Conventions:
* `m ≥ 1`: for `m = 0` the orbit is constantly `σ(1) = 1`, which is trivial and not intended.
* `main` states the existence asked about. A disproof shows that every orbit eventually leaves the
  odd squares.
-/

namespace OMA.S_mo_375261

/-- The question of mo-375261, stated as existence. -/
theorem main : ∃ m : ℕ, 0 < m ∧ ∀ k : ℕ,
    Odd ((ArithmeticFunction.sigma 1)^[k] ((2 * m + 1) ^ 2)) ∧
      IsSquare ((ArithmeticFunction.sigma 1)^[k] ((2 * m + 1) ^ 2)) := by
  sorry

end OMA.S_mo_375261
