import Mathlib

/-!
# If n is a multiperfect number, then necessarily does one of its prime factors p satisfy p || n?

Source: https://mathoverflow.net/questions/368675
Credit: @JeremyDevs

Question (MathOverflow 368675, 2020). If `n` is a multiperfect number, then necessarily does one
of its prime factors `p` satisfy `p ∥ n` (i.e. `p` divides `n` exactly once)? This was observed
for all multiperfect numbers in the known lists.

`main` states the affirmative answer.

Conventions:
* A multiperfect number is an integer `n > 1` with `n ∣ σ(n)`, where `σ` is the sum of divisors
  (`ArithmeticFunction.sigma 1`). The trivial case `n = 1` (which has no prime factor) is
  excluded; perfect numbers (`σ(n) = 2n`) are included.
* `p ∥ n` is `n.factorization p = 1`.
-/

namespace OMA.S_mo_368675

/-- Every multiperfect number `n > 1` has a prime factor dividing it exactly once. -/
theorem main : ∀ n : ℕ, 1 < n → n ∣ ArithmeticFunction.sigma 1 n →
    ∃ p : ℕ, p.Prime ∧ n.factorization p = 1 := by
  sorry

end OMA.S_mo_368675
