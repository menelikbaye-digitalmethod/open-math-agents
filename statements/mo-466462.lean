import Mathlib

/-!
The question asks about the asymptotics of ϑ(x + y) − ϑ(x), where ϑ(x) = Σ_{p ≤ x} log p is
Chebyshev's function. This file states Chebyshev's classical upper bound in product form: the
product of all primes p ≤ n is at most 4ⁿ, that is, ϑ(n) ≤ n log 4.

Source: https://mathoverflow.net/questions/466462
-/

namespace OMA.S_mo_466462

/-- The product of the primes up to n is at most 4ⁿ. -/
theorem main : ∀ n : ℕ, primorial n ≤ 4 ^ n := by
  sorry

end OMA.S_mo_466462
