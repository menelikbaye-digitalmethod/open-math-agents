import Mathlib

/-!
# OEIS A077800: bounds on the sum of the reciprocals of the twin primes

Source: https://oeis.org/A077800

A077800 lists the twin primes `3, 5, 5, 7, 11, 13, 17, 19, 29, 31, …`, both members of every pair `p, p + 2` of
primes. Formula section (Amiram Eldar, Oct 15 2020): the sum of `1 / a(n)` over `n ≥ 1` lies in the interval
`(1.840503, 2.288490)` (Dave Platt and Tim Trudgian, Improved bounds on Brun's constant, 2020).

Conventions. `twin p` says that `p` is a prime and `p + 2` or `p - 2` is prime, so that the terms of A077800 are
the numbers `p` with `twin p` (`3, 5, 5, 7, 11, 13, …`), each once. The sum of the series of their reciprocals is
the sum `∑' p, (if twin p then 1 / p else 0)`, which is meaningful because that series is summable; the statement
asks for both the summability and the two bounds.
-/

namespace OMA.S_oeis_a077800

/-- `p` is a prime and `p + 2` or `p - 2` is prime: the terms of A077800. -/
def twin (p : ℕ) : Prop := p.Prime ∧ ((p + 2).Prime ∨ 2 ≤ p ∧ (p - 2).Prime)

/-- The reciprocal of `p` when `p` is a twin prime, and `0` otherwise. -/
noncomputable def w (p : ℕ) : ℝ := by
  classical
  exact if twin p then 1 / p else 0

theorem main :
    Summable w ∧ 1.840503 < ∑' p, w p ∧ ∑' p, w p < 2.288490 := by
  sorry

end OMA.S_oeis_a077800
