import Mathlib

/-!
# A235334: Numbers n such that for any positive integers (a, b), if a * b = n then a + b is a square.

Source: https://oeis.org/A235334
Credit: @chmillera-hub

The entry records the conjecture that the numbers `n` such that `a + b` is a square for all
positive integers `a` and `b` with `a * b = n` are the products of twin primes, and that
`a * b + 1` is also a perfect square. The entry also remarks that `n` seems to be a product of
twin primes for `n > 3`. The first term `3` is not a product of twin primes, so the statement
below is for `n > 3`, as in that remark.

The second term is `323 = 17 * 19`, where `1 + 323 = 18 ^ 2`, `17 + 19 = 6 ^ 2` and
`323 + 1 = 18 ^ 2`.
-/

namespace OMA.S_oeis_a235334

/-- If `n > 3` and `a + b` is a square for all positive integers `a` and `b` with `a * b = n`,
then `n` is a product of twin primes and `n + 1` is a perfect square. -/
theorem main : ∀ n : ℕ, 3 < n →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) →
    (∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ n = p * (p + 2)) ∧ IsSquare (n + 1) := by
  sorry

end OMA.S_oeis_a235334
