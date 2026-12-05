import Mathlib

/-!
# A224481: Positive integers x such that x^2 - 34 is the average of a twin prime pair.

Source: https://oeis.org/A224481
Credit: @chmillera-hub

The entry records that the conjecture of Dickson implies that this sequence is infinite. The
statement below is that infinitude.

The number `x ^ 2 - 34` is the average of a twin prime pair when `x ^ 2 - 35` and `x ^ 2 - 33`
are both prime. For `x < 6` the natural number `x ^ 2 - 35` is `0`, which is not prime, so
natural number subtraction does not add terms. The first term is `8`, since `64 - 34 = 30` is
the average of the twin primes 29 and 31.
-/

namespace OMA.S_oeis_a224481

/-- There are infinitely many positive integers `x` such that `x ^ 2 - 35` and `x ^ 2 - 33` are
both prime. -/
theorem main : {x : ℕ | 0 < x ∧ (x ^ 2 - 35).Prime ∧ (x ^ 2 - 33).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a224481
