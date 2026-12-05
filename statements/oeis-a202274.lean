import Mathlib

/-!
# A202274: Numbers k for which sigma(k) = 2^m - 1 for some m.

Source: https://oeis.org/A202274
Credit: @chmillera-hub

The entry records that, if the Goormaghtigh conjecture is valid, then 25 is the only odd prime
power (after 1) in this sequence. The statement below is that 25 is the only odd prime power
greater than 1 in the sequence.

Here `sigma` is the sum of divisors function `ArithmeticFunction.sigma 1`. An odd prime power
greater than 1 is `p ^ e` with `p` an odd prime and `e` positive. The number `25` is in the
sequence because `sigma(25) = 1 + 5 + 25 = 31 = 2 ^ 5 - 1`.
-/

namespace OMA.S_oeis_a202274

/-- If `p` is an odd prime, `e` is positive and the sum of divisors of `p ^ e` equals
`2 ^ m - 1` for some `m`, then `p ^ e = 25`. -/
theorem main : ∀ p e m : ℕ, p.Prime → Odd p → 0 < e →
    ArithmeticFunction.sigma 1 (p ^ e) = 2 ^ m - 1 → p ^ e = 25 := by
  sorry

end OMA.S_oeis_a202274
