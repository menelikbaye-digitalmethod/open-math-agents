import Mathlib

/-!
# A219033: Numbers k such that k = x + y, sigma_1(k) = sigma_1(x) + sigma_1(y) and sigma_2(k) = sigma_2(x) + sigma_2(y).

Source: https://oeis.org/A219033
Credit: @chmillera-hub

The entry records the conjecture that this sequence is infinite.

Here `sigma_1` is the sum of the divisors and `sigma_2` is the sum of the squares of the
divisors, which are `ArithmeticFunction.sigma 1` and `ArithmeticFunction.sigma 2` in Mathlib.
The parts `x` and `y` are positive. The first term is `434 = 428 + 6`, where
`sigma_1(434) = 768 = 756 + 12` and `sigma_2(434) = 240500 = 240450 + 50`.
-/

namespace OMA.S_oeis_a219033

/-- There are infinitely many `k` that can be written as `k = x + y` with `x` and `y` positive
such that both the divisor sum and the sum of squares of divisors are additive on this
decomposition. -/
theorem main : {k : ℕ | ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ k = x + y ∧
    ArithmeticFunction.sigma 1 k = ArithmeticFunction.sigma 1 x + ArithmeticFunction.sigma 1 y ∧
    ArithmeticFunction.sigma 2 k =
      ArithmeticFunction.sigma 2 x + ArithmeticFunction.sigma 2 y}.Infinite := by
  sorry

end OMA.S_oeis_a219033
