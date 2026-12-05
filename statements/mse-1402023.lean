import Mathlib

/-!
# A divisor identity satisfied by odd perfect numbers

Source: https://math.stackexchange.com/questions/1402023
Credit: @ymontenegro

The source notes that if $n \geq 1$ is an odd perfect number then
$$\sigma\left(\sigma(n)^{\sigma_0(n)}\right)=\left(2^{\sigma_0(n)+1}-1\right)\cdot
  \sigma\left(\prod_{d\mid n}d^2\right),$$
where $\sigma(n)$ is the sum of the divisors and $\sigma_0(n)$ the number of divisors of $n$, and
asks for the converse: prove that if an integer $n \geq 1$ satisfies this identity then $n$ is odd
and a perfect number (that is, an odd perfect number), or give a counterexample.

Formalization notes:
* `σ 1` and `σ 0` are Mathlib's `ArithmeticFunction.sigma 1` (sum of divisors) and
  `ArithmeticFunction.sigma 0` (number of divisors); the product runs over `n.divisors`, the
  positive divisors of `n`.
* `2 ^ (σ 0 n + 1) - 1` is a subtraction in `ℕ` that never truncates, since
  `2 ^ (σ 0 n + 1) ≥ 2`.
* "Perfect" is Mathlib's `Nat.Perfect`: the proper divisors sum to `n` and `0 < n`.
* The converse asked for is stated; a counterexample would disprove it.
-/

namespace OMA.S_mse_1402023

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Every `n ≥ 1` satisfying the identity is an odd perfect number. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d ^ 2) →
    Odd n ∧ n.Perfect := by
  sorry

end OMA.S_mse_1402023
