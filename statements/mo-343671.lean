import Mathlib

/-!
# Alternating series of arithmetic function values

Source: https://mathoverflow.net/questions/343671
Credit: @zarnab222-dev

On the way to its question on the error term, the source uses sigma(2n) relations to derive
sum_{n <= 4x} (-1)^n sigma(n) = - sum_{n <= 4x} sigma(n) + 6 sum_{n <= 2x} sigma(n)
- 4 sum_{n <= x} sigma(n), that is A(4x) = -S(4x) + 6 S(2x) - 4 S(x) with
S(y) = sum_{n <= y} sigma(n). This states that identity for every real x, where
sigma(n) = sum of the divisors of n and the sums run over the integers 1 <= n <= y
(empty for y < 1).
-/

namespace OMA.S_mo_343671

/-- `S y = sum_{1 <= n <= y} sigma(n)`. -/
noncomputable def S (y : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (ArithmeticFunction.sigma 1 n : ℤ)

/-- `A y = sum_{1 <= n <= y} (-1)^n sigma(n)`. -/
noncomputable def A (y : ℝ) : ℤ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (-1) ^ n * (ArithmeticFunction.sigma 1 n : ℤ)

theorem main : ∀ x : ℝ, A (4 * x) = -S (4 * x) + 6 * S (2 * x) - 4 * S x := by
  sorry

end OMA.S_mo_343671
