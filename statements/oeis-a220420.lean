import Mathlib

/-!
# OEIS A220420: power product expansion of the partition generating function

Source: https://oeis.org/A220420
Credit: Sudharsan Rajendiran

A220420 (offset 1) expresses `Sum_{n ≥ 0} p(n) x^n`, where `p(n)` is the partition function, as a
product `Product_{k ≥ 1} (1 + a(k) x^k)`; the data begin `1, 2, 1, 4, 1, 0, 1, 14, 1, -4, ...`.
Alkauskas (2016, Problem 3) conjectured that `a(8k+2)`, `a(8k+4)` and `a(8k+6)` are all negative and
`a(8k)` is positive for `k ≥ 1` (the statement fails for `k = 0`: `a(2) = 2`, `a(4) = 4`, `a(6) = 0`).
We state the conjecture for all `k ≥ 1`.

Conventions: the coefficients are uniquely determined one at a time: since
`P = Product_{i ≥ 1} (1 + a(i) x^i)` with `P` the partition generating function, the quotient
`P / Product_{1 ≤ i < k} (1 + a(i) x^i)` is `1 + a(k) x^k + O(x^(k+1))`, so `a(k)` is its coefficient
of `x^k`. We use this as a recursive definition over `ℚ` (the values are integers); `a 0 = 1` is a
placeholder outside the offset. This reproduces the data, and the conjecture holds for `k ≤ 49`.
-/

namespace OMA.S_oeis_a220420

/-- The partition generating function `Sum_{n ≥ 0} p(n) x^n` over `ℚ`. -/
noncomputable def P : PowerSeries ℚ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)

/-- A220420(k): the coefficient of `x^k` in `P / Product_{1 ≤ i < k} (1 + a(i) x^i)`. -/
noncomputable def a (k : ℕ) : ℚ :=
  PowerSeries.coeff k (P * (∏ i : Fin (k - 1),
    (1 + PowerSeries.C (a (i + 1)) * PowerSeries.X ^ ((i : ℕ) + 1)))⁻¹)
termination_by k
decreasing_by all_goals (have := i.isLt; omega)

/-- Conjecture (Alkauskas): for `k ≥ 1`, `a(8k+2)`, `a(8k+4)`, `a(8k+6)` are negative and `a(8k)`
is positive. -/
theorem main : ∀ k : ℕ, 1 ≤ k →
    a (8 * k + 2) < 0 ∧ a (8 * k + 4) < 0 ∧ a (8 * k + 6) < 0 ∧ 0 < a (8 * k) := by
  sorry

end OMA.S_oeis_a220420
