import Mathlib

/-!
# Graham's conjecture on `σ(k) - k = ⌊k/2⌋` (OEIS A376478)

Source: https://oeis.org/A376478 (CC BY-SA 4.0); R. K. Guy, Unsolved Problems in Number Theory,
Springer, 1st edition, 1981, section B2.
Credit: @timehub-uk

`A376478` is `1, 2, 3, 9, 27, 81, …`: `a(1) = 1`, `a(2) = 2` and `a(n) = 3^(n-2)` for `n > 2`.
The entry records Graham's conjecture that these are also the numbers `k` with
`σ(k) - k = ⌊k/2⌋`, where `σ(k)` is the sum of the divisors of `k`. Each listed number satisfies
the equation (for `3^m`, `σ(3^m) - 3^m = (3^m - 1)/2`); the open part is that no other `k` does.
`main` states the equivalence for every `k ≥ 1`.

Formalization notes:
* `σ(k)` is `ArithmeticFunction.sigma 1 k`; `⌊k/2⌋` is the natural division `k / 2`.
* The equation is written `σ(k) = k + k / 2`, which is `σ(k) - k = ⌊k/2⌋` without truncated
  subtraction, since `σ(k) ≥ k`.
* `k = 0` is excluded: there `σ(0) = 0` in Mathlib and the equation would hold trivially.
* Checked numerically: the solutions with `k ≤ 5 * 10^6` are exactly `1, 2` and `3^m` for
  `1 ≤ m ≤ 14`.
-/

namespace OMA.S_oeis_a376478

/-- Graham's conjecture (OEIS A376478, Guy B2): for `k ≥ 1`, `σ(k) - k = ⌊k/2⌋` exactly when
`k = 1`, `k = 2` or `k` is a positive power of `3`. -/
theorem main : ∀ k : ℕ, 0 < k →
    (ArithmeticFunction.sigma 1 k = k + k / 2 ↔ k = 1 ∨ k = 2 ∨ ∃ m : ℕ, 1 ≤ m ∧ k = 3 ^ m) := by
  sorry

end OMA.S_oeis_a376478
