import Mathlib

/-!
# Odd quadratically perfect numbers (OEIS A339599)

Source: https://oeis.org/A339599 (CC BY-SA 4.0); P. Lescot, An arithmetical question related to
perfect numbers, The Mathematical Gazette 104 (2020), 20-26.
Credit: @timehub-uk

A positive integer `k` is quadratically perfect when `(σ(k) - 2k)^2 = σ(k)`. The known terms are
`1, 3, 66, 491536`. Lescot showed that an even term has the form `m (2m - 1)` with `m` an even
perfect number and `2m - 1` prime, checked that there is no odd term between `5` and `10^6`, and
conjectured that there is no further odd term. That conjecture is `main`: the only odd
quadratically perfect numbers are `1` and `3`.

Formalization notes:
* `σ` is Mathlib's `ArithmeticFunction.sigma 1`, the sum of the divisors.
* `σ(k) - 2k` can be negative (for `k = 1` it is `-1`), so the equation is stated in `ℤ`.
* `k = 0` is excluded explicitly; it is not odd in any case.
* Checked numerically: the terms up to `2 * 10^6` are exactly `1, 3, 66, 491536`.
-/

namespace OMA.S_oeis_a339599

/-- `k` is quadratically perfect: `k > 0` and `(σ(k) - 2k)^2 = σ(k)`, computed in `ℤ`. -/
def IsQuadraticallyPerfect (k : ℕ) : Prop :=
  0 < k ∧ ((ArithmeticFunction.sigma 1 k : ℤ) - 2 * k) ^ 2 = (ArithmeticFunction.sigma 1 k : ℤ)

/-- Lescot's conjecture (OEIS A339599): the only odd quadratically perfect numbers are `1` and
`3`. -/
theorem main : ∀ k : ℕ, Odd k → IsQuadraticallyPerfect k → k = 1 ∨ k = 3 := by
  sorry

end OMA.S_oeis_a339599
