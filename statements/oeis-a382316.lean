import Mathlib

/-!
# A382316: G.f. satisfies A(x) = A(x^2) + A(x^2)^2*A(x^3)/A(x^6), with A(0) = 0 and A'(0) = 1.

Source: https://oeis.org/A382316
Credit: @Squee451

Data (offset 1): 1, 1, 2, 2, 5, 4, 9, 7, 20, 14, 31, 24, 60, 40, 90, 66, 167, 108, 241, 176, ...

Conjecture (in the entry's comments; the entry is by Paul D. Hanna, May 08 2025): there are no
negative terms.

Conventions.
* `A` is a formal power series over ℚ with `A(0) = 0`, `A'(0) = 1`, and `A(x^k)` is formal
  substitution of `x^k` (`PowerSeries.subst`).
* `A(x^6) = x^6 + ...` is not invertible as a power series, so the quotient `A(x^3)/A(x^6)` is a
  Laurent series; the equation is stated with the denominator cleared,
  `A(x) * A(x^6) = A(x^2) * A(x^6) + A(x^2)^2 * A(x^3)`,
  which is equivalent because `A(x^6) ≠ 0` and power series over ℚ form an integral domain.
* The equation determines the coefficients one by one (the coefficient of `x^(n+6)` gives `a(n)` in
  terms of earlier ones), so the statement is about the series of the entry; it is stated for every
  series satisfying the three conditions. The coefficient `a(0) = 0` is included.
-/

namespace OMA.S_oeis_a382316

open PowerSeries in
theorem main : ∀ A : PowerSeries ℚ,
    constantCoeff A = 0 → coeff 1 A = 1 →
    A * subst (X ^ 6 : PowerSeries ℚ) A =
      subst (X ^ 2 : PowerSeries ℚ) A * subst (X ^ 6 : PowerSeries ℚ) A +
        subst (X ^ 2 : PowerSeries ℚ) A ^ 2 * subst (X ^ 3 : PowerSeries ℚ) A →
    ∀ n : ℕ, 0 ≤ coeff n A := by
  sorry

end OMA.S_oeis_a382316
