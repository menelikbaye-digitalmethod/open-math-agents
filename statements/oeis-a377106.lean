import Mathlib

/-!
# A377106: G.f. A(x) satisfies A(x)^3 = A( x^3 + 9*x*A(x)^3 ), with A(0)=0, A'(0)=1.

Source: https://oeis.org/A377106
Credit: @Squee451

Data (offset 1): 1, 3, 18, 127, 966, 7686, 63068, 529503, 4526262, 39262658, 344789172, ...

Conjecture (in the entry's comments; the entry is by Paul D. Hanna, Nov 08 2024): a(n) is odd iff
n = 2^k for some k >= 0.
(In the data the odd terms are a(1) = 1, a(2) = 3, a(4) = 127, a(8) = 529503 and
a(16) = 20570124766951.)

Conventions.
* `A` is a formal power series with integer coefficients, `a(n)` is its coefficient of `x^n`, and
  `A( x^3 + 9*x*A(x)^3 )` is formal substitution (`PowerSeries.subst`), which is defined because the
  inner series has constant term 0.
* The normalisation `A(0) = 0`, `A'(0) = 1` is `constantCoeff A = 0`, `coeff 1 A = 1`. The functional
  equation then determines every further coefficient (the coefficient of `x^(m+2)` gives `3*a(m)` in
  terms of earlier ones), so the statement is about the one series of the entry; it is stated for
  every series satisfying the three conditions. The index `n = 0` is included: `a(0) = 0` is even
  and 0 is not a power of 2.
-/

namespace OMA.S_oeis_a377106

open PowerSeries in
theorem main : ∀ A : PowerSeries ℤ,
    constantCoeff A = 0 → coeff 1 A = 1 →
    A ^ 3 = subst (X ^ 3 + 9 * X * A ^ 3) A →
    ∀ n : ℕ, Odd (coeff n A) ↔ ∃ k : ℕ, n = 2 ^ k := by
  sorry

end OMA.S_oeis_a377106
