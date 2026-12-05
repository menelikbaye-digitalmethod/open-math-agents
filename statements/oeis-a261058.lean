import Mathlib

/-!
# A261058: Mathar's recurrence for column 1 of A213221

Source: https://oeis.org/A261058
Credit: @ivillar

Status: open conjecture (R. J. Mathar, Aug 08 2015).

A261058 (offset 1): column k = 1 of A213221, the Riordan array (f(x), x*g(x)) where f(x) is the g.f. of
A157004 and g(x) is the g.f. of A157003;
data 1, 3, 10, 32, 106, 357, 1222, 4230, 14770, 51918, 183472, 651191, ...

Conjecture (R. J. Mathar, Aug 08 2015):
n*a(n) +(n-3)*a(n-1) +3*(-7*n+10)*a(n-2) +3*(n-1)*a(n-3) +40*(n-2)*a(n-4) +2*(-2*n+3)*a(n-5)
+10*(-2*n+5)*a(n-6) = 0.

Formalization: the g.f. of A157004 is f(x) = 1/sqrt(1 - 4*x*(1 - x^2)) and the g.f. of A157003 is
g(x) = c(x*(1 - x^2)), with c(y) = (1 - sqrt(1 - 4*y))/(2*y) the Catalan g.f. (both as recorded in those
entries). So S is the formal power series over ℚ with S^2 = 1 - 4*x*(1 - x^2) and constant term 1, that is
S = sqrt(1 - 4*x*(1 - x^2)) (the constant term selects the branch of the square root); F is determined by
F*S = 1; g is determined by 2*(1 - x^2)*(x*g) = 1 - S; and column 1 of the Riordan array has g.f.
H = F*(x*g), so a(n) = [x^n] H for n >= 1. The recurrence is stated for n >= 7, where all of
a(n-6), ..., a(n) are terms of the sequence (offset 1).
-/

namespace OMA.S_oeis_a261058

open PowerSeries

/-- Mathar's conjectured recurrence for A261058, for every `n ≥ 7`. -/
theorem main : ∀ S F g H : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X * (1 - X ^ 2) →
    coeff 0 S = 1 →
    F * S = 1 →
    2 * (1 - X ^ 2) * (X * g) = 1 - S →
    H = F * (X * g) →
    ∀ n : ℕ, 7 ≤ n →
      (n : ℚ) * coeff n H + ((n : ℚ) - 3) * coeff (n - 1) H +
        3 * (-7 * (n : ℚ) + 10) * coeff (n - 2) H + 3 * ((n : ℚ) - 1) * coeff (n - 3) H +
        40 * ((n : ℚ) - 2) * coeff (n - 4) H + 2 * (-2 * (n : ℚ) + 3) * coeff (n - 5) H +
        10 * (-2 * (n : ℚ) + 5) * coeff (n - 6) H = 0 := by
  sorry

end OMA.S_oeis_a261058
