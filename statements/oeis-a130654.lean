import Mathlib

/-!
# Powers of two in ratios of Taylor coefficient numerators

Alexander Adamchuk conjectured that for every index `n ≥ 1`, the ratio
A002430(n) / A046990(n) is a power of two. These are the reduced numerators
of the coefficients of degrees `2*n-1` in `tan x` and `2*n` in `log(sec x)`.
The Bernoulli formula is given in A002430. Since the derivative of `log(sec x)`
is `tan x`, integration divides the first coefficient by `2*n`.

Source: https://oeis.org/A130654
Coefficient formulas: https://oeis.org/A002430 and https://oeis.org/A046990
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a130654

/-- Coefficient of degree `2*n-1` in the Taylor series of the tangent, for positive `n`. -/
def tangentCoeff (n : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n - 1) * 4 ^ n * (4 ^ n - 1) * bernoulli (2 * n) / (2 * n).factorial

/-- Coefficient of degree `2*n` in the Taylor series of `log(sec x)`, for positive `n`. -/
def logSecCoeff (n : ℕ) : ℚ := tangentCoeff n / ((2 * n : ℕ) : ℚ)

/-- The reduced numerator of each tangent coefficient is a power of two times
that of the corresponding log-secant coefficient. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m : ℕ,
    (tangentCoeff n).num = (2 : ℤ) ^ m * (logSecCoeff n).num := by
  sorry

end OMA.S_oeis_a130654
