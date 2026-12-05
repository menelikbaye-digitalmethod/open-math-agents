import Mathlib

/-!
# A248557: Decimal expansion of (Pi/2)^(1/4)/Gamma(3/4).

Source: https://oeis.org/A248557
Credit: @marcusbuffett

Conjecture (Simon Plouffe), in the formula section of A248557:
  Equals Sum_{k>=0} A002448(k) / exp(k*Pi).

A002448 is the expansion of the Jacobi theta function theta_4(x) = Sum_{m in ℤ} (-1)^m x^(m^2) =
1 + 2 * Sum_{m >= 1} (-1)^m x^(m^2) (offset 0, data 1, -2, 0, 0, 2, 0, 0, 0, 0, -2, ...). Its
coefficient of x^n is (-1)^n times that of theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2), since
m^2 and m have the same parity. The coefficients of theta_3 are defined as in the formalization
of https://oeis.org/A004405 (the expansion of 1 / theta_3^4, whose conjecture evaluates the
companion theta value). The conjecture is stated as `HasSum`, so it also asserts that the
series converges.
-/

namespace OMA.S_oeis_a248557

open Classical

/-- Coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- A002448(n): coefficient of x^n in theta_4(x) = theta_3(-x). -/
noncomputable def A002448 (n : ℕ) : ℤ := (-1) ^ n * theta3Coeff n

/-- Plouffe's conjecture: (Pi/2)^(1/4) / Gamma(3/4) = Sum_{k >= 0} A002448(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (A002448 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      ((Real.pi / 2) ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  sorry

end OMA.S_oeis_a248557
