import Mathlib

/-!
# A175574: Decimal expansion of sqrt(Pi) / (Gamma(3/4))^2.

Source: https://oeis.org/A175574
Credit: @marcusbuffett

Conjecture (Simon Plouffe, Sep 09 2025), in the formula section of A175574:
  Equals Sum_{k>=0} A004018(k) / exp(k*Pi).

A004018 is the theta series of the square lattice, a(n) = number of ways of writing n as a sum of
2 squares, i.e. the coefficients of theta_3(x)^2 with theta_3(x) = Sum_{m in ℤ} x^(m^2) =
1 + 2 * Sum_{m >= 1} x^(m^2). It is defined below as that coefficient, the convolution of the
coefficients of theta_3 with themselves, as in the formalization of https://oeis.org/A004405
(the expansion of 1 / theta_3^4, whose conjecture evaluates the same theta value). The
conjecture is stated as `HasSum`, so it also asserts that the series converges.
-/

namespace OMA.S_oeis_a175574

open Classical

/-- Coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- A004018(n): the coefficient of x^n in theta_3(x)^2, the number of ways of writing n as a
sum of 2 squares of integers. -/
noncomputable def A004018 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), theta3Coeff k * theta3Coeff (n - k)

/-- Plouffe's conjecture: sqrt(Pi) / Gamma(3/4)^2 = Sum_{k >= 0} A004018(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (A004018 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 2) := by
  sorry

end OMA.S_oeis_a175574
