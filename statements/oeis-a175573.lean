import Mathlib

/-!
# A175573: Decimal expansion of Pi^(1/4)/Gamma(3/4).

Source: https://oeis.org/A175573
Credit: @marcusbuffett

Conjecture (Simon Plouffe), in the formula section of A175573:
  Equals Sum_{k>=0} A000122(k) / exp(k*Pi).

A000122 is the expansion of the Jacobi theta function theta_3(x) = Sum_{m in ℤ} x^(m^2) =
1 + 2 * Sum_{m >= 1} x^(m^2): the number of ways of writing n as a square of an integer
(offset 0, data 1, 2, 0, 0, 2, 0, 0, 0, 0, 2, ...). It is defined below as in the formalization
of https://oeis.org/A004405 (the expansion of 1 / theta_3^4, whose conjecture evaluates the same
theta value). The conjecture is stated as `HasSum`, so it also asserts that the series
converges.
-/

namespace OMA.S_oeis_a175573

open Classical

/-- A000122(n): coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Plouffe's conjecture: Pi^(1/4) / Gamma(3/4) = Sum_{k >= 0} A000122(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (theta3Coeff k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.pi ^ (1 / 4 : ℝ) / Real.Gamma (3 / 4)) := by
  sorry

end OMA.S_oeis_a175573
