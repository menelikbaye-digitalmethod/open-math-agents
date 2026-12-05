import Mathlib

/-!
# A327995: Decimal expansion of Gamma(3/4)/Pi^(1/4).

Source: https://oeis.org/A327995
Credit: @marcusbuffett

Conjecture (Simon Plouffe), in the formula section of A327995:
  Equals Sum_{k>=0} A004402(k) / exp(k*Pi).

A004402 is the expansion of 1 / Sum_{n=-oo..oo} x^(n^2), that is Sum_{k >= 0} A004402(k) * x^k =
1 / theta_3(x) with theta_3(x) = Sum_{m in ℤ} x^(m^2) = 1 + 2 * Sum_{m >= 1} x^(m^2) (offset 0,
data 1, -2, 4, -8, 14, -24, 40, ...). The coefficients are defined recursively from those of
theta_3, as in the formalization of https://oeis.org/A004405 (the expansion of 1 / theta_3^4,
whose conjecture evaluates the same theta value). The conjecture is stated as `HasSum`, so it
also asserts that the series converges.
-/

namespace OMA.S_oeis_a327995

open Classical

/-- Coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- A004402(n): coefficient of x^n in 1 / theta_3(x), defined recursively since
theta3Coeff 0 = 1. -/
noncomputable def A004402 : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), A004402 k.1 * theta3Coeff (n + 1 - k.1)

/-- Plouffe's conjecture: Gamma(3/4) / Pi^(1/4) = Sum_{k >= 0} A004402(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (A004402 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.Gamma (3 / 4) / Real.pi ^ (1 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a327995
