import Mathlib

/-!
# A228497: Decimal expansion of the fourth root of 1/2.

Source: https://oeis.org/A228497
Credit: @marcusbuffett

Conjecture (Simon Plouffe), in the formula section of A228497:
  Equals Sum_{k>=0} A189925(k) / exp(k*Pi).

A189925 is the expansion of theta_4(q) / theta_3(q) (offset 0, data 1, -4, 8, -16, 32, -56,
96, ...), with theta_3(q) = Sum_{m in ℤ} q^(m^2) =
1 + 2 * Sum_{m >= 1} q^(m^2) and theta_4(q) = theta_3(-q) = Sum_{m in ℤ} (-1)^m q^(m^2). The
coefficients of theta_3 are defined as in the formalization of https://oeis.org/A004405 (the
expansion of 1 / theta_3^4, whose conjecture evaluates the same theta value), those of
1 / theta_3 recursively, and those of the quotient as a Cauchy product. The conjecture is stated
as `HasSum`, so it also asserts that the series converges.
-/

namespace OMA.S_oeis_a228497

open Classical

/-- Coefficient of q^n in theta_3(q) = 1 + 2 * Sum_{m >= 1} q^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Coefficient of q^n in theta_4(q) = theta_3(-q). -/
noncomputable def theta4Coeff (n : ℕ) : ℤ := (-1) ^ n * theta3Coeff n

/-- Coefficient of q^n in 1 / theta_3(q), defined recursively since theta3Coeff 0 = 1. -/
noncomputable def inv : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), inv k.1 * theta3Coeff (n + 1 - k.1)

/-- A189925(n): the coefficient of q^n in theta_4(q) / theta_3(q). -/
noncomputable def A189925 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), theta4Coeff k * inv (n - k)

/-- Plouffe's conjecture: Sum_{k >= 0} A189925(k) / exp(k * Pi) = (1/2)^(1/4). -/
theorem main :
    HasSum (fun k : ℕ => (A189925 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a228497
