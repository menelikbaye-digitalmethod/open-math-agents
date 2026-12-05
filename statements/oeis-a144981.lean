import Mathlib

/-!
# A144981: Decimal expansion of cos(Pi/8) = cos(22.5 degrees).

Source: https://oeis.org/A144981
Credit: @marcusbuffett

Conjecture (Simon Plouffe), in the formula section of A144981:
  Equals Sum_{k>=0} A210065(k) / exp(k*Pi).

A210065 is the expansion of phi(q^2) / phi(q) in powers of q, where phi(q) = theta_3(q) =
Sum_{m in ℤ} q^(m^2) = 1 + 2 * Sum_{m >= 1} q^(m^2) is a Ramanujan theta function (offset 0,
data 1, -2, 6, -12, 22, -40, 68, ...). The coefficients of phi are defined as in the
formalization of https://oeis.org/A004405 (the expansion of 1 / theta_3^4, whose conjecture
evaluates the same theta value), those of 1 / phi recursively, and those of the quotient as a
Cauchy product. The conjecture is stated as `HasSum`, so it also asserts that the series
converges.
-/

namespace OMA.S_oeis_a144981

open Classical

/-- Coefficient of q^n in phi(q) = 1 + 2 * Sum_{m >= 1} q^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Coefficient of q^n in phi(q^2). -/
noncomputable def phiSq (n : ℕ) : ℤ := if n % 2 = 0 then theta3Coeff (n / 2) else 0

/-- Coefficient of q^n in 1 / phi(q), defined recursively since theta3Coeff 0 = 1. -/
noncomputable def inv : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), inv k.1 * theta3Coeff (n + 1 - k.1)

/-- A210065(n): the coefficient of q^n in phi(q^2) / phi(q). -/
noncomputable def A210065 (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), phiSq k * inv (n - k)

/-- Plouffe's conjecture: cos(Pi/8) = Sum_{k >= 0} A210065(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (A210065 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      (Real.cos (Real.pi / 8)) := by
  sorry

end OMA.S_oeis_a144981
