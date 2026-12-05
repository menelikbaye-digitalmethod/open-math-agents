import Mathlib

/-!
# A096427: Decimal expansion of 1/(sqrt(2)*G), where G is Gauss's constant A014549.

Source: https://oeis.org/A096427
Credit: @marcusbuffett

Gauss's constant (A014549) is G = 1 / agm(1, sqrt 2), the reciprocal of the arithmetic-geometric
mean of 1 and sqrt 2; the constant of this entry is C = 1 / (sqrt(2) * G) = 0.8472130847...
In the formula section of A096427, Peter Bala (Feb 26 2019) lists
  C = (1/sqrt(2)) * 1/( Sum_{n = -oo..oo} (-1)^n*exp(-Pi*n^2) )^2
and writes:
  Conjecturally, C = (1/sqrt(2)) * 1/( Sum_{n = -oo..oo} exp(-Pi*(n+1/2)^2) )^2.
The entry also records the conjecture (Simon Plouffe):
  Equals Sum_{k>=0} A004403(k) / exp(k*Pi).

A004403 is the expansion of 1 / theta_3(x)^2 with theta_3(x) = Sum_{m in ℤ} x^(m^2) =
1 + 2 * Sum_{m >= 1} x^(m^2) (offset 0, data 1, -4, 12, -32, 76, -168, ...). The coefficients
of theta_3 and theta_3^2 are defined as in the formalization of https://oeis.org/A004405 (the
expansion of 1 / theta_3^4), those of 1 / theta_3^2 recursively. `NNReal.agm` is Mathlib's
arithmetic-geometric mean. Both conjectures are stated; the second as `HasSum`, so it also
asserts that the series converges.
-/

namespace OMA.S_oeis_a096427

open Classical

/-- Gauss's constant A014549: G = 1 / agm(1, sqrt 2). -/
noncomputable def gauss : ℝ := 1 / (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)

/-- A096427: C = 1 / (sqrt(2) * G). -/
noncomputable def C : ℝ := 1 / (Real.sqrt 2 * gauss)

/-- Coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Coefficient of x^n in theta_3(x)^2. -/
noncomputable def r2 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), theta3Coeff k * theta3Coeff (n - k)

/-- A004403(n): coefficient of x^n in 1 / theta_3(x)^2, defined recursively since r2 0 = 1. -/
noncomputable def A004403 : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), A004403 k.1 * r2 (n + 1 - k.1)

/-- Bala's and Plouffe's conjectures for C = 1 / (sqrt(2) * G). -/
theorem main :
    C = (1 / Real.sqrt 2) * (1 / (∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2) ∧
    HasSum (fun k : ℕ => (A004403 k : ℝ) / Real.exp ((k : ℝ) * Real.pi)) C := by
  sorry

end OMA.S_oeis_a096427
