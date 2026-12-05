import Mathlib

/-!
# A293238: Decimal expansion of the escape probability for a random walk on the 3D bcc lattice.

Source: https://oeis.org/A293238
Credit: @marcusbuffett

Conjecture (Simon Plouffe, Sep 09 2025), in the formula section of A293238:
  Equals Sum_{k>=0} A004405(k) / exp(k*Pi).

The constant: the entry's formula section gives it in closed form, "Equals Gamma(3/4)^4/Pi"
(Stefano Spezia, Apr 05 2025), equivalently (4*Pi^3)/Gamma(1/4)^4 (G. C. Greubel) and
Pi^2/(4*K(1/sqrt(2))^2); this is Watson's evaluation of the bcc lattice Green function (the
expected number of visits to the origin is the inverse, A091670). The constant is written below
as (1 / Pi) * Gamma(3/4)^4.

A004405 is the expansion of 1 / (Sum_{n=-oo..oo} x^(n^2))^4, with the definitions of the
formalization of that entry (https://oeis.org/A004405, which records the same identity as its
conjecture): Sum_{k >= 0} a(k) * x^k = 1 / theta_3(x)^4 and theta_3(x) = Sum_{m in ℤ} x^(m^2).
The conjecture is stated as `HasSum`, so it also asserts that the series converges.
-/

namespace OMA.S_oeis_a293238

open Classical

/-- Coefficient of x^n in theta_3(x) = 1 + 2 * Sum_{m >= 1} x^(m^2). -/
noncomputable def theta3Coeff (n : ℕ) : ℤ :=
  if n = 0 then 1 else if IsSquare n then 2 else 0

/-- Coefficient of x^n in theta_3(x)^2. -/
noncomputable def r2 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), theta3Coeff k * theta3Coeff (n - k)

/-- Coefficient of x^n in theta_3(x)^4. -/
noncomputable def r4 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), r2 k * r2 (n - k)

/-- A004405(n): the coefficient of x^n in 1 / theta_3(x)^4, defined recursively since
r4(0) = 1. -/
noncomputable def A004405 : ℕ → ℤ
  | 0 => 1
  | n + 1 => - ∑ k : Fin (n + 1), A004405 k.1 * r4 (n + 1 - k.1)

/-- Plouffe's conjecture: A293238 = Gamma(3/4)^4 / Pi equals Sum_{k >= 0} A004405(k) / exp(k * Pi). -/
theorem main :
    HasSum (fun k : ℕ => (A004405 k : ℝ) / Real.exp ((k : ℝ) * Real.pi))
      ((1 / Real.pi) * (Real.Gamma (3 / 4)) ^ 4) := by
  sorry

end OMA.S_oeis_a293238
