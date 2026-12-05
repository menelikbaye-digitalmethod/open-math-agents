import Mathlib

/-!
# OEIS A273991: conjectured relation between odd Bessel moments t(5,k)

Source: https://oeis.org/A273991
Credit: @max-otc

Claim: t(5,5) = 76/15 * t(5,3) - 16/45 * t(5,1), where t(5,k) = ∫_0^∞ x^k I0(x)^2 K0(x)^3 dx.
Conventions: I0 is given by its power series and K0(x) = ∫_0^∞ exp(-x cosh t) dt for x > 0.
Integrals are Lebesgue integrals over Ioi 0.
Not stated here: the decimal expansion of t(5,5).
-/

namespace OMA.S_oeis_a273991

/-- Modified Bessel function I0 via its power series. -/
noncomputable def I0 (x : ℝ) : ℝ := ∑' k : ℕ, (x / 2) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)

/-- Modified Bessel function K0 via the integral representation, valid for x > 0. -/
noncomputable def K0 (x : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh t)

/-- The Bessel moment t(5,k) = ∫_0^∞ x^k I0(x)^2 K0(x)^3 dx. -/
noncomputable def t5 (k : ℕ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), x ^ k * I0 x ^ 2 * K0 x ^ 3

theorem main : t5 5 = 76 / 15 * t5 3 - 16 / 45 * t5 1 := by
  sorry

end OMA.S_oeis_a273991
