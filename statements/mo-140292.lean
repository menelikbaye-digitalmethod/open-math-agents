import Mathlib

/-!
# Definite integral probably equal to zeta with known (but unusable) closed form for the indefinite integral

Source: https://mathoverflow.net/questions/140292
Credit: @zarnab222-dev

The asker writes the fractional part as F(x) = -arctan(cot(pi x))/pi + 1/2 (principal branch of
arctan), defines Z(s) = s/(s-1) - 1/2 + s * integral from 1 to infinity of (1/2 - F(x))/x^(s+1) dx,
and claims: Unless multivalued functions cause problems, we should have Z(s) = zeta(s).
This states Z(s) = riemannZeta s for every complex s with real part greater than 1 (the source
claims it for real part greater than 0; this is the special case Re s > 1). Conventions: Mathlib's
Real.cot is cos/sin, so cot(pi n) = 0 at integers n and F(n) = 1/2 there (a null set, irrelevant
for the integral); x^(s+1) is the complex power of the positive real x; the integral is the
Lebesgue integral over the open half-line (1, infinity).
-/

namespace OMA.S_mo_140292

open Real

/-- The asker's formula for the fractional part. -/
noncomputable def F (x : ℝ) : ℝ := -Real.arctan (Real.cot (π * x)) / π + 1 / 2

/-- The asker's function Z(s). -/
noncomputable def Z (s : ℂ) : ℂ :=
  s / (s - 1) - 1 / 2 + s * ∫ x in Set.Ioi (1 : ℝ), ((1 / 2 - F x : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)

theorem main : ∀ s : ℂ, 1 < s.re → Z s = riemannZeta s := by
  sorry

end OMA.S_mo_140292
