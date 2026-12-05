import Mathlib

/-!
# Volumes of n-balls and Bernoulli numbers of negative order

Source: https://mathoverflow.net/questions/445428
Credit: @zarnab222-dev

The question combines the unit ball volume V_n = pi^(n/2) / Gamma(n/2 + 1) with the zeta
functional equation and the generalized Bernoulli numbers B^+_n = -n zeta(1 - n) and asserts
V_n B^+_n = V_(1-n) B^+_(1-n). This states that identity for every complex order s other
than the two points s = 0 and s = 1 (where one side involves the pole of zeta at 1);
real orders n are the special case of real s. Powers are complex powers of pi, Gamma is
Complex.Gamma and zeta is riemannZeta, with the Mathlib values at poles.
-/

namespace OMA.S_mo_445428

/-- The volume of the unit ball of dimension s, pi^(s/2) / Gamma(s/2 + 1). -/
noncomputable def V (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (s / 2) / Complex.Gamma (s / 2 + 1)

/-- The generalized Bernoulli number B^+_s = -s zeta(1 - s). -/
noncomputable def Bplus (s : ℂ) : ℂ := -s * riemannZeta (1 - s)

theorem main : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → V s * Bplus s = V (1 - s) * Bplus (1 - s) := by
  sorry

end OMA.S_mo_445428
