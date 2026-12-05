import Mathlib

/-!
# Lower bound for the Fourier cosine transform of exp(-x^α)

Source: https://mathoverflow.net/questions/366302

Credit: @max-otc

Claim: for every ω > 0 and every 1 < α < 2,
∫_0^∞ cos(ω x) exp(-x^α) dx ≥ (α^2 √π / 8) exp(-ω^2/4).
Conventions: x^α is the real power Real.rpow on x ≥ 0; the integral is the Lebesgue
(Bochner) integral over Set.Ioi 0.
Not stated here: the weaker probabilistic bound with Gamma functions given as research effort.
-/

namespace OMA.S_mo_366302

theorem main : ∀ ω α : ℝ, 0 < ω → 1 < α → α < 2 →
    (α ^ 2 * Real.sqrt Real.pi / 8) * Real.exp (-(ω ^ 2) / 4) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.cos (ω * x) * Real.exp (-(x ^ α)) := by
  sorry

end OMA.S_mo_366302
