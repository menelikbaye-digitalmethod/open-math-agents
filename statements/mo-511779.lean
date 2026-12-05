import Mathlib

/-!
# Monotonicity of a ratio of theta-function derivatives

Source: https://mathoverflow.net/questions/511779
Credit: Sudharsan Rajendiran

The asker wants a proof that the ratio

  R(t) = (∑_{n ≥ 1} n^2 e^(-4 n^2 t)) / (∑_{n ≥ 1} n^2 e^(-n^2 t))

is decreasing in t > 0 (it is a ratio of two Brownian hitting-time densities). We formalise
the claim as strict decrease on (0, ∞). Since R is real-analytic and nonconstant on (0, ∞)
(it tends to 1/8 as t → 0+ and to 0 as t → ∞), strict and non-strict decrease are equivalent.

Conventions: the sums are written as tsums over all n : ℕ; the n = 0 term vanishes, so this is
the sum over n ≥ 1. Both series converge absolutely for t > 0.
-/

namespace OMA.S_mo_511779

/-- The ratio R(t) of the two theta-type series. -/
noncomputable def R (t : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-4 * (n : ℝ) ^ 2 * t)) /
    (∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) ^ 2 * t))

theorem main : StrictAntiOn R (Set.Ioi 0) := by
  sorry

end OMA.S_mo_511779
