import Mathlib

/-!
# Gaussian integral with a constant perturbation

For the one-dimensional nonhomogeneous potential V(x)=x²+c, the integral
has the exact form exp(−tc)√(π/t). This example exhibits no logarithmic term;
it does not determine the general asymptotic expansion.

Source: https://mathoverflow.net/questions/277827
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_277827

open MeasureTheory

theorem main : ∀ t c : ℝ, 0 < t →
  (∫ x : ℝ, Real.exp (-t*(x^2+c))) = Real.exp (-t*c)*Real.sqrt (Real.pi/t) := by sorry

end OMA.S_mo_277827