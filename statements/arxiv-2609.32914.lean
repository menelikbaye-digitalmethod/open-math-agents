import Mathlib

/-!
# Spatial integration by parts for the Kuramoto–Sivashinsky energy balance

Arnab Roy and Tobin A. Driscoll, *Amortized Generative Modeling of Invariant
Measures Across a Family of Kuramoto-Sivashinsky PDEs*, Appendix A.4,
equation (17).
https://arxiv.org/abs/2609.32914

On one spatial period, the quadratic pairing with the second derivative
is the negative squared first derivative integral. The quadratic pairing
with the fourth derivative is the squared second derivative integral.
-/

namespace OMA.S_arxiv_2609_32914

theorem main : ∀ (u : ℝ → ℝ), ContDiff ℝ 4 u → Function.Periodic u (2 * Real.pi) →
    (∫ x in (0 : ℝ)..(2 * Real.pi), u x * iteratedDeriv 2 u x) =
      -(∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2) ∧
    (∫ x in (0 : ℝ)..(2 * Real.pi), u x * iteratedDeriv 4 u x) =
      (∫ x in (0 : ℝ)..(2 * Real.pi), (iteratedDeriv 2 u x) ^ 2) := by
  sorry

end OMA.S_arxiv_2609_32914
